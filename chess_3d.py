#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
3D Шахматы (стиль 1988) — десктоп-программа на Python + PyQt5.
Один файл, без внешних ассетов. Рендер на QPainter (painter's algorithm).
"""

import sys
import math
import time
import random
from PyQt5.QtCore import Qt, QPoint, QThread, pyqtSignal
from PyQt5.QtGui import QPainter, QColor, QPen, QPolygonF, QFont, QBrush
from PyQt5.QtWidgets import (
    QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
    QPushButton, QComboBox, QLabel, QDialog, QFrame
)

# ====================== 3D-МАТЕМАТИКА ======================

class V3:
    __slots__ = ("x", "y", "z")
    def __init__(self, x, y, z):
        self.x = float(x); self.y = float(y); self.z = float(z)

    def __add__(self, o): return V3(self.x + o.x, self.y + o.y, self.z + o.z)
    def __sub__(self, o): return V3(self.x - o.x, self.y - o.y, self.z - o.z)
    def __mul__(self, s): return V3(self.x * s, self.y * s, self.z * s)

    def dot(self, o): return self.x * o.x + self.y * o.y + self.z * o.z

    def cross(self, o):
        return V3(
            self.y * o.z - self.z * o.y,
            self.z * o.x - self.x * o.z,
            self.x * o.y - self.y * o.x
        )

    def norm(self):
        l = math.sqrt(self.x * self.x + self.y * self.y + self.z * self.z)
        if l > 1e-8:
            inv = 1.0 / l
            return V3(self.x * inv, self.y * inv, self.z * inv)
        return V3(0.0, 1.0, 0.0)


# ====================== ШАХМАТНАЯ ЛОГИКА ======================

WHITE = 0
BLACK = 1

PAWN = 1
KNIGHT = 2
BISHOP = 3
ROOK = 4
QUEEN = 5
KING = 6

KIND_SYM = {
    PAWN: "П", KNIGHT: "К", BISHOP: "С",
    ROOK: "Л", QUEEN: "Ф", KING: "Кр"
}


class Board:
    """Состояние шахматной доски."""
    __slots__ = ("pieces", "turn", "castling", "en_passant")

    def __init__(self):
        self.pieces = [0] * 64
        back = [ROOK, KNIGHT, BISHOP, QUEEN, KING, BISHOP, KNIGHT, ROOK]
        for c in range(8):
            self.pieces[c] = (WHITE << 3) | back[c]
            self.pieces[8 + c] = (WHITE << 3) | PAWN
            self.pieces[48 + c] = (BLACK << 3) | PAWN
            self.pieces[56 + c] = (BLACK << 3) | back[c]
        self.turn = WHITE
        self.castling = 0b1111
        self.en_passant = -1

    def copy(self):
        b = Board.__new__(Board)
        b.pieces = self.pieces[:]
        b.turn = self.turn
        b.castling = self.castling
        b.en_passant = self.en_passant
        return b

    @staticmethod
    def in_bounds(r, c):
        return 0 <= r < 8 and 0 <= c < 8

    def get(self, r, c):
        return self.pieces[r * 8 + c]

    def set(self, r, c, val):
        self.pieces[r * 8 + c] = val

    def is_attacked(self, r, c, by_color):
        ri, ci = r, c

        # Пешки
        pr = ri - 1 if by_color == WHITE else ri + 1
        for dc in (-1, 1):
            pc = ci + dc
            if self.in_bounds(pr, pc):
                p = self.get(pr, pc)
                if p and (p >> 3) == by_color and (p & 7) == PAWN:
                    return True

        # Кони
        for dr, dc in ((-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)):
            nr, nc = ri + dr, ci + dc
            if self.in_bounds(nr, nc):
                p = self.get(nr, nc)
                if p and (p >> 3) == by_color and (p & 7) == KNIGHT:
                    return True

        # Король
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                if dr == 0 and dc == 0:
                    continue
                nr, nc = ri + dr, ci + dc
                if self.in_bounds(nr, nc):
                    p = self.get(nr, nc)
                    if p and (p >> 3) == by_color and (p & 7) == KING:
                        return True

        # Слоны / Ферзи
        for dr, dc in ((-1,-1),(-1,1),(1,-1),(1,1)):
            nr, nc = ri + dr, ci + dc
            while self.in_bounds(nr, nc):
                p = self.get(nr, nc)
                if p:
                    if (p >> 3) == by_color:
                        k = p & 7
                        if k == BISHOP or k == QUEEN:
                            return True
                    break
                nr += dr; nc += dc

        # Ладьи / Ферзи
        for dr, dc in ((-1,0),(1,0),(0,-1),(0,1)):
            nr, nc = ri + dr, ci + dc
            while self.in_bounds(nr, nc):
                p = self.get(nr, nc)
                if p:
                    if (p >> 3) == by_color:
                        k = p & 7
                        if k == ROOK or k == QUEEN:
                            return True
                    break
                nr += dr; nc += dc

        return False

    def find_king(self, color):
        target = (color << 3) | KING
        for i in range(64):
            if self.pieces[i] == target:
                return i // 8, i % 8
        return None

    def in_check(self, color):
        k = self.find_king(color)
        if k is None:
            return False
        return self.is_attacked(k[0], k[1], 1 - color)

    def pseudo_moves(self, r, c):
        res = []
        p = self.get(r, c)
        if not p:
            return res
        color = p >> 3
        kind = p & 7

        if kind == PAWN:
            dir_ = 1 if color == WHITE else -1
            start_r = 1 if color == WHITE else 6
            promo_r = 7 if color == WHITE else 0

            nr = r + dir_
            if self.in_bounds(nr, c) and self.get(nr, c) == 0:
                if nr == promo_r:
                    for pk in (QUEEN, ROOK, BISHOP, KNIGHT):
                        res.append((r, c, nr, c, pk, False, False))
                else:
                    res.append((r, c, nr, c, 0, False, False))
                    if r == start_r:
                        nr2 = r + dir_ * 2
                        if self.in_bounds(nr2, c) and self.get(nr2, c) == 0:
                            res.append((r, c, nr2, c, 0, False, False))

            for dc in (-1, 1):
                nc = c + dc
                if self.in_bounds(nr, nc):
                    t = self.get(nr, nc)
                    if t and (t >> 3) != color:
                        if nr == promo_r:
                            for pk in (QUEEN, ROOK, BISHOP, KNIGHT):
                                res.append((r, c, nr, nc, pk, False, False))
                        else:
                            res.append((r, c, nr, nc, 0, False, False))
                    elif t == 0 and self.en_passant == nr * 8 + nc:
                        cap = self.get(r, nc)
                        if cap and (cap >> 3) != color and (cap & 7) == PAWN:
                            res.append((r, c, nr, nc, 0, True, False))

        elif kind == KNIGHT:
            for dr, dc in ((-2,-1),(-2,1),(-1,-2),(-1,2),(1,-2),(1,2),(2,-1),(2,1)):
                nr, nc = r + dr, c + dc
                if self.in_bounds(nr, nc):
                    t = self.get(nr, nc)
                    if t == 0 or (t >> 3) != color:
                        res.append((r, c, nr, nc, 0, False, False))

        elif kind in (BISHOP, ROOK, QUEEN):
            if kind == BISHOP:
                dirs = ((-1,-1),(-1,1),(1,-1),(1,1))
            elif kind == ROOK:
                dirs = ((-1,0),(1,0),(0,-1),(0,1))
            else:
                dirs = ((-1,-1),(-1,1),(1,-1),(1,1),(-1,0),(1,0),(0,-1),(0,1))
            for dr, dc in dirs:
                nr, nc = r + dr, c + dc
                while self.in_bounds(nr, nc):
                    t = self.get(nr, nc)
                    if t:
                        if (t >> 3) != color:
                            res.append((r, c, nr, nc, 0, False, False))
                        break
                    res.append((r, c, nr, nc, 0, False, False))
                    nr += dr; nc += dc

        elif kind == KING:
            for dr in (-1, 0, 1):
                for dc in (-1, 0, 1):
                    if dr == 0 and dc == 0:
                        continue
                    nr, nc = r + dr, c + dc
                    if self.in_bounds(nr, nc):
                        t = self.get(nr, nc)
                        if t == 0 or (t >> 3) != color:
                            res.append((r, c, nr, nc, 0, False, False))

            if color == WHITE and (r, c) == (0, 4):
                if (self.castling & 1) and self.get(0, 5) == 0 and self.get(0, 6) == 0 \
                        and self.get(0, 7) == ((WHITE << 3) | ROOK) \
                        and not self.is_attacked(0, 4, BLACK) \
                        and not self.is_attacked(0, 5, BLACK) \
                        and not self.is_attacked(0, 6, BLACK):
                    res.append((0, 4, 0, 6, 0, False, True))
                if (self.castling & 2) and self.get(0, 3) == 0 and self.get(0, 2) == 0 and self.get(0, 1) == 0 \
                        and self.get(0, 0) == ((WHITE << 3) | ROOK) \
                        and not self.is_attacked(0, 4, BLACK) \
                        and not self.is_attacked(0, 3, BLACK) \
                        and not self.is_attacked(0, 2, BLACK):
                    res.append((0, 4, 0, 2, 0, False, True))
            elif color == BLACK and (r, c) == (7, 4):
                if (self.castling & 4) and self.get(7, 5) == 0 and self.get(7, 6) == 0 \
                        and self.get(7, 7) == ((BLACK << 3) | ROOK) \
                        and not self.is_attacked(7, 4, WHITE) \
                        and not self.is_attacked(7, 5, WHITE) \
                        and not self.is_attacked(7, 6, WHITE):
                    res.append((7, 4, 7, 6, 0, False, True))
                if (self.castling & 8) and self.get(7, 3) == 0 and self.get(7, 2) == 0 and self.get(7, 1) == 0 \
                        and self.get(7, 0) == ((BLACK << 3) | ROOK) \
                        and not self.is_attacked(7, 4, WHITE) \
                        and not self.is_attacked(7, 3, WHITE) \
                        and not self.is_attacked(7, 2, WHITE):
                    res.append((7, 4, 7, 2, 0, False, True))

        return res

    def apply(self, mv):
        fr, fc, tr, tc, promo, is_ep, is_castle = mv
        moving = self.get(fr, fc)
        color = self.turn

        if is_ep:
            cap_r = tr - 1 if color == WHITE else tr + 1
            self.set(cap_r, tc, 0)

        if is_castle:
            if tc == 6:
                rook = self.get(fr, 7)
                self.set(fr, 5, rook)
                self.set(fr, 7, 0)
            elif tc == 2:
                rook = self.get(fr, 0)
                self.set(fr, 3, rook)
                self.set(fr, 0, 0)

        self.set(fr, fc, 0)
        if promo:
            placed = (color << 3) | promo
        else:
            placed = moving
        self.set(tr, tc, placed)

        if moving:
            kind = moving & 7
            if kind == KING:
                if color == WHITE:
                    self.castling &= ~0b0011
                else:
                    self.castling &= ~0b1100
            elif kind == ROOK:
                if (fr, fc) == (0, 0): self.castling &= ~2
                if (fr, fc) == (0, 7): self.castling &= ~1
                if (fr, fc) == (7, 0): self.castling &= ~8
                if (fr, fc) == (7, 7): self.castling &= ~4

        if (tr, tc) == (0, 0): self.castling &= ~2
        if (tr, tc) == (0, 7): self.castling &= ~1
        if (tr, tc) == (7, 0): self.castling &= ~8
        if (tr, tc) == (7, 7): self.castling &= ~4

        self.en_passant = -1
        if moving and (moving & 7) == PAWN and abs(fr - tr) == 2:
            self.en_passant = ((fr + tr) // 2) * 8 + fc

        self.turn = 1 - color

    def legal_moves(self, color=None):
        if color is None:
            color = self.turn
        out = []
        for idx in range(64):
            p = self.pieces[idx]
            if p and (p >> 3) == color:
                r, c = idx // 8, idx % 8
                for mv in self.pseudo_moves(r, c):
                    cp = self.copy()
                    cp.apply(mv)
                    if not cp.in_check(color):
                        out.append(mv)
        return out

    def legal_from(self, r, c):
        p = self.get(r, c)
        if not p or (p >> 3) != self.turn:
            return []
        color = self.turn
        res = []
        for mv in self.pseudo_moves(r, c):
            cp = self.copy()
            cp.apply(mv)
            if not cp.in_check(color):
                res.append(mv)
        return res

    def status(self):
        moves = self.legal_moves(self.turn)
        chk = self.in_check(self.turn)
        if not moves:
            if chk:
                return ("mate", 1 - self.turn)
            return ("stalemate", -1)
        if chk:
            return ("check", self.turn)
        return ("playing", self.turn)


# ====================== ИИ (NEGAMAX + ALPHA-BETA) ======================

PIECE_VAL = {0: 0, PAWN: 100, KNIGHT: 320, BISHOP: 330, ROOK: 500, QUEEN: 900, KING: 20000}

PST_PAWN = [
    0,  0,  0,  0,  0,  0,  0,  0,
   50, 50, 50, 50, 50, 50, 50, 50,
   10, 10, 20, 30, 30, 20, 10, 10,
    5,  5, 10, 25, 25, 10,  5,  5,
    0,  0,  0, 20, 20,  0,  0,  0,
    5, -5,-10,  0,  0,-10, -5,  5,
    5, 10, 10,-20,-20, 10, 10,  5,
    0,  0,  0,  0,  0,  0,  0,  0,
]
PST_KNIGHT = [
  -50,-40,-30,-30,-30,-30,-40,-50,
  -40,-20,  0,  0,  0,  0,-20,-40,
  -30,  0, 10, 15, 15, 10,  0,-30,
  -30,  5, 15, 20, 20, 15,  5,-30,
  -30,  0, 15, 20, 20, 15,  0,-30,
  -30,  5, 10, 15, 15, 10,  5,-30,
  -40,-20,  0,  5,  5,  0,-20,-40,
  -50,-40,-30,-30,-30,-30,-40,-50,
]
PST_BISHOP = [
  -20,-10,-10,-10,-10,-10,-10,-20,
  -10,  0,  0,  0,  0,  0,  0,-10,
  -10,  0,  5, 10, 10,  5,  0,-10,
  -10,  5,  5, 10, 10,  5,  5,-10,
  -10,  0, 10, 10, 10, 10,  0,-10,
  -10, 10, 10, 10, 10, 10, 10,-10,
  -10,  5,  0,  0,  0,  0,  5,-10,
  -20,-10,-10,-10,-10,-10,-10,-20,
]
PST_ROOK = [
    0,  0,  0,  0,  0,  0,  0,  0,
    5, 10, 10, 10, 10, 10, 10,  5,
   -5,  0,  0,  0,  0,  0,  0, -5,
   -5,  0,  0,  0,  0,  0,  0, -5,
   -5,  0,  0,  0,  0,  0,  0, -5,
   -5,  0,  0,  0,  0,  0,  0, -5,
   -5,  0,  0,  0,  0,  0,  0, -5,
    0,  0,  0,  5,  5,  0,  0,  0,
]
PST_QUEEN = [
  -20,-10,-10, -5, -5,-10,-10,-20,
  -10,  0,  0,  0,  0,  0,  0,-10,
  -10,  0,  5,  5,  5,  5,  0,-10,
   -5,  0,  5,  5,  5,  5,  0, -5,
    0,  0,  5,  5,  5,  5,  0, -5,
  -10,  5,  5,  5,  5,  5,  0,-10,
  -10,  0,  5,  0,  0,  0,  0,-10,
  -20,-10,-10, -5, -5,-10,-10,-20,
]
PST_KING = [
  -30,-40,-40,-50,-50,-40,-40,-30,
  -30,-40,-40,-50,-50,-40,-40,-30,
  -30,-40,-40,-50,-50,-40,-40,-30,
  -30,-40,-40,-50,-50,-40,-40,-30,
  -20,-30,-30,-40,-40,-30,-30,-20,
  -10,-20,-20,-20,-20,-20,-20,-10,
   20, 20,  0,  0,  0,  0, 20, 20,
   20, 30, 10,  0,  0, 10, 30, 20,
]

PST_ALL = {
    PAWN: PST_PAWN, KNIGHT: PST_KNIGHT, BISHOP: PST_BISHOP,
    ROOK: PST_ROOK, QUEEN: PST_QUEEN, KING: PST_KING
}


def evaluate(board):
    score = 0
    for idx in range(64):
        p = board.pieces[idx]
        if not p:
            continue
        color = p >> 3
        kind = p & 7
        r, c = idx // 8, idx % 8
        pst_idx = idx if color == WHITE else (7 - r) * 8 + c
        v = PIECE_VAL[kind] + PST_ALL[kind][pst_idx]
        if color == WHITE:
            score += v
        else:
            score -= v
    return score


class SearchAborted(Exception):
    pass


class AISearch:
    def __init__(self, board, difficulty):
        self.board = board
        self.diff = difficulty
        self.deadline = 0.0
        self.nodes = 0

    def check_time(self):
        self.nodes += 1
        if (self.nodes & 1023) == 0 and time.monotonic() >= self.deadline:
            raise SearchAborted()

    def order_moves(self, moves):
        b = self.board
        def key(mv):
            tr, tc = mv[2], mv[3]
            promo = mv[4]
            s = 0
            target = b.get(tr, tc)
            if target:
                s += PIECE_VAL[target & 7] * 10
            if promo:
                s += 800
            return -s
        moves.sort(key=key)

    def quiescence(self, alpha, beta, color):
        self.check_time()
        saved = self.board

        stand = evaluate(saved)
        stand = stand if color == WHITE else -stand
        if stand >= beta:
            return beta
        if stand > alpha:
            alpha = stand

        moves = []
        for idx in range(64):
            p = saved.pieces[idx]
            if p and (p >> 3) == color:
                r, c = idx // 8, idx % 8
                for mv in saved.pseudo_moves(r, c):
                    if saved.get(mv[2], mv[3]) or mv[4]:
                        moves.append(mv)
        self.order_moves(moves)

        for mv in moves:
            cp = saved.copy()
            cp.apply(mv)
            if cp.in_check(color):
                continue
            self.board = cp
            try:
                score = -self.quiescence(-beta, -alpha, 1 - color)
            finally:
                self.board = saved

            if score >= beta:
                return beta
            if score > alpha:
                alpha = score
        return alpha

    def negamax(self, depth, alpha, beta, color):
        self.check_time()
        if depth <= 0:
            return self.quiescence(alpha, beta, color)

        saved = self.board
        moves = saved.legal_moves(color)
        if not moves:
            if saved.in_check(color):
                return -100000 - depth
            return 0

        self.order_moves(moves)
        best = -999999
        for mv in moves:
            cp = saved.copy()
            cp.apply(mv)
            self.board = cp
            try:
                score = -self.negamax(depth - 1, -beta, -alpha, 1 - color)
            finally:
                self.board = saved
            if score > best:
                best = score
            if best > alpha:
                alpha = best
            if alpha >= beta:
                break
        return best

    def find_best(self):
        cfg = {
            0: (1, 0.12, True),   # Новичок
            1: (2, 0.35, False),  # Лёгкий
            2: (3, 0.80, False),  # Средний
            3: (4, 1.50, False),  # Сложный
            4: (5, 2.20, False),  # Эксперт
            5: (6, 3.20, False),  # Гроссмейстерский
        }
        max_depth, time_lim, is_random = cfg.get(self.diff, (3, 0.8, False))
        self.deadline = time.monotonic() + time_lim

        root = self.board
        color = root.turn
        moves = root.legal_moves(color)
        if not moves:
            return None

        if is_random:
            captures = [m for m in moves if root.get(m[2], m[3])]
            if captures and random.random() < 0.45:
                return random.choice(captures)
            return random.choice(moves)

        self.order_moves(moves)
        best_move = moves[0]

        for d in range(1, max_depth + 1):
            alpha = -999999
            beta = 999999
            iter_best = None
            iter_score = -999999
            try:
                for mv in moves:
                    cp = root.copy()
                    cp.apply(mv)
                    self.board = cp
                    try:
                        score = -self.negamax(d - 1, -beta, -alpha, 1 - color)
                    finally:
                        self.board = root
                    if score > iter_score:
                        iter_score = score
                        iter_best = mv
                    if score > alpha:
                        alpha = score
                if iter_best is not None:
                    best_move = iter_best
                    moves.remove(best_move)
                    moves.insert(0, best_move)
            except SearchAborted:
                break

        return best_move


class AIThread(QThread):
    finished_move = pyqtSignal(int, object)

    def __init__(self, board, difficulty, generation):
        super().__init__()
        self.board = board.copy()
        self.difficulty = difficulty
        self.generation = generation

    def run(self):
        time.sleep(0.15)
        search = AISearch(self.board, self.difficulty)
        mv = search.find_best()
        self.finished_move.emit(self.generation, mv)


# ====================== 3D-РЕНДЕР (1988) ======================

class Face:
    __slots__ = ("pts", "normal", "base_color", "stroke")
    def __init__(self, pts, normal, base_color, stroke_color=None):
        self.pts = pts
        self.normal = normal
        self.base_color = base_color
        self.stroke = QColor(8, 10, 18) if stroke_color is None else stroke_color


def quantize_shade(base_rgb, normal, light):
    ndl = max(0.0, normal.norm().dot(light.norm()))
    if ndl > 0.70:
        lv = 1.28
    elif ndl > 0.40:
        lv = 1.00
    elif ndl > 0.15:
        lv = 0.72
    else:
        lv = 0.45
    r = min(255, int(base_rgb[0] * lv))
    g = min(255, int(base_rgb[1] * lv))
    b = min(255, int(base_rgb[2] * lv))
    return QColor(r, g, b)


def add_box(faces, cx, cy, cz, sx, sy, sz, rgb):
    hx, hy, hz = sx * 0.5, sy * 0.5, sz * 0.5
    def P(dx, dy, dz):
        return V3(cx + dx, cy + dy, cz + dz)

    quads = [
        ([P(-hx, hy, -hz), P(hx, hy, -hz), P(hx, hy, hz), P(-hx, hy, hz)], V3(0, 1, 0)),
        ([P(-hx, -hy, hz), P(hx, -hy, hz), P(hx, hy, hz), P(-hx, hy, hz)], V3(0, 0, 1)),
        ([P(hx, -hy, -hz), P(-hx, -hy, -hz), P(-hx, hy, -hz), P(hx, hy, -hz)], V3(0, 0, -1)),
        ([P(hx, -hy, hz), P(hx, -hy, -hz), P(hx, hy, -hz), P(hx, hy, hz)], V3(1, 0, 0)),
        ([P(-hx, -hy, -hz), P(-hx, -hy, hz), P(-hx, hy, hz), P(-hx, hy, -hz)], V3(-1, 0, 0)),
        ([P(-hx, -hy, -hz), P(hx, -hy, -hz), P(hx, -hy, hz), P(-hx, -hy, hz)], V3(0, -1, 0)),
    ]
    for pts, n in quads:
        faces.append(Face(pts, n, rgb))


def add_pyramid(faces, cx, cy, cz, w, h, rgb):
    hw = w * 0.5
    apex = V3(cx, cy + h, cz)
    cr = [
        V3(cx - hw, cy, cz + hw),
        V3(cx + hw, cy, cz + hw),
        V3(cx + hw, cy, cz - hw),
        V3(cx - hw, cy, cz - hw),
    ]
    inner = V3(cx, cy + h * 0.25, cz)
    for i in range(4):
        a = cr[i]
        b = cr[(i + 1) % 4]
        n = (b - a).cross(apex - a).norm()
        fc = (a + b + apex) * (1.0 / 3.0)
        if n.dot(fc - inner) < 0:
            n = n * -1.0
        faces.append(Face([a, b, apex], n, rgb))


def add_piece_faces(faces, color, kind, wx, wz):
    if color == WHITE:
        rgb = (236, 224, 198)
    else:
        rgb = (78, 92, 142)

    y0 = 0.18
    add_box(faces, wx, y0 + 0.08, wz, 0.72, 0.16, 0.72, rgb)

    if kind == PAWN:
        add_box(faces, wx, y0 + 0.36, wz, 0.42, 0.40, 0.42, rgb)
        add_pyramid(faces, wx, y0 + 0.56, wz, 0.46, 0.34, rgb)
    elif kind == ROOK:
        add_box(faces, wx, y0 + 0.55, wz, 0.52, 0.78, 0.52, rgb)
        add_box(faces, wx, y0 + 0.98, wz, 0.66, 0.12, 0.66, rgb)
        for dx, dz in ((-0.26, -0.26), (0.26, -0.26), (-0.26, 0.26), (0.26, 0.26)):
            add_box(faces, wx + dx, y0 + 1.10, wz + dz, 0.16, 0.16, 0.16, rgb)
    elif kind == KNIGHT:
        add_box(faces, wx, y0 + 0.42, wz, 0.46, 0.52, 0.46, rgb)
        add_box(faces, wx - 0.05, y0 + 0.86, wz + 0.08, 0.34, 0.42, 0.54, rgb)
        add_box(faces, wx - 0.12, y0 + 1.14, wz + 0.22, 0.24, 0.20, 0.32, rgb)
        add_pyramid(faces, wx - 0.12, y0 + 1.24, wz + 0.06, 0.18, 0.18, rgb)
    elif kind == BISHOP:
        add_box(faces, wx, y0 + 0.46, wz, 0.44, 0.60, 0.44, rgb)
        add_box(faces, wx, y0 + 0.86, wz, 0.52, 0.20, 0.52, rgb)
        add_pyramid(faces, wx, y0 + 0.96, wz, 0.42, 0.48, rgb)
        add_box(faces, wx, y0 + 1.48, wz, 0.14, 0.14, 0.14, rgb)
    elif kind == QUEEN:
        add_box(faces, wx, y0 + 0.50, wz, 0.48, 0.68, 0.48, rgb)
        add_box(faces, wx, y0 + 0.92, wz, 0.62, 0.20, 0.62, rgb)
        for i in range(4):
            ang = i * math.pi / 2.0 + 0.785
            add_box(faces, wx + math.cos(ang) * 0.24, y0 + 1.18, wz + math.sin(ang) * 0.24,
                    0.14, 0.34, 0.14, rgb)
        add_box(faces, wx, y0 + 1.40, wz, 0.18, 0.22, 0.18, rgb)
    elif kind == KING:
        add_box(faces, wx, y0 + 0.52, wz, 0.50, 0.72, 0.50, rgb)
        add_box(faces, wx, y0 + 0.94, wz, 0.64, 0.20, 0.64, rgb)
        add_box(faces, wx, y0 + 1.20, wz, 0.22, 0.34, 0.22, rgb)
        add_box(faces, wx, y0 + 1.46, wz, 0.40, 0.12, 0.12, rgb)
        add_box(faces, wx, y0 + 1.58, wz, 0.12, 0.30, 0.12, rgb)


# ====================== ВИДЖЕТ 3D-ДОСКИ ======================

class ChessCanvas(QWidget):
    def __init__(self, main_window, parent=None):
        super().__init__(parent if parent is not None else main_window)
        self.main_win = main_window
        self.setMouseTracking(True)
        self.setFocusPolicy(Qt.StrongFocus)
        self.setMinimumSize(640, 480)

        self.yaw = -0.65
        self.pitch = 0.78
        self.dist = 11.5

        self.last_mouse = QPoint()
        self.dragging = False
        self.moved_during_drag = False

    def reset_camera(self):
        self.yaw = -0.65
        self.pitch = 0.78
        self.dist = 11.5
        self.update()

    def camera_basis(self):
        target = V3(0.0, 0.0, 0.0)
        cp = V3(
            target.x + self.dist * math.cos(self.pitch) * math.sin(self.yaw),
            target.y + self.dist * math.sin(self.pitch),
            target.z + self.dist * math.cos(self.pitch) * math.cos(self.yaw)
        )
        fw = (target - cp).norm()
        rt = fw.cross(V3(0.0, 1.0, 0.0)).norm()
        up = rt.cross(fw).norm()
        return cp, fw, rt, up

    def pick_square(self, pos):
        w, h = self.width(), self.height()
        cx, cy = w * 0.5, h * 0.5
        focal = h * 0.95

        cp, fw, rt, up = self.camera_basis()
        nx = (pos.x() - cx) / focal
        ny = -(pos.y() - cy) / focal
        ray = (fw + rt * nx + up * ny).norm()

        if abs(ray.y) < 1e-5:
            return None
        t = (0.0 - cp.y) / ray.y
        if t <= 0:
            return None
        hit = cp + ray * t

        c = math.floor(hit.x + 4.0)
        r = math.floor(4.0 - hit.z)
        if 0 <= r < 8 and 0 <= c < 8:
            return int(r), int(c)
        return None

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self.dragging = True
            self.moved_during_drag = False
            self.last_mouse = e.pos()

    def mouseMoveEvent(self, e):
        if self.dragging:
            d = e.pos() - self.last_mouse
            if abs(d.x()) + abs(d.y()) > 2:
                self.moved_during_drag = True
            self.yaw -= d.x() * 0.008
            self.pitch = max(0.25, min(1.45, self.pitch + d.y() * 0.006))
            self.last_mouse = e.pos()
            self.update()

    def mouseReleaseEvent(self, e):
        if e.button() == Qt.LeftButton:
            was_drag = self.moved_during_drag
            self.dragging = False
            if not was_drag:
                sq = self.pick_square(e.pos())
                if sq is not None:
                    self.main_win.handle_board_click(sq[0], sq[1])

    def wheelEvent(self, e):
        delta = e.angleDelta().y() / 120.0
        self.dist = max(7.0, min(18.0, self.dist - delta * 0.7))
        self.update()

    def paintEvent(self, event):
        painter = QPainter(self)
        painter.setRenderHint(QPainter.Antialiasing, True)
        w, h = self.width(), self.height()
        painter.fillRect(0, 0, w, h, QColor(8, 10, 24))

        hy = int(h * 0.36)
        for i in range(14):
            t = (i / 14.0) ** 2
            y = hy + int(t * (h - hy))
            painter.setPen(QPen(QColor(24, 34, 72), 1))
            painter.drawLine(0, y, w, y)

        mw = self.main_win
        board = mw.board
        selected = mw.selected
        targets = mw.targets
        last_move = mw.last_move

        check_king_pos = None
        if mw.status_type in ("check", "mate"):
            check_king_pos = board.find_king(board.turn)

        cp, fw, rt, up = self.camera_basis()
        cx, cy = w * 0.5, h * 0.5
        focal = h * 0.95

        def project(p):
            rel = p - cp
            cz = rel.dot(fw)
            if cz < 0.25:
                return None
            return (
                cx + (rel.dot(rt) / cz) * focal,
                cy - (rel.dot(up) / cz) * focal,
                cz
            )

        faces = []
        light = V3(-0.45, 0.85, 0.35)

        add_box(faces, 0.0, -0.18, 0.0, 8.9, 0.36, 8.9, (58, 52, 82))

        light_sq = (176, 186, 158)
        dark_sq = (64, 78, 104)
        for r in range(8):
            for c in range(8):
                wx = c - 3.5
                wz = 3.5 - r
                col = light_sq if (r + c) % 2 == 0 else dark_sq

                if last_move and (r, c) in last_move:
                    col = (210, 150, 110)
                if selected == (r, c):
                    col = (240, 215, 140)
                if (r, c) in targets:
                    if board.get(r, c):
                        col = (235, 110, 140)
                    else:
                        col = (100, 210, 120)
                if check_king_pos == (r, c):
                    col = (240, 90, 120)

                pts = [
                    V3(wx - 0.5, 0.02, wz - 0.5),
                    V3(wx + 0.5, 0.02, wz - 0.5),
                    V3(wx + 0.5, 0.02, wz + 0.5),
                    V3(wx - 0.5, 0.02, wz + 0.5),
                ]
                faces.append(Face(pts, V3(0.0, 1.0, 0.0), col, QColor(12, 16, 30)))

        for idx in range(64):
            p = board.pieces[idx]
            if not p:
                continue
            color = p >> 3
            kind = p & 7
            r, c = idx // 8, idx % 8
            wx = c - 3.5
            wz = 3.5 - r
            add_piece_faces(faces, color, kind, wx, wz)

        draw_list = []
        for f in faces:
            n_pts = len(f.pts)
            cx3 = sum(p.x for p in f.pts) / n_pts
            cy3 = sum(p.y for p in f.pts) / n_pts
            cz3 = sum(p.z for p in f.pts) / n_pts
            center = V3(cx3, cy3, cz3)

            if f.normal.dot(cp - center) <= 0.0:
                continue

            proj = []
            ok = True
            cz_sum = 0.0
            for p in f.pts:
                pr = project(p)
                if pr is None:
                    ok = False
                    break
                proj.append(pr)
                cz_sum += pr[2]
            if not ok or len(proj) < 3:
                continue

            qcol = quantize_shade(f.base_color, f.normal, light)
            poly = QPolygonF([QPoint(int(px), int(py)) for px, py, _ in proj])
            draw_list.append((cz_sum / len(proj), poly, qcol, f.stroke))

        draw_list.sort(key=lambda x: x[0], reverse=True)

        for _, poly, qcol, stroke in draw_list:
            painter.setBrush(QBrush(qcol))
            painter.setPen(QPen(stroke, 1))
            painter.drawPolygon(poly)

        painter.setPen(QColor(137, 180, 250))
        painter.setFont(QFont("Consolas", 9))
        painter.drawText(12, h - 12, "ЛКМ+тянуть — вращать камеру • Колесо — зум • Клик по фигуре — выбрать ход")


# ====================== ДИАЛОГ ПРЕВРАЩЕНИЯ ПЕШКИ ======================

class PromotionDialog(QDialog):
    def __init__(self, color, parent=None):
        super().__init__(parent)
        self.setWindowTitle("Превращение пешки")
        self.setModal(True)
        self.setFixedSize(360, 110)
        self.setStyleSheet("background-color: #181825; color: #cdd6f4;")
        self.chosen = None

        lay = QHBoxLayout(self)
        lbl = QLabel("Выберите фигуру:")
        lay.addWidget(lbl)

        for pk, name in ((QUEEN, "Ферзь"), (ROOK, "Ладья"), (BISHOP, "Слон"), (KNIGHT, "Конь")):
            btn = QPushButton(name)
            btn.setStyleSheet("background:#313244; color:#cdd6f4; padding:6px 10px; border-radius:4px;")
            btn.clicked.connect(lambda checked=False, k=pk: self._pick(k))
            lay.addWidget(btn)

    def _pick(self, kind):
        self.chosen = kind
        self.accept()


# ====================== ГЛАВНОЕ ОКНО ======================

class ChessMainWindow(QMainWindow):
    def __init__(self):
        super().__init__()
        self.setWindowTitle("♟ 3D Шахматы (1988) — Python/PyQt5")
        self.resize(1280, 820)
        self.setStyleSheet("background-color: #1e1e2e; color: #cdd6f4;")

        self.board = Board()
        self.selected = None
        self.targets = set()
        self.last_move = None
        self.captured_white = []
        self.captured_black = []
        self.promo_candidates = []

        self.mode_pc = False
        self.difficulty = 2
        self.player_color = WHITE

        self.ai_thread = None
        self.ai_thinking = False
        self.generation = 0

        self.status_type = "playing"
        self.status_winner = -1

        self._build_ui()
        self._update_status_bar()
        self.canvas.update()

    def _build_ui(self):
        central = QWidget()
        self.setCentralWidget(central)
        root = QVBoxLayout(central)
        root.setContentsMargins(6, 6, 6, 6)
        root.setSpacing(6)

        top = QFrame()
        top.setStyleSheet("QFrame { background: #181825; border-radius: 6px; padding: 4px; }")
        top_lay = QHBoxLayout(top)
        top_lay.setContentsMargins(8, 4, 8, 4)

        self.btn_mode2 = QPushButton("👥 2 Игрока")
        self.btn_mode_pc = QPushButton("🤖 Против ПК")
        self.btn_mode2.setCheckable(True)
        self.btn_mode_pc.setCheckable(True)
        self.btn_mode2.setChecked(True)
        style_btn = (
            "QPushButton { background:#313244; color:#cdd6f4; padding:6px 12px; border-radius:4px; } "
            "QPushButton:checked { background:#89b4fa; color:#11111b; font-weight:bold; }"
        )
        self.btn_mode2.setStyleSheet(style_btn)
        self.btn_mode_pc.setStyleSheet(style_btn)
        self.btn_mode2.clicked.connect(lambda: self.set_mode(False))
        self.btn_mode_pc.clicked.connect(lambda: self.set_mode(True))
        top_lay.addWidget(self.btn_mode2)
        top_lay.addWidget(self.btn_mode_pc)

        top_lay.addSpacing(12)
        lbl_d = QLabel("Сложность:")
        top_lay.addWidget(lbl_d)
        self.combo_diff = QComboBox()
        self.combo_diff.addItems([
            "Новичок", "Лёгкий", "Средний",
            "Сложный", "Эксперт", "Гроссмейстерский"
        ])
        self.combo_diff.setCurrentIndex(2)
        self.combo_diff.setStyleSheet("QComboBox { background:#313244; color:#cdd6f4; padding:4px 8px; border-radius:4px; }")
        self.combo_diff.currentIndexChanged.connect(self.on_diff_changed)
        top_lay.addWidget(self.combo_diff)

        self.btn_color = QPushButton("♔ Вы: Белые")
        self.btn_color.setStyleSheet(style_btn)
        self.btn_color.clicked.connect(self.toggle_player_color)
        top_lay.addWidget(self.btn_color)

        top_lay.addStretch()

        self.btn_cam = QPushButton("🎥 Сброс камеры")
        self.btn_cam.setStyleSheet(style_btn)
        top_lay.addWidget(self.btn_cam)

        self.btn_new = QPushButton("🔄 Новая игра")
        self.btn_new.setStyleSheet(
            "QPushButton { background:#a6e3a1; color:#11111b; font-weight:bold; padding:6px 14px; border-radius:4px; }"
        )
        self.btn_new.clicked.connect(self.new_game)
        top_lay.addWidget(self.btn_new)

        root.addWidget(top)

        self.canvas = ChessCanvas(self)
        self.btn_cam.clicked.connect(self.canvas.reset_camera)
        root.addWidget(self.canvas, 1)

        bottom = QFrame()
        bottom.setStyleSheet("QFrame { background: #181825; border-radius: 6px; padding: 4px; }")
        bot_lay = QHBoxLayout(bottom)
        bot_lay.setContentsMargins(10, 4, 10, 4)

        self.lbl_turn = QLabel("Ход: Белые")
        self.lbl_turn.setStyleSheet("color:#89b4fa; font-weight:bold;")
        bot_lay.addWidget(self.lbl_turn)

        bot_lay.addSpacing(16)
        self.lbl_status = QLabel("Игра идёт")
        self.lbl_status.setStyleSheet("color:#a6e3a1; font-weight:bold;")
        bot_lay.addWidget(self.lbl_status)

        bot_lay.addSpacing(16)
        self.lbl_cap_w = QLabel("Съедено белыми: —")
        bot_lay.addWidget(self.lbl_cap_w)

        bot_lay.addSpacing(16)
        self.lbl_cap_b = QLabel("Съедено чёрными: —")
        bot_lay.addWidget(self.lbl_cap_b)

        bot_lay.addStretch()
        root.addWidget(bottom)

        self.combo_diff.setEnabled(False)
        self.btn_color.setEnabled(False)

    def set_mode(self, vs_pc):
        self.mode_pc = vs_pc
        self.btn_mode_pc.setChecked(vs_pc)
        self.btn_mode2.setChecked(not vs_pc)
        self.combo_diff.setEnabled(vs_pc)
        self.btn_color.setEnabled(vs_pc)
        self.new_game()

    def on_diff_changed(self, idx):
        self.difficulty = idx

    def toggle_player_color(self):
        self.player_color = 1 - self.player_color
        self.btn_color.setText("♔ Вы: Белые" if self.player_color == WHITE else "♚ Вы: Чёрные")
        self.new_game()

    def new_game(self):
        self.generation += 1
        self.ai_thinking = False
        self.board = Board()
        self.selected = None
        self.targets.clear()
        self.last_move = None
        self.captured_white.clear()
        self.captured_black.clear()
        self.promo_candidates.clear()
        self._refresh_status()
        self.canvas.update()
        self.maybe_trigger_ai()

    def _refresh_status(self):
        st, val = self.board.status()
        self.status_type = st
        self.status_winner = val
        self._update_status_bar()

    def _update_status_bar(self):
        self.lbl_turn.setText("Ход: Белые" if self.board.turn == WHITE else "Ход: Чёрные")

        if self.status_type == "playing":
            self.lbl_status.setText("Игра идёт")
            self.lbl_status.setStyleSheet("color:#a6e3a1; font-weight:bold;")
        elif self.status_type == "check":
            self.lbl_status.setText("⚠ ШАХ!")
            self.lbl_status.setStyleSheet("color:#fab387; font-weight:bold;")
        elif self.status_type == "mate":
            win = "белых" if self.status_winner == WHITE else "чёрных"
            self.lbl_status.setText(f"🏆 МАТ! Победа {win}")
            self.lbl_status.setStyleSheet("color:#f38ba8; font-weight:bold;")
        elif self.status_type == "stalemate":
            self.lbl_status.setText("🤝 ПАТ (ничья)")
            self.lbl_status.setStyleSheet("color:#f9e2af; font-weight:bold;")

        if self.ai_thinking:
            self.lbl_status.setText(self.lbl_status.text() + " • Компьютер думает...")

        cw = " ".join(KIND_SYM[k] for k in self.captured_white) if self.captured_white else "—"
        cb = " ".join(KIND_SYM[k] for k in self.captured_black) if self.captured_black else "—"
        self.lbl_cap_w.setText("Съедено белыми: " + cw)
        self.lbl_cap_b.setText("Съедено чёрными: " + cb)

    def handle_board_click(self, r, c):
        if self.ai_thinking or self.promo_candidates:
            return
        if self.status_type in ("mate", "stalemate"):
            return
        if self.mode_pc and self.board.turn != self.player_color:
            return

        if self.selected is not None:
            cands = [m for m in self.board.legal_from(*self.selected)
                     if (m[2], m[3]) == (r, c)]
            if cands:
                if len(cands) > 1:
                    self.promo_candidates = cands
                    dlg = PromotionDialog(self.board.turn, self)
                    if dlg.exec_() == QDialog.Accepted and dlg.chosen:
                        chosen = [m for m in cands if m[4] == dlg.chosen]
                        if chosen:
                            self._finish_move(chosen[0])
                    self.promo_candidates = []
                else:
                    self._finish_move(cands[0])
                return

        p = self.board.get(r, c)
        if p and (p >> 3) == self.board.turn:
            self.selected = (r, c)
            self.targets = {(m[2], m[3]) for m in self.board.legal_from(r, c)}
        else:
            self.selected = None
            self.targets.clear()
        self.canvas.update()

    def _finish_move(self, mv):
        fr, fc, tr, tc, promo, is_ep, is_castle = mv

        cap_piece = None
        if is_ep:
            cap_r = tr - 1 if self.board.turn == WHITE else tr + 1
            cap_piece = self.board.get(cap_r, tc)
        else:
            cap_piece = self.board.get(tr, tc)

        mover = self.board.turn
        if cap_piece:
            kind = cap_piece & 7
            if mover == WHITE:
                self.captured_white.append(kind)
            else:
                self.captured_black.append(kind)

        self.board.apply(mv)
        self.last_move = {(fr, fc), (tr, tc)}
        self.selected = None
        self.targets.clear()
        self._refresh_status()
        self.canvas.update()
        self.maybe_trigger_ai()

    def maybe_trigger_ai(self):
        if not self.mode_pc:
            return
        if self.status_type not in ("playing", "check"):
            return
        if self.board.turn == self.player_color:
            return
        if self.ai_thinking:
            return

        self.ai_thinking = True
        self._update_status_bar()
        self.canvas.update()

        gen = self.generation
        self.ai_thread = AIThread(self.board, self.difficulty, gen)
        self.ai_thread.finished_move.connect(self.on_ai_done)
        self.ai_thread.start()

    def on_ai_done(self, generation, mv):
        if generation != self.generation:
            return
        self.ai_thinking = False
        if mv is not None and self.mode_pc and self.board.turn != self.player_color \
                and self.status_type in ("playing", "check"):
            self._finish_move(mv)
        self._update_status_bar()
        self.canvas.update()


def main():
    app = QApplication(sys.argv)
    win = ChessMainWindow()
    win.show()
    sys.exit(app.exec_())


if __name__ == "__main__":
    main()