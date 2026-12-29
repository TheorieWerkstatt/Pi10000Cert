#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Generate exact integer certificate data for Pi10000Cert.

Run from anywhere: python3 generate_bounds.py 10000
Produces Data.lean next to this script (or at the Lake project root).
This is integer computation, not a Lean proof.
"""
import sys
from pathlib import Path

DIGITS = 10000
GUARD = 10 ** 10
M1 = 3590
M2 = 1060
BASE = 10 ** 100


def term(x: int, scale: int, k: int) -> int:
    return scale // ((2 * k + 1) * x ** (2 * k + 1))


def lower(x: int, scale: int, m: int) -> int:
    acc = 0
    for i in range(m - 1, -1, -1):
        even = term(x, scale, 2 * i)
        odd = term(x, scale, 2 * i + 1)
        acc += max(0, even - odd - 1)
    return acc


def upper(x: int, scale: int, m: int) -> int:
    return lower(x, scale, m) + term(x, scale, 2 * m) + m + 1


def lean_natural(n: int) -> str:
    if n < 0:
        raise ValueError('Negative certificate integer')
    chunks = []
    while n >= BASE:
        n, r = divmod(n, BASE)
        chunks.append(r)
    expression = str(n)
    for r in reversed(chunks):
        expression = f'({expression} * {BASE} + {r})'
    return expression


def calculate() -> dict[str, int]:
    s = 10 ** DIGITS
    scale = s * GUARD * GUARD
    a5_lo, a5_hi = lower(5, scale, M1), upper(5, scale, M1)
    a239_lo, a239_hi = lower(239, scale, M2), upper(239, scale, M2)
    raw_lo = 16 * a5_lo - 4 * a239_hi
    raw_hi = 16 * a5_hi - 4 * a239_lo + GUARD
    if raw_lo < 0 or raw_hi < raw_lo:
        raise ArithmeticError('Invalid Machin interval')
    nl = raw_lo // GUARD
    nu = (raw_hi + GUARD - 1) // GUARD
    k = (25 * nl) // GUARD
    if not (nl * GUARD <= raw_lo and raw_hi <= nu * GUARD):
        raise ArithmeticError('Interval rounding failed')
    if not (k * GUARD <= 25 * nl and 25 * nu < (k + 1) * GUARD):
        raise ArithmeticError('25*pi interval does not determine a unique integer')
    return dict(certM1=M1, certM2=M2, certS=s, certNL=nl,
                certNU=nu, certPiDigits=nl // GUARD, certK=k)


def main() -> None:
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 2 or (len(sys.argv) == 2 and sys.argv[1] != '10000'):
        raise SystemExit('Usage: python3 generate_bounds.py 10000')
    values = calculate()
    root = Path(__file__).resolve().parent
    if not (root / 'lakefile.toml').exists() and (root.parent / 'lakefile.toml').exists():
        root = root.parent
    output = root / 'Data.lean'
    lines = ['import Mathlib', '', 'namespace Pi10000Cert', '']
    for name, value in values.items():
        lines.extend([f'def {name} : ℕ :=', f'  {lean_natural(value)}', ''])
    lines.append('end Pi10000Cert')
    output.write_text('\n'.join(lines) + '\n', encoding='utf-8')
    print(f'Generated {output} with exact integer data.')
    print('Lean proof and CI verification are still required.')


if __name__ == '__main__':
    main()
