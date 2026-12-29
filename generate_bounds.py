#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Erzeugt Data.lean fuer das exakte 25*pi-Zertifikat.

Berechnet ausschliesslich ganzzahlige Schranken. Die Lean-Verifikation
muss separat durch Certificate.lean erfolgen.
"""
import sys
from pathlib import Path

DIGITS = 10000
G = 10 ** 10
HORNER_BASE = 10 ** 100


def find_project_root() -> Path:
    here = Path(__file__).resolve().parent
    for candidate in (here, here.parent):
        if (candidate / 'lakefile.toml').is_file():
            return candidate
    raise FileNotFoundError('lakefile.toml im Projekt-Root nicht gefunden')


def to_lean_horner_100(n: int) -> str:
    if n < 0:
        raise ValueError('Negative Zertifikatszahl')
    if n < HORNER_BASE:
        return str(n)
    chunks = []
    while n > 0:
        chunks.append(n % HORNER_BASE)
        n //= HORNER_BASE
    expr = str(chunks[-1])
    for chunk in reversed(chunks[:-1]):
        expr = f'({expr}\n    * {HORNER_BASE} + {chunk})'
    return expr


def arctan_term(x: int, scale: int, k: int) -> int:
    if x < 2 or scale < 0 or k < 0:
        raise ValueError('Ungueltige Parameter')
    return scale // ((2 * k + 1) * pow(x, 2 * k + 1))


def arctan_lower_scaled(x: int, scale: int, m: int) -> int:
    if x < 2 or scale < 0 or m < 0:
        raise ValueError('Ungueltige Parameter')
    if m == 0:
        return 0
    acc = 0
    x2 = x * x
    pow_even = pow(x, 4 * (m - 1) + 1)
    pow_odd = pow_even * x2
    for i in range(m - 1, -1, -1):
        even_term = scale // ((4 * i + 1) * pow_even)
        odd_term = scale // ((4 * i + 3) * pow_odd)
        acc += max(0, even_term - (odd_term + 1))
        if i > 0:
            pow_odd = pow_even // x2
            pow_even = pow_odd // x2
    return acc


def arctan_upper_scaled(x: int, scale: int, m: int, lower: int) -> int:
    return lower + arctan_term(x, scale, 2 * m) + (2 * m + 1)


def calculate_certificate(digits: int) -> dict[str, int]:
    if digits != DIGITS:
        raise ValueError('Dieses Zertifikat verlangt genau 10000 Stellen')
    S = 10 ** digits
    scale = S * G * G
    m1 = ((digits + 25) * 100 // 279) + 5
    m2 = ((digits + 25) * 100 // 951) + 5
    print(f'Berechne Schranken: digits={digits}, m1={m1}, m2={m2}', flush=True)
    low5 = arctan_lower_scaled(5, scale, m1)
    high5 = arctan_upper_scaled(5, scale, m1, low5)
    low239 = arctan_lower_scaled(239, scale, m2)
    high239 = arctan_upper_scaled(239, scale, m2, low239)
    lhs_low = max(0, 16 * low5 - 4 * high239)
    lhs_high = max(0, 16 * high5 - 4 * low239) + G
    NL = lhs_low // G
    NU = (lhs_high + G - 1) // G
    if not (NL * G <= lhs_low and lhs_high <= NU * G):
        raise ArithmeticError('Machin-Ganzzahlschranken ungueltig')
    pi_digits = NL // G
    if not (pi_digits * G <= NL and NU < (pi_digits + 1) * G):
        raise ArithmeticError('Pi-Intervall nicht eindeutig')
    K = (25 * NL) // G
    if not (K * G <= 25 * NL and 25 * NU < (K + 1) * G):
        raise ArithmeticError('25*pi-Intervall nicht eindeutig')
    return dict(certM1=m1, certM2=m2, certS=S, certNL=NL,
                certNU=NU, certPiDigits=pi_digits, certK=K)


def write_data_lean(root: Path, values: dict[str, int]) -> Path:
    lines = ['import Mathlib.Data.Nat.Basic', '', 'namespace Pi10000Cert', '']
    for name in ('certM1', 'certM2', 'certS', 'certNL', 'certNU',
                 'certPiDigits', 'certK'):
        lines.append(f'def {name} : ℕ :=\n  {to_lean_horner_100(values[name])}')
        lines.append('')
    lines += ['end Pi10000Cert', '']
    target = root / 'Data.lean'
    target.write_text('\n'.join(lines), encoding='utf-8')
    return target


def main() -> None:
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) > 2:
        raise ValueError('Aufruf: python3 generate_bounds.py 10000')
    digits = int(sys.argv[1]) if len(sys.argv) == 2 else DIGITS
    root = find_project_root()
    values = calculate_certificate(digits)
    path = write_data_lean(root, values)
    print(f'Data.lean erzeugt: {path}')
    print('Ganzzahlbedingungen geprueft; Lean-Verifikation noch ausstehend.')


if __name__ == '__main__':
    main()
