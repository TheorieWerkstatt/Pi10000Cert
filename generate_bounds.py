#!/usr/bin/env python3
# -*- coding: utf-8 -*-

"""
Pi10000Cert - Zertifikatsgenerator.

Erzeugt Data.lean mit:
- certM1, certM2, certS
- certNL, certNU, certPiDigits, certK
- certTaylor5Lower, certTaylor239Lower
- certTaylor5Chunks, certTaylor239Chunks

Die Berechnung verwendet exakte Python-Ganzzahlen.
Der Generator selbst ist kein formaler Lean-Beweis.
"""

import sys
from pathlib import Path

DIGITS = 10000
GUARD = 10 ** 10
CHUNK_SIZE = 32
HORNER_BASE = 10 ** 100

M1 = 3598
M2 = 1060


def arctan_term(x: int, scale: int, k: int) -> int:
    if x < 2 or scale < 0 or k < 0:
        raise ValueError("Invalid Taylor term parameters")

    return scale // (
        (2 * k + 1) * pow(x, 2 * k + 1)
    )


def taylor_step(
    x: int,
    scale: int,
    i: int,
    acc: int
) -> int:
    even = arctan_term(x, scale, 2 * i)
    odd = arctan_term(x, scale, 2 * i + 1)

    return acc + max(0, even - (odd + 1))


def calculate_chunks(
    x: int,
    scale: int,
    m: int
):
    remaining = m
    accumulator = 0
    chunks = []

    while remaining:
        start_rem = remaining
        start_value = accumulator
        steps = min(CHUNK_SIZE, remaining)

        for _ in range(steps):
            accumulator = taylor_step(
                x,
                scale,
                remaining - 1,
                accumulator
            )
            remaining -= 1

        chunks.append((
            start_rem,
            steps,
            start_value,
            accumulator
        ))

    rem = m
    value = 0

    for start_rem, steps, start_value, end_value in chunks:
        if (
            start_rem != rem
            or start_value != value
            or not 0 < steps <= rem
        ):
            raise ArithmeticError(
                "Broken Taylor chunk chain"
            )

        rem -= steps
        value = end_value

    if rem != 0 or value != accumulator:
        raise ArithmeticError(
            "Incomplete Taylor chunk chain"
        )

    return accumulator, chunks


def lean_nat(value: int) -> str:
    if value < 0:
        raise ValueError(
            "Negative certificate value"
        )

    remainders = []

    while value >= HORNER_BASE:
        value, remainder = divmod(
            value,
            HORNER_BASE
        )
        remainders.append(remainder)

    expression = str(value)

    for remainder in reversed(remainders):
        expression = (
            f"({expression} * {HORNER_BASE}"
            f" + {remainder})"
        )

    return expression


def calculate_certificate():
    s = 10 ** DIGITS
    scale = s * GUARD * GUARD

    lower5, chunks5 = calculate_chunks(
        5, scale, M1
    )

    lower239, chunks239 = calculate_chunks(
        239, scale, M2
    )

    upper5 = (
        lower5
        + arctan_term(5, scale, 2 * M1)
        + M1 + 1
    )

    upper239 = (
        lower239
        + arctan_term(239, scale, 2 * M2)
        + M2 + 1
    )

    raw_low = 16 * lower5 - 4 * upper239

    raw_high = (
        16 * upper5
        - 4 * lower239
        + GUARD
    )

    if raw_low < 0 or raw_high < raw_low:
        raise ArithmeticError(
            "Invalid Machin interval"
        )

    nl = raw_low // GUARD

    nu = (
        raw_high + GUARD - 1
    ) // GUARD

    k = 25 * nl // GUARD

    if not (
        nl * GUARD <= raw_low
        and raw_high <= nu * GUARD
    ):
        raise ArithmeticError(
            "Machin bound check failed"
        )

    if not (
        k * GUARD <= 25 * nl
        and 25 * nu < (k + 1) * GUARD
    ):
        raise ArithmeticError(
            "Strict integer enclosure failed"
        )

    return {
        "certM1": M1,
        "certM2": M2,
        "certS": s,
        "certNL": nl,
        "certNU": nu,
        "certPiDigits": nl // GUARD,
        "certK": k,
        "certTaylor5Lower": lower5,
        "certTaylor239Lower": lower239,
        "certTaylor5Chunks": chunks5,
        "certTaylor239Chunks": chunks239,
    }


def write_data(root: Path, values: dict) -> Path:
    lines = [
        "import Mathlib",
        "",
        "namespace Pi10000Cert",
        "",
    ]

    names = (
        "certM1",
        "certM2",
        "certS",
        "certNL",
        "certNU",
        "certPiDigits",
        "certK",
        "certTaylor5Lower",
        "certTaylor239Lower",
    )

    for name in names:
        lines.extend((
            f"def {name} : ℕ :=",
            f"  {lean_nat(values[name])}",
            "",
        ))

    for name in (
        "certTaylor5Chunks",
        "certTaylor239Chunks",
    ):
        lines.append(
            f"def {name} : "
            "Array (ℕ × ℕ × ℕ × ℕ) := #["
        )

        chunks = values[name]

        for index, (rem, steps, start, end) in enumerate(chunks):
            comma = (
                ","
                if index + 1 < len(chunks)
                else ""
            )

            lines.append(
                f"  ({rem}, {steps}, "
                f"{lean_nat(start)}, "
                f"{lean_nat(end)}){comma}"
            )

        lines.extend(("]", ""))

    lines.append("end Pi10000Cert")

    output = root / "Data.lean"

    output.write_text(
        "\n".join(lines) + "\n",
        encoding="utf-8"
    )

    return output


def main() -> None:
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)

    if (
        len(sys.argv) > 2
        or (
            len(sys.argv) == 2
            and sys.argv[1] != "10000"
        )
    ):
        raise SystemExit(
            "Usage: python3 generate_bounds.py 10000"
        )

    root = Path(__file__).resolve().parent

    if (
        not (root / "lakefile.toml").is_file()
        and (root.parent / "lakefile.toml").is_file()
    ):
        root = root.parent

    values = calculate_certificate()

    output = write_data(root, values)

    print(f"Generated {output}")

    print(
        "Taylor chunks: x=5:",
        len(values["certTaylor5Chunks"])
    )

    print(
        "Taylor chunks: x=239:",
        len(values["certTaylor239Chunks"])
    )

    print(
        "Lean kernel verification still required."
    )


if __name__ == "__main__":
    main()
