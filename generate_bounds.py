import sys
from pathlib import Path


DIGITS = 10000
GUARD = 10 ** 10


def to_lean_horner_100(n: int) -> str:
    if n < 0:
        raise ValueError("Negative Zertifikatszahl")

    base = 10 ** 100

    if n < base:
        return str(n)

    chunks = []

    while n > 0:
        chunks.append(n % base)
        n //= base

    expr = str(chunks[-1])

    for chunk in reversed(chunks[:-1]):
        expr = f"({expr} * {base} + {chunk})"

    return expr


def arctan_term(x: int, scale: int, k: int) -> int:
    return scale // ((2 * k + 1) * x ** (2 * k + 1))


def arctan_lower_scaled(
    x: int,
    scale: int,
    m: int
) -> int:

    acc = 0

    for i in range(m - 1, -1, -1):
        even_term = arctan_term(x, scale, 2 * i)
        odd_term = arctan_term(x, scale, 2 * i + 1)

        acc += max(0, even_term - odd_term - 1)

    return acc


def arctan_upper_scaled(
    x: int,
    scale: int,
    m: int,
    lower: int
) -> int:

    return (
        lower
        + arctan_term(x, scale, 2 * m)
        + 2 * m
        + 1
    )


def main():

    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)

    digits = (
        int(sys.argv[1])
        if len(sys.argv) > 1
        else DIGITS
    )

    if digits != DIGITS:
        raise ValueError(
            "Dieses Zertifikat verlangt exakt 10000 Stellen."
        )

    root = Path(__file__).resolve().parent

    if not (root / "lakefile.toml").is_file():
        raise FileNotFoundError(
            "lakefile.toml im Projekt-Root nicht gefunden"
        )

    S = 10 ** DIGITS
    G = GUARD

    scale = S * G * G

    m1 = (DIGITS + 25) * 100 // 279 + 5
    m2 = (DIGITS + 25) * 100 // 951 + 5

    print("Berechne Machin-Schranken ...")

    low5 = arctan_lower_scaled(5, scale, m1)
    low239 = arctan_lower_scaled(239, scale, m2)

    high5 = arctan_upper_scaled(
        5, scale, m1, low5
    )

    high239 = arctan_upper_scaled(
        239, scale, m2, low239
    )

    lhs_low = max(
        0,
        16 * low5 - 4 * high239
    )

    lhs_high = (
        max(0, 16 * high5 - 4 * low239)
        + G
    )

    NL = lhs_low // G
    NU = (lhs_high + G - 1) // G

    assert NL * G <= lhs_low
    assert lhs_high <= NU * G

    pi_digits = NL // G

    assert pi_digits * G <= NL
    assert NU < (pi_digits + 1) * G

    K = (25 * NL) // G

    assert K * G <= 25 * NL
    assert 25 * NU < (K + 1) * G

    values = {
        "certM1": m1,
        "certM2": m2,
        "certS": S,
        "certNL": NL,
        "certNU": NU,
        "certPiDigits": pi_digits,
        "certK": K,
    }

    lines = [
        "namespace Pi10000Cert",
        "",
    ]

    for name, value in values.items():
        lines.append(
            f"def {name} : ℕ :=\n"
            f"  {to_lean_horner_100(value)}"
        )
        lines.append("")

    lines.append("end Pi10000Cert")
    lines.append("")

    output = root / "Data.lean"

    output.write_text(
        "\n".join(lines),
        encoding="utf-8"
    )

    print("Data.lean erfolgreich erzeugt.")
    print("Alle ganzzahligen Schranken geprüft.")
    print("Lean-Verifikation noch erforderlich.")


if __name__ == "__main__":
    main()
