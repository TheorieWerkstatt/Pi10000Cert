# Zertifikatsdaten für 25*pi erzeugen

    data_file = root / "Data.lean"

    values = {
        "certM1": m1,
        "certM2": m2,
        "certS": S,
        "certNL": NL,
        "certNU": NU,
        "certPiDigits": pi_digits,
        "certK": K,
    }

    with data_file.open("w", encoding="utf-8") as f:

        f.write("import Mathlib.Data.Nat.Basic\n\n")

        f.write("namespace Pi10000Cert\n\n")

        for name, value in values.items():

            f.write(
                f"def {name} : ℕ :=\n"
                f"  {to_lean_horner_100(value)}\n\n"
            )

        f.write("end Pi10000Cert\n")

    print("Data.lean erfolgreich erzeugt.")
