# Exaktes Ganzzahlzertifikat fuer 25*pi
    K_L = (25 * N_L) // G
    K_U = (25 * N_U) // G

    assert K_L == K_U, (
        f"Schutzstellen reichen nicht aus: {K_U - K_L}"
    )

    assert K_L * G <= 25 * N_L
    assert 25 * N_U < (K_L + 1) * G

    # Projekt-Root bestimmen
    script_dir = Path(__file__).resolve().parent

    if (script_dir / "lakefile.toml").is_file():
        root_dir = script_dir
    elif (script_dir.parent / "lakefile.toml").is_file():
        root_dir = script_dir.parent
    else:
        raise FileNotFoundError(
            "Projekt-Root mit lakefile.toml nicht gefunden"
        )

    data_file = root_dir / "Data.lean"

    # Zertifikatsdaten erzeugen
    with data_file.open("w", encoding="utf-8") as f:
        f.write("namespace Pi10000Cert\n\n")

        f.write(f"def certM1 : ℕ := {m1}\n")
        f.write(f"def certM2 : ℕ := {m2}\n\n")

        f.write(
            f"def certS : ℕ :=\n"
            f"  {to_lean_horner_100(S)}\n\n"
        )

        f.write(
            f"def certNL : ℕ :=\n"
            f"  {to_lean_horner_100(N_L)}\n\n"
        )

        f.write(
            f"def certNU : ℕ :=\n"
            f"  {to_lean_horner_100(N_U)}\n\n"
        )

        f.write(
            f"def certPiDigits : ℕ :=\n"
            f"  {to_lean_horner_100(pi_floor_L)}\n\n"
        )

        f.write(
            f"def certK : ℕ :=\n"
            f"  {to_lean_horner_100(K_L)}\n\n"
        )

        f.write("end Pi10000Cert\n")

    print(f"Zertifikatsdaten erzeugt: {data_file}")
