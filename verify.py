"""Rebuild the project and audit both presentations of the proof. Python 3.9+."""
import argparse
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
STANDALONE = "Standalone/Frobenius7.lean"
MODULES = ("Smooth", "Quartic", "Cubic", "Param", "Degree", "Integral", "Component", "Main")
CHECKS = {
    "BN.counterexample", "BN.example_over_F7", "BN.param_injective", "BN.component",
    "BN.quartic_irreducible", "BN.quartic_jacobian", "BN.frobJet_det", "BN.cubic_degree",
}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check_sources():
    """Compare the two editions independently of their module headers."""
    single = (ROOT / STANDALONE).read_text(encoding="utf-8")
    imports = set()
    bodies = []
    for name in MODULES:
        src = (ROOT / "BN" / (name + ".lean")).read_text(encoding="utf-8")
        imports.update(re.findall(r"^public import (Mathlib[.][^\s]+)$", src, re.M))
        body = src.split("@[expose] public section", 1)[1].strip()
        if "\nnoncomputable section\n" in body:
            body += "\nend"
        bodies.append(body)
    header, marker, body = single.partition("The main result and its axiom audit are at the end of this file.\n-/")
    if not marker or body.strip() != "\n\n".join(bodies):
        raise SystemExit("Standalone proof bodies differ from the modules.")
    actual = set(re.findall(r"^public import (\S+)$", header, re.M))
    if not imports or imports != actual:
        raise SystemExit("Standalone imports differ from the modules.")
    print(f"Matched {len(bodies)} module bodies and {len(imports)} external imports.", flush=True)
    return sorted(imports)


def lake(*args, capture=False):
    print("+ lake", *args, flush=True)
    proc = subprocess.run(["lake", *args], cwd=ROOT, stdout=subprocess.PIPE if capture else None,
                          encoding="utf-8", errors="replace")
    if capture:
        print(proc.stdout, end="")
    if proc.returncode:
        raise SystemExit(proc.returncode)
    return proc.stdout


def audit(path):
    output = lake("env", "lean", "-DwarningAsError=true", path, capture=True)
    reports = re.findall(r"'(BN[.]\w+)' depends on axioms:\s*\[([^\]]*)\]", output)
    if len(reports) != len(CHECKS) or {n for n, _ in reports} != CHECKS:
        raise SystemExit(f"Unexpected axiom report in {path}.")
    for name, values in reports:
        if {s.strip() for s in values.split(",")} != AXIOMS:
            raise SystemExit(f"Unexpected axioms for {name} in {path}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="fetch the relevant Mathlib cache first")
    args = parser.parse_args()
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    required = check_sources()
    if args.fetch:
        lake("exe", "cache", "get", *required)
    lake("build", "BN.Main")
    audit("BN/Main.lean")
    audit(STANDALONE)
    print(f"Both editions passed all {len(CHECKS)} axiom checks.")
