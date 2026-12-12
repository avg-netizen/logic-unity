"""A-R46: audit raw-row calibration and the Wilken/PORAL index distinction.

This is a finite translation audit. It does not decide ordinal elementarity
or replace Wilken's Theorem 3.9. Run from any directory; --output writes JSON.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path

import blp as B
import bridge_arc as bridge
import level4 as L4
import level4_terms as LT4
import veb2 as v


def audit() -> dict:
    results = Path(__file__).resolve().parent.parent / "results"
    census = json.loads((results / "poral_single_arc_7.json").read_text())
    finite_conventions = []
    failures = []
    count = 0
    for entry in census["shapes realized (exponents of the top; least pattern)"]:
        shape = [int(x) for x in entry["shape"].split(",")]
        markers, closing, index = bridge.translate(shape)
        literal_rows = bridge.rows(markers, closing)
        xi = bridge.level_notation(index)
        expected = v.phi(xi, v.ZERO)
        # Wilken 2006 Lemma 4.11: theta_W(Omega*rho) = bar_phi(1+rho,0).
        # On this bounded index range the fixed-point-free convention at zero
        # leaves the value unchanged. Finite xi needs rho = xi-1.
        finite = all(e == 0 for e in index)
        rho = v.nat(len(index) - 1) if finite else xi
        source_value = v.phi(v.add(v.ONE, rho), v.ZERO)
        checks = {
            "independent term constructor": LT4.pattern_of(bridge.term(markers, closing)) == literal_rows,
            "legal raw pattern": B.is_blp(L4.to_blp(literal_rows)),
            "row valuation": v.cmp(L4.V4(literal_rows), expected) == 0,
            "corrected source index": v.cmp(source_value, expected) == 0,
            "archived oracle display": entry["value"] == bridge.display(index),
        }
        if not all(checks.values()):
            failures.append({"shape": shape, "checks": checks})
        if finite:
            # The naive substitution uses xi, and is one level too high.
            naive = v.phi(v.add(v.ONE, xi), v.ZERO)
            if v.cmp(naive, expected) <= 0:
                failures.append({"shape": shape, "naive source reading not strictly larger": True})
            finite_conventions.append({
                "shape": shape,
                "veblen index": len(index),
                "poral display": entry["value"],
                "Wilken Omega coefficient": len(index) - 1,
                "rank": v.show(expected),
            })
        count += 1
    baseline = bridge.facts()
    if baseline["failures"]:
        failures.append({"baseline": baseline["failures"]})
    return {
        "what": "A-R46 raw translation and source-convention audit; no elementarity decision procedure",
        "archived census max nodes": census["max nodes"],
        "archived verified patterns": census["equal to the prediction"],
        "distinct shapes checked": count,
        "baseline calibration": baseline,
        "finite convention corrections": finite_conventions,
        "failures": failures,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = audit()
    text = json.dumps(report, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(text)
    print(text, end="")
    if report["failures"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
