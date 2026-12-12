"""Require a reproducible route-to-Lean translation for the C-R95 balance."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TRACK = ROOT / "tracks" / "C-collatz"


def test_qpn_regular_replay(tmp_path):
    subprocess.run([
        sys.executable, TRACK / "code" / "generate_singleton_zero_neighbor_pad_lean.py",
        TRACK / "evidence" / "finite-pair-binary-palette-qpn-rx.json",
        tmp_path, "--prebucketed",
    ], check=True)
    lane = ROOT / "lean" / "LogicUnity" / "Lanes" / "AstraC4"
    expected = {p.name for p in lane.glob("FinitePairFullPaletteQPNRX*.lean")}
    assert "FinitePairFullPaletteQPNRXPrebucketedCertificate.lean" in expected
    assert {p.name for p in tmp_path.iterdir()} == expected
    for name in sorted(expected):
        assert (tmp_path / name).read_bytes() == (lane / name).read_bytes(), name
