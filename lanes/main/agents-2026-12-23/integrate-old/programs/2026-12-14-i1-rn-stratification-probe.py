"""Targeted stratification audit for the R_n correspondence (Task 1).

Halting condition: finite table of 15 fixed benchmark BLPs + bounded M-step
check (<= 5 M calls each) on P_START and E(P_BO, 0..2).
"""
import sys
sys.path.insert(0, '/srv/vault/projects/logic-unity/tracks/A-reflection-algebra/code')
import blp

def phi2_pattern():
    # From BRIDGES A-R14 / A-R17: 8-row Phi_2 of rank phi(2,0)
    # p_ep + generator row + limit row:
    # Let's also check Sigma_3 = 3 roots + C(2,5) (A-R18 / A-R20, rank phi(2,0))
    return blp.blp(
        (0,1,2),1, (0,1,2,3),1,
        (0,1,2,3,4),2, (0,1,2,4,5),2, (0,1,2,5,6),2,
        (2,5,6,7),1
    )

SIGMA_3 = phi2_pattern()  # rank phi(2,0) (A-R18/A-R20/A-R44)
SIGMA_W = blp.blp(
    (0,1,2),1, (0,1,2,3),1, (0,1,2,3,4),2, (0,1,2,3,4,5),3,
    (0,1,2,5,6),2, (2,5,6,7),1
)  # rank phi(omega, 0) (A-R25/A-R27/A-R44)
GAMMA_0 = blp.blp(
    (0,1,2),1, (0,1,2,3),1, (0,1,2,3,4),2, (0,1,2,3,4,5),3,
    (0,1,2,5,6),2, (0,1,2,6,7),2, (2,6,7,8),1
)  # rank Gamma_0 (A-R32/A-R33)
PART_1_5 = blp.blp(
    (0,1,2),1, (0,1,2,3),1, (0,1,2,3,4),2, (0,1,2,3,4,5),3,
    (3,4,5,6),1, (3,4,5,6,7),2, (5,6,7,8),1, (0,1,2,5,8,9),3
)  # rank L(1) = LVO (A-R983)

benchmarks = [
    ("ZERO", blp.ZERO, "0"),
    ("P_OMEGA", blp.P_OMEGA, "omega"),
    ("P_EP", blp.P_EP, "eps_0"),
    ("SIGMA_3", SIGMA_3, "phi(2,0)"),
    ("SIGMA_W", SIGMA_W, "phi(omega,0)"),
    ("GAMMA_0", GAMMA_0, "Gamma_0"),
    ("E(P_BO,0)", blp.E(blp.P_BO, 0), "gain 0 (first base)"),
    ("E(P_BO,1)", blp.E(blp.P_BO, 1), "gain 1 = S (SVO)"),
    ("PART_1_5", PART_1_5, "L(1) = LVO"),
    ("E(P_BO,2)", blp.E(blp.P_BO, 2), "gain 2 > L(1)"),
    ("P_BO", blp.P_BO, "announced psi(Omega_omega)"),
    ("P_INIT", blp.P_INIT, "above P_BO"),
    ("P_START", blp.P_START, "start pattern"),
]

print("=== Benchmark Stratification Table ===")
print(f"{'Name':12s} | {'len':>3s} | {'max_w':>5s} | {'max_s':>5s} | {'crits':12s} | {'case':9s} | Rank")
print("-" * 86)
for name, p, rk in benchmarks:
    assert blp.is_blp(p), f"Invalid BLP: {name}"
    rows, steps = p
    crits = sorted(set(r[0] for r in rows))
    print(f"{name:12s} | {len(rows):3d} | {max(len(r) for r in rows):5d} | {max(steps):5d} | {str(crits):12s} | {blp.case(p):9s} | {rk}")

print("\n=== Step / Width Inflation Under M ===")
for name, p in [("P_START", blp.P_START), ("E(P_BO,0)", blp.E(blp.P_BO, 0)), ("E(P_BO,1)", blp.E(blp.P_BO, 1))]:
    cur = p
    for k in range(1, 4):
        if blp.case(cur) != "M":
            print(f"  {name} after {k-1} M-steps: stopped at case={blp.case(cur)}")
            break
        cur = blp.M(cur)
        rows, steps = cur
        print(f"  M^{k}({name}): len={len(rows)}, max_w={max(len(r) for r in rows)}, max_step={max(steps)}, case={blp.case(cur)}")
