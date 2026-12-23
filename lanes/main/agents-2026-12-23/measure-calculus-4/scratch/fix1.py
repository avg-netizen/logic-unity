p='MainMeasExpPow.lean'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r("""mul_add, mul_one]
        rw [ct, opow_natCast]""","""mul_add, mul_one]
        congr 1
        rw [ct, opow_natCast, MainCoitPart.W]""")
r("Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hk⟩)",
  "Finset.le_sup (s := Finset.univ.biUnion fun i => (L i).toFinset) (f := id) (b := k)\n      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hk⟩)")
i=s.index("    have a := lt_run i k (φ := ct.{u}) dU.dec"); j=s.index("  have sum' (i k m)")
s=s[:i]+"""    rw [v, v, v', v', ← lt_run_iff i k dU.dec, ← lt_run_iff i k dU'.dec, runU]
"""+s[j:]
r("theorem run_append","""theorem lt_run_iff (a b : Fin n) {U : List (Rw n)} (d : Dec ct.{u} U) : run (.inl (a, b)) 0 U = 1 ↔ vl ct.{u} U a < vl ct U b := by
  rw [lt_run a b d]
  split_ifs with h h' <;> simp [h]

theorem run_append""")
r("  have empty {l : List ℕ}","  have empty (l : List ℕ)")
r("rw [← empty.{u}, ← empty.{u} (l := pw U' _), ← L1 i]; exact zero' _","rw [← empty (l i), ← empty (pw U' _), ← L1 i]; exact zero' _")
r("""      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      have hk : k < N := mD.mp hk
      change k < _""","""      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hx
      have hk' : k < N := mD.mp hk'
      change k < _""")
open(p,'w').write(s)
