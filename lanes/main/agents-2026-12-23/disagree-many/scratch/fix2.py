s=open('MainCoitMnyMain.lean').read()
def r(a,b,n=1):
    global s
    assert s.count(a)>=1,a
    s=s.replace(a,b) if n==0 else s.replace(a,b,n)
r("theorem lim_succ {x","theorem lim_succ (U : NormalMeasure Ω) {x")
r("variable (c : Cst U)\n\nlocal notation","variable {U} (c : Cst U)\n\nlocal notation")
r("/-- **The next value**","variable (U)\n\n/-- **The next value**")
# seq_cover
r("""  obtain ⟨a', ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha'
  have e := (row_iff t c.mκ (t _ (s hN) _ hy)).mp e""","""  obtain ⟨a0, h0, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha'
  have e := (row_iff t c.mκ (t _ (s hN) _ hy)).mp e""")
r("hull_ord U c.lt ha'.le","hull_ord U c.lt h0.le")
r("""    obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    refine ⟨⟨_, row_lev U c.Lm c.lt mS ha⟩, ?_, (row_iff t c.mκ (row_lev U c.Lm c.lt mS ha)).mpr rfl⟩
    change row S κκ a ∈ fam U
    rw [rS ha]""","""    obtain ⟨a, h0, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    refine ⟨⟨_, row_lev U c.Lm c.lt mS h0⟩, ?_, (row_iff t c.mκ (row_lev U c.Lm c.lt mS h0)).mpr rfl⟩
    change row S κκ a ∈ fam U
    rw [rS h0]""")
r("""  obtain ⟨a, ha, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  have := R a ha""","""  obtain ⟨a, h0, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
  have := R a h0""")
r("""(κκ).toZFSet (fn (ss U c) i) S := by
""","""(κκ).toZFSet (fn (ss U c) i) S := by
  classical
""")
r("  obtain ⟨φ, hφ⟩ := uf_row.{u} (0 : Fin 4) 1 2 3\n","")
open('MainCoitMnyMain.lean','w').write(s)
