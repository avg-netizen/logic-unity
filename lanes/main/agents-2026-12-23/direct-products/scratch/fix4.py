p='RoadCrossRootMainCoitDirTruth.lean'
s=open(p).read()
s=s.replace("""      refine ⟨Fin.snoc w ⟨y, hy⟩, Fin.lastCases ?_ fun i => ?_, ?_⟩
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using e
      · simpa only [Fin.snoc_castSucc] using hw i
""","""      refine ⟨Fin.snoc w ⟨y, hy⟩, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using e
        · simpa only [Fin.snoc_castSucc] using hw i
""")
s=s.replace("""      · simpa only [Fin.snoc_castSucc] using hw i.castSucc
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hw (Fin.last n)
""","""      · have := hw i.castSucc
        simp only [Fin.snoc_castSucc] at this; exact this
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hw (Fin.last n)
""")
s=s.replace("have b2 : D + 2 ≤ b' := by gcongr; exact le_max_right _ _","have b2 : D + 2 ≤ b' := add_le_add_left (le_max_right _ _) 2")
s=s.replace("""        refine ⟨Fin.snoc w ⟨o, ho⟩, Fin.lastCases ?_ fun i => ?_, ?_⟩
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left] using e
        · simp only [Fin.snoc_castSucc, Fin.append_right]
""","""        refine ⟨Fin.snoc w ⟨o, ho⟩, fun i => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa only [Fin.snoc_last, Fin.snoc_castSucc, Fin.append_left] using e
          · simp only [Fin.snoc_castSucc, Fin.append_right]
""")
s=s.replace("""(fun i => rfl) fun i => by
          simpa only [Fin.snoc_castSucc, Fin.append_right] using hw i.castSucc])""","""(fun i => rfl) fun i => by
          have := hw i.castSucc
          simp only [Fin.snoc_castSucc, Fin.append_right] at this; exact this])""")
s=s.replace("rwa [show w = Fin.init w' from w_uniq hw fun i => by simpa only [Fin.snoc_castSucc] using hw' i.castSucc]","""rwa [show w = Fin.init w' from w_uniq hw fun i => by
        have := hw' i.castSucc
        simp only [Fin.snoc_castSucc] at this; exact this]""")
s=s.replace("""      refine ⟨Fin.snoc w ⟨o, ho⟩, Fin.lastCases ?_ fun i => ?_, ?_⟩
      · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using e.symm
      · simpa only [Fin.snoc_castSucc] using hw i
""","""      refine ⟨Fin.snoc w ⟨o, ho⟩, fun i => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa only [Fin.snoc_last, Fin.snoc_castSucc] using e.symm
        · simpa only [Fin.snoc_castSucc] using hw i
""")
# Ta
s=s.replace("""end
end Os

/-- Proves""","""
/-- "(m, e, w) is in A, before y". -/
def Ta (A : ZFSet.{u}) (y m e w : Ordinal.{u}) : Prop := (pr (pr m e) w).toZFSet ∈ A ∧ Bef (pr m e) y

theorem Os.ta {y m e z : (Fin n → Iio D) → Ordinal.{u}} (hy : Fnc N D n y) (hm : Fnc N D n m) (he : Fnc N D n e) (hz : Fnc N D n z) :
    Os N D S n fun w A => Ta A (y w) (m w) (e w) (z w) := by
  refine Os.and hc hS (Os.mem hc hS (Fnc.pr hc (Fnc.pr hc hm he) hz)) (Os.dt hc hS ?_)
  unfold Bef
  simp only [pi1_pr, pi2_pr]
  exact (Dt.lt hm (.pi1 hc hy)).or ((Dt.eq hm (.pi1 hc hy)).and (Dt.lt he (.pi2 hc hy)))

end
end Os

/-- Proves""")
s=s.replace("  | with_reducible apply Os.mem $hc $hS\n","  | with_reducible apply Os.mem $hc $hS\n  | with_reducible apply Os.ta $hc $hS\n")
s=s.replace("""/-- The levels in use. -/""","""theorem tri_pt (A : ZFSet.{u}) (y : Ordinal.{u}) : tri (Pt' A y) = Ta A y := by
  funext m e w; simp only [tri, Pt', Ta, mem_setOf_eq, pi1_pr]

/-- The levels in use. -/""")
s=s.replace("""      simp only [In1, tri, nm, Pt', Bef, mem_setOf_eq]
      ofn hc (fun _ h => h)
""","""      have hS : ∀ a ∈ {a : Ordinal.{u} | D + 2 ≤ a}, D + 2 ≤ a := fun _ h => h
      simp only [In1, nm, tri_pt]
      ofn hc hS
""")
s=s.replace("simp only [Clause, OnlyN, MemN, EqN, MemC, In1, tri, nm, Pt', Bef, mem_setOf_eq] at ords ⊢","simp only [tri_pt] at ords ⊢\n    unfold Clause OnlyN MemN EqN MemC In1 nm")
open(p,'w').write(s)
