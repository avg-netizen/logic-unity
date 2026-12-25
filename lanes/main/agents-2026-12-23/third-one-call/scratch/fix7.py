s=open('ThirdRows.lean').read()
s=s.replace("have := congrArg List.length e; rw [Shape.tape_length] at this; rw [← this]; simp; rfl","have := congrArg List.length e; rw [Shape.tape_length,List.length_append] at this; exact this.symm")
s=s.replace("rw [List.getElem?_append_right (show 3 ≤ 3+i by omega)]\n","rw [List.getElem?_append_right (show 3 ≤ 3+i by omega)]; exact congrArg (U[·]?) (Nat.add_sub_cancel_left 3 i)\n")
s=s.replace("    dsimp only at this\n    rw [List.getElem?_map,","    rw [List.getElem?_map,").replace("TR (Calc.zr rs j)","TR (Gen.zr rs j)")
s=s.replace("have := congrArg (fun L : Pat => L[i]?) (show (stem++U).map RawNodeProjection.skeletal = stem++U from p)","have : ((stem++U).map RawNodeProjection.skeletal)[i]? = (stem++U)[i]? := congrArg (fun L : Pat => L[i]?) p")
s=s.replace(":= sorry",":= Count.tree_least t").replace("import ThirdCall\n","import ThirdCall\nimport LogicUnity.CrossRepo.RoadCrossRootOpsCountMap\n")
s=s.replace("""end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
""","""theorem Grows.same {a b : List ℕ} (g : Grows a b) (h : ∀ z ∈ b, z ≤ 6) : b.length = a.length := by
  induction g with
  | nil => rfl
  | keep n g ih => simp [ih fun z m => h z (by simp [m])]
  | two n l _ g ih => have := h (n+2) (by simp); omega
  | more n z c l hz g ih => have := h z (by simp); omega

/-- If the end has no row of more than 6 entries, nothing is completed on the way, and **one call at most doubles**. -/
theorem narrow_call {P Q : Pat} (t : TreeIn Q) (v : Valid P) (h : Calc.Unary P Q) (n : ∀ r ∈ Q, r.1.length ≤ 6) : Q.length+3 ≤ 2*P.length := by
  have l6 : 6 ≤ Q.length := Count.tree_least t
  obtain ⟨U,rfl,s,rfl,g⟩ := t
  obtain ⟨D,g⟩ := Option.isSome_iff_exists.mp g
  exact call_two (s.reads g).block.linked l6 v h n

/-- The exact bound of `ThirdOn` for one call, from `L = 22` on, under the hypothesis that the class has no row of 7 entries at these ranks. -/
theorem third_of_narrow {f : NONote} (h : Att (.low f)) (big : 16 ≤ wN eC f.1) {P Q : Pat} (t : TreeIn Q) (v : Valid P) (u : Calc.Unary P Q)
    (r : HasRankRaw P (ε_ f.repr)) (n : ∀ r ∈ Q, r.1.length ≤ 6) : 6+wN eC f.1+16 ≤ 3*P.length := by
  have a := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single u) r)
  have b := narrow_call t v u n
  omega

#print axioms one_call
#print axioms third_of_narrow
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
""")
open('ThirdRows.lean','w').write(s)
c=open('ThirdCall.lean').read()
# split call_tri: common facts first
i=c.index("/-- A linked tape whose rows"); body=c[i:]
c=c[:i]+"""/-- One call that ends in a linked tape: the numbers of entries grow by completions only, and the copy does not begin in the first row. -/
theorem call_parts {U : Pat} (lk : Linked U) (l6 : 6 ≤ (stem++U).length) (v : Valid P) (h : Calc.Unary P (stem++U)) :
    (stem++U).length+1 = P.length ∨ ∃ P₀ : Pat, P₀.length+3 ≤ 2*P.length ∧ Grows (lens P₀) (lens (stem++U)) := by
"""+body[body.index("  have b := v.base_len"):]
c=c.replace("  · rw [hP] at l6 ⊢; rw [List.length_append]; simp only [List.length_singleton]; omega\n","  · left; rw [hP]; simp\n  right\n")
a=c.index("  have seven :"); b=c.index("  have := Grows.count_from"); e=c.index("  have two : 2 ≤ cutLo r")
seven=c[a:b]
c=c[:a]+c[e:]
c=c.replace("""  simp only [List.length_append,List.length_singleton] at this ⊢
  omega
end Logic""","""  refine ⟨_,?_,g⟩
  simp only [List.length_append,List.length_singleton]
  omega

/-- A linked tape whose rows have at most 6 entries, except for rows of 7 after rows of 5 and 6: **one call at most triples it.** -/
theorem call_tri {U : Pat} (t : Tri 0 0 (lens (stem++U))) (lk : Linked U) (l6 : 6 ≤ (stem++U).length) (v : Valid P)
    (h : Calc.Unary P (stem++U)) : (stem++U).length+7 ≤ 3*P.length := by
  have vQ : Valid (stem++U) := raw_call_valid v (Joint.unary_step h)
"""+seven+"""  rcases call_parts lk l6 v h with e|⟨P₀,l,g⟩
  · omega
  have := Grows.count_from 6 g t (by rwa [lens_length]) seven
  rw [lens_length,lens_length] at this
  omega

theorem Grows.same {a b : List ℕ} (g : Grows a b) (h : ∀ z ∈ b, z ≤ 6) : b.length = a.length := by
  induction g with
  | nil => rfl
  | keep n g ih => simp [ih fun z m => h z (by simp [m])]
  | two n l _ g ih => have := h (n+2) (by simp); omega
  | more n z c l hz g ih => have := h z (by simp); omega

theorem call_two {U : Pat} (lk : Linked U) (l6 : 6 ≤ (stem++U).length) (v : Valid P) (h : Calc.Unary P (stem++U))
    (n : ∀ r ∈ stem++U, r.1.length ≤ 6) : (stem++U).length+3 ≤ 2*P.length := by
  rcases call_parts lk l6 v h with e|⟨P₀,l,g⟩
  · omega
  have := g.same fun z m => by obtain ⟨r,a,rfl⟩ := List.mem_map.mp m; exact n r a
  rw [lens_length,lens_length] at this
  omega
end Logic""")
open('ThirdCall.lean','w').write(c)
s=open('ThirdRows.lean').read()
i=s.index("theorem Grows.same"); j=s.index("/-- If the end has no row"); s=s[:i]+s[j:]
open('ThirdRows.lean','w').write(s)
