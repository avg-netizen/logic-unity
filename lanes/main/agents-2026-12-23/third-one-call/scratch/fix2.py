s=open('ThirdCall.lean').read()
s=s.replace("(s'.length::a) (s'.length+1::s'.length+2::lens X)","(s'.length::a) ((s'.length+1)::(s'.length+2)::lens X)")
s=s.replace("w.step_allowed","w.step").replace("List.take_succ,","List.take_add_one,")
s=s.replace("theorem Grows.count_from {a b : List ℕ} (k : ℕ) :","theorem Grows.count_from (k : ℕ) :")
i=s.index("theorem Grows.mem"); j=s.index("/-- A linked tape whose")
s=s[:i]+"""theorem Grows.low {a b : List ℕ} (g : Grows a b) {n : ℕ} (l : n < 5) : a.count n ≤ b.count n := by
  induction g with
  | nil => exact le_rfl
  | keep k g ih => simp only [List.count_cons]; omega
  | two k h _ g ih =>
    simp only [List.count_cons]
    rw [show (k == n) = false by simp; omega]; simp; omega
  | more k z c h _ g ih =>
    simp only [List.count_cons,List.count_append]
    rw [show (k == n) = false by simp; omega]; simp; omega

"""+s[j:]
s=s.replace("""    intro i hi e
    sorry
""","""    intro i hi e
    rw [lens,List.getElem?_map] at e
    obtain ⟨q,hq,l7⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨hi',hq'⟩ := List.getElem?_eq_some_iff.mp hq
    have w := vQ.rows i hi'
    rw [hq'] at w
    by_cases i3 : i < 3
    · rw [List.getElem?_append_left (by simpa [stem,base,Above.leaf] using i3)] at hq
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> (cases hq; simp at l7)
    · rw [List.getElem?_append_right (by simp [stem,base,Above.leaf]; omega)] at hq
      cases lk q (List.mem_of_getElem? hq) with
      | link k _ => simp [k] at l7
      | upper k =>
        have h3 := k.1
        have inc := w.increasing
        have nx := w.next
        obtain ⟨t,l⟩ := q
        dsimp only at l7 h3 inc nx
        match t,l7 with
        | [a,b,c,d,e,f,g],_ =>
          have := h3 a (by simp)
          simp [Increasing,List.pairwise_cons] at inc
          simp [fromEnd] at nx
          omega
""")
s=s.replace("""  have two : 2 ≤ cutLo r := by
    sorry
""","""  have two : 2 ≤ cutLo r := by
    by_contra lt
    have one : cutLo r = 1 := by omega
    have c2 : 2 ≤ C.length := by
      by_contra q
      have : (C++[r]).length = 2 := by have := v.base_len; simp at this ⊢; omega
      unfold copied at c; rw [if_pos this] at c; cases c
    have bC : base <+: C := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simpa [base] using c2)
    have c0 : C[0]? = some ([0,1,2],1) := pre_get bC (by decide)
    obtain ⟨x,hx,gx⟩ := gI 0 I[0] (List.getElem?_eq_getElem (by omega))
    rw [one,Nat.sub_self,Nat.add_zero,c0] at hx
    obtain rfl := Option.some.inj hx
    have l3 := (remap_rel (s:=[0,1,2]) (l:=1) gx).2.length_eq
    have m1 : 3 ∈ lens C := List.mem_map.mpr ⟨_,List.mem_of_getElem? c0,rfl⟩
    have m2 : 3 ∈ lens I := List.mem_map.mpr ⟨_,List.getElem_mem (by omega),l3.symm⟩
    have low := g.low (n:=3) (by omega)
    rw [lens_append,lens_append,List.count_append,List.count_append] at low
    have z : (lens U).count 3 = 0 := List.count_eq_zero.mpr fun m => absurd (four 3 m) (by omega)
    have o : (lens stem).count 3 = 1 := by decide
    have := List.count_pos_iff.mpr m1
    have := List.count_pos_iff.mpr m2
    omega
""")
open('ThirdCall.lean','w').write(s)
