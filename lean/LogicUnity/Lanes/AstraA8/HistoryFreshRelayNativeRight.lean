import LogicUnity.Lanes.AstraA8.HistoryFreshRelayRetainedReceipt

/-! An actual right exit after a reminted relay still
has a native ancestor below the previous read. The
bound is in the native call order and does not charge
physical row counts in unrelated sparse tests. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ : List ℕ} {P A₀ B K C : Pat} {r t z : R} {g : ℕ→ℕ} {a b : ℕ}

private theorem sparse_composite_zero (rTag : RowAt (P.length+1) r) (hi : 3≤hd r)
    (move : SparseMove Γ (P.length+1) ((C++[t]).map (mapRow (act r))) g) :
    (g∘act r) 0=0 := by
  change g (act r 0)=0
  rw [(act_ren rTag hi).fix 0 (by decide),move.fix 0 (by decide)]

/-- At an affine upper cut the right suffix is
literally the same reindexed native suffix, even if
the native computation just reminted the entire
active packet. -/
theorem reminted_affine_right_tail
    (rTag : RowAt (P.length+1) r) (hi : 3≤hd r)
    (move : SparseMove Γ (P.length+1) ((C++[t]).map (mapRow (act r))) g)
    (pin : K.length+1=g (P.length+1))
    (affine : cutLo r≤cutHi t) :
    (K++C.map (mapRow (g∘act r))).drop (cutHi (mapRow (g∘act r) t)-1)=
      (C.drop (cutHi t-cutLo r)).map (mapRow (g∘act r)) := by
  have z := sparse_composite_zero rTag hi move
  have cutsR := cuts rTag
  have eqUpper : cutHi (mapRow (g∘act r) t)=
      K.length+1+(cutHi t-cutLo r) := by
    change fromEnd (mapRow (g∘act r) t).1 (t.2+1)=_
    rw [RawNodeProjection.mapped_fromEnd _ z]
    change g (act r (cutHi t))=_
    rw [act,if_neg (by omega),rTag.own,show cutHi t+(P.length+1-cutLo r)=
      P.length+1+(cutHi t-cutLo r) by omega,move.tail,←pin]
  rw [eqUpper,show K.length+1+(cutHi t-cutLo r)-1=K.length+(cutHi t-cutLo r) by omega,
    List.drop_append,List.drop_of_length_le (by omega),List.nil_append,Nat.add_sub_cancel_left,
    ←List.map_drop]

/-- For a retained-receipt width-six step-two Fresh
return, every candidate right donor whose head lies
in the original gap is a reindexed row of the native
continuation. The affine case gives the exact suffix;
the boundary case may also include old gap rows, none
of which can supply this head. -/
theorem fresh_gap_right_donor_is_native
    (u : Unbounded.Real Γ P) (rTag : RowAt (P.length+1) r)
    (rHead : hd r∈Γ) (rCut : cutLo r∈Γ) (strict : hd r<cutLo r)
    (rWidth : r.1.length=6) (rStep : r.2=3)
    (tTag : RowAt i t) (tWidth : t.1.length=6) (tStep : t.2=2)
    (support : OnRows (available P r) (C++[t]))
    (move : SparseMove Γ (P.length+1) ((C++[t]).map (mapRow (act r))) g)
    (pin : (A₀++B).length+1=g (P.length+1))
    (fence : A₀.length<g (History.receiving r)) (gap : HeadGap B a b)
    (retain : g (hd r)∈Δ ∨ (lowerSaved Γ r).map g ⊆ Δ)
    (v : Valid (A₀++B++C.map (mapRow (g∘act r))))
    (next : Valid (A₀++B++C.map (mapRow (g∘act r))++[mapRow (g∘act r) t]))
    (high : 3≤hd (mapRow (g∘act r) t))
    (fit : Fits (mapRow (g∘act r) t)
      (spanRows (A₀++B++C.map (mapRow (g∘act r))) (mapRow (g∘act r) t)))
    (fresh : History.needsTarget Δ (A₀++B++C.map (mapRow (g∘act r))) (mapRow (g∘act r) t))
    (mz : z∈(A₀++B++C.map (mapRow (g∘act r))).drop (cutHi (mapRow (g∘act r) t)-1))
    (lo : a≤hd z) (hi : hd z<b) :
    ∃ d∈C,z=mapRow (g∘act r) d := by
  have rHigh := (u.bound rHead).1
  by_cases aff : cutLo r≤cutHi t
  · rw [reminted_affine_right_tail rTag rHigh move pin aff] at mz
    obtain ⟨d,md,e⟩ := List.mem_map.mp mz
    exact ⟨d,List.mem_of_mem_drop md,e.symm⟩
  have old : cutHi t<cutLo r := by omega
  have tMem : cutHi t∈t.1 := end_mem (by have := tTag.step_pos;omega)
    (by have := tTag.step_fits;omega)
  have h := support _ (by simp) _ tMem
  obtain ⟨le,eq⟩ := step_three_old_read rTag rWidth rStep old h.1
  have tie : cutHi t=hd r := by
    by_contra neq
    have left : History.receiving t<hd r :=
      (step_two_target_eq_upper tWidth tStep).trans_lt (lt_of_le_of_ne le neq)
    have receipt : available P r (History.receiving t) :=
      (step_two_target_eq_upper tWidth tStep).symm ▸ h
    have debts := fresh_strict_left_needs_rewind u rTag rHead rCut strict tWidth receipt
      move left v next high fit fresh
    rcases retain with head|lower
    · exact debts.2.2.1 head
    have pay : History.receiving t∈lowerSaved Γ r :=
      List.mem_filter.mpr ⟨debts.1,decide_eq_true left⟩
    exact debts.2.1 (lower (List.mem_map_of_mem pay))
  have mappedUpper : cutHi (mapRow (g∘act r) t)=g (History.receiving r) := by
    change fromEnd (mapRow (g∘act r) t).1 (t.2+1)=_
    rw [RawNodeProjection.mapped_fromEnd _ (sparse_composite_zero rTag rHigh move)]
    change g (act r (cutHi t))=_
    rw [eq,replaceHead,if_pos tie]
  rw [mappedUpper,List.append_assoc,List.drop_append,
    List.drop_of_length_le (by omega : A₀.length≤g (History.receiving r)-1),List.nil_append] at mz
  rcases List.mem_append.mp (List.mem_of_mem_drop mz) with bRow|cRow
  · exact ((gap _ bRow).elim lo.not_gt hi.not_ge).elim
  obtain ⟨d,md,e⟩ := List.mem_map.mp cRow
  exact ⟨d,md,e.symm⟩

/-- Turn the exact pulled-back row into a strictly
smaller native prefix. This step uses the actual
native call order, not the length of the tested
receiving archive or the copied donor. -/
theorem native_right_row_has_strict_predecessor {H D : Pat}
    (baseH : base<+:H) (v : Valid (H++C)) (c : Clean (H++C))
    (rank : A (H++C))
    (path : TransGen (StepR rawStep) (H++C) (H++D))
    (native : ∃ d∈C,z=mapRow (g∘act r) d) :
    ∃ (j : ℕ) (hj : j<C.length),
      z=mapRow (g∘act r) C[j] ∧
      TransGen (StepR rawStep) (H++C.take (j+1)) (H++D) := by
  obtain ⟨d,md,h⟩ := native
  obtain ⟨j,jl,e⟩ := List.getElem_of_mem md
  refine ⟨j,jl,by rwa [e],?_⟩
  rcases (show j+1≤C.length by omega).eq_or_lt with equal|less
  · rw [List.take_of_length_le equal.ge]
    exact path
  have pre : H++C.take (j+1)<+:H++C :=
    (List.prefix_append_right_inj _).mpr (List.take_prefix ..)
  have size : (H++C.take (j+1)).length<(H++C).length := by
    simp only [List.length_append,List.length_take]
    omega
  exact (earlier v c rank (baseH.trans (List.prefix_append ..)) pre size).trans path

/-- The strict native bound is supplied by the actual
old Real archive and the descendant in the action
callback. It is uniform in the receiving archive,
sparse map, and the amount of internal reminting. -/
theorem fresh_right_predecessor_from_real
    (u : Unbounded.Real Γ P) (tape : Unbounded.Tape P)
    (rTag : RowAt (P.length+1) r)
    (rHead : hd r∈Γ) (rCut : cutLo r∈Γ) (strict : hd r<cutLo r)
    (rWidth : r.1.length=6) (rStep : r.2=3)
    (tWidth : t.1.length=6) (tStep : t.2=2)
    (support : OnRows (available P r) (C++[t]))
    (move : SparseMove Γ (P.length+1) ((C++[t]).map (mapRow (act r))) g)
    (path : TransGen (StepR rawStep) (P.take (cutLo r-1)++C)
      (P.take (cutLo r-1)++spanRows P r))
    (nativeTape : Unbounded.Tape (P.take (cutLo r-1)++C++[t]))
    (pin : (A₀++B).length+1=g (P.length+1))
    (fence : A₀.length<g (History.receiving r)) (gap : HeadGap B a b)
    (retain : g (hd r)∈Δ ∨ (lowerSaved Γ r).map g ⊆ Δ)
    (next : Unbounded.Tape (A₀++B++C.map (mapRow (g∘act r))++[mapRow (g∘act r) t]))
    (high : 3≤hd (mapRow (g∘act r) t))
    (fit : Fits (mapRow (g∘act r) t)
      (spanRows (A₀++B++C.map (mapRow (g∘act r))) (mapRow (g∘act r) t)))
    (fresh : History.needsTarget Δ (A₀++B++C.map (mapRow (g∘act r))) (mapRow (g∘act r) t))
    (mz : z∈(A₀++B++C.map (mapRow (g∘act r))).drop (cutHi (mapRow (g∘act r) t)-1))
    (lo : a≤hd z) (hi : hd z<b) :
    ∃ (j : ℕ) (hj : j<C.length), z=mapRow (g∘act r) C[j] ∧
      TransGen (StepR rawStep) (P.take (cutLo r-1)++C.take (j+1))
        (P.take (cutLo r-1)++spanRows P r) := by
  let H := P.take (cutLo r-1)
  have room := u.bound rCut
  have baseH : base<+:H := List.prefix_of_prefix_length_le tape.1.starts
    (List.take_prefix ..) (by change 2≤(P.take _).length;rw [List.length_take];omega)
  have read : H++spanRows P r<+:P := by
    unfold H spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have source := acc_pre tape.1 tape.2 u.base.2 (baseH.trans (List.prefix_append ..)) read
  have rank : A (H++C) := acc_transGen_iff.mp ((acc_transGen_iff.mpr source).inv path)
  have front : Unbounded.Tape (H++C) := Unbounded.policy.pre nativeTape
    (List.prefix_append ..) (baseH.trans (List.prefix_append ..))
  have pre : A₀++B++C.map (mapRow (g∘act r))<+:
      A₀++B++C.map (mapRow (g∘act r))++[mapRow (g∘act r) t] := List.prefix_append ..
  have baseK : base<+:A₀++B++C.map (mapRow (g∘act r)) :=
    List.prefix_of_prefix_length_le next.1.starts pre (by
      have d := tape.1.base_len
      have e := move.nonshrinking
      change 2≤(A₀++B++C.map (mapRow (g∘act r))).length
      simp only [List.length_append,List.length_map] at pin ⊢
      omega)
  have avail := next.1.prefix baseK pre
  have native := fresh_gap_right_donor_is_native u rTag rHead rCut strict rWidth rStep
    (rowAt_last nativeTape.1) tWidth tStep support move pin fence gap retain avail next.1
    high fit fresh mz lo hi
  exact native_right_row_has_strict_predecessor baseH front.1 front.2 rank path native

#print axioms reminted_affine_right_tail
#print axioms fresh_gap_right_donor_is_native
#print axioms native_right_row_has_strict_predecessor
#print axioms fresh_right_predecessor_from_real

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
