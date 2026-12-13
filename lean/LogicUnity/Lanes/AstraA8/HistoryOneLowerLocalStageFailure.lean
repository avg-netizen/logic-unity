import LogicUnity.Lanes.AstraA8.HistoryOneLowerReceiverDebt

/-! A failed generated receiver stage cannot be
blamed on an unpaid proper name in the untouched
archive. Below the tile, every used high name was
already paid. Above it a first obstruction is either
a local source/fence conflict or a moving external
row in the active native prefix. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Extra : List ℕ} {P K V : Pat} {q t : R} {g : ℕ→ℕ} {a p x : ℕ}

/-- Old references from an arbitrary supported
step-three descendant are settled uniformly. This
uses actual appearance of the name, not a global map
or the preservation of unused numeric coordinates. -/
theorem step_three_mapped_old_reference_paid
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (recv : History.receiving q∈Γ) (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (mt : t∈V.map (mapRow (g∘act q))) (mx : x∈t.1)
    (hi : 3≤x) (old : x<g (P.length+1)) : x∈Γ.map g := by
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
  have h := support _ mr _ my
  change g (act q y)<g (P.length+1) at old
  have below : y<cutLo q := by
    by_contra! aff
    have tail : P.length+1≤act q y := by
      have c := cuts row
      rw [act,if_neg (by omega),row.own]
      omega
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le tail
    rw [e,move.tail] at old
    omega
  rcases step_three_old_images_paid world row width step head cut recv h below with sm|saved
  · change 3≤g (act q y) at hi
    rw [move.fix _ sm] at hi
    omega
  exact List.mem_map_of_mem saved

/-- For a stage beyond the old tape, a Clear failure
can only be caused by an active generated source or a
generated name newly fenced by an extra save. A
simple-external failure exposes an actual moving row
of the supported tile. -/
theorem generated_stage_failure_local
    (world : Unbounded.Real Γ P) (row : RowAt (P.length+1) q)
    (width : q.1.length=6) (step : q.2=3) (head : hd q∈Γ) (cut : cutLo q∈Γ)
    (recv : History.receiving q∈Γ) (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (pin : K.length+1=g (P.length+1)) (start : g (P.length+1)≤p)
    (tape : Unbounded.Tape (K++V.map (mapRow (g∘act q))))
    (u : Unbounded.Real (Extra++Γ.map g) (K++V.map (mapRow (g∘act q))))
    (endAt : p≤(K++V.map (mapRow (g∘act q))).length+1)
    (bad : ¬Block Unbounded.Tape (Extra++Γ.map g) p
      ((K++V.map (mapRow (g∘act q))).drop (p-1))) :
    let D := (K++V.map (mapRow (g∘act q))).drop (p-1)
    (∃ r∈D, r∈V.map (mapRow (g∘act q)) ∧ 3≤hd r ∧ hd r<src r ∧ src r<p) ∨
    (∃ r∈D, ∃ x∈r.1, g (P.length+1)≤x ∧ x<p ∧ x∉(Extra++Γ.map g) ∧
      (x=src r ∨ ∃ y∈Extra,x≤y)) := by
  intro D
  have p0 : 3≤p := by
    have m := move.nonshrinking
    have l := world.base.1
    omega
  have mapped (r : R) (mr : r∈D) : r∈V.map (mapRow (g∘act q)) := by
    change r∈(K++V.map (mapRow (g∘act q))).drop (p-1) at mr
    rw [List.drop_append,List.drop_of_length_le (by omega : K.length≤p-1),List.nil_append] at mr
    exact List.mem_of_mem_drop mr
  by_cases sm : Simple (p-1) D
  · have nc : ¬Clear (Extra++Γ.map g) p D := fun cl=>
      bad (u.native_simple_clear_suffix tape p0 endAt sm cl)
    unfold Clear at nc
    push Not at nc
    obtain ⟨r,mr,x,mx,small,unsaved,before,why⟩ := nc
    have big : 3≤x := by omega
    have floor : g (P.length+1)≤x := by
      by_contra! under
      have mp := step_three_mapped_old_reference_paid world row width step head cut recv
        support move (mapped _ mr) mx big under
      exact unsaved (List.mem_append_right _ mp)
    refine .inr ⟨r,mr,x,mx,floor,by omega,unsaved,?_⟩
    by_cases eq : x=src r
    · exact .inl eq
    apply Or.inr
    have w : ¬∀ k∈Extra++Γ.map g,k<x := fun all=>eq (why all)
    push Not at w
    obtain ⟨y,my,le⟩ := w
    rcases List.mem_append.mp my with more|prior
    · exact ⟨y,more,le⟩
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp prior
    have lt := move.lt (.inr (.inl mz)) (.inr (.inr (.inl le_rfl)))
      (by have := (world.bound mz).2;omega)
    omega
  unfold Simple at sm
  push Not at sm
  obtain ⟨r,mr,lo,hi,ne⟩ := sm
  have rw := row_mem tape.1 (List.mem_of_mem_drop mr)
  have b := hd_le rw.choose_spec (src_mem rw.choose_spec)
  exact .inl ⟨r,mr,mapped _ mr,by omega,lt_of_le_of_ne b ne,by omega⟩

/-- A moving stage row with an external source still
in the old archive repeats the one-lower pair, but
its native prefix is strictly below the original
read. This remains true after reminting and a sparse
test; no slot counts are compared. -/
theorem one_lower_old_stage_repeat_descends
    (world : Unbounded.Real Γ P) (baseTape : Unbounded.Tape P)
    (row : RowAt (P.length+1) q) (width : q.1.length=6) (step : q.2=3)
    (head : hd q∈Γ) (cut : cutLo q∈Γ) (one : OneLowerSave Γ a (hd q))
    (support : OnRows (available P q) V)
    (move : SparseMove Γ (P.length+1) (V.map (mapRow (act q))) g)
    (nativeTape : Unbounded.Tape (P.take (cutLo q-1)++V))
    (path : TransGen (StepR rawStep) (P.take (cutLo q-1)++V)
      (P.take (cutLo q-1)++spanRows P q))
    (mt : t∈V.map (mapRow (g∘act q))) {m : ℕ} (actual : RowAt m t)
    (high : 3≤hd t) (moving : hd t<src t) (old : src t<g (P.length+1)) :
    hd t=g a ∧ src t=g (History.receiving q) ∧
      ∃ (j : ℕ) (hj : j<V.length), t=mapRow (g∘act q) V[j] ∧
        TransGen (StepR rawStep) (P.take (cutLo q-1)++V.take (j+1))
          (P.take (cutLo q-1)++spanRows P q) := by
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
  obtain ⟨k,kl,eq⟩ := List.getElem_of_mem mr
  let C := V.take k
  have chosen : C++[r]<+:V := by
    unfold C
    rw [←eq,←List.take_succ_eq_append_getElem kl]
    exact List.take_prefix ..
  have pre : (C++[r]).map (mapRow (act q))<+:V.map (mapRow (act q)) := chosen.map _
  have prior := move.pre pre
  have sup : OnRows (available P q) (C++[r]) :=
    fun t mt x mx=>support _ (chosen.subset mt) _ mx
  have rHead := (world.bound head).1
  have pin : g (P.length+1)-1+1=g (P.length+1) := by
    have := move.nonshrinking
    omega
  have F := prior.ren_comp pin (act_ren row rHead)
  have use : ∀ x∈r.1,Keep Γ P.length (C++[r]) (Dom q) (act q) x :=
    mapped_keep (Γ:=Γ) (n:=P.length) (f:=act q) (fun t mt x mx=>(sup _ mt _ mx).1) _ (by simp)
  have mH : hd r∈r.1 := by
    have len := actual.nontrivial
    simp only [mapRow,List.length_map] at len
    unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hs : src r<cutLo q := by
    rw [F.src _ (use _ mH)] at old
    change g (act q (src r))<g (P.length+1) at old
    by_contra! after
    have tail : P.length+1≤act q (src r) := by
      have := cuts row
      rw [act,if_neg (by omega),row.own]
      omega
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le tail
    rw [e,move.tail] at old
    omega
  obtain ⟨_,_,hh,ss,_⟩ :=
    one_lower_sparse_exit_shape world row width step head cut one sup prior actual high moving hs
  let H := P.take (cutLo q-1)
  have qcut := (world.bound cut).1
  have baseH : base<+:H := List.prefix_of_prefix_length_le baseTape.1.starts
    (List.take_prefix ..) (by change 2≤(P.take _).length;rw [List.length_take];have := baseTape.1.base_len;omega)
  have read : H++spanRows P q<+:P := by
    unfold H spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have originRank := acc_pre baseTape.1 baseTape.2 world.base.2
    (baseH.trans (List.prefix_append ..)) read
  have priorRank : A (H++V) := acc_transGen_iff.mp ((acc_transGen_iff.mpr originRank).inv path)
  exact ⟨hh,ss,native_right_row_has_strict_predecessor baseH nativeTape.1 nativeTape.2
    priorRank path ⟨r,mr,rfl⟩⟩

#print axioms step_three_mapped_old_reference_paid
#print axioms generated_stage_failure_local
#print axioms one_lower_old_stage_repeat_descends

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
