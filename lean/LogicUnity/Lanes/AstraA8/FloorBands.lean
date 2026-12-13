import LogicUnity.Lanes.AstraA8.PointerBands

/-! After the initial pointer at 5, all pure floor outputs have
at most one external nonbase source across every cut. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA7 (Floor.F Stages.startTape)
open RawRelativeClosure RawNodeProjection RawUnderExact

theorem floor_bands (h : Under Floor.F P) (u : Pure P) : P=floorNode ∨ Bands P := by
  have no {U} (p : Stages.startTape 1<+:U) (v : Pure U) : False :=
    (show ¬Pure (Stages.startTape 1) by unfold RawNodeProjection.Pure;decide) (pure_pre v p)
  have aux {U} (a : Under Floor.F U) : Valid U ∧ Stable U := by
    induction a with
    | self => exact ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide)⟩
    | pre _ e b ih => exact ⟨ih.1.prefix b e,stable_prefix ih.1 ih.2 e⟩
    | step _ g ih => exact ⟨raw_call_valid ih.1 g.choose_spec,raw_stable ih.1 ih.2 g⟩
  have l : Bands landing := by unfold Bands;decide
  induction h with
  | self => exact (no (List.prefix_append ..) u).elim
  | @pre U Q a p _ ih =>
    by_cases eq : Q=U
    · subst Q;exact ih u
    have sub : Q<+:U.dropLast := List.prefix_of_prefix_length_le p (List.dropLast_prefix _)
      (by have := mt p.eq_of_length_le eq;rw [List.length_dropLast];omega)
    right
    rcases small_floor a with keep|rfl|rfl|v
    · have lt : Q.length<(Stages.startTape 1).length := by
        by_contra! le
        exact no (List.prefix_of_prefix_length_le keep p le) u
      have r : Q<+:(Stages.startTape 1).dropLast := List.prefix_of_prefix_length_le p
        ((List.dropLast_prefix _).trans keep) (by rw [List.length_dropLast];omega)
      exact (show Bands (Stages.startTape 1).dropLast by unfold Bands;decide).pre r
    · exact l.pre sub
    · exact l.pre sub
    rcases ih v with rfl|b
    · exact l.pre sub
    exact b.pre p
  | @step U Q a g ih =>
    obtain ⟨v,s⟩ := aux a
    rcases small_floor a with keep|rfl|rfl|pure
    · rcases keep.length_le.eq_or_lt with eq|lt
      · obtain rfl := keep.eq_of_length eq
        rw [step_M (by decide) (show M (Stages.startTape 1)=some floorCap by decide)
          g.choose_spec] at u
        exact ((show ¬Pure floorCap by unfold RawNodeProjection.Pure;decide) u).elim
      exact (no ((List.prefix_of_prefix_length_le keep (List.dropLast_prefix _)
        (by rw [List.length_dropLast];omega)).trans (stable_step_prefix v s g)) u).elim
    · rw [step_M (by decide) (show M floorCap=some floorEntry by decide) g.choose_spec] at u
      exact ((show ¬Pure floorEntry by unfold RawNodeProjection.Pure;decide) u).elim
    · exact .inl (step_M (by decide) (show M floorEntry=some floorNode by decide) g.choose_spec)
    right
    rcases ih pure with rfl|b
    · exact after_node g
    exact b.step v pure g

theorem low_head (u : Pure P) (v : Valid P) (m : r∈P) : hd r<3 := by
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem m
  by_cases a : 2≤ i
  · obtain ⟨p,_,e⟩ := (pure_rows v).mp u i h a
    rw [e];unfold nodeRow;split <;> exact (by change 0<3;decide)
  obtain ⟨B,e⟩ := v.starts
  subst P
  interval_cases i <;> exact (by change 0<3;decide)

theorem floor_no_exposed (h : InFloor x) : ¬Exposed x := by
  intro e
  have u := floor_exposed h e
  have v := x.six.1
  let f := x.op.f
  have get (t : R) (m : t∈x.arg) (l : src t≤x.op.H.length) :
      mapRow f t∈x.output ∧ src (mapRow f t)=f (src t) ∧
      f (src t)≤x.op.K.length ∧ f (hd t)<3 ∧
      x.op.K.length<fromEnd (mapRow f t).1 2 := by
    have a := row_mem x.test.valid (List.mem_append_right _ m)
    have z := x.test.supported _ m
    have n : mapRow f t∈x.arg.map (mapRow f) := List.mem_map_of_mem m
    have g : mapRow f t∈x.output := List.mem_append_right _ n
    have low := low_head u v g
    rw [x.test.ren.head] at low
    exact ⟨g,x.test.ren.src _ (z _ (head_mem a.choose_spec)),
      x.test.ren.low (z _ (src_mem a.choose_spec)) l,low,owner_tail v n⟩
  obtain ⟨t,m,l,big⟩ := e.1
  obtain ⟨a,eq,le,sm,own⟩ := get t m l
  let p := f (src t)
  have lt : 4<p := by
    change ¬LowSource p (f (hd t)) _ at big
    exact lt_of_not_ge fun h=>big (h.eq_or_lt.elim
      (fun q=>.inr ⟨q,.inl sm⟩) Or.inl)
  have high : 3≤src (mapRow f t) := by rw [eq];exact (show 3≤p by omega)
  rcases floor_bands h u with same|b
  · rw [same] at a
    have z := (show ∀ r∈floorNode,src r≤4 by decide) _ a
    exact lt.not_ge (eq.ge.trans z)
  have light : Light p x.op.K := by
    intro r mr sr
    have vr := v.prefix x.test.right (List.prefix_append ..)
    have d := owner_tail (show Valid (x.op.K.take (p-1)++x.op.K.drop (p-1)) by
      rwa [List.take_append_drop]) mr
    rw [List.length_take] at d
    have mem : r∈x.output := List.mem_append_left _ (List.mem_of_mem_drop mr)
    left
    by_contra! n
    apply sr.not_ge
    change f (src t)≤src r
    rw [←eq]
    apply b _ a high _ mem (by omega)
    rw [eq]
    change p≤_
    change p≤_ at le
    omega
  obtain ⟨r,mr,lr,no⟩ := e.2 p lt le light
  obtain ⟨ar,er,lr',smr,or'⟩ := get r mr lr
  apply no
  by_cases small : f (src r)<3
  · exact .inl (.inl (Nat.lt_succ_of_lt small))
  right
  have hi : 3≤src (mapRow f r) := by rw [er];omega
  refine ⟨?_,.inl smr⟩
  change f (src r)=f (src t)
  rw [←eq,←er]
  exact le_antisymm (b _ ar hi _ a high (er.le.trans (lr'.trans own.le)))
    (b _ a high _ ar hi (eq.le.trans (le.trans or'.le)))

theorem floor_no_remote (h : InFloor x) : ¬Remote y x :=
  fun e=>floor_no_exposed h e.1.2.1

theorem floor_late : LateClosure (fun X=>Six X ∧ Under Floor.F X) :=
  fun _ _ _ v c a _ _ _ _=>floor_clean_rank a.2 v c

theorem floor_tests_empty (h : InFloor x) :
    (∀ i, ¬MovingSide .split i y x) ∧ (∀ i, ¬MovingSide .early i y x) ∧ ¬Remote y x :=
  ⟨floor_no_side h .split,floor_no_side h .early,floor_no_remote h⟩

#print axioms floor_bands
#print axioms low_head
#print axioms floor_no_exposed
#print axioms floor_no_remote
#print axioms floor_late
#print axioms floor_tests_empty
end LogicUnity.Lanes.AstraA8.Transform

