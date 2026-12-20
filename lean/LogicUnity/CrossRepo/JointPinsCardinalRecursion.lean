import LogicUnity.CrossRepo.JointPinsCardinalGaps

/-!
# Adding one coordinate to a family of unary tests

A family is realized in the next gap precisely when almost every
index covers each of its tests by families realized in the current
gap. This yields a strict increase whenever the current obstruction
has cofinality equal to the base size.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
variable {A : Set (Set Ω)} {n : ℕ}

theorem slice_lift {T : Set Ω} {p : I} :
    MemLift M T p ↔ {a | MemLift M T (slice p a)} ∈ M.U := by
  have v : Supp (rep p).arity {w | val p w ∈ T} := by
    intro t w l h
    change val p w ∈ T
    rw [←val_congr p l]
    exact h
  rw [lift_ae]
  constructor
  · intro h
    refine Filter.mem_of_superset (uncons h) fun a l => ?_
    change MemLift M T (slice p a)
    apply lift_ae.mpr
    change AE M _ at l
    refine (l.inter (val_slice p a)).mono fun t q => ?_
    change val (slice p a) t ∈ T
    rw [show val (slice p a) t = _ from q.2]
    exact q.1
  intro h
  apply ae_of_not v
  intro r
  obtain ⟨a,m,l⟩ := M.U.nonempty_of_mem (M.U.inter_mem h (uncons r))
  change AE M _ at l
  change MemLift M T (slice p a) at m
  obtain ⟨w,⟨d,e⟩,u⟩ := (((lift_ae.mp m).inter (val_slice p a)).inter l).nonempty
  exact u (show val p (push a w) ∈ T from (congrArg (· ∈ T) e).mp d)

theorem gap_nonempty (M : NormalMeasure Ω) (n : ℕ) : Hits M n ∅ := by
  apply Hits.mono (Nat.zero_le n)
  exact hits_zero.mpr (selector_small (by simp) (by simp))

theorem hits_succ : Hits M (n+1) A ↔
    ∃ B : Ω → Set (Set Ω), (∀ a, B a ⊆ A ∧ Hits M n (B a)) ∧
      ∀ T ∈ A, {a | T ∈ B a} ∈ M.U := by
  classical
  have e (i : ℕ) : up M (s i) = s (i+1) := shift_seed _ _ succ_strict _
  constructor
  · rintro ⟨y,l,u,t⟩
    rw [←e,up_lt] at l
    rw [←e,lt_up] at u
    let B (a : Ω) := {T ∈ A | s n < slice y a ∧ slice y a < s (n+1) ∧
      MemLift M T (slice y a)}
    refine ⟨B,fun a => ⟨fun _ m => m.1,?_⟩,?_⟩
    · by_cases r : (B a).Nonempty
      · obtain ⟨T,_,v,w,_⟩ := r
        exact ⟨_,v,w,fun _ m => m.2.2.2⟩
      rw [Set.not_nonempty_iff_eq_empty.mp r]
      exact gap_nonempty _ _
    intro T m
    exact Filter.mem_of_superset (M.U.inter_mem l (M.U.inter_mem u (slice_lift.mp (t T m))))
      fun _ w => ⟨m,w⟩
  rintro ⟨B,h,w⟩
  choose Y v b q using fun a => (h a).2
  obtain ⟨y,d⟩ := assemble Y
  refine ⟨y,?_,?_,?_⟩
  · rw [←e,up_lt]
    exact Filter.mem_of_superset d fun a t => lt_of_lt_of_eq (v a) (Eq.symm t)
  · rw [←e,lt_up]
    exact Filter.mem_of_superset d fun a t => lt_of_eq_of_lt t (b a)
  intro T m
  apply slice_lift.mpr
  refine Filter.mem_of_superset (M.U.inter_mem d (w T m)) fun a t => ?_
  change MemLift M T (slice y a)
  rw [show slice y a = Y a from t.1]
  exact q _ _ t.2

theorem union_cardinal {Y : Type u} {F : Set Y} (h : (#F).ord.cof = #Ω) :
    ∃ A : Ω → Set Y, (∀ a, A a ⊆ F ∧ #(A a) < #F) ∧
      (∀ x ∈ F, {a | x ∈ A a} ∈ M.U) := by
  classical
  let X := (#F).ord.ToType
  obtain ⟨S,q,b⟩ := Ordinal.exists_ord_cof_eq X
  have t : Ordinal.type (α:=Ω) (· < ·) = Ordinal.type (α:=S) (· < ·) := by
    rw [←base_order_type (M:=M),b]
    exact congrArg Cardinal.ord (h.symm.trans (Ordinal.cof_toType _).symm)
  obtain ⟨g⟩ := Ordinal.type_eq.mp t
  let f : Ω ≃o S := OrderIso.ofRelIsoLT g
  have u : #X = #F := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp u
  let A (a : Ω) := (fun z : X => (e z).val) '' Set.Iio (f a).val
  refine ⟨A,fun a => ⟨?_,?_⟩,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact (e z).property
  · have j' : (#X).ord = Ordinal.type (α:=X) (· < ·) :=
      (congrArg Cardinal.ord u).trans (Ordinal.type_toType _).symm
    exact mk_image_le.trans_lt ((mk_Iio_lt (f a).val j').trans_eq u)
  intro x hx
  obtain ⟨z,p⟩ := e.surjective (⟨x,hx⟩ : F)
  obtain ⟨y,m,l⟩ := q z
  obtain ⟨i,r⟩ := f.surjective ⟨y,m⟩
  refine Filter.mem_of_superset (M.tail i) fun a ha => ⟨z,?_,congrArg Subtype.val p⟩
  have v : (⟨y,m⟩ : S) < f a := lt_of_eq_of_lt r.symm (f.strictMono ha)
  exact l.trans_lt v

theorem strict_gap_of_cof (M : NormalMeasure Ω) (n : ℕ)
    (h : (gapSize M n).ord.cof = #Ω) : gapSize M n < gapSize M (n+1) := by
  refine lt_of_le_of_ne (gap_mono M (Nat.le_succ n)) fun e => ?_
  obtain ⟨A,d,u,t⟩ := (gap_least M (n+1)).1
  have m := d.trans e.symm
  obtain ⟨B,w,v⟩ := union_cardinal (M:=M) (F:=A) (by rw [m,h])
  exact t (hits_succ.mpr ⟨B,fun a =>
    ⟨(w a).1,hits_small M ((w a).2.trans_eq m) (fun T l => u _ ((w a).1 l))⟩,v⟩)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.hits_succ
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.union_cardinal
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.strict_gap_of_cof
