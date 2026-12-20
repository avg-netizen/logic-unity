import LogicUnity.CrossRepo.JointPinsGapCofinality

/-!
# Removing a coordinate in the measured iterate

After one input is fixed, the remaining coordinates still present the
same iterate. Countable completeness allows an arbitrary family of
values in the remaining coordinates to be assembled into one point.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

theorem uncons {T : Set (ℕ → Ω)} (h : AE M T) :
    {a : Ω | AE M {w | push a w ∈ T}} ∈ M.U := by
  obtain ⟨n,h⟩ := h
  have q : {a : Ω | prodMem M n {xs | ∀ w : ℕ → Ω, (∀ i : Fin (n+1),
      w i = (Fin.cons (α:=fun _ => Ω) a xs) i) → w ∈ T}} ∈ M.U := raise (Nat.le_succ n) h
  refine Filter.mem_of_superset q fun a ha => ⟨n,prodMem_mono M ?_ ha⟩
  intro xs good w e
  apply good (push a w)
  intro i
  refine Fin.cases rfl (fun i => ?_) i
  simpa only [Fin.cons_succ,Fin.val_succ,push] using e i

noncomputable def slice (p : I) (a : Ω) : I :=
  ofFn M (rep p).arity a (fun w => val p (push a w))

theorem val_slice (p : I) (a : Ω) :
    AE M {w | val (slice p a) w = val p (push a w)} := by
  apply val_ofFn a
  intro w t e
  refine val_congr p ?_
  rintro (_|i) h
  · rfl
  exact e i (Nat.lt_of_succ_lt h)

theorem slice_lt {p q : I} (h : p < q) : {a | slice p a < slice q a} ∈ M.U := by
  refine Filter.mem_of_superset (uncons ((lt_iff_ae p q).mp h)) fun a ha => ?_
  change slice p a < slice q a
  change AE M _ at ha
  apply (lt_iff_ae _ _).mpr
  refine ((ha.inter (val_slice p a)).inter (val_slice q a)).mono ?_
  rintro w ⟨⟨l,e⟩,f⟩
  change val p (push a w) < val q (push a w) at l
  exact lt_of_eq_of_lt e (lt_of_lt_of_eq l (Eq.symm f))

theorem slice_lt_iff {p q : I} : p < q ↔ {a | slice p a < slice q a} ∈ M.U := by
  refine ⟨slice_lt,fun h => ?_⟩
  rcases lt_trichotomy p q with l|rfl|l
  · exact l
  · obtain ⟨a,h⟩ := M.U.nonempty_of_mem h
    exact (lt_irrefl (slice p a) h).elim
  obtain ⟨a,u,v⟩ := M.U.nonempty_of_mem (M.U.inter_mem h (slice_lt l))
  change slice p a < slice q a at u
  exact (u.asymm v).elim

theorem slice_eq_iff {p q : I} : p = q ↔ {a | slice p a = slice q a} ∈ M.U := by
  constructor
  · rintro rfl
    exact Filter.mem_of_superset Filter.univ_mem fun _ _ => rfl
  intro h
  rcases lt_trichotomy p q with l|e|l
  · obtain ⟨a,u,v⟩ := M.U.nonempty_of_mem (M.U.inter_mem h (slice_lt l))
    exact (ne_of_lt v u).elim
  · exact e
  obtain ⟨a,u,v⟩ := M.U.nonempty_of_mem (M.U.inter_mem h (slice_lt l))
  exact (ne_of_gt v u).elim

theorem slice_up (p : I) : {a | slice (j p) a = p} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (val_shift succ_strict p)) fun a ha => ?_
  apply (eq_iff_ae _ _).mpr
  exact (ha.inter (val_slice (j p) a)).mono fun _ h => Eq.trans h.2 h.1

theorem slice_k (p : I) : {a | slice (k p) a = j (slice p a)} ∈ M.U := by
  refine Filter.mem_of_superset (uncons (val_kShift p)) fun a ha => ?_
  apply (eq_iff_ae _ _).mpr
  have t := ae_comp succ_strict (val_slice p a)
  refine (((ha.inter (val_slice (k p) a)).inter t).inter (val_shift succ_strict (slice p a))).mono ?_
  rintro w ⟨⟨⟨v,u⟩,e⟩,f⟩
  have c : push a w ∘ skipSecond = push a (fun i => w (i+1)) := by
    funext i
    cases i <;> rfl
  exact (Eq.trans u v).trans ((congrArg (val p) c).trans (Eq.trans f e).symm)

theorem assemble (X : Ω → I) : ∃ p : I, {a | slice p a = X a} ∈ M.U := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨n,h⟩ := prodMem_nat_const M (n:=1) (fun v => (rep (X (v 0))).arity)
  have b : {a | (rep (X a)).arity = n} ∈ M.U := h
  let Y (w : ℕ → Ω) := if (rep (X (w 0))).arity = n then
      val (X (w 0)) (fun i => w (i+1)) else d
  let p := ofFn M (n+1) d Y
  have e : AE M {w | val p w = Y w} := by
    apply val_ofFn d
    intro w t g
    unfold Y
    rw [g 0 (Nat.succ_pos _)]
    split
    · rename_i l
      exact val_congr _ fun i hi => g (i+1) (Nat.succ_lt_succ (hi.trans_eq l))
    · rfl
  refine ⟨p,Filter.mem_of_superset (M.U.inter_mem b (uncons e)) ?_⟩
  rintro a ⟨ha,E⟩
  apply (eq_iff_ae _ _).mpr
  refine ((val_slice p a).inter E).mono fun w v => ?_
  have q : Y (push a w) = val (X a) w := if_pos ha
  exact (Eq.trans v.1 v.2).trans q

theorem up_lt {p z : I} : j z < p ↔ {a | z < slice p a} ∈ M.U := by
  rw [slice_lt_iff]
  constructor <;> intro h <;>
    refine Filter.mem_of_superset (M.U.inter_mem h (slice_up z)) fun a w => ?_ <;>
    simp only [Set.mem_setOf_eq] at w ⊢
  · exact lt_of_eq_of_lt (Eq.symm w.2) w.1
  exact lt_of_eq_of_lt w.2 w.1

theorem lt_up {p z : I} : p < j z ↔ {a | slice p a < z} ∈ M.U := by
  rw [slice_lt_iff]
  constructor <;> intro h <;>
    refine Filter.mem_of_superset (M.U.inter_mem h (slice_up z)) fun a w => ?_ <;>
    simp only [Set.mem_setOf_eq] at w ⊢
  · exact lt_of_lt_of_eq w.1 w.2
  exact lt_of_lt_of_eq w.1 (Eq.symm w.2)

theorem k_lt {p z : I} : k z < p ↔ {a | j (slice z a) < slice p a} ∈ M.U := by
  rw [slice_lt_iff]
  constructor <;> intro h <;>
    refine Filter.mem_of_superset (M.U.inter_mem h (slice_k z)) fun a w => ?_ <;>
    simp only [Set.mem_setOf_eq] at w ⊢
  · exact lt_of_eq_of_lt (Eq.symm w.2) w.1
  exact lt_of_eq_of_lt w.2 w.1

theorem unary_lt {f g : Ω → Ω} :
    unaryAt M 0 f < unaryAt M 0 g ↔ {a | f a < g a} ∈ M.U := by
  exact cls_lt (M:=M) (N:=1) (g:=fun w => f (w (Fin.last 0)))
    (h:=fun w => g (w (Fin.last 0)))

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_eq_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_lt_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_k
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.assemble
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.up_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.k_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.unary_lt
