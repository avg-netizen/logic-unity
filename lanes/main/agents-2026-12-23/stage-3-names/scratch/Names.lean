import LogicUnity.CrossRepo.DotMeasureGuardedComparison
import LogicUnity.CrossRepo.MeasureDependentMitchell
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCompare
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnMeas
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnShort
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevAmple
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevMeasure
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevSame
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartCompare
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartExamples
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartIterate
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartOrder
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartStructure
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigClosure
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigLadder
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigNext
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigShort
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoAttach
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoExamples
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoIterate
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLevel
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoLong
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoSum
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcIter
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcMove
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcPat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCanon
import LogicUnity.CrossRepo.RoadCrossRootMainMeasCount
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovNat
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovOrd
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovProg
import LogicUnity.CrossRepo.RoadCrossRootMainMeasNames
import LogicUnity.CrossRepo.RoadCrossRootMainMeasRank
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumComp
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumFin
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumName
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumOrder
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumRec
import LogicUnity.CrossRepo.RoadCrossRootMainMeasTwoAbs
import LogicUnity.CrossRepo.RoadCrossRootMainMeasTwoUlt

/-! Written by `names.py`: type and axioms of every name in brackets in `lanes/main/stage-3/EXPOSITION.md`, in the order of the page. -/

/-! ## Copied from `audit-22/scratch/LevClub.lean`: `lev_low` -/
namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel
open MainCoit (Stage clubs ClubIn)
open SubtleOmega (NormalMeasure)
set_option autoImplicit false
universe u
variable {V V' X : Set ZFSet.{u}} {θ : Cardinal.{u}}

theorem def_congr (h : ∀ y ∈ X, y ∈ V ↔ y ∈ V') : Def V X = Def V' X := by
  have e : (fun x : X => x.1 ∈ V) = fun x : X => x.1 ∈ V' := funext fun x => propext (h _ x.2)
  unfold Def In'; rw [e]

/-- The levels depend only on the elements of the levels that are in the predicate. -/
theorem lev_congr (a : Ordinal.{u}) (h : ∀ b < a, ∀ y ∈ Lev V b, y ∈ V ↔ y ∈ V') : Lev V a = Lev V' a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    ext y
    rw [mem_lev, mem_lev]
    refine exists_congr fun b => and_congr_right fun hb => ?_
    rw [← ih b hb fun c hc => h c (hc.trans hb), def_congr (h b hb)]

/-- A set of the club class has rank at least θ. -/
theorem cls_rank {y : ZFSet.{u}} (h : y ∈ cls (clubs θ)) : θ.ord ≤ y.rank := by
  obtain ⟨⟨C, ⟨-, hC⟩, sub⟩, -⟩ := h
  by_contra l
  obtain ⟨c, hc, le⟩ := hC.isCofinal ⟨y.rank, not_le.mp l⟩
  have m : c.1.toZFSet ∈ y := sub hc
  have := ZFSet.rank_lt_of_mem m
  rw [Ordinal.rank_toZFSet] at this
  exact absurd this (not_lt.mpr le)

/-- **Up to θ + 1 the levels over the club filter are the levels of L.** -/
theorem lev_low {a : Ordinal.{u}} (h : a ≤ Order.succ θ.ord) : Lev (cls (clubs θ)) a = Lev ∅ a := by
  refine lev_congr a fun b hb y hy => iff_of_false (fun m => ?_) (notMem_empty y)
  exact absurd ((rank_lt hy).trans_le (Order.lt_succ_iff.mp (hb.trans_le h))) (not_lt.mpr (cls_rank m))

end LogicUnity.CrossRepo.MainCoitPart

/-! ## Copied from `audit-19/scratch/VacPart.lean`: `common_occurs` -/
namespace LogicUnity.CrossRepo.MainCoitPart.Audit19
open Cardinal Ordinal Set FirstOrder Language
open MainCoit (Stage)
set_option autoImplicit false
universe u v
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω)

def ltR : M.lang.Relations 2 := ⟨{s : Fin 2 → Ω | s 0 < s 1}, M.lt (M.coord 0) (M.coord 1)⟩

/-- &0 is a limit or the least element. -/
def limF : M.lang.BoundedFormula Empty 1 :=
  ∀' (((ltR M).boundedFormula₂ (&1) (&0)) ⟹
    ∃' (((ltR M).boundedFormula₂ (&1) (&2)) ⊓ ((ltR M).boundedFormula₂ (&2) (&0))))
/-- &1 is the predecessor of &0. -/
def adjF : M.lang.BoundedFormula Empty 2 :=
  ((ltR M).boundedFormula₂ (&1) (&0)) ⊓
    ∼(∃' (((ltR M).boundedFormula₂ (&1) (&2)) ⊓ ((ltR M).boundedFormula₂ (&2) (&0))))

def IsLim {X : Type*} [LT X] (x : X) : Prop := ∀ y, y < x → ∃ z, y < z ∧ z < x

theorem ltR_real (x y : Ω) : Structure.RelMap (ltR M) ![x, y] ↔ x < y := Iff.rfl

theorem ltR_iter {I : Type v} [LinearOrder I] (p q : M.Iter I) :
    Structure.RelMap (ltR M) ![p, q] ↔ p < q := by
  conv_rhs => rw [← M.el_nm p, ← M.el_nm q, M.el_lt]
  rfl

theorem limF_real (v : Fin 1 → Ω) : (limF M).Realize default v ↔ IsLim (v 0) := by
  simp [limF, IsLim, BoundedFormula.realize_rel₂, ltR_real, Fin.snoc]

theorem adjF_real (v : Fin 2 → Ω) : (adjF M).Realize default v ↔ v 1 < v 0 ∧ ¬ ∃ z, v 1 < z ∧ z < v 0 := by
  simp [adjF, BoundedFormula.realize_rel₂, ltR_real, Fin.snoc]

theorem limF_iter {I : Type v} [LinearOrder I] (w : Fin 1 → M.Iter I) :
    (limF M).Realize default w ↔ IsLim (w 0) := by
  simp [limF, IsLim, BoundedFormula.realize_rel₂, ltR_iter, Fin.snoc]

/-- **With definable choice almost all points are limits.** -/
theorem limits_large (ch : M.Choice) : {x : Ω | IsLim x} ∈ M.D := by
  have := M.neBot
  have hR : {t : Fin (0+1) → Ω | IsLim (t 0)} ∈ M.rel (0+1) := by
    have := Measured.formula_mem ch (limF M)
    simpa only [limF_real] using this
  have hA : {t : Fin (1+1) → Ω | t 1 < t 0 ∧ ¬ ∃ z, t 1 < z ∧ z < t 0} ∈ M.rel (1+1) := by
    have := Measured.formula_mem ch (adjF M)
    simpa only [adjF_real] using this
  have e (s : Fin 0 → Ω) (x : Ω) : sn s x 0 = x := by simp [sn, Fin.snoc]
  have d := M.decide hR Fin.elim0
  simp only [mem_setOf_eq, e] at d
  refine d.resolve_right fun no => ?_
  obtain ⟨f, hf, c⟩ := ch hA
  have a0 (s : Fin 1 → Ω) (y : Ω) : sn s y 0 = s 0 := by simp [sn, Fin.snoc]
  have a1 (s : Fin 1 → Ω) (y : Ω) : sn s y 1 = y := by simp [sn, Fin.snoc]
  have adj (x : Ω) (n : ¬ IsLim x) : f (sn Fin.elim0 x) < x ∧ ¬ ∃ z, f (sn Fin.elim0 x) < z ∧ z < x := by
    unfold IsLim at n
    push Not at n
    obtain ⟨y, l, h⟩ := n
    have := c (sn Fin.elim0 x) y (by
      simp only [mem_setOf_eq, a0, a1, e]
      exact ⟨l, fun ⟨z, p, q⟩ => absurd q (not_lt.mpr (h z p))⟩)
    simpa only [mem_setOf_eq, a0, a1, e] using this
  obtain ⟨h, -, p⟩ := M.press (n := 0) hf
  have q := p Fin.elim0 (Filter.mem_of_superset no fun x hx => (adj x hx).1)
  obtain ⟨x, hx, ex⟩ := Filter.nonempty_of_mem (Filter.inter_mem no q)
  obtain ⟨y, ⟨hy, ey⟩, l⟩ := Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem no q) (M.tail x))
  have ex : f (sn Fin.elim0 x) = h Fin.elim0 := ex
  have ey : f (sn Fin.elim0 y) = h Fin.elim0 := ey
  exact (adj y hy).2 ⟨x, by rw [ey, ← ex]; exact (adj x hx).1, l⟩

/-- **No structure on the natural numbers has definable choice.** So `linear` has none. -/
theorem no_choice_on_nat (M : Measured ℕ) : ¬ M.Choice := fun ch => by
  have := M.neBot
  obtain ⟨x, h, l⟩ := Filter.nonempty_of_mem (Filter.inter_mem (limits_large M ch) (M.tail 0))
  have l : 0 < x := l
  obtain ⟨z, p, q⟩ := h (x-1) (by omega)
  omega

/-- **Completeness inside the structure** follows from normality, if there is definable choice: fewer than β sets of the
measure, given by one relation, have a large intersection. -/
theorem complete (ch : M.Choice) {R : Set (Fin 2 → Ω)} (hR : R ∈ M.rel 2) (β : Ω)
    (all : ∀ α < β, {x | ![α, x] ∈ R} ∈ M.D) : {x | ∀ α < β, ![α, x] ∈ R} ∈ M.D := by
  have := M.neBot
  -- places: β, x, α
  have hB : {t : Fin (2+1) → Ω | t 2 < t 0 ∧ ![t 2, t 1] ∉ R} ∈ M.rel (2+1) := by
    have := M.inter (M.lt (M.coord (n := 3) 2) (M.coord 0)) (M.compl (M.pull (n := 3) (g := ![fun t => t 2, fun t => t 1]) hR
      (by intro k; fin_cases k; exacts [M.coord 2, M.coord 1])))
    convert this using 1
    ext t
    have e : (fun k => (![fun t : Fin 3 → Ω => t 2, fun t => t 1] : Fin 2 → (Fin 3 → Ω) → Ω) k t) = ![t 2, t 1] := by
      funext k; fin_cases k <;> rfl
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, e]
  obtain ⟨f, hf, c⟩ := ch hB
  have b0 (s : Fin 2 → Ω) (y : Ω) : sn s y 0 = s 0 := by simp [sn, Fin.snoc]
  have b1 (s : Fin 2 → Ω) (y : Ω) : sn s y 1 = s 1 := by simp [sn, Fin.snoc]
  have b2 (s : Fin 2 → Ω) (y : Ω) : sn s y 2 = y := by simp [sn, Fin.snoc]
  have hQ : {s : Fin (1+1) → Ω | f s < s 0 ∧ ![f s, s 1] ∉ R} ∈ M.rel (1+1) := by
    have := M.inter (M.lt hf (M.coord (n := 2) 0)) (M.compl (M.pull (n := 2) (g := ![f, fun t => t 1]) hR
      (by intro k; fin_cases k; exacts [hf, M.coord 1])))
    convert this using 1
    ext t
    have e : (fun k => (![f, fun t => t 1] : Fin 2 → (Fin 2 → Ω) → Ω) k t) = ![f t, t 1] := by
      funext k; fin_cases k <;> rfl
    simp only [mem_setOf_eq, mem_inter_iff, mem_compl_iff, e]
  let s : Fin 1 → Ω := fun _ => β
  have a0 (x : Ω) : sn s x 0 = β := by simp [sn, Fin.snoc, s]
  have a1 (x : Ω) : sn s x 1 = x := by simp [sn, Fin.snoc]
  have d := M.decide hQ s
  simp only [mem_setOf_eq, a0, a1] at d
  rcases d with no | ok
  · obtain ⟨h, -, p⟩ := M.press (n := 1) hf
    have q := p s (Filter.mem_of_superset (Filter.inter_mem no (M.tail β)) fun x hx => lt_trans hx.1.1 hx.2)
    obtain ⟨x, hx, ex⟩ := Filter.nonempty_of_mem (Filter.inter_mem no q)
    have ex : f (sn s x) = h s := ex
    obtain ⟨y, ⟨hy, ey⟩, m⟩ := Filter.nonempty_of_mem (Filter.inter_mem (Filter.inter_mem no q) (all (h s) (ex ▸ hx.1)))
    have ey : f (sn s y) = h s := ey
    exact absurd m (ey ▸ hy.2)
  · refine Filter.mem_of_superset ok fun x hx α l => ?_
    by_contra m
    have := c (sn s x) α (by simp only [mem_setOf_eq, b0, b1, b2, a0, a1]; exact ⟨l, m⟩)
    simp only [mem_setOf_eq, b0, b1, b2, a0, a1] at this
    exact hx this

/-- The name of the set of limits. -/
def Lim (Ω : Type u) [LinearOrder Ω] : Set (Fin (0+1) → Ω) := {t | IsLim (t 0)}

theorem shadow_lim (ch : M.Choice) {I : Type u} [LinearOrder I] [WellFoundedLT (M.Iter I)] (a : Fin 0 → I) :
    M.shadow (Lim Ω) a = {o : Ordinal.{u} | o < M.height I ∧ ∀ b < o, ∃ c, b < c ∧ c < o} := by
  have key (p : M.Iter I) : p ∈ M.Sect (Lim Ω) a ↔ IsLim p := by
    refine Iff.trans ?_ (limF_iter M fun _ => p)
    rw [Measured.los ch]
    simp only [limF_real]
    refine iff_of_eq (congrArg M.ae ?_)
    ext s
    simp [Lim, sn, Fin.snoc]
  have lt (p : M.Iter I) : M.pos p < M.height I := typein_lt_type (α := M.Iter I) (· < ·) p
  ext o
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨lt p, fun b hb => ?_⟩
    obtain ⟨q, rfl⟩ := M.pos_onto (hb.trans (lt p))
    obtain ⟨z, h1, h2⟩ := (key p).mp hp q (M.pos_lt.mp hb)
    exact ⟨_, M.pos_lt.mpr h1, M.pos_lt.mpr h2⟩
  · rintro ⟨h, l⟩
    obtain ⟨p, rfl⟩ := M.pos_onto h
    refine ⟨p, (key p).mpr fun q hq => ?_, rfl⟩
    obtain ⟨c, h1, h2⟩ := l _ (M.pos_lt.mpr hq)
    obtain ⟨z, rfl⟩ := M.pos_onto (h2.trans h)
    exact ⟨z, M.pos_lt.mp h1, M.pos_lt.mp h2⟩

theorem lim_large (ch : M.Choice) {I : Type u} [LinearOrder I] (a : Fin 0 → I) : M.Large (Lim Ω) a := by
  refine ae_of_forall _ fun s => ?_
  refine Filter.mem_of_superset (limits_large M ch) fun x hx => ?_
  simpa [Lim, sn, Fin.snoc] using hx

/-- **`compare` is not vacuous for different structures**: at θ and θ' the set of limits is common, and large in both. -/
theorem common_occurs {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ')
    {κ : Cardinal.{u+1}} (hκ : ℵ₀ < κ) (f : (order r h).size < κ) (g : (order r' h').size < κ)
    (a b : Fin 0 → Stage κ) :
    (order r h).shadow (Lim _) a = (order r' h').shadow (Lim _) b ∧
      (order r h).Large (Lim _) a ∧ (order r' h').Large (Lim _) b := by
  refine ⟨?_, lim_large _ (order_choice r h) a, lim_large _ (order_choice r' h') b⟩
  rw [shadow_lim _ (order_choice r h), shadow_lim _ (order_choice r' h'),
    Measured.height_eq _ hκ f, Measured.height_eq _ hκ g]

end LogicUnity.CrossRepo.MainCoitPart.Audit19

/-! ## The names of the page -/
#check @LogicUnity.CrossRepo.MainCoitPart.no_total_measure
#print axioms LogicUnity.CrossRepo.MainCoitPart.no_total_measure
#check @LogicUnity.CrossRepo.MeasureDependentMitchell.exists_mitchellLT_iff_concentrates_on_measurables
#print axioms LogicUnity.CrossRepo.MeasureDependentMitchell.exists_mitchellLT_iff_concentrates_on_measurables
#check @LogicUnity.CrossRepo.MainMeas.same_iff
#print axioms LogicUnity.CrossRepo.MainMeas.same_iff
#check @LogicUnity.CrossRepo.MainMeas.below_iff
#print axioms LogicUnity.CrossRepo.MainMeas.below_iff
#check @LogicUnity.CrossRepo.MainMeas.rank_lt_iff
#print axioms LogicUnity.CrossRepo.MainMeas.rank_lt_iff
#check @LogicUnity.CrossRepo.MainMeas.mitchell_iff_mem
#print axioms LogicUnity.CrossRepo.MainMeas.mitchell_iff_mem
#check @LogicUnity.CrossRepo.MainMeas.card_pred_le
#print axioms LogicUnity.CrossRepo.MainMeas.card_pred_le
#check @LogicUnity.CrossRepo.MainMeas.rank_lt
#print axioms LogicUnity.CrossRepo.MainMeas.rank_lt
#check @LogicUnity.CrossRepo.MainMeas.smaller_domain
#print axioms LogicUnity.CrossRepo.MainMeas.smaller_domain
#check @LogicUnity.CrossRepo.MainMeas.greatest_iff
#print axioms LogicUnity.CrossRepo.MainMeas.greatest_iff
#check @LogicUnity.CrossRepo.MainMeas.common_name_card
#print axioms LogicUnity.CrossRepo.MainMeas.common_name_card
#check @LogicUnity.CrossRepo.MainMeas.absolute_of_few
#print axioms LogicUnity.CrossRepo.MainMeas.absolute_of_few
#check @LogicUnity.CrossRepo.MainMeas.no_absolute_of_rank
#print axioms LogicUnity.CrossRepo.MainMeas.no_absolute_of_rank
#check @LogicUnity.CrossRepo.MainCoitPart.Measured
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured
#check @LogicUnity.CrossRepo.MainCoitPart.orderDecided
#print axioms LogicUnity.CrossRepo.MainCoitPart.orderDecided
#check @LogicUnity.CrossRepo.MainCoitPart.order
#print axioms LogicUnity.CrossRepo.MainCoitPart.order
#check @LogicUnity.CrossRepo.MainMeasCalc.iterIso
#print axioms LogicUnity.CrossRepo.MainMeasCalc.iterIso
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.los
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.los
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.wellFounded
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.wellFounded
#check @LogicUnity.CrossRepo.MainCoitPart.linear_not_wellFounded
#print axioms LogicUnity.CrossRepo.MainCoitPart.linear_not_wellFounded
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.crit_club
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.crit_club
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.large_iff_club
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.large_iff_club
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.compare
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.compare
#check @LogicUnity.CrossRepo.MainCoit.compare
#print axioms LogicUnity.CrossRepo.MainCoit.compare
#check @LogicUnity.CrossRepo.MainCoitPart.order_compare
#print axioms LogicUnity.CrossRepo.MainCoitPart.order_compare
#check @LogicUnity.CrossRepo.MainCoitPart.order_compare_stage
#print axioms LogicUnity.CrossRepo.MainCoitPart.order_compare_stage
#check @LogicUnity.CrossRepo.MainCoitPart.Audit19.common_occurs
#print axioms LogicUnity.CrossRepo.MainCoitPart.Audit19.common_occurs
#check @LogicUnity.CrossRepo.MainCoit.size_needed
#print axioms LogicUnity.CrossRepo.MainCoit.size_needed
#check @LogicUnity.CrossRepo.DotMeasureGuardedComparison.stageAgreed_of_limit
#print axioms LogicUnity.CrossRepo.DotMeasureGuardedComparison.stageAgreed_of_limit
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.imageD_neBot_iff
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.imageD_neBot_iff
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.rich_of_choice
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.rich_of_choice
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.rich_of_noMax
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.rich_of_noMax
#check @LogicUnity.CrossRepo.MainCoitPart.bare_not_rich
#print axioms LogicUnity.CrossRepo.MainCoitPart.bare_not_rich
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.iterate
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.iterate
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.sumIso
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.sumIso
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.sumIso_formula
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.sumIso_formula
#check @LogicUnity.CrossRepo.MainCoitPart.Measured.iterable_iterate
#print axioms LogicUnity.CrossRepo.MainCoitPart.Measured.iterable_iterate
#check @LogicUnity.CrossRepo.MainCoitPart.iterate_not_common
#print axioms LogicUnity.CrossRepo.MainCoitPart.iterate_not_common
#check @LogicUnity.CrossRepo.MainCoitPart.hier
#print axioms LogicUnity.CrossRepo.MainCoitPart.hier
#check @LogicUnity.CrossRepo.MainCoitPart.Long
#print axioms LogicUnity.CrossRepo.MainCoitPart.Long
#check @LogicUnity.CrossRepo.MainCoitPart.Short
#print axioms LogicUnity.CrossRepo.MainCoitPart.Short
#check @LogicUnity.CrossRepo.MainCoitPart.Long.short
#print axioms LogicUnity.CrossRepo.MainCoitPart.Long.short
#check @LogicUnity.CrossRepo.MainCoitPart.Short.los
#print axioms LogicUnity.CrossRepo.MainCoitPart.Short.los
#check @LogicUnity.CrossRepo.MainCoitPart.Short.iter_obeys
#print axioms LogicUnity.CrossRepo.MainCoitPart.Short.iter_obeys
#check @LogicUnity.CrossRepo.MainCoitPart.Short.iter_level
#print axioms LogicUnity.CrossRepo.MainCoitPart.Short.iter_level
#check @LogicUnity.CrossRepo.MainCoitPart.Short.initial_part
#print axioms LogicUnity.CrossRepo.MainCoitPart.Short.initial_part
#check @LogicUnity.CrossRepo.MainCoitPart.Long.initial_part
#print axioms LogicUnity.CrossRepo.MainCoitPart.Long.initial_part
#check @LogicUnity.CrossRepo.MainCoitPart.order_initial
#print axioms LogicUnity.CrossRepo.MainCoitPart.order_initial
#check @LogicUnity.CrossRepo.MainCoitPart.ladder_initial
#print axioms LogicUnity.CrossRepo.MainCoitPart.ladder_initial
#check @LogicUnity.CrossRepo.MainCoitPart.ladder_not_long
#print axioms LogicUnity.CrossRepo.MainCoitPart.ladder_not_long
#check @LogicUnity.CrossRepo.MainCoitPart.ofRule_obeys
#print axioms LogicUnity.CrossRepo.MainCoitPart.ofRule_obeys
#check @LogicUnity.CrossRepo.MainCoitPart.measure_initial
#print axioms LogicUnity.CrossRepo.MainCoitPart.measure_initial
#check @LogicUnity.CrossRepo.MainCoitPart.Rel.Lev
#print axioms LogicUnity.CrossRepo.MainCoitPart.Rel.Lev
#check @LogicUnity.CrossRepo.MainCoitPart.Rel.Def
#print axioms LogicUnity.CrossRepo.MainCoitPart.Rel.Def
#check @LogicUnity.CrossRepo.MainCoitPart.pairRule
#print axioms LogicUnity.CrossRepo.MainCoitPart.pairRule
#check @LogicUnity.CrossRepo.MainCoitPart.next_level
#print axioms LogicUnity.CrossRepo.MainCoitPart.next_level
#check @LogicUnity.CrossRepo.MainCoitPart.ample_card
#print axioms LogicUnity.CrossRepo.MainCoitPart.ample_card
#check @LogicUnity.CrossRepo.MainCoitPart.exists_ample
#print axioms LogicUnity.CrossRepo.MainCoitPart.exists_ample
#check @LogicUnity.CrossRepo.MainCoitPart.same_sets
#print axioms LogicUnity.CrossRepo.MainCoitPart.same_sets
#check @LogicUnity.CrossRepo.MainCoitPart.Short.iterate_sets
#print axioms LogicUnity.CrossRepo.MainCoitPart.Short.iterate_sets
#check @LogicUnity.CrossRepo.MainCoitPart.measure_sets
#print axioms LogicUnity.CrossRepo.MainCoitPart.measure_sets
#check @LogicUnity.CrossRepo.MainCoitPart.lev_low
#print axioms LogicUnity.CrossRepo.MainCoitPart.lev_low
#check @LogicUnity.CrossRepo.MainCoitPart.Ample.limC
#print axioms LogicUnity.CrossRepo.MainCoitPart.Ample.limC
#check @LogicUnity.CrossRepo.MainCoitPart.IsMeasure
#print axioms LogicUnity.CrossRepo.MainCoitPart.IsMeasure
#check @LogicUnity.CrossRepo.MainCoitPart.numb_level
#print axioms LogicUnity.CrossRepo.MainCoitPart.numb_level
#check @LogicUnity.CrossRepo.MainCoitPart.inner_iff
#print axioms LogicUnity.CrossRepo.MainCoitPart.inner_iff
#check @LogicUnity.CrossRepo.MainCoitPart.innerShort_obeys
#print axioms LogicUnity.CrossRepo.MainCoitPart.innerShort_obeys
#check @LogicUnity.CrossRepo.MainCoitPart.inner_initial
#print axioms LogicUnity.CrossRepo.MainCoitPart.inner_initial
#check @LogicUnity.CrossRepo.MainCoitPart.ofNormal
#print axioms LogicUnity.CrossRepo.MainCoitPart.ofNormal
#check @LogicUnity.CrossRepo.MainCoitPart.ofNormal_wellFounded
#print axioms LogicUnity.CrossRepo.MainCoitPart.ofNormal_wellFounded
#check @LogicUnity.CrossRepo.MainMeasCalc.named_iff_free
#print axioms LogicUnity.CrossRepo.MainMeasCalc.named_iff_free
#check @LogicUnity.CrossRepo.MainMeasCalc.pt_eq_iff
#print axioms LogicUnity.CrossRepo.MainMeasCalc.pt_eq_iff
#check @LogicUnity.CrossRepo.MainMeasCalc.nlt_iff
#print axioms LogicUnity.CrossRepo.MainMeasCalc.nlt_iff
#check @LogicUnity.CrossRepo.MainMeasCalc.nlt_primrec
#print axioms LogicUnity.CrossRepo.MainMeasCalc.nlt_primrec
#check @LogicUnity.CrossRepo.MainMeasCalc.occurs_iff
#print axioms LogicUnity.CrossRepo.MainMeasCalc.occurs_iff
#check @LogicUnity.CrossRepo.MainMeasCalc.least_copy
#print axioms LogicUnity.CrossRepo.MainMeasCalc.least_copy
#check @LogicUnity.CrossRepo.MainMeasCalc.recover_iter
#print axioms LogicUnity.CrossRepo.MainMeasCalc.recover_iter
#check @LogicUnity.CrossRepo.MainMeasCalc.marks_do_not_recover
#print axioms LogicUnity.CrossRepo.MainMeasCalc.marks_do_not_recover
#check @LogicUnity.CrossRepo.MainMeasMov.tower_iff
#print axioms LogicUnity.CrossRepo.MainMeasMov.tower_iff
#check @LogicUnity.CrossRepo.MainMeasCalc.not_along_nat
#print axioms LogicUnity.CrossRepo.MainMeasCalc.not_along_nat
#check @LogicUnity.CrossRepo.MainMeasMov.threshold
#print axioms LogicUnity.CrossRepo.MainMeasMov.threshold
#check @LogicUnity.CrossRepo.MainMeasMov.one_mover
#print axioms LogicUnity.CrossRepo.MainMeasMov.one_mover
#check @LogicUnity.CrossRepo.MainMeasMov.minimal_finite
#print axioms LogicUnity.CrossRepo.MainMeasMov.minimal_finite
#check @LogicUnity.CrossRepo.MainMeasMov.minCopies_iff
#print axioms LogicUnity.CrossRepo.MainMeasMov.minCopies_iff
#check @LogicUnity.CrossRepo.MainMeasMov.minCopies_primrec
#print axioms LogicUnity.CrossRepo.MainMeasMov.minCopies_primrec
#check @LogicUnity.CrossRepo.MainMeasSum.sumDecided
#print axioms LogicUnity.CrossRepo.MainMeasSum.sumDecided
#check @LogicUnity.CrossRepo.MainMeasSum.mul_not_plain
#print axioms LogicUnity.CrossRepo.MainMeasSum.mul_not_plain
#check @LogicUnity.CrossRepo.MainMeasSum.all_named
#print axioms LogicUnity.CrossRepo.MainMeasSum.all_named
#check @LogicUnity.CrossRepo.MainMeasSum.cmp_iff
#print axioms LogicUnity.CrossRepo.MainMeasSum.cmp_iff
#check @LogicUnity.CrossRepo.MainMeasSum.cmp_primrec
#print axioms LogicUnity.CrossRepo.MainMeasSum.cmp_primrec
#check @LogicUnity.CrossRepo.MainMeasSum.recover_plus
#print axioms LogicUnity.CrossRepo.MainMeasSum.recover_plus
#check @LogicUnity.CrossRepo.MainMeasSum.closed_iff
#print axioms LogicUnity.CrossRepo.MainMeasSum.closed_iff
#check @LogicUnity.CrossRepo.MainMeasSum.raise_map
#print axioms LogicUnity.CrossRepo.MainMeasSum.raise_map
#check @LogicUnity.CrossRepo.MainMeasSum.bottom_map
#print axioms LogicUnity.CrossRepo.MainMeasSum.bottom_map
#check @LogicUnity.CrossRepo.MainMeasSum.later_map
#print axioms LogicUnity.CrossRepo.MainMeasSum.later_map
#check @LogicUnity.CrossRepo.MainMeasSum.finite_not_enough
#print axioms LogicUnity.CrossRepo.MainMeasSum.finite_not_enough
#check @LogicUnity.CrossRepo.MainMeasMov.occurs_iff_copy
#print axioms LogicUnity.CrossRepo.MainMeasMov.occurs_iff_copy
#check @LogicUnity.CrossRepo.MainMeasMov.occursPow_iff
#print axioms LogicUnity.CrossRepo.MainMeasMov.occursPow_iff
