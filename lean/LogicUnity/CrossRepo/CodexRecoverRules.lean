import LogicUnity.CrossRepo.CodexRecoverKernel
import LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas

/-!
# The exact two-point test, using only equalities between left powers

Loop equations can be folded into the list of words agreeing with a
distinguished word. At any cap it then suffices to test a single class
of equal left-power outputs below that cap and a single missing label.
The other labels have no conditions, and there is no lower bound.
-/

namespace LogicUnity.CrossRepo.CodexRecoverRules

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo CodexRecoverJoin
open CodexRecoverProjection CodexRecoverKernel DotRecoverFullOreActual
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas GeminiRecoverKappaShiftCoinc
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "Cmp'" => universeComp ho'
local notation "O'" => Set.Iio o'
local notation "γ" => gamma Alg

variable {E L U : Set Code} {a b : Code}

def Rule (z : Self ho) (E : Set Code) (a b : Code) : Prop :=
  ∀ x : O, (∀ e ∈ E, atPoint z e x = atPoint z a x) → atPoint z b x = atPoint z a x

def Two (z : Self ho) (z' : Self ho') : Prop :=
  ∀ (W : Set Code), W.Finite → ∀ P : Pattern (Fin 2),
    Observes Cmp z W P → Observes Cmp' z' W P

def augment (E L U : Set Code) (a : Code) : Set Code :=
  E ∪ Code.comp a '' L ∪ (fun u => Code.comp u a) '' U

theorem augment_iff (z : Self ho) : Rule z (augment E L U a) a b ↔ Forces z E L U a b := by
  have h (x : O) : (∀ e ∈ augment E L U a, atPoint z e x = atPoint z a x) ↔
      Agrees z E L U a x := by
    simp only [augment,Set.mem_union,or_imp,forall_and,Set.forall_mem_image,point_comp,CodexRecoverKernel.Agrees,and_assoc]
    apply and_congr_right
    intro _
    apply and_congr_left
    intro _
    exact forall_congr' fun _ => forall_congr' fun _ => ((actual z).strict a).injective.eq_iff
  simp only [Rule,Forces,h]

theorem two_iff_rules (z : Self ho) (z' : Self ho') :
    Two z z' ↔ ∀ (E : Set Code), E.Finite → ∀ a b, Rule z' E a b → Rule z E a b := by
  constructor
  · intro incl E hE a b f x hx
    have r := reflects_of_signed z z' (incl _ ((hE.insert b).insert a)) a (by simp)
      b (by simp) E (fun _ he => .inr (.inr he)) ∅ (by simp) ∅ (by simp)
    exact r (fun t ht => f t ht.1) x ⟨hx,by simp,by simp⟩
  · intro transfer W hW
    apply (signed_iff_reflects z z' hW).mpr
    intro a _ b _ E hE L hL U hU
    rw [← augment_iff,← augment_iff]
    exact transfer _ (((hW.subset hE).union ((hW.subset hL).image _)).union
      ((hW.subset hU).image _)) a b

/-- A common right factor supplies an unconditional test of a rule. -/
theorem Rule.after (z : Self ho) (h : Rule z E a b) (w : Code)
    (eq : ∀ e ∈ E, word z (.comp e w) = word z (.comp a w)) :
    word z (.comp b w) = word z (.comp a w) := by
  apply (faithful z _ _).mp
  intro x
  change atPoint z (.comp b w) x = atPoint z (.comp a w) x
  rw [point_comp,point_comp]
  apply h
  intro e he
  rw [← point_comp,← point_comp]
  exact congrArg (fun g => (Alg).act g x) (eq e he)

/-- If all the premise words have the shift of a, an implication on
ordinals already holds on every rank object, including sets and graphs. -/
theorem rule_iff_objects (z : Self ho) (hE : E.Finite)
    (same : ∀ e ∈ E, codeShift e = codeShift a) :
    Rule z E a b ↔ codeShift b = codeShift a ∧
       ∀ t : Space o, (∀ e ∈ E, obj z e t = obj z a t) → obj z b t = obj z a t := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (((hE.insert b).insert a).image codeThreshold).bddAbove
    have ha := hn (Set.mem_image_of_mem _ (Set.mem_insert a _))
    have hb := hn (Set.mem_image_of_mem _ (show b ∈ insert a (insert b E) by simp))
    have hc e (he : e ∈ E) := hn (Set.mem_image_of_mem _
      (show e ∈ insert a (insert b E) by simp [he]))
    have step (t : Space o) (ht : ∀ e ∈ E, obj z e t = obj z a t) :
        codeShift b = codeShift a ∧ obj z b t = obj z a t := by
      obtain ⟨y,_,p⟩ := finite_conjunction z n (cp z a) (Set.finite_singleton t)
      have eq := h y (fun e he => (p e a (hc e he) ha).mpr ⟨same _ he,by simpa using ht _ he⟩)
      simpa using (p b a hb ha).mp eq
    have shift : codeShift b = codeShift a := by
      let t := orbit z (levels o (cp z a)) n
      apply (step t ?_).1
      intro e he
      unfold t
      rw [obj_eventually z _ _ _ (hc _ he),obj_eventually z _ _ _ ha,same _ he]
    exact ⟨shift,fun t ht => (step t ht).2⟩
  · rintro ⟨_,h⟩ x hx
    have lev (w : Code) : levels o (atPoint z w x) = obj z w (levels o x) :=
      Horizon.point_index (word z w).val _
    apply (levels o).injective
    rw [lev,lev]
    apply h
    intro e he
    rw [← lev,← lev,hx _ he]

#print axioms two_iff_rules
#print axioms Rule.after
#print axioms rule_iff_objects


variable {n : ℕ}

def label (i : Letters n) : Code := RealizeQiComparison.pure (AppDyadicCritical.shiftWord i.val)
def guard (n : ℕ) : Code := RealizeQiComparison.pure (AppDyadicCritical.shiftWord (2^n - 1))

theorem letter_act (z : Self ho) (i : Letters n) (x : O) :
    atPoint z (label i) x = output z n i x := letter_action z n i x

theorem guard_fix (z : Self ho) (n : ℕ) (x : O) :
    atPoint z (guard n) x = x ↔ x < γ z n := top_fixed z n x

def Test (z : Self ho) (A : Set (Letters n)) (i j : Letters n) : Prop :=
  ∃ x : O, output z n i x < γ z n ∧
    (∀ k ∈ A, output z n k x = output z n i x) ∧ output z n j x ≠ output z n i x

theorem test_iff (z : Self ho) (A : Set (Letters n)) (i j : Letters n) :
    Test z A i j ↔
      ¬Rule z (insert (Code.comp (guard n) (label i)) (label '' A)) (label i) (label j) := by
  unfold Rule
  push Not
  simp only [Test,Set.forall_mem_insert,Set.forall_mem_image,point_comp,letter_act,guard_fix,and_assoc]

theorem test_of_two (z : Self ho) (z' : Self ho') (incl : Two z z')
    (A : Set (Letters n)) (i j : Letters n) : Test z A i j → Test z' A i j := by
  rw [test_iff,test_iff]
  exact mt ((two_iff_rules z z').mp incl _ (((Set.toFinite A).image _).insert _) _ _)

def col (n : ℕ) (a : Code) : Letters n := letterOf n (some a)

theorem col_eq (z : Self ho) (n : ℕ) (a : Code) (x : O)
    (h : atPoint z a x < γ z n ∨ output z n (col n a) x < γ z n) :
    atPoint z a x = output z n (col n a) x :=
  match_core z n (some a) x h

/-- Every word agreeing with a single live output is detected exactly.
This applies also to the one word required to disagree. -/
theorem col_iff (z : Self ho) {x : O} (h : atPoint z a x < γ z n) (b : Code) :
    atPoint z b x = atPoint z a x ↔ output z n (col n b) x = output z n (col n a) x := by
  have eq := col_eq z n a x (Or.inl h)
  constructor
  · intro e
    exact (col_eq z n b x (Or.inl (e.trans_lt h))).symm.trans (e.trans eq)
  · intro e
    exact (col_eq z n b x (Or.inr (e.trans_lt (eq.symm.trans_lt h)))).trans (e.trans eq.symm)

/-- Only the common output is bounded. No other input or output
is required to lie in a prescribed interval. Any cofinal caps suffice. -/
theorem two_iff_tests_from (z : Self ho) (z' : Self ho') (m : ℕ) :
    Two z z' ↔ ∀ n ≥ m, ∀ (A : Set (Letters n)) (i j : Letters n),
      Test z A i j → Test z' A i j := by
  refine ⟨fun h _ _ => test_of_two z z' h, (two_iff_rules z z').mpr ∘ ?_⟩
  intro step E _ a b rule x hx
  by_contra bad
  obtain ⟨r,hr⟩ := chart_cofinal z (atPoint z a x)
  let n := max r m
  have bound : atPoint z a x < γ z n :=
    hr.trans_le ((RealizeAbstractTables.strict Alg z).monotone (le_max_left _ _))
  have test : Test z (col n '' E) (col n a) (col n b) := by
    refine ⟨x,(col_eq z n a x (.inl bound)).symm.trans_lt bound,?_,mt (col_iff z bound b).mpr bad⟩
    rintro _ ⟨e,he,rfl⟩
    exact (col_iff z bound e).mp (hx _ he)
  obtain ⟨y,hy,agree,diff⟩ := step n (le_max_right _ _) _ _ _ test
  have hy' := (col_eq z' n a y (.inr hy)).trans_lt hy
  exact diff ((col_iff z' hy' b).mp (rule y fun e he =>
    (col_iff z' hy' e).mpr (agree _ (Set.mem_image_of_mem _ he))))

#print axioms test_iff
#print axioms two_iff_tests_from

end LogicUnity.CrossRepo.CodexRecoverRules
