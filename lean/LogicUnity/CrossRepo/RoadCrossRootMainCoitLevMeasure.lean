import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigNext
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSigShort
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTwoAttach

/-!
# Structures for every rule from a normal measure on all subsets

`allSets U`: all functions and relations on Ω, with a normal measure U on all subsets of Ω. `ofRule`: for each rule φ and each
well-order J a structure on Ω + J that obeys φ (with `pairRule` as the case of interest). `measure_initial`: for two such structures
all hypotheses of the theorem on initial parts hold, so of the two iterates one is an initial part of the other.

`decides`: what any structure `Short` asks of its measure. If c is a constant of the structure, the measure decides every
subset of Ω that is definable over the part of the structure below c, with parameters from Ω.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Cardinal Ordinal Set
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Measure
variable {Ω : Type u} [LinearOrder Ω]

/-- All functions and relations on Ω, with a normal measure that decides every set. -/
def allSets (U : NormalMeasure Ω) : Measured Ω where
  fn _ := univ
  rel _ := univ
  D := U.U
  neBot := inferInstance
  coord _ := trivial
  comp _ _ := trivial
  lt _ _ := trivial
  compl _ := trivial
  inter _ _ := trivial
  pull _ _ := trivial
  tail := U.tail
  decide _ s := U.U.mem_or_compl_mem _
  amen _ := trivial
  press := by
    classical
    intro n f _
    obtain ⟨x0⟩ := Filter.nonempty_of_neBot (U.U : Filter Ω)
    have key (s : Fin n → Ω) (l : {x | f (sn s x) < x} ∈ (U.U : Filter Ω)) :
        ∃ c, {x | f (sn s x) = c} ∈ (U.U : Filter Ω) := by
      by_contra no
      have no (c) : {x | f (sn s x) = c}ᶜ ∈ U.U := Ultrafilter.compl_mem_iff_notMem.mpr fun h => no ⟨c, h⟩
      obtain ⟨x, h1, h2⟩ := Filter.nonempty_of_mem (Filter.inter_mem l (U.diag _ no))
      exact h2 _ h1 rfl
    refine ⟨fun s => if l : {x | f (sn s x) < x} ∈ (U.U : Filter Ω) then (key s l).choose else x0, trivial,
      fun s l => ?_⟩
    simp only [dif_pos l]
    exact (key s l).choose_spec

theorem allSets_common (U : NormalMeasure Ω) : Common (allSets U).D := fun H h =>
  Filter.nonempty_of_mem (f := (U.U : Filter Ω)) (U.countable H h)

/-- Any family of sets on Ω + J gives a structure over `allSets U`. -/
noncomputable def ofSets (U : NormalMeasure Ω) {J : Type u} [LinearOrder J] (C : Ω ⊕ₗ J → Ω ⊕ₗ J → Prop) :
    Short (allSets U) (Ω ⊕ₗ J) where
  inc := Sum.inlₗ
  inc_strict := Sum.Lex.inl_strictMono
  initial a x h := (lex_cases a).resolve_right fun ⟨_, e⟩ => Sum.Lex.not_inr_lt_inl (e ▸ h)
  fn _ := univ
  comp _ _ := trivial
  inc_fn _ := trivial
  back := by
    classical
    intro n f _
    obtain ⟨x0⟩ := Filter.nonempty_of_neBot (U.U : Filter Ω)
    refine ⟨fun s => if h : ∃ x, f s = Sum.inlₗ x then h.choose else x0, trivial, fun s x e => ?_⟩
    have h : ∃ x, f s = Sum.inlₗ x := ⟨x, e⟩
    simp only [dif_pos h]
    exact Sum.Lex.inl_strictMono.injective (h.choose_spec.symm.trans e)
  C := C
  lt _ _ := trivial
  mem _ _ := trivial
  witness := by
    classical
    intro n k φ _ g _ j
    let Q (s : Fin n → Ω) (a : Ω ⊕ₗ J) : Prop := a < g j s ∧
      Sat C (fun b => {x | C (Sum.inlₗ x) b} ∈ (allSets U).D) φ (Fin.snoc (fun i => g i s) a)
    refine ⟨fun s => if h : ∃ a, Q s a then h.choose else g j s, trivial, fun s a l m => ?_⟩
    have h : ∃ a, Q s a := ⟨a, l, m⟩
    simp only [dif_pos h]
    exact h.choose_spec

variable (J : Type u) [LinearOrder J] [WellFoundedLT Ω] [WellFoundedLT J]

instance : WellFoundedLT (Ω ⊕ₗ J) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩

/-- The sets that U makes large, as sets of ordinals. -/
def numbers (U : NormalMeasure Ω) : Set (Set Ordinal.{u}) :=
  {X | {x : Ω | place (Sum.inlₗ x : Ω ⊕ₗ J) ∈ X} ∈ (U.U : Filter Ω)}

/-- **The structure of the rule φ on Ω + J.** -/
noncomputable def ofRule (U : NormalMeasure Ω) (φ : Lset.BoundedFormula Empty 1) : Short (allSets U) (Ω ⊕ₗ J) :=
  ofSets U fun a b => place a ∈ hier φ (numbers J U) (place b)

/-- **It obeys the rule.** -/
theorem ofRule_obeys (U : NormalMeasure Ω) (φ : Lset.BoundedFormula Empty 1) :
    Obeys (ofRule J U φ).C (ofRule J U φ).P φ := by
  intro b a
  change place a ∈ hier φ (numbers J U) (place b) ↔ _
  rw [hier_eq]
  have sw (h : a < b) := sat_iso (belowIso b) (C := fun x y => (ofRule J U φ).C x.1 y.1)
    (P := fun x => (ofRule J U φ).P x.1) (C' := fun x y => x.1 ∈ hier φ (numbers J U) y.1)
    (P' := fun x => hier φ (numbers J U) x.1 ∈ numbers J U) (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)
    1 φ fun _ => ⟨a, h⟩
  exact ⟨fun ⟨h, s⟩ => ⟨place_lt.mp h, (sw _).mpr s⟩, fun ⟨h, s⟩ => ⟨place_lt.mpr h, (sw h).mp s⟩⟩

noncomputable instance (U : NormalMeasure Ω) (φ : Lset.BoundedFormula Empty 1) {I : Type u} [LinearOrder I]
    [WellFoundedLT I] : WellFoundedLT ((ofRule J U φ).Iter I) := (ofRule J U φ).wellFounded (allSets_common U)

/-- **Two iterates for one rule**, from normal measures on all subsets of Ω and Λ. For θ regular, uncountable and larger than
the numbers of functions on Ω and on Λ, one iterate along θ is an initial part of the other, with the same sets and the same
large sets. For `φ = pairRule` this is the case of the hierarchy T. -/
theorem measure_initial {Λ : Type u} [LinearOrder Λ] [WellFoundedLT Λ] (K : Type u) [LinearOrder K] [WellFoundedLT K]
    (U : NormalMeasure Ω) (V : NormalMeasure Λ) (φ : Lset.BoundedFormula Empty 1) {θ : Cardinal.{u}} (r : θ.IsRegular)
    (h : ℵ₀ < θ) (f : (allSets U).size < θ) (g : (allSets V).size < θ) :
    (∃ e : InitialSeg ((· < ·) : (ofRule J U φ).Iter (Stage θ) → (ofRule J U φ).Iter (Stage θ) → Prop)
        ((· < ·) : (ofRule K V φ).Iter (Stage θ) → (ofRule K V φ).Iter (Stage θ) → Prop),
      (∀ p q, (ofRule J U φ).C' p q ↔ (ofRule K V φ).C' (e p) (e q)) ∧
        ∀ q, (ofRule J U φ).P' q ↔ (ofRule K V φ).P' (e q)) ∨
    ∃ e : InitialSeg ((· < ·) : (ofRule K V φ).Iter (Stage θ) → (ofRule K V φ).Iter (Stage θ) → Prop)
        ((· < ·) : (ofRule J U φ).Iter (Stage θ) → (ofRule J U φ).Iter (Stage θ) → Prop),
      (∀ p q, (ofRule K V φ).C' p q ↔ (ofRule J U φ).C' (e p) (e q)) ∧
        ∀ q, (ofRule K V φ).P' q ↔ (ofRule J U φ).P' (e q) :=
  (ofRule J U φ).initial_or (ofRule K V φ) r h f g (ofRule_obeys J U φ) (ofRule_obeys K V φ)

end Measure

section Necessary
variable {Ω : Type u} [LinearOrder Ω] {M : Measured Ω} {A : Type u} [LinearOrder A] (L : Short M A)

/-- **The measure of a structure decides all definable subsets of Ω.** Let c be a constant of the structure, above Ω. For every
formula φ, with unbounded quantifiers over the part below c, and parameters s in Ω, the set of the x with φ(s,x) or its
complement is in the measure. -/
theorem Short.decides {c : A} (hc : ∀ n, (fun _ => c) ∈ L.fn n) (top : ∀ x, L.inc x < c) {n : ℕ}
    (φ : Lset.BoundedFormula Empty (n+1)) (s : Fin n → Ω) :
    {x | SatBelow L.C L.P c φ fun i => ⟨L.inc (sn s x i), top _⟩} ∈ M.D ∨
      {x | SatBelow L.C L.P c φ fun i => ⟨L.inc (sn s x i), top _⟩}ᶜ ∈ M.D := by
  have h := L.define (within_bdd _ φ) (g := Fin.cons (α := fun _ => (Fin (n+1) → Ω) → A) (fun _ => c)
    fun i t => L.inc (t i)) (by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hc _
      · exact L.inc_fn (M.coord j))
  have e (x : Ω) : sn s x ∈ {t : Fin (n+1) → Ω | L.Holds (within φ)
      fun i => (Fin.cons (α := fun _ => (Fin (n+1) → Ω) → A) (fun _ => c) (fun i t => L.inc (t i)) : _) i t} ↔
      SatBelow L.C L.P c φ fun i => ⟨L.inc (sn s x i), top _⟩ := by
    rw [← sat_within]
    refine iff_of_eq (congrArg (Sat L.C L.P (within φ)) ?_)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  have d := M.decide h s
  simp only [e] at d
  exact d

end Necessary
end LogicUnity.CrossRepo.MainCoitPart
