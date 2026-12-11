import LogicUnity.Lanes.AstraC4.ObservableRank
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The reachable subspace and its quotient by the invisible directions. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

variable {d : ℕ}

abbrev LeadingState (d : ℕ) := Fin (d+1) → ℝ

abbrev DigitWord (w : List Sym) : Prop := ∀ s ∈ w, IsDigit s

/-- Assign zero to markers so words containing a marker impose no further
invariance or observability conditions on the digit action. -/
def observableDigit (I : MatrixInterp (d+1)) (s : Sym) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  if s = .lmark ∨ s = .rmark then 0 else leading I s

theorem observableDigit_eq (I : MatrixInterp (d+1)) {s : Sym} (hs : IsDigit s) :
    observableDigit I s = leading I s := by
  cases s <;> simp_all [observableDigit,IsDigit]

def observableProduct (I : MatrixInterp (d+1)) (w : List Sym) := (w.map (observableDigit I)).prod

@[simp] theorem observableProduct_nil (I : MatrixInterp (d+1)) : observableProduct I [] = 1 := rfl

theorem observableProduct_eq (I : MatrixInterp (d+1)) {w : List Sym} (hw : DigitWord w) :
    observableProduct I w = (w.map (leading I)).prod := by
  unfold observableProduct
  congr 1
  exact List.map_congr_left fun s hs => observableDigit_eq I (hw s hs)

theorem observableProduct_zero (I : MatrixInterp (d+1)) {w : List Sym} (hw : ¬ DigitWord w) :
    observableProduct I w = 0 := by
  change ¬ ∀ s ∈ w, IsDigit s at hw
  push Not at hw
  obtain ⟨s,hs,hnd⟩ := hw
  have zero : observableDigit I s = 0 := by cases s <;> simp_all [observableDigit,IsDigit]
  exact List.prod_eq_zero (List.mem_map.mpr ⟨s,hs,zero⟩)

def markedColumn (I : MatrixInterp (d+1)) (w : List Sym) : LeadingState d :=
  suffixColumn I (w ++ [.rmark])

private def observableGenerators (I : MatrixInterp (d+1)) (seed : LeadingState d) : Set (LeadingState d) :=
  {x | x = seed ∨ ∃ u v : List Sym, DigitWord u ∧ DigitWord v ∧ x = markedColumn I u - markedColumn I v}

/-- The least digit-invariant subspace containing the seed and all marked suffix differences. -/
def observableReach (I : MatrixInterp (d+1)) (seed : LeadingState d) : Submodule ℝ (LeadingState d) :=
  sInf {U | observableGenerators I seed ⊆ U ∧
    ∀ s : Sym, ∀ x ∈ U, (observableDigit I s) *ᵥ x ∈ U}

theorem observableReach_le (I : MatrixInterp (d+1)) (seed : LeadingState d)
    {U : Submodule ℝ (LeadingState d)} (hseed : seed ∈ U)
    (hsuffix : ∀ u v, DigitWord u → DigitWord v → markedColumn I u - markedColumn I v ∈ U)
    (hstable : ∀ s : Sym, ∀ x ∈ U, (observableDigit I s) *ᵥ x ∈ U) : observableReach I seed ≤ U := by
  apply sInf_le
  refine ⟨?_, hstable⟩
  rintro x (rfl | ⟨u,v,hu,hv,rfl⟩)
  · exact hseed
  · exact hsuffix u v hu hv

theorem seed_mem_observableReach (I : MatrixInterp (d+1)) (seed : LeadingState d) :
    seed ∈ observableReach I seed := by
  rw [observableReach,Submodule.mem_sInf]
  exact fun U hU => hU.1 (Or.inl rfl)

theorem suffix_diff_mem_observableReach (I : MatrixInterp (d+1)) (seed : LeadingState d)
    {u v : List Sym} (hu : DigitWord u) (hv : DigitWord v) :
    markedColumn I u - markedColumn I v ∈ observableReach I seed := by
  rw [observableReach,Submodule.mem_sInf]
  exact fun U hU => hU.1 (Or.inr ⟨u,v,hu,hv,rfl⟩)

theorem observableReach_invariant (I : MatrixInterp (d+1)) (seed : LeadingState d)
    (s : Sym) {x : LeadingState d} (hx : x ∈ observableReach I seed) :
    (observableDigit I s) *ᵥ x ∈ observableReach I seed := by
  rw [observableReach,Submodule.mem_sInf] at hx ⊢
  exact fun U hU => hU.2 s x (hx U hU)

def observableRow (I : MatrixInterp (d+1)) (w : List Sym) : LeadingState d →ₗ[ℝ] ℝ :=
  (leftMarkerRow I).comp (observableProduct I w).mulVecLin

theorem observableRow_snoc (I : MatrixInterp (d+1)) (w : List Sym) (s : Sym) (x : LeadingState d) :
    observableRow I (w ++ [s]) x = observableRow I w ((observableDigit I s) *ᵥ x) := by
  simp [observableRow,observableProduct,List.prod_append,mulVec_mulVec]

/-- Reachable directions on which every marked prefix vanishes. -/
def observableInvisible (I : MatrixInterp (d+1)) (seed : LeadingState d) :
    Submodule ℝ (observableReach I seed) :=
  ⨅ w : List Sym, ((observableRow I w).comp (observableReach I seed).subtype).ker

theorem mem_observableInvisible (I : MatrixInterp (d+1)) (seed : LeadingState d)
    (x : observableReach I seed) : x ∈ observableInvisible I seed ↔ ∀ w, observableRow I w x = 0 := by
  simp [observableInvisible,Submodule.mem_iInf,LinearMap.mem_ker]

theorem mem_observableInvisible_iff_digits (I : MatrixInterp (d+1)) (seed : LeadingState d)
    (x : observableReach I seed) : x ∈ observableInvisible I seed ↔
      ∀ w, DigitWord w → observableRow I w x = 0 := by
  rw [mem_observableInvisible]
  constructor
  · exact fun h w _ => h w
  · intro h w
    by_cases hw : DigitWord w
    · exact h w hw
    · simp [observableRow,observableProduct_zero I hw]

abbrev ObservableSpace (I : MatrixInterp (d+1)) (seed : LeadingState d) :=
  (observableReach I seed) ⧸ observableInvisible I seed

def observableClass (I : MatrixInterp (d+1)) (seed : LeadingState d)
    (x : observableReach I seed) : ObservableSpace I seed := (observableInvisible I seed).mkQ x

private def reachDigit (I : MatrixInterp (d+1)) (seed : LeadingState d) (s : Sym) :
    Module.End ℝ (observableReach I seed) :=
  (observableDigit I s).mulVecLin.restrict (fun _ hx => observableReach_invariant I seed s hx)

/-- Digit action induced on the reachable and observable quotient. -/
def observableAction (I : MatrixInterp (d+1)) (seed : LeadingState d) (s : Sym) :
    Module.End ℝ (ObservableSpace I seed) :=
  (observableInvisible I seed).mapQ (observableInvisible I seed) (reachDigit I seed s) (by
    intro x hx
    apply (mem_observableInvisible I seed _).2
    intro w
    change observableRow I w ((observableDigit I s) *ᵥ (x : LeadingState d)) = 0
    rw [← observableRow_snoc]
    exact (mem_observableInvisible I seed x).1 hx (w ++ [s]))

theorem observableAction_class (I : MatrixInterp (d+1)) (seed : LeadingState d) (s : Sym)
    (x : observableReach I seed) :
    observableAction I seed s (observableClass I seed x) = observableClass I seed
      ⟨(observableDigit I s) *ᵥ x, observableReach_invariant I seed s x.property⟩ := rfl

def observableFunctional (I : MatrixInterp (d+1)) (seed : LeadingState d) (w : List Sym) :
    ObservableSpace I seed →ₗ[ℝ] ℝ :=
  (observableInvisible I seed).liftQ ((observableRow I w).comp (observableReach I seed).subtype)
    (fun x hx => (mem_observableInvisible I seed x).1 hx w)

theorem observableFunctional_class (I : MatrixInterp (d+1)) (seed : LeadingState d)
    (w : List Sym) (x : observableReach I seed) :
    observableFunctional I seed w (observableClass I seed x) = observableRow I w x := rfl

def observableWordAction (I : MatrixInterp (d+1)) (seed : LeadingState d) (w : List Sym) :
    Module.End ℝ (ObservableSpace I seed) := (w.map (observableAction I seed)).prod

theorem observableProduct_mem (I : MatrixInterp (d+1)) (seed : LeadingState d) (w : List Sym)
    (x : observableReach I seed) : (observableProduct I w) *ᵥ x ∈ observableReach I seed := by
  induction w with
  | nil => simp [observableProduct]
  | cons s w ih =>
    change (observableDigit I s * observableProduct I w) *ᵥ (x : LeadingState d) ∈ observableReach I seed
    rw [← mulVec_mulVec]
    exact observableReach_invariant I seed s ih

theorem observableWordAction_class (I : MatrixInterp (d+1)) (seed : LeadingState d)
    (w : List Sym) (x : observableReach I seed) :
    observableWordAction I seed w (observableClass I seed x) = observableClass I seed
      ⟨(observableProduct I w) *ᵥ x, observableProduct_mem I seed w x⟩ := by
  induction w with
  | nil => simp [observableWordAction,observableProduct]
  | cons s w ih =>
    change observableAction I seed s (observableWordAction I seed w (observableClass I seed x)) = _
    rw [ih,observableAction_class]
    congr 1
    apply Subtype.ext
    change (observableDigit I s) *ᵥ ((observableProduct I w) *ᵥ (x : LeadingState d)) =
      (observableDigit I s * observableProduct I w) *ᵥ (x : LeadingState d)
    rw [mulVec_mulVec]

theorem observableAction_product_eq (I : MatrixInterp (d+1)) (seed : LeadingState d)
    {a b c e : Sym} (h : observableDigit I a * observableDigit I b = observableDigit I c * observableDigit I e) :
    observableAction I seed a * observableAction I seed b = observableAction I seed c * observableAction I seed e := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (observableInvisible I seed).mkQ_surjective z
  change observableAction I seed a (observableAction I seed b (observableClass I seed x)) =
    observableAction I seed c (observableAction I seed e (observableClass I seed x))
  simp only [observableAction_class,mulVec_mulVec,h]

end
end LogicUnity.Lanes.AstraC4
