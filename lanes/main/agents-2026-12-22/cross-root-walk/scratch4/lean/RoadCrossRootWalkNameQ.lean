import LogicUnity.CrossRepo.RoadCrossRootWalkParse
import LogicUnity.CrossRepo.RoadCrossRootWalkName

/-!
# CROSS-ROOT: the entry point on the parser and the closed-form small blocks

`nameQ b fuel P`: the one-function clause on the parser `allWP b`, then the endpoint program
`endpointE`, then the Mixed translator `transMixedQ`. No scan over path codes, over word
codes or over small codes for natural exponents is left; `b` bounds the codes of the sources.

* **`nameQ_sound`**: for every tape, every `b` and every fuel, a result denotes the rank of the
  tape. `NameClassQ`, **`nameQ_halts`**, **`nameQ_cmp`**.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RawLiteralReach
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {P Q : Pat} {b fuel fuel' : ℕ} {i j : CutAddr}

/-- **The entry point.** The clause on the parser, then the endpoint program, then the Mixed
translator. (The order is for cost: `describe` is the expensive test on tapes that are not
Mixed.) -/
def nameQ (b fuel : ℕ) (P : Pat) : Option CutAddr :=
  match allWP b P fuel with
  | some i => some (toE i)
  | none =>
    match endpointE epsStep fuel P with
    | some i => some i
    | none => (transMixedQ epsStep fuel P).map toE

/-- **Soundness, for every tape, every bound and every fuel.** -/
theorem nameQ_sound (h : nameQ b fuel P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x ∧ x < height (fun a => ε_ a) := by
  unfold nameQ at h
  cases c : allWP b P fuel with
  | some j =>
    rw [c] at h
    obtain rfl := Option.some.inj h
    obtain ⟨x,rx,dx⟩ := allWP_free c
    exact ⟨x,rx,denotesE_of dx,denotesE_lt epsilon_jump (denotesE_of dx)⟩
  | none =>
    rw [c] at h
    cases d : endpointE epsStep fuel P with
    | some j =>
      rw [d] at h
      obtain rfl := Option.some.inj h
      obtain ⟨_,_,x,rx,dx⟩ := endpointE_sound epsilon_jump d
      exact ⟨x,rx,dx,denotesE_lt epsilon_jump dx⟩
    | none =>
      rw [d] at h
      obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨_,_,x,rx,dx,_⟩ := transMixedQ_sound epsilon_jump e
      exact ⟨x,rx,denotesE_of dx,denotesE_lt epsilon_jump (denotesE_of dx)⟩

/-- The class on which the entry point is proved to return. -/
def NameClassQ (b : ℕ) (P : Pat) : Prop :=
  (Mixed.Normal.describe (epsStep 5) P).isSome = true ∨ ParsedW b P ∨
    ∃ n, Reaches (family epsStep n) P

/-- **Totality on the class.** -/
theorem nameQ_halts (K : NameClassQ b P) :
    ∃ f, ∀ fuel, f ≤ fuel → (nameQ b fuel P).isSome = true := by
  rcases K with d|s|⟨n,r⟩
  · obtain ⟨f,i,e⟩ := (transMixedQ_domain epsilon_jump).mpr d
    refine ⟨f,fun fuel l => ?_⟩
    unfold nameQ
    cases c : allWP b P fuel with
    | some j => rfl
    | none =>
      cases d : endpointE epsStep fuel P with
      | some j => rfl
      | none =>
        simp only [transMixedQ_mono l e,Option.map_some]
        rfl
  · obtain ⟨k,h⟩ := allWP_solves s
    refine ⟨k,fun fuel l => ?_⟩
    obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp (h fuel l)
    rw [nameQ,e]
    rfl
  · obtain ⟨f,h⟩ := endpointE_halts epsilon_jump r
    refine ⟨f,fun fuel l => ?_⟩
    unfold nameQ
    cases c : allWP b P fuel with
    | some j => rfl
    | none =>
      obtain ⟨j,e⟩ := Option.isSome_iff_exists.mp (h fuel l)
      simp only [e]
      rfl

/-- **Comparison of any two tapes it names.** -/
theorem nameQ_cmp {b' : ℕ} {x y : O} (h : nameQ b fuel P = some i) (h' : nameQ b' fuel' Q = some j)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q y) : (cmpE epsStep i j).Compares x y := by
  obtain ⟨x',rx,dx,_⟩ := nameQ_sound h
  obtain ⟨y',ry,dy,_⟩ := nameQ_sound h'
  rw [hasRankRaw_unique rP rx,hasRankRaw_unique rQ ry]
  exact cmpE_spec epsilon_jump dx dy

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameQ_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameQ_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameQ_cmp
