import LogicUnity.CrossRepo.RoadCrossRootWalkParse
import LogicUnity.CrossRepo.RoadCrossRootWalkName

/-!
# CROSS-ROOT: the entry point on the parser and the closed-form small blocks

`nameQ b fuel P`: the Mixed translator `transMixedQ`, then the one-function clause on the
parser `allWP b`, then the endpoint program `endpointE`. No scan over path codes, over word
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

/-- The Mixed translator, then the clause on the parser. -/
def firstQ (b fuel : ℕ) (P : Pat) : Option CutAddr :=
  (transMixedQ epsStep fuel P).orElse fun _ => allWP b P fuel

/-- **The entry point.** -/
def nameQ (b fuel : ℕ) (P : Pat) : Option CutAddr :=
  match firstQ b fuel P with
  | some i => some (toE i)
  | none => endpointE epsStep fuel P

theorem firstQ_free (h : firstQ b fuel P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  unfold firstQ at h
  cases c : transMixedQ epsStep fuel P with
  | some j =>
    rw [c] at h
    obtain rfl : j = i := Option.some.inj h
    obtain ⟨_,_,x,rx,dx,_⟩ := transMixedQ_sound epsilon_jump c
    exact ⟨x,rx,dx⟩
  | none =>
    rw [c] at h
    exact allWP_free h

/-- **Soundness, for every tape, every bound and every fuel.** -/
theorem nameQ_sound (h : nameQ b fuel P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x ∧ x < height (fun a => ε_ a) := by
  unfold nameQ at h
  cases c : firstQ b fuel P with
  | some j =>
    rw [c] at h
    obtain rfl := Option.some.inj h
    obtain ⟨x,rx,dx⟩ := firstQ_free c
    exact ⟨x,rx,denotesE_of dx,denotesE_lt epsilon_jump (denotesE_of dx)⟩
  | none =>
    rw [c] at h
    obtain ⟨_,_,x,rx,dx⟩ := endpointE_sound epsilon_jump h
    exact ⟨x,rx,dx,denotesE_lt epsilon_jump dx⟩

/-- The class on which the entry point is proved to return. -/
def NameClassQ (b : ℕ) (P : Pat) : Prop :=
  (Mixed.Normal.describe (epsStep 5) P).isSome = true ∨ ParsedW b P ∨
    ∃ n, Reaches (family epsStep n) P

theorem nameQ_of_first (h : (firstQ b fuel P).isSome = true) : (nameQ b fuel P).isSome = true := by
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  rw [nameQ,e]
  rfl

/-- **Totality on the class.** -/
theorem nameQ_halts (K : NameClassQ b P) :
    ∃ f, ∀ fuel, f ≤ fuel → (nameQ b fuel P).isSome = true := by
  rcases K with d|s|⟨n,r⟩
  · obtain ⟨f,i,e⟩ := (transMixedQ_domain epsilon_jump).mpr d
    refine ⟨f,fun fuel l => nameQ_of_first ?_⟩
    rw [firstQ,transMixedQ_mono l e]
    rfl
  · obtain ⟨k,h⟩ := allWP_solves s
    refine ⟨k,fun fuel l => nameQ_of_first ?_⟩
    unfold firstQ
    cases c : transMixedQ epsStep fuel P with
    | some j => rfl
    | none => exact h fuel l
  · obtain ⟨f,h⟩ := endpointE_halts epsilon_jump r
    refine ⟨f,fun fuel l => ?_⟩
    unfold nameQ
    cases c : firstQ b fuel P with
    | some j => rfl
    | none => exact h fuel l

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
