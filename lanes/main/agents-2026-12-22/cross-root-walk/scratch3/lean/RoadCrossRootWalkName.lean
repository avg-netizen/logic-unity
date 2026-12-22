import LogicUnity.CrossRepo.RoadCrossRootWalkEnd
import LogicUnity.CrossRepo.RoadCrossRootWalkAll

/-!
# CROSS-ROOT: one entry point

`nameR fuel P`: for a raw tape `P` alone, try the Mixed translator `transMixedR`, then the
runnable limit clauses `sameGR`, `allWR`, then the endpoint program `endpointE`. The result
is a name that may end at any tape (`denotesE`).

* `sameGR_free`, `allWR_free`: the limit clauses are sound on every input with no promise:
  a result denotes a rank of the tape, which therefore has one.
* **`nameR_sound`**: for every tape and every fuel, a result denotes the rank of the tape.
* `NameClass`, **`nameR_halts`**: it returns from some fuel on if the tape is recognized as a
  Mixed tape, or is in the class of one of the two limit clauses, or is in the cone of a
  chain root.
* **`nameR_cmp`**: the comparison `cmpE` of two results decides the order of the ranks of the
  two tapes.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open Mixed.Normal
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {P Q : Pat} {fuel fuel' n : ℕ} {i j : CutAddr}

/-! ## The limit clauses with no promise on the input -/

theorem tryS_free {p q : Src} {e : SegE Unit} (h : trySR P n p q e = some i) :
    ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  have g := epsilon_jump
  unfold trySR at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (fun _ => gStep p q) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hd,hh,h⟩ := Option.bind_eq_some_iff.mp h
  obtain rfl := headZero_some hh
  by_cases d : cmpExpr hd.1 (form p.term) = .eq ∧ cmpExpr hd.2.1 (form q.term) = .eq
  swap
  · rw [if_neg d] at h
    cases h
  rw [if_pos d] at h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨eu,ev⟩ := same_vals hw d.1 d.2
  obtain ⟨c',hit,_,dn,_⟩ := snoc_namedR g hw (wDigit_pos e.ht)
  obtain rfl := trial_value hit hc
  have rP := same_rank e lp lq hw eu ev
  rw [← eP] at rP
  exact ⟨_,rP,dn⟩

theorem sameGR_free (h : sameGR P n = some i) : ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryS_free hc

theorem tryA_free {p q : Src} {e : SegE (Option Src)} (h : tryAR P n p q e = some i) :
    ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  unfold tryAR at h
  by_cases c : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧
      P = stem ++ closeAt (baseOf P) (e.den (advAtoms (gStep p q) LX) (slot (baseOf P)))
  swap
  · rw [if_neg c] at h
    cases h
  rw [if_pos c] at h
  obtain ⟨lp,lq,eP⟩ := c
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c',hit,dn,_⟩ := all_namedR (p:=p) (q:=q) e hw
  obtain rfl := trial_value hit hc
  have rP := all_rank e lp lq hw
  rw [← eP] at rP
  exact ⟨_,rP,dn⟩

theorem allWR_free (h : allWR P n = some i) : ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  obtain ⟨c,hc⟩ := firstSome_some h
  exact tryA_free hc

theorem limitR_free (h : limitR P n = some i) : ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  unfold limitR orCodeC at h
  cases c : sameGR P n with
  | some j =>
    rw [c] at h
    obtain rfl : j = i := Option.some.inj h
    exact sameGR_free c
  | none =>
    rw [c] at h
    exact allWR_free h

/-! ## The entry point -/

/-- The Mixed translator, then the limit clauses. -/
def firstC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (transMixedR epsStep fuel P).orElse fun _ => limitR P fuel

/-- **One entry point for a raw tape.** -/
def nameR (fuel : ℕ) (P : Pat) : Option CutAddr :=
  match firstC fuel P with
  | some i => some (toE i)
  | none => endpointE epsStep fuel P

theorem firstC_free (h : firstC fuel P = some i) : ∃ x, HasRankRaw P x ∧ denotesC epsStep i x := by
  unfold firstC at h
  cases c : transMixedR epsStep fuel P with
  | some j =>
    rw [c] at h
    obtain rfl : j = i := Option.some.inj h
    obtain ⟨_,_,x,rx,dx,_⟩ := transMixedR_sound epsilon_jump c
    exact ⟨x,rx,dx⟩
  | none =>
    rw [c] at h
    exact limitR_free h

/-- **Soundness, for every tape and every fuel.** -/
theorem nameR_sound (h : nameR fuel P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x ∧ x < height (fun a => ε_ a) := by
  unfold nameR at h
  cases c : firstC fuel P with
  | some j =>
    rw [c] at h
    obtain rfl := Option.some.inj h
    obtain ⟨x,rx,dx⟩ := firstC_free c
    exact ⟨x,rx,denotesE_of dx,denotesE_lt epsilon_jump (denotesE_of dx)⟩
  | none =>
    rw [c] at h
    obtain ⟨_,_,x,rx,dx⟩ := endpointE_sound epsilon_jump h
    exact ⟨x,rx,dx,denotesE_lt epsilon_jump dx⟩

/-- The class on which the entry point is proved to return. -/
def NameClass (P : Pat) : Prop :=
  (Mixed.Normal.describe (epsStep 5) P).isSome = true ∨ SameG P ∨ AllW P ∨
    ∃ n, Reaches (family epsStep n) P

theorem nameR_of_first (h : (firstC fuel P).isSome = true) : (nameR fuel P).isSome = true := by
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  rw [nameR,e]
  rfl

theorem firstC_of_limit (h : (limitR P fuel).isSome = true) : (firstC fuel P).isSome = true := by
  unfold firstC
  cases c : transMixedR epsStep fuel P with
  | some j => rfl
  | none => exact h

/-- **Totality on the class.** -/
theorem nameR_halts (K : NameClass P) : ∃ f, ∀ fuel, f ≤ fuel → (nameR fuel P).isSome = true := by
  rcases K with d|s|a|⟨n,r⟩
  · obtain ⟨f,i,e⟩ := (transMixedR_domain epsilon_jump).mpr d
    refine ⟨f,fun fuel l => nameR_of_first ?_⟩
    rw [firstC,transMixedR_mono l e]
    rfl
  · obtain ⟨k,h⟩ := limitR_law.solves (.inl s)
    exact ⟨k,fun fuel l => nameR_of_first (firstC_of_limit (h fuel l))⟩
  · obtain ⟨k,h⟩ := limitR_law.solves (.inr a)
    exact ⟨k,fun fuel l => nameR_of_first (firstC_of_limit (h fuel l))⟩
  · obtain ⟨f,h⟩ := endpointE_halts epsilon_jump r
    refine ⟨f,fun fuel l => ?_⟩
    unfold nameR
    cases c : firstC fuel P with
    | some j => rfl
    | none => exact h fuel l

/-- **Comparison of any two tapes it names.** -/
theorem nameR_cmp {x y : O} (h : nameR fuel P = some i) (h' : nameR fuel' Q = some j)
    (rP : HasRankRaw P x) (rQ : HasRankRaw Q y) : (cmpE epsStep i j).Compares x y := by
  obtain ⟨x',rx,dx,_⟩ := nameR_sound h
  obtain ⟨y',ry,dy,_⟩ := nameR_sound h'
  rw [hasRankRaw_unique rP rx,hasRankRaw_unique rQ ry]
  exact cmpE_spec epsilon_jump dx dy

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.sameGR_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.allWR_free
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameR_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameR_cmp
