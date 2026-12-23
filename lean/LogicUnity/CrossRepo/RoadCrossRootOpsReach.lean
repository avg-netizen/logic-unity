import LogicUnity.CrossRepo.RoadCrossRootOpsReachEx
/-!
# CROSS-ROOT: the tapes that calls reach from `OrdA`

* `FarA P`: some tape of `OrdA` reaches `P` by calls. `OrdF`: the closure of `FarA` under isolated sums, ω-pointers and unary calls backwards.
* **`far_spec`**: `FarA` contains `OrdA` and is larger (`farQ`); it is closed under all calls; every tape in it is valid and has a rank below H; every ordinal below H occurs.
* **`ordF_spec`**: the same for `OrdF`, which is also closed under the three operations. **`ordF_least`**: it is the least class with these closure properties that contains `OrdA`.
* `far_left`, `far_body`, `far_right`: what is known on sums and ω-pointers for `FarA` itself. Whether `FarA` is closed under them, that is whether `FarA` is `OrdF`, is open here.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawFrozenSuffixCopy RawIsolatedProduct
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
namespace Count
variable {P Q U D : Pat} {x : O} {m : ℕ}

/-- Reached by calls from a tape of `OrdA`. -/
def FarA (P : Pat) : Prop := ∃ S, Wide.OrdA S ∧ Reaches S P
/-- What sums, ω-pointers and unary calls backwards make of these tapes. -/
abbrev OrdF (P : Pat) : Prop := Gen FarA P

theorem ordA_far (h : Wide.OrdA P) : FarA P := ⟨P,h,.refl _⟩
theorem FarA.reach (h : FarA P) (w : Reaches P Q) : FarA Q := h.imp fun _ h => ⟨h.1,h.2.trans w⟩
theorem FarA.low (h : FarA P) : Joint.Low P := by
  obtain ⟨S,a,w⟩ := h
  obtain ⟨x,r,l⟩ := Wide.OrdA.low a
  obtain ⟨y,k,s⟩ := reach_rank w r
  exact ⟨y,s,k.trans_lt l⟩
theorem FarA.valid (h : FarA P) : Valid P := by
  obtain ⟨S,a,w⟩ := h
  exact (Joint.reach_ranked w (in_valid (c:=.ordA) a) (ranked_in (c:=.ordA) a)).1
theorem FarA.ordF (h : FarA P) : OrdF P := .leaf h.valid h

/-- A tape is in one of the classes with a rank below H, and then all tapes reached from it. -/
theorem ordF_low (h : OrdF P) : Joint.Low P := by
  induction h with
  | leaf _ h => exact h.low
  | add hu hv s d iu iv =>
    obtain ⟨x,rx,lx⟩ := iu
    obtain ⟨y,ry,ly⟩ := iv
    exact ⟨_,add_isolated hu.valid s hv.valid d rx ry,height_add lx ly⟩
  | times u s d l iu =>
    obtain ⟨x,rx,lx⟩ := iu
    exact ⟨_,omega_pointer_rank l u.valid s d rx,height_times lx⟩
  | back q v w iq =>
    obtain ⟨x,rx,lx⟩ := iq
    refine ⟨_,unary_rank w rx,?_⟩
    split
    · exact height_add lx one_low
    · exact lx
theorem ordF_call (h : OrdF P) (e : rawStep P m = some Q) : OrdF Q :=
  Gen.call (R := fun _ => True) (fun _ l _ e => (l.reach (.call ⟨_,e⟩)).ordF) (ordA_far (safe_base (c:=.ordA) (by decide)).here) h trivial e
theorem ordF_reach (h : OrdF P) (w : Reaches P Q) : OrdF Q := by
  unfold Reaches at w
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | head e _ ih => obtain ⟨m,e⟩ := e; exact ordF_call ih e

theorem farQ_far : FarA farQ := ⟨farP,Wide.OrdW.toA farP_in,.call ⟨0,farP_call.2⟩⟩

/-- **The class of the reached tapes.** -/
theorem far_spec : (∀ P, Wide.OrdA P → FarA P) ∧ (FarA farQ ∧ ¬ Wide.OrdA farQ) ∧ (∀ P Q m, FarA P → rawStep P m = some Q → FarA Q) ∧
    (∀ P, FarA P → Valid P) ∧ ∀ x, (∃ P, FarA P ∧ HasRankRaw P x) ↔ x < height εF := by
  refine ⟨fun _ => ordA_far,⟨farQ_far,farQ_out⟩,fun P Q m h e => h.reach (.call ⟨m,e⟩),fun _ => FarA.valid,fun x => ⟨?_,fun l => ?_⟩⟩
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := h.low
    exact hasRankRaw_unique s r ▸ l
  · obtain ⟨P,h,r⟩ := Wide.ordA_ranks.mpr l
    exact ⟨P,ordA_far h,r⟩
/-- **Its closure** under sums, ω-pointers and unary calls backwards is still closed under all calls, and its ranks are the same. -/
theorem ordF_spec : (∀ P, FarA P → OrdF P) ∧ (∀ P Q m, OrdF P → rawStep P m = some Q → OrdF Q) ∧
    (∀ U D, OrdF U → OrdF (base++D) → Stable U → Isolated D → OrdF (inflate U D)) ∧
    (∀ D, OrdF (base++D) → Stable (base++D) → Isolated D → 0 < D.length → OrdF (omegaPointer D)) ∧
    (∀ P Q, OrdF Q → Valid P → Unary P Q → OrdF P) ∧
    (∀ P, OrdF P → Valid P) ∧ ∀ x, (∃ P, OrdF P ∧ HasRankRaw P x) ↔ x < height εF := by
  refine ⟨fun _ => FarA.ordF,fun P Q m h e => ordF_call h e,fun U D => .add,fun D => .times,fun P Q => .back,fun _ => Gen.valid,fun x => ⟨?_,fun l => ?_⟩⟩
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := ordF_low h
    exact hasRankRaw_unique s r ▸ l
  · obtain ⟨P,h,r⟩ := Wide.ordA_ranks.mpr l
    exact ⟨P,(ordA_far h).ordF,r⟩
/-- **It is the least such class** over `OrdA`. -/
theorem ordF_least (C : Pat → Prop) (a : ∀ P, Wide.OrdA P → C P) (c : ∀ P Q m, C P → rawStep P m = some Q → C Q)
    (s : ∀ U D, C U → C (base++D) → Stable U → Isolated D → C (inflate U D)) (t : ∀ D, C (base++D) → Stable (base++D) → Isolated D → 0 < D.length → C (omegaPointer D))
    (b : ∀ P Q, C Q → Valid P → Unary P Q → C P) (P : Pat) (h : OrdF P) : C P := by
  refine gen_sub (fun v l => ?_) (fun {U D} => s U D) (fun {D} => t D) (fun {P Q} => b P Q) h
  clear v
  obtain ⟨S,i,w⟩ := l
  unfold Reaches at w
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact a _ i
  | head e _ ih => obtain ⟨m,e⟩ := e; exact c _ _ m ih e

/-- The left part of a sum in `FarA` is in `FarA`. -/
theorem far_left (h : FarA (inflate U D)) (u : Valid U) (s : Stable U) (v : Valid (base++D)) (d : Isolated D) : FarA U :=
  h.reach (Joint.sum_reach u s v d (h.low.imp fun _ h => h.1))
/-- The body of an ω-pointer in `FarA` is in `FarA`. -/
theorem far_body (h : FarA (omegaPointer D)) (v : Valid (base++D)) (s : Stable (base++D)) (d : Isolated D) (l : 0 < D.length) : FarA (base++D) := by
  obtain ⟨Q,m,e,w⟩ := Joint.omega_reach v s d l (h.low.imp fun _ h => h.1)
  exact h.reach ((Reaches.call ⟨m,e⟩).trans w)
/-- A stable tape of `OrdA` plus a tape reached from an isolated tape of `OrdA` is in `FarA`. -/
theorem far_right (u : Wide.OrdA U) (s : Stable U) (h : Wide.OrdA (base++D)) (d : Isolated D) (w : Reaches (base++D) Q) :
    ∃ Z, Q = base++Z ∧ Isolated Z ∧ FarA (inflate U Z) := by
  obtain ⟨Z,e,r,_,i⟩ := Joint.lift_reach_sum (in_valid (c:=.ordA) u) s w (in_valid (c:=.ordA) h) d
  exact ⟨Z,e,i,_,sum_in (c:=.ordA) (by decide) u h s d,r⟩
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
