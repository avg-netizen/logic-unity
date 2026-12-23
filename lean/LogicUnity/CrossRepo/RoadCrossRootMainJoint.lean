import LogicUnity.CrossRepo.RoadCrossRootLeafRest
import LogicUnity.CrossRepo.RoadCrossRootOpsArith

/-!
# CROSS-ROOT: the main theorems on the joint classes

A part of `RoadCrossRootMain`, where the words are explained. Nothing new is proved: the proofs only apply the theorems named in them.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Main
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## 2. The joint class -/

section
open Calc.Gen
variable {P Q : Pat}

/-- **The search for `OrdZ`: it ends.** `askF k P` is a program; it searches to the depth `k` and answers a term, "no", or "depth not
enough" (`none`). On a valid tape with a rank every large depth is enough. No bound for the depth is computed. -/
theorem ordZ_search_ends (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (askF k P).isSome = true := (askF_halts v r).up

/-- **The search for `OrdZ`: yes.** If it answers a term, the tape is in the class and the term is its rank. No hypothesis on `P`. -/
theorem ordZ_search_yes {k : ℕ} {t : Ot} (h : askF k P = some (some t)) : OrdZ P ∧ HasRankRaw P t.val :=
  ⟨ordL_iff.mp (askF_in k h),(askF_sound k h).rank⟩

/-- **The search for `OrdZ`: no.** If it answers "no", the tape is not in the class. No hypothesis on `P`. -/
theorem ordZ_search_no {k : ℕ} (h : askF k P = some none) : ¬ OrdZ P := fun c => askF_ordL c.toL k h

/-- **Comparison on `OrdZ`.** Two tapes of the class have ranks, and `cmpZL` returns the order of these ranks. -/
theorem ordZ_compared (p : OrdZ P) (q : OrdZ Q) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpZL P Q p q).Compares x y := cmpZL_spec p q

/-- `OrdZ` is contained in `OrdK`. -/
theorem ordZ_in_ordK (h : OrdZ P) : OrdK P := h.toK

/-- **The search for `OrdK`: it ends.** `askB leafK k P` answers yes, no, or "depth not enough" (`none`). On a valid tape with a rank
every large depth is enough. No bound for the depth is computed. -/
theorem ordK_search_ends (v : Valid P) (r : Ranked P) : ∃ N, ∀ k, N ≤ k → (askB leafK k P).isSome = true := (askB_halts v r).up

/-- **The search for `OrdK`: yes and no are right**, on every tape. -/
theorem ordK_search_right {k : ℕ} {b : Bool} (h : askB leafK k P = some b) : b = true ↔ OrdK P := by
  cases b with
  | true => exact ⟨fun _ => cls_iff.mp (askB_in k h),fun _ => rfl⟩
  | false => exact ⟨(fun c => Bool.noConfusion c),fun c => absurd h (askB_cls (cls_iff.mpr c) k)⟩

/-- **Names on `OrdK`.** A tape of the class has a rank, and `nameOf` returns a name of it at the epsilon base. -/
theorem ordK_named (h : OrdK P) : ∃ x, HasRankRaw P x ∧ denotesE epsStep (nameOf P h) x := nameOf_spec h

/-- **Comparison on `OrdK`.** Two tapes of the class have ranks, and `cmpK` returns the order of these ranks. -/
theorem ordK_compared (p : OrdK P) (q : OrdK Q) :
    ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ (cmpK P Q p q).Compares x y := cmpK_spec p q

/-- **The ranks of `OrdZ`**: the values of the normal terms (`Nz`) over the well-formed descriptions in which every exponent occurs (`InZ`: it is
below `powerLimit` = ε_(ω^ω), or the rank of an attained description plus a natural number). On normal terms `inzB` decides `InZ` (`inzB_iff`). -/
theorem ordZ_rank_set : (∃ P, OrdZ P ∧ HasRankRaw P x) ↔ ∃ t : Compose.Te Ix, Nz t ∧ InZ t ∧ vl t = x := ordZ_ranks

/-- **A tape for every term**: `tapeZ t` is valid and has the value of `t` as its rank, for every term over the well-formed descriptions, also when
no tape of `OrdZ` has this rank. -/
theorem term_written (t : Compose.Te Ix) : Valid (tapeZ t) ∧ HasRankRaw (tapeZ t) (vl t) := tapeZ_rank t

/-- **Canonical tape in `OrdZ`: what.** For a tape `P` of `OrdZ` the value of `canonZ` is in `OrdZ` and has the same rank. The proof `p` is not used
in the run, which is the search for `OrdZ`; no bound for it is computed. -/
theorem canonZ_sound (p : OrdZ P) : OrdZ (canonZ P p) ∧ ∀ x, HasRankRaw P x ↔ HasRankRaw (canonZ P p) x :=
  ⟨canonZ_in p,fun _ => canonZ_rank p⟩

/-- **Canonical tape in `OrdZ`: uniqueness.** Two tapes of `OrdZ` have the same rank exactly if their canonical tapes are equal. The canonical tape is
not always the shortest one (`four_short` in `OpsEx`). -/
theorem canonZ_unique (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : x = y ↔ canonZ P p = canonZ Q q :=
  canonZ_iff p q hx hy

/-- **Sum, product and power of two tapes of `OrdZ`**, for all pairs: valid tapes with the ranks `x+y`, `x*y`, `x^y`. -/
theorem arithmetic (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    (Valid (plusZ P p Q q) ∧ HasRankRaw (plusZ P p Q q) (x+y)) ∧ (Valid (mulZ P p Q q) ∧ HasRankRaw (mulZ P p Q q) (x*y)) ∧
      (Valid (powZ P p Q q) ∧ HasRankRaw (powZ P p Q q) (x^y)) :=
  ⟨plusZ_rank p q hx hy,mulZ_rank p q hx hy,powZ_rank p q hx hy⟩

/-- **When the results stay in `OrdZ`**: the sum always; product and power exactly if some tape of `OrdZ` has the rank (`RankIn`). -/
theorem arithmetic_in (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) :
    OrdZ (plusZ P p Q q) ∧ (OrdZ (mulZ P p Q q) ↔ RankIn (x*y)) ∧ (OrdZ (powZ P p Q q) ↔ RankIn (x^y)) :=
  ⟨plusZ_in p q,(mulZ_iff p q hx hy).1,(powZ_iff p q hx hy).1⟩

/-- **The product in numbers.** For ranks `x`, `y` of tapes `P`, `Q` of `OrdZ`: `x*y` is a rank of `OrdZ` exactly if `x` is below `powerLimit`, or every
exponent `e` of the normal term of `Q` is finite or absorbs the leading exponent `a` of the term of `P` (`a+e = e`). -/
theorem product_rank (p : OrdZ P) (q : OrdZ Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : RankIn (x*y) ↔
    x < Calc.powerLimit ∨ ∀ e ∈ exps (termZ Q q), vl e < ω ∨ vl (Compose.Te.lead (termZ P p)) + vl e = vl e := mul_rank_iff p q hx hy

/-- **The power in numbers**, for a rank `x` of `OrdZ` with `powerLimit ≤ x`: `x^y` is a rank of `OrdZ` exactly if `y` is 0, 1, or the rank of an attained
description above `x`. For `x < powerLimit ≤ y` there is no such criterion here. -/
theorem power_rank (h : RankIn x) (l : Calc.powerLimit ≤ x) :
    RankIn (x^y) ↔ y = 0 ∨ y = 1 ∨ ∃ D : Desc, D.Ok ∧ Att D ∧ y = D.rank ∧ x < y := pow_rank_big h l

end

end LogicUnity.CrossRepo.RoadCrossRoot.Main
