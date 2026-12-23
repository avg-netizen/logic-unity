import LogicUnity.CrossRepo.RoadCrossRootOpsHighV
/-!
# CROSS-ROOT: maps of rows between tapes below `C`, with rows `V`

* **`lift_rank_V`**: a map of rows from `P` to `Q` gives rank `P` ≤ rank `Q`, except for `VStep P Q`.
* **`vstep_rank`**: for `VStep P Q` the rank of `Q` is at most that of `P`.
* **`lift_rank_noV`**: rows `V` in `Q` do no harm if `P` has none.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Shape (Kd NestL LiftL NestEmb LiftEmb NoV HL dep num VStep kdAt)
open Shape.Kd
open Nest (Lx)
variable {x y z θ : O} {i j k m n b c s t W : ℕ} {P Q U : Pat} {g h : ℕ → Kd}

/-- **Maps of rows and the rank below `C`, with rows `V`.** The only exception is `VStep P Q`. -/
theorem lift_rank_V (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (l : x < coreBound) (H : LiftEmb P Q) (nv : ¬ VStep P Q) : x ≤ z := by
  by_contra! c
  obtain ⟨b,y,ry,ly⟩ := cover_lt l
  obtain ⟨g,n,rfl,T⟩ := lift_of ry hP r ly
  obtain ⟨N,wP,wu⟩ := CNam.cone_two hP hQ
  obtain ⟨hN,_⟩ := rootAt epsilon_jump N
  obtain ⟨_,rN⟩ := hN.ranked
  obtain ⟨h,m,rfl,T',q⟩ := T.reach (cone_chain (raw_calls_accessible rN) hN wu wP r' r c)
  rcases q with ⟨rfl,rfl⟩|q
  · exact c.ne' (hasRankRaw_unique r r')
  · rcases Shape.LiftL.lx_cases T.nest T'.nest q with q|q
    · exact T'.not_liftc T.nest H q
    · exact nv ((Shape.vstep_iff T.nest.tame.good T'.nest.tame.good).mpr q)
/-- **In the exception the rank does not grow.** -/
theorem vstep_rank (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (l : z < coreBound) (H : VStep P Q) : z ≤ x := by
  by_contra! c
  obtain ⟨b,y,ry,ly⟩ := cover_lt l
  obtain ⟨h,m,rfl,T'⟩ := lift_of ry hQ r' ly
  obtain ⟨N,wP,wu⟩ := CNam.cone_two hP hQ
  obtain ⟨hN,_⟩ := rootAt epsilon_jump N
  obtain ⟨_,rN⟩ := hN.ranked
  obtain ⟨g,n,rfl,T,q⟩ := T'.reach (cone_chain (raw_calls_accessible rN) hN wP wu r r' c)
  rcases q with ⟨rfl,rfl⟩|q
  · exact c.ne (hasRankRaw_unique r r')
  · have q' := Shape.VSt.lx T.nest T'.nest ((Shape.vstep_iff T.nest.tame.good T'.nest.tame.good).mp H)
    obtain ⟨k,k1,kn,_,q⟩ := q.trans q'
    rcases q with q|q <;> omega
/-- **Rows `V` in the second tape do no harm if the first tape has none.** -/
theorem lift_rank_noV (hP : InCh P) (hQ : InCh Q) (r : HasRankRaw P x) (r' : HasRankRaw Q z) (l : x < coreBound) (v : NoV P) (H : LiftEmb P Q) : x ≤ z :=
  lift_rank_V hP hQ r r' l H fun h => v P.length (by omega) h.1 h.2.2.2.1
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lift_rank_V
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.vstep_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.lift_rank_noV
