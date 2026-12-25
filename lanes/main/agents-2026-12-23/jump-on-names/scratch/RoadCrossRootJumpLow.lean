import LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite
/-!
# CROSS-ROOT: starting tapes for index runs, below φ(ω,φ(ω,0))

* **`spine_below`**: for every epsilon number ε_a < φ(ω,φ(ω,0)) there is a block W of rank ε_d with d ≤ a < d+ε_d such that `W ++ segK 0 W (slot W)` (W, then its own copy on one stub row) is in place below `factorRows`.

These are the tapes before the last index run in `GeminiCrossRootEpsTransfinite` (by Gemini; statements read by us, N:integrate-gemini-4); its lemmas `seq_atom_seg_place`, `seq_feed_seg_place`, `stepOmPure_segK_place`, `stepEmit_complete` are used as they stand.
Existence only; nothing is said from φ(ω,φ(ω,0)) on.
-/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace LogicUnity.CrossRepo.RoadCrossRoot.JumpLow

open Ordinal
open LogicUnity.TrackA hiding phiOmega
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack
open BOPath.Above.Product hiding feed
open LogicUnity.CrossRepo.RoadCrossRoot
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Comp RoadCrossRoot.Open
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab RoadCrossRoot.Compose.EpsLow
open RoadCrossRoot.Compose.EpsZeta
open RoadCrossRoot.Calc.Gen
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open GeminiCrossRootFreeBaseVeblen
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
open GeminiCrossRootEpsTransfinite

/-- A starting tape for ε_a, in place below `factorRows`. -/
def Low (a : O) : Prop := ∃ W d, Block W (ε_ d) ∧ d ≤ a ∧ a < d+ε_ d ∧ InPlace factorRows (W ++ segK 0 W (slot W))

/-- The stairs from one value of a level to the next. -/
theorem stairs (k : ℕ) {d a : O} (hlo : fVeb (k+1) d ≤ ε_ a) (hhi : ε_ a < fVeb (k+1) (d+1)) :
    ∃ j, fVeb k (stairK k (fVeb (k+1) d) j) ≤ ε_ a ∧ ε_ a < fVeb k (stairK k (fVeb (k+1) d) j + fVeb k (stairK k (fVeb (k+1) d) j)) := by
  classical
  have hex : ∃ j : ℕ, ε_ a < fVeb k (stairK k (fVeb (k + 1) d) j) := by
    rw [← iSup_fVeb_stairK_succ k d] at hhi
    exact (Ordinal.lt_iSup_iff.mp hhi).imp' (fun m => 2^(m+1)) fun _ h => h
  have h1 := Nat.find_spec hex
  rcases q : Nat.find hex with _|j
  · rw [q,stairK_zero,fVeb_fix] at h1; exact absurd hlo h1.not_ge
  · refine ⟨j,not_lt.mp (Nat.find_min hex (by omega)),?_⟩
    rwa [q,stairK_succ] at h1

theorem start : ∀ (k : ℕ) {W : Pat} {c a : O}, Block W (fVeb k c) → 0 < W.length → InPlace factorRows (W ++ segK k W (slot W)) →
    fVeb k c ≤ ε_ a → ε_ a < fVeb k (c+fVeb k c) → Low a
  | 0,W,c,a,h,_,p,lo,hi => ⟨W,c,h,(fVeb_normal 0).strictMono.le_iff_le.mp lo,(fVeb_normal 0).strictMono.lt_iff_lt.mp hi,p⟩
  | k+1,W,c,a,h,l,p,lo,hi => by
    obtain ⟨y,y1,l1,l2⟩ := veb_interval (k+1) lo hi (fVeb_isSuccLimit (k+1) c)
    obtain ⟨_,_,U,_,hU,lU,pU⟩ := stepEmit_complete h l p ((lt_add_one y).trans_le y1)
    rw [← add_assoc] at l2
    obtain ⟨j,m1,m2⟩ := stairs k l1 l2
    exact start k (seq_feed_rank k hU lU j) (by simp only [Product.sequence, List.length_append]; omega) (seq_feed_seg_place k hU lU pU j) m1 m2

theorem low_phiOmega {a : O} (hi : ε_ a < phiOmega) : Low a := by
  classical
  have hex : ∃ m : ℕ, ε_ a < fVeb m 0 := Ordinal.lt_iSup_iff.mp hi
  have h1 := Nat.find_spec hex
  rcases q : Nat.find hex with _|k
  · rw [q] at h1; exact absurd ((fVeb_normal 0).monotone zero_le) h1.not_ge
  have h0 : fVeb k 0 ≤ ε_ a := not_lt.mp (Nat.find_min hex (by omega))
  rw [q,← iSup_fVeb_stairK_zero k] at h1
  have hexj : ∃ j : ℕ, ε_ a < fVeb k (stairK k 0 j) := (Ordinal.lt_iSup_iff.mp h1).imp' (fun n => 2^(n+1)-1) fun _ h => h
  have h2 := Nat.find_spec hexj
  rcases r : Nat.find hexj with _|j
  · rw [r,stairK_zero] at h2; exact absurd h0 h2.not_ge
  rw [r,stairK_succ] at h2
  exact start k (seq_atom_rank k j) (by simp only [Product.sequence, List.length_append, atomRows, List.length_singleton]; omega)
    (seq_atom_seg_place k j) (not_lt.mp (Nat.find_min hexj (by omega))) h2

/-- **Starting tapes below φ(ω,φ(ω,0)).** -/
theorem spine_below {a : O} (hi : ε_ a < phiOmTop) : Low a := by
  rcases lt_or_ge (ε_ a) phiOmega with h|h
  · exact low_phiOmega h
  have hlo' : fVebOm 0 ≤ ε_ a := by rwa [fVebOm_zero]
  have hhi' : ε_ a < fVebOm (0 + phiOmega) := by simpa [phiOmTop] using hi
  obtain ⟨y, hy1, lo, h2⟩ := vebOm_interval hlo' hhi' phiOmega_isSuccLimit
  rw [zero_add] at lo h2
  have hylt : y < fVebOm 0 := by rw [fVebOm_zero]; exact (lt_add_one y).trans_le hy1
  obtain ⟨_, _, U, _, hU, lU, pU⟩ := stepEmitOm_complete omegaBase_rank (by decide) omegaBase_seg_place hylt
  rw [zero_add] at hU
  rw [← iSup_fVeb_double_fVebOm y] at h2
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp h2
  refine start k (c:=fVebOm y) (by rwa [fVeb_fix_fVebOm]) lU (stepOmPure_segK_place k hU lU pU) (by rwa [fVeb_fix_fVebOm]) (by rwa [fVeb_fix_fVebOm])
end LogicUnity.CrossRepo.RoadCrossRoot.JumpLow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.JumpLow.spine_below
