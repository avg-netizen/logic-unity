import LogicUnity.CrossRepo.LineagesEnclosure
import Proofs.N61.PureRestartCompare
import Proofs.N61.PureFirstArenaAlgorithm

/-!
# Splitting a least maximum at any pure cut

Generalizes the interval reassembly of Lineages N61 PureRestartSplit. The right
part may have its own rows, even if the cut is a limit.
-/

namespace LogicUnity.CrossRepo.Lineages

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open RnSerialCalibration (rows_le rows_refl hardWall_zero)
open RnAnFamily (rows1_between)
open RnBeyondCore RnBeyondCoreOmegaPowOmega
open scoped Ordinal Classical

noncomputable section

variable {x y z u v w a b t d : Ord} {F G : Finset Ord} {g : Ord → Ord} {R : Rows}
open RnBeyondCoreOmegaPowOmegaSq
variable {n k : ℕ}
open RnII3Canonical313 RnGeneralCoreHierarchy HeightWilkenTrace
open Proofs.Dec5.F (exists_firstStrictPair firstStrictPair_horizon)
open RnGeneralKappaRecursion
variable {r m : ℕ}
variable {L p q : Ord}
open Proofs.N56 (existsB existsB_spec forallB forallB_spec primrec_existsB primrec_forallB)
variable {c s i j : ℕ} {δ : Ord}

def tailRows (R : Rows) (t : Ord) : Rows := fun k x y => R k (t+x) (t+y)

def Cut (R : Rows) (t : Ord) := ∀ x < t, ¬ R 1 x t

theorem split_at_cut {R : Rows} (hR : presents (· ≤ 3) false R)
    (h : Cut R t) (hc : pattern 3 c) (δ : Ord) :
    canonicalValue 3 c≤t+δ ↔
      ∃ s≤size c, SafePatternCut c s ∧
        (0<s → canonicalValue 3 (intervalCode 3 c 0 s)<t) ∧
        (s<size c → FirstArenaFit (tailRows R t) δ (suffixCode 3 c s)) := by
  constructor
  · intro hB
    obtain ⟨w,hw,hW⟩ := (firstArenaFit_iff_value_le hR hc (t+δ)).2 hB
    obtain ⟨s,hs,hCut⟩ := cut_index_exists w hw.1 t
    refine ⟨s,hs,?_,?_,?_⟩
    · intro k hk hK i hi j hj hJ hr
      let i' : Fin (size c) := ⟨i,hi.trans_le hs⟩
      let j' : Fin (size c) := ⟨j,hJ⟩
      exact no_row_cross_at_pure_cut hR (by decide) h hK hk ((hCut i').1 hi)
        (le_of_not_gt (fun e => hj.not_gt ((hCut j').2 e))) (hw.2 k hk i' j' hr)
    · intro hs0
      have hP : pattern 3 (intervalCode 3 c 0 s) := intervalCode_pattern hc hs0 (by omega)
      apply (canonical_lt_iff_bounded_cover hR hP t).2
      obtain ⟨f,hf,hF⟩ := intervalCode_cover_restrict (by omega : 0+s≤size c) hw
      refine ⟨f,hf,fun i => ?_⟩
      obtain ⟨hi,hI⟩ := hF i
      rw [hI]
      apply (hCut _).1
      have hh : i.val<s := lt_of_lt_of_eq i.isLt (intervalCode_size 3 c 0 s)
      simpa only [Nat.zero_add] using hh
    · intro hS0

      let e (i : Fin (size (suffixCode 3 c s))) : Fin (size c) :=
        ⟨s+i.val,by have hh : i.val<size c-s := lt_of_lt_of_eq i.isLt (size_suffixCode 3 c s); omega⟩
      have hLeft (i : Fin (size (suffixCode 3 c s))) : t≤w (e i) :=
        le_of_not_gt (fun he => (show ¬(e i).val<s from Nat.not_lt.mpr (Nat.le_add_right _ _)) ((hCut _).2 he))
      let f (i : Fin (size (suffixCode 3 c s))) : Ord := w (e i)-t
      have he (i : Fin (size (suffixCode 3 c s))) : t+f i=w (e i) :=
        Ordinal.add_sub_cancel_of_le (hLeft i)
      refine ⟨f,⟨?_,?_⟩,fun i => (add_le_add_iff_left t).1 (by rw [he]; exact hW _)⟩
      · intro i j hij
        apply (add_lt_add_iff_left t).1
        rw [he,he]
        exact hw.1 (Nat.add_lt_add_left hij _)
      · intro k hk i j hr
        unfold tailRows
        rw [he,he]
        exact hw.2 k hk _ _ ((rel_suffixCode hk (lt_of_lt_of_eq i.isLt (size_suffixCode 3 c s)) (lt_of_lt_of_eq j.isLt (size_suffixCode 3 c s))).1 hr)
  · rintro ⟨s,hs,hSafe,hPrefix,hTail⟩
    let p := intervalCode 3 c 0 s
    let d := suffixCode 3 c s
    have hPsize : size p=s := intervalCode_size ..
    have hDsize : size d=size c-s := size_suffixCode ..
    have hL : ∃ f : Fin (size p)→Ord, covers R 3 p f ∧ ∀ i, f i<t := by
      by_cases hs0 : 0<s
      · exact (canonical_lt_iff_bounded_cover hR
          (intervalCode_pattern hc hs0 (by omega : 0+s≤size c)) t).1 (hPrefix hs0)
      · have e : size p=0 := by omega
        exact ⟨fun _ => 0,emptyCodeCover e,fun i => by have := i.isLt; omega⟩
    have hD : ∃ f : Fin (size d)→Ord, covers (tailRows R t) 3 d f ∧ ∀ i, f i≤δ := by
      by_cases hS0 : s<size c
      · exact hTail hS0
      · have e : size d=0 := by omega
        exact ⟨fun _ => 0,emptyCodeCover e,fun _ => zero_le⟩
    obtain ⟨u,hu,hU⟩ := hL
    obtain ⟨v,hv,hV⟩ := hD
    let l (i : Fin (size c)) (hI : i.val<s) : Fin (size p) := ⟨i.val,hPsize.symm ▸ hI⟩
    let r (i : Fin (size c)) (hI : s ≤ i.val) : Fin (size d) :=
      ⟨i.val-s,by rw [hDsize]; have := i.isLt; omega⟩
    let f (i : Fin (size c)) : Ord := if hi : i.val<s then u (l i hi) else t+v (r i (Nat.le_of_not_gt hi))
    have hFl (i : Fin (size c)) (hi : i.val<s) : f i=u (l i hi) := dif_pos hi
    have hFr (i : Fin (size c)) (hi : ¬i.val<s) : f i=t+v (r i (Nat.le_of_not_gt hi)) := dif_neg hi
    have hF : StrictMono f := by
      intro i j hij
      have hij' : i.val<j.val := hij
      by_cases hj : j.val<s
      · have hi := hij'.trans hj
        rw [hFl i hi,hFl j hj]
        exact hu.1 hij
      · rw [hFr j hj]
        by_cases hi : i.val<s
        · rw [hFl i hi]
          exact (hU _).trans_le le_self_add
        · rw [hFr i hi]
          apply (isNormal_add_right t).strictMono
          apply hv.1
          change i.val-s<j.val-s
          omega
    apply (firstArenaFit_iff_value_le hR hc (t+δ)).1
    refine ⟨f,⟨hF,?_⟩,fun i => ?_⟩
    · intro k hk i j he
      have hij : i≤j := pattern_index_le hc i.isLt j.isLt k hk he
      rcases Nat.eq_zero_or_pos k with rfl | hK
      · exact (hR.1 _ _).2 (hF.monotone hij)
      by_cases hj : j.val<s
      · have hi := (show i.val≤j.val from hij).trans_lt hj
        rw [hFl i hi,hFl j hj]
        apply hu.2 k hk
        apply (intervalCode_rel hk hi hj).2
        simpa only [Nat.zero_add] using he
      · rw [hFr j hj]
        by_cases hi : i.val<s
        · exact (hSafe k hk hK i.val hi j.val (Nat.le_of_not_gt hj) j.isLt he).elim
        · rw [hFr i hi]
          apply hv.2 k hk
          have eI := Nat.add_sub_of_le (Nat.le_of_not_gt hi)
          have eJ := Nat.add_sub_of_le (Nat.le_of_not_gt hj)
          apply (rel_suffixCode hk (lt_of_lt_of_eq (r i (Nat.le_of_not_gt hi)).isLt hDsize) (lt_of_lt_of_eq (r j (Nat.le_of_not_gt hj)).isLt hDsize)).2
          rwa [eI,eJ]
    · by_cases hi : i.val<s
      · rw [hFl i hi]
        exact (hU _).le.trans le_self_add
      · rw [hFr i hi]
        exact (isNormal_add_right _).monotone (hV _)

theorem split_shift (H : presents (· ≤ 3) false R) (l : Cut R t)
    (E : ∀ j ≤ 3, ∀ x y, tailRows R t j x y ↔ R j x y) (P : pattern 3 c) (δ : Ord) :
    canonicalValue 3 c ≤ t+δ ↔
      ∃ s ≤ size c, SafePatternCut c s ∧
        (0 < s → canonicalValue 3 (intervalCode 3 c 0 s) < t) ∧
        (s < size c → canonicalValue 3 (suffixCode 3 c s) ≤ δ) := by
  rw [split_at_cut H l P]
  refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun r => ?_
  rw [← firstArenaFit_iff_value_le H (suffixCode_pattern P r) δ]
  constructor
  · rintro ⟨f,⟨m,h⟩,u⟩
    exact ⟨f,⟨m,fun k v i j z => (E k v _ _).mp (h k v i j z)⟩,u⟩
  · rintro ⟨f,⟨m,h⟩,u⟩
    exact ⟨f,⟨m,fun k v i j z => (E k v _ _).mpr (h k v i j z)⟩,u⟩

theorem shift_cut (H : presents (· ≤ 3) false R) (l : Cut R (Order.succ t)) :
    ∀ j ≤ 3, ∀ x y, tailRows R (Order.succ t) j x y ↔ R j x y :=
  fun j v x y => pure_rows_shift_after_successor_cut H H (by decide) le_rfl t l y j v x

#print axioms split_at_cut
#print axioms split_shift
#print axioms shift_cut

end
end LogicUnity.CrossRepo.Lineages
