import LogicUnity.CrossRepo.HeightWilkenTraceCompile
import LogicUnity.CrossRepo.RnWilken2018Independence
import LogicUnity.CrossRepo.HeightChainReachUpsilon

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

open HeightChainUpper (Stack Replay FreeSplit Pieces pieces compile)
open RnChainVeblenCube (chainValue)
open RnSerialCalibration (rows2_rows1)
open RnAnFamily (rows1_between)
open RnAllRowCore313 (rowTwo_between_of_rowOne)
open scoped Classical

variable {S U V : Finset O} {f g : O → O} {w z : O}
variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a : Trace}
variable {R : Rows} {A B : ℕ → O}

open Alexander313.Carlson (coreBound IsominimalOrdinalSet isominimal_core_iff_lt)
open RnWilken313 (rows presents_rows)
open RnCarlson313 (coord coord_le coord_covers)
open RnWilken2018Independence (packFinset pattern_packFinset coord_packFinset_eq)
open RnUnmarkedCore313 (isominimal_filter_le_of_hardWall carlsonHardWall_iff_wilken)
open HeightChainReachUpsilon (chainValue_lt_succ chainValue_hardWall coreBound_eq_iSup_chainValue)
open RnSerialCalibration (rows_refl rows_le hardWall_zero)

/-!
# Isominimality controls the distinguished coordinate

Zero is the sole point omitted from a positive play. Extend a replay
over zero as in `HeightChainUpperEnded`, keeping the specified positive
coordinate. On the core, the original rows agree with Carlson's rows,
so the minimality of the full vector applies to this replay.
-/

theorem replay_zero_mark (hR : presents (· ≤ 2) false R)
    (p : Replay R A B 0 (S.erase 0) 0 z f) :
    ∃ g : O → O, (∀ x : O, 0 < x → g x = f x) ∧ (∀ x ∈ S, g x ≤ z) ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → g x < g y) ∧
      ∀ k ≤ 2, ∀ x ∈ S, ∀ y ∈ S, R k x y → R k (g x) (g y) := by
  let g := fun x => if x = 0 then (0:O) else f x
  have a (x) (h : x ∈ S) (l : 0 < x) : x ∈ S.erase 0 := Finset.mem_erase.mpr ⟨l.ne',h⟩
  have t (x) (h : x ∈ S) (y) (m : y ∈ S) (l : x < y) :
      g x < g y ∧ (R 1 x y → R 1 (g x) (g y)) ∧ (R 2 x y → R 2 (g x) (g y)) := by
    have u := zero_le.trans_lt l
    rcases eq_or_ne x 0 with rfl|e
    · have w := hardWall_zero hR 0 le_rfl y l
      simp only [g,if_pos rfl,if_neg u.ne']
      exact ⟨(p.bounds _ (a _ m l)).1,fun q => (w q).elim,
        fun q => (w (rows2_rows1 hR q)).elim⟩
    simp only [g,if_neg e,if_neg u.ne']
    exact p.pairs x (a _ h (lt_of_le_of_ne zero_le (Ne.symm e))) y (a _ m u) l
  refine ⟨g,fun _ l => if_neg l.ne',?_,fun x h y m l => (t x h y m l).1,?_⟩
  · intro x h
    dsimp only [g]
    split
    · exact zero_le
    · rename_i e
      exact (p.bounds _ (a _ h (lt_of_le_of_ne zero_le (Ne.symm e)))).2
  intro k hk x h y m l
  rcases (rows_le hR hk l).eq_or_lt with rfl|xy
  · rcases Nat.eq_zero_or_pos k with rfl|v
    · exact (hR.1 _ _).mpr le_rfl
    exact rows_refl hR v hk _
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact (hR.1 _ _).mpr (t _ h _ m xy).1.le
  · exact (t _ h _ m xy).2.1 l
  · exact (t _ h _ m xy).2.2 l

theorem core_agreement : RnCarlson313.CoreAgreement rows := by
  intro k hk x y _ hy
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · exact presents_rows.1 x y
  · exact (RnCoreConverse313.agreement x y hy).1
  · exact (RnCoreConverse313.agreement x y hy).2

theorem pointed_minimal (hS : IsominimalOrdinalSet S)
    (small : ∀ w ∈ S, w < coreBound) (hx : x ∈ S) (pos : 0 < x)
    (p : Replay rows A B 0 (S.erase 0) 0 z f) (low : z < coreBound) :
    x ≤ f x := by
  have ne : S.Nonempty := ⟨x,hx⟩
  let d := packFinset S
  have hd : pattern 2 d := pattern_packFinset ne
  have hsz : size d = S.card := by simp [d,packFinset,size,Nat.unpair_pair]
  let j : Fin (size d) := Fin.cast hsz.symm ((S.orderIsoOfFin rfl).symm ⟨x,hx⟩)
  have eq : coord d j = x := by
    rw [coord_packFinset_eq ne hS j]
    simp [j]
  have mem (i : Fin (size d)) : coord d i ∈ S := by
    rw [coord_packFinset_eq ne hS i]
    exact Subtype.property _
  obtain ⟨g,e,b,m,r⟩ := replay_zero_mark presents_rows p
  have cov := coord_covers hd
  have cv : covers RnCarlson313.rows 2 d (g ∘ coord d) := by
    refine ⟨fun i j l => m _ (mem i) _ (mem j) (cov.1 l), ?_⟩
    intro k hk i j h
    have a := (core_agreement k hk _ _ (small _ (mem i)) (small _ (mem j))).mpr
      (cov.2 k hk i j h)
    exact (core_agreement k hk _ _ ((b _ (mem i)).trans_lt low) ((b _ (mem j)).trans_lt low)).mp
      (r k hk _ (mem i) _ (mem j) a)
  have l := coord_le hd cv j
  rw [Function.comp_apply, eq,e _ pos] at l
  exact l

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.replay_zero_mark
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.pointed_minimal

