import LogicUnity.CrossRepo.LineagesRepetition
import Proofs.N61.PureExtendedLimitRows

/-!
# Pure restart with constant incoming rows through a bounded interval

The matrix and three-round game arguments adapt Lineages N61 PureTailCoordinates,
PureTailForward and PureSuccessorReset. The crossing case now allows nonempty rows.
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

/-- All old vertices see the tail uniformly in each positive row. -/
def Flat (R : Rows) (K : ℕ) (t b : Ord) :=
  ∀ k, 1 ≤ k → k ≤ K → ∀ x < t, ∀ y z, t ≤ y → t ≤ z → y < t+b → z < t+b →
    (R k x y ↔ R k x z)

theorem flat_agree {R S : Rows} {K : ℕ}
    (hR : presents (· ≤ K) false R) {t b : Ord}
    (hT : Flat R K t b)
    (hShift : ∀ j≤K, ∀ u v, v<b → (R j (t+u) (t+v) ↔ S j u v))
    {n : ℕ} {x y u v : ℕ→Ord}
    (hy : ∀ i<n, x i<t+b ∧ y i<t+b)
    (hAlign : TailAligned t n x y u v)
    (hAgree : AgreeMatrices S K false n u v) :
    AgreeMatrices R K false n x y := by
  have hLe (i j : ℕ) (hi : i<n) (hj : j<n) : x i≤x j ↔ y i≤y j := by
    rcases hAlign i hi with ⟨hI,hX⟩|⟨hXI,hYI⟩ <;> rcases hAlign j hj with ⟨hJ,hY⟩|⟨hXJ,hYJ⟩
    · rw [hX,hY]
    · rw [hX,hXJ,hYJ]
      exact iff_of_true (hI.le.trans le_self_add) (hI.le.trans le_self_add)
    · rw [hXI,hYI,hY]
      exact iff_of_false (hJ.trans_le le_self_add).not_ge (hJ.trans_le le_self_add).not_ge
    · rw [hXI,hYI,hXJ,hYJ,add_le_add_iff_left,add_le_add_iff_left]
      exact hAgree (.le i j) ⟨hi,hj⟩
  have hRows (k i j : ℕ) (hk : k≤K) (hi : i<n) (hj : j<n) :
      R k (x i) (x j) ↔ R k (y i) (y j) := by
    rcases Nat.eq_zero_or_pos k with rfl|hP
    · exact (hR.1 _ _).trans ((hLe i j hi hj).trans (hR.1 _ _).symm)
    rcases hAlign i hi with ⟨hI,hX⟩|⟨hXI,hYI⟩ <;> rcases hAlign j hj with ⟨hJ,hY⟩|⟨hXJ,hYJ⟩
    · rw [hX,hY]
    · rw [hX,hXJ,hYJ]
      exact hT k hP hk _ hI _ _ le_self_add le_self_add
        (hXJ ▸ (hy j hj).1) (hYJ ▸ (hy j hj).2)
    · rw [hXI,hYI,hY]
      exact iff_of_false (fun h => (hJ.trans_le le_self_add).not_ge (presented_row_le hR hk h))
        (fun h => (hJ.trans_le le_self_add).not_ge (presented_row_le hR hk h))
    · have hu : u j<b := (add_lt_add_iff_left t).mp (hXJ ▸ (hy j hj).1)
      have hv : v j<b := (add_lt_add_iff_left t).mp (hYJ ▸ (hy j hj).2)
      rw [hXI,hYI,hXJ,hYJ,hShift k hk _ _ hu,hShift k hk _ _ hv]
      simpa only [Matrix.eval,hk,true_and] using hAgree (.row k i j) ⟨hi,hj⟩
  intro p hp
  induction p with
  | eqn i j =>
    exact ⟨fun he => le_antisymm ((hLe i j hp.1 hp.2).mp he.le) ((hLe j i hp.2 hp.1).mp he.ge),
      fun he => le_antisymm ((hLe i j hp.1 hp.2).mpr he.le) ((hLe j i hp.2 hp.1).mpr he.ge)⟩
  | le i j => exact hLe i j hp.1 hp.2
  | row k i j =>
    by_cases hk : k≤K
    · exact and_congr_right (fun _ => hRows k i j hk hp.1 hp.2)
    · simp [Matrix.eval,hk]
  | add i j l => simp [Matrix.eval]
  | neg p ih => exact (ih hp).not
  | conj p q ih ih' => exact and_congr (ih hp.1) (ih' hp.2)

theorem append_flat {R S : Rows} {K j : ℕ}
    (hR : presents (· ≤ K) false R) {t a b : Ord}
    (ha : 0<a) (hab : a≤b) (hT : Flat R K t b)
    (hShift : ∀ k≤K, ∀ u v, v<b → (R k (t+u) (t+v) ↔ S k u v))
    (hG : RankGame j S K false a b) :
    RankGame j R K false (t+a) (t+b) := by
  intro n m l r hl hr v w hv hw
  have hb := ha.trans_le hab
  let vS (i : ℕ) := tailErase t (v i)
  let wS (i : Fin m) := tailErase t (w i)
  obtain ⟨fS,hfS,hF⟩ := hG n m l r hl hr vS wS
    (fun i hi => tailErase_lt ha (hv i hi)) (fun i => tailErase_lt hb (hw i))
  let f (i : Fin m) := tailReplace t (w i) (fS i)
  have hf (i : Fin m) : f i<t+a := tailReplace_lt ha (hfS i)
  refine ⟨f,hf,fun u hu => ?_⟩
  let uS (i : Fin l) := tailErase t (u i)
  obtain ⟨gS,hgS,hU⟩ := hF uS (fun i => tailErase_lt ha (hu i))
  let g (i : Fin l) := tailReplace t (u i) (gS i)
  have hg (i : Fin l) : g i<t+b := tailReplace_lt hb (hgS i)
  refine ⟨g,hg,fun z hz => ?_⟩
  let zS (i : Fin r) := tailErase t (z i)
  obtain ⟨qS,hqS,hE⟩ := hU zS (fun i => tailErase_lt hb (hz i))
  let q (i : Fin r) := tailReplace t (z i) (qS i)
  have hq (i : Fin r) : q i<t+a := tailReplace_lt ha (hqS i)
  refine ⟨q,hq,?_⟩
  have hN : TailAligned t n v v vS vS := fun i _ => tailPair_self_erased t (v i)
  have hM := tailAligned_push hN
    (fun (i : Fin m) => (tailReplacement_pair t (w i) (fS i)).symm)
  have hL := tailAligned_push hM
    (fun (i : Fin l) => tailReplacement_pair t (u i) (gS i))
  have hR' := tailAligned_push hL
    (fun (i : Fin r) => (tailReplacement_pair t (z i) (qS i)).symm)
  have hI : t+a≤t+b := (isNormal_add_right t).monotone hab
  have hLow : ∀ i<r+(l+(m+n)), push r q (push l u (push m f v)) i<t+b :=
    push_below (push_below (push_below (fun i hi => (hv i hi).trans_le hI)
      (fun i => (hf i).trans_le hI)) (fun i => (hu i).trans_le hI))
      (fun i => (hq i).trans_le hI)
  have hUp : ∀ i<r+(l+(m+n)), push r z (push l g (push m w v)) i<t+b :=
    push_below (push_below (push_below (fun i hi => (hv i hi).trans_le hI) hw) hg) hz
  exact flat_agree hR hT hShift (fun i hi => ⟨hLow i hi,hUp i hi⟩) hR' hE

theorem shift_step {R S : Rows} {K : ℕ}
    (hR : presents (· ≤ K) false R) (hS : presents (· ≤ K) false S) (hK : K≤3)
    {θ b : Ord} (hT : Flat R K (Order.succ θ) b)
    (hShift : ∀ k ≤ K, ∀ x y, y < b → (R k (Order.succ θ + x) (Order.succ θ + y) ↔ S k x y)) :
    ∀ j ≤ K, ∀ a, R j (Order.succ θ+a) (Order.succ θ+b) ↔ S j a b := by
    intro j hj a
    let t := Order.succ θ
    have hreg := (isNormal_add_right t).strictMono
    rcases Nat.eq_zero_or_pos j with rfl|hpos
    · exact (hR.1 _ _).trans (hreg.le_iff_le.trans (hS.1 _ _).symm)
    by_cases hab : a≤b
    · by_cases he : a=b
      · subst a
        exact iff_of_true (row_reflexive hR hpos hj _) (row_reflexive hS hpos hj _)
      have hal := lt_of_le_of_ne hab he
      constructor
      · intro h
        have hG := ((row_iff_rankGame hR hpos hj (hj.trans hK) _ _).mp h).2
        exact (row_iff_rankGame hS hpos hj (hj.trans hK) _ _).mpr
          ⟨hab,rankGame_remove_successor_prefix hab hShift hG⟩
      · intro h
        have ha := (strict_row_source_isLimit hS hpos hj hal h).bot_lt
        have hG := ((row_iff_rankGame hS hpos hj (hj.trans hK) _ _).mp h).2
        exact (row_iff_rankGame hR hpos hj (hj.trans hK) _ _).mpr
          ⟨hreg.monotone hab,append_flat hR ha hab hT hShift hG⟩
    · exact iff_of_false (fun h => hab (hreg.le_iff_le.mp (presented_row_le hR hj h)))
        (fun h => hab (presented_row_le hS hj h))

theorem shift_flat {K : ℕ} (H : presents (· ≤ K) false R) (p : K ≤ 3)
    {θ : Ord} (h : Flat R K (Order.succ θ) b) :
    ∀ y ≤ b, ∀ j ≤ K, ∀ x, R j (Order.succ θ+x) (Order.succ θ+y) ↔ R j x y := by
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro l
    exact shift_step H H p
      (fun k i u x a m n c d' f g => h k i u x a m n c d'
        (f.trans_le (add_le_add_right l _)) (g.trans_le (add_le_add_right l _)))
      (fun k i x z f => ih z f (f.le.trans l) k i x)

#print axioms append_flat
#print axioms shift_step
#print axioms shift_flat

end
end LogicUnity.CrossRepo.Lineages
