import LogicUnity.CrossRepo.Wilken2021TSFull
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {Ω A B : ℕ → TSOrd} {t x y : TSOrd}
private theorem hullMove (s : ∀ i, A (i+1) = Ω (i+1)) {n m : ℕ} (h : 0 < m)
    {H g a b z} (p : Hull Ω n m H g a b z) : Hull A n m H g a b z := by
  induction p with
  | lowΩ l => exact .lowΩ (by cases m with | zero => omega | succ i => rwa [s])
  | lowβ l => exact .lowβ l
  | add _ _ i j => exact .add i j
  | high l u v _ i => exact .high l u (by rw [s]; exact v) i
  | self l _ i => exact .self l i

private theorem levelMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (h : 0 < m) (H) :
    collapseLevel Ω n m H = collapseLevel A n m H := by
  funext a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    rw [collapseLevel_eq,collapseLevel_eq (Ω := A)]
    refine (collapseStep_congr (fun _ _ => rfl) ih).trans ?_
    have E : ∀ b z, Hull Ω n m H (collapseLevel A n m H) a b z = Hull A n m H (collapseLevel A n m H) a b z :=
      fun _ _ => propext ⟨hullMove s h,hullMove (fun i => (s i).symm) h⟩
    simp only [collapseStep,Candidate,E,s]

private theorem thetaMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (h : 0 < m) :
    theta Ω n m = theta A n m := by
  rw [theta.eq_1,theta.eq_1 A]
  split
  · rw [levelMove s n m h]
    congr 1
    funext k
    split
    · rename_i l
      exact thetaMove s n k (h.trans l)
    · rfl
  · rfl
termination_by n-m

private theorem bigMove (s : ∀ i, A (i+1) = Ω (i+1)) (n k m : ℕ) (h : 0 < m) :
    bigTheta Ω n k m = bigTheta A n k m := by
  rw [bigTheta.eq_1,bigTheta.eq_1 A,thetaMove s n m h]
  split
  · rw [bigMove s n k (m+1) (by omega)]
  · rfl
termination_by n-m

private theorem supMove (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) :
    thetaSup Ω n (m+1) = thetaSup A n (m+1) := by
  unfold thetaSup
  exact congrArg iSup (funext fun k => bigMove s n k _ (by omega))

private theorem itMove (s : ∀ i, A (i+1) = Ω (i+1)) {n a b} (p : IT Ω B n a b) : IT A B n a b := by
  induction p with
  | par l => exact .par l
  | add l u v w z _ _ i j k => exact .add l u v w z j k i
  | @theta n k a b d _ i =>
    have R : thetaLimSup Ω (k+2) = thetaLimSup A (k+2) := by simp only [thetaLimSup,supMove s]
    simp only [thetaLim,limIndex,supMove s,thetaMove s _ (k+1) (Nat.succ_pos k)]
    exact .theta (R ▸ d) i

/-- The positive levels coincide. This also covers the unit base, without an epsilon
hypothesis on the lower ladder or an extra bound by the successor notation. -/
theorem muBase_between (ht : IsE1 t) (ex : IsEps x) (ey : IsEps y) (l : t < x) (d : x < y)
    (u : y < infOp t) : muBase t y = muBase x y := by
  have hx : IsE1 x := .inr ex
  have L := baseLadder ht
  have M := baseLadder hx
  have C : baseCard x = baseCard t := by
    have v := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp ((d.trans u).trans (infOp_lt_baseΩ_one ht)))
    exact le_antisymm (max_le (le_max_left _ _) v) (max_le_max le_rfl (card_le_card l.le))
  have s : ∀ i, baseΩ x (i+1) = baseΩ t (i+1) := by intro i; rw [baseΩ_succ,baseΩ_succ,C]
  have H := isTheta0_of_lt_oneInf L (principal_of_eps ey) (l.trans d).le (by rw [← infOp_eq_oneInf L ht]; exact u)
  have G := isTheta0_of_lt_oneInf M (principal_of_eps ey) d.le (by rw [← infOp_eq_oneInf M hx]; exact u.trans_le (infOp_mono_le ht hx l.le))
  have j := argD_trans L M s H G (l.trans d) d
  have r : iotaT (baseΩ t) (baseΩ y) = iotaT (baseΩ x) (baseΩ y) := by
    have z : IT (baseΩ t) (baseΩ y) = IT (baseΩ x) (baseΩ y) := by
      funext n a b
      exact propext ⟨itMove s,itMove (fun i => (s i).symm)⟩
    unfold iotaT
    rw [z]
  simp only [muBase,muOp,r,j,s 0]

#print axioms muBase_between
