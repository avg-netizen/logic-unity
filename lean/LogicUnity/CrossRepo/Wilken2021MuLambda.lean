import LogicUnity.CrossRepo.Wilken2021MuChi
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
variable {Ω A : ℕ → Ordinal.{0}} {i n k : ℕ} {x y : Ordinal.{0}}
private theorem hullUpper (s : ∀ i, A (i+1) = Ω (i+1)) (p : 0 < i)
    (h : ∀ k, i < k → k < n → theta A n k = theta Ω n k)
    (r : ∀ z < x, theta A n i z = theta Ω n i z) {a : Ordinal.{0}}
    (t : Hull A n i (theta A n) (theta A n i) x y a) : Hull Ω n i (theta Ω n) (theta Ω n i) x y a := by
  induction t with
  | lowΩ l => cases i with
    | zero => omega
    | succ i => exact .lowΩ (l.trans_eq (s i))
  | lowβ l => exact .lowβ l
  | add _ _ a b => exact .add a b
  | @high k z l u d _ a => rw [h k l u]; exact .high l u (d.trans_eq (s _)) a
  | self l _ a => rw [r _ l]; exact .self l a

private theorem thetaUpper (s : ∀ i, A (i+1) = Ω (i+1)) (p : 0 < i) (l : i < n) :
    theta A n i = theta Ω n i := by
  induction i using Nat.strong_decreasing_induction with
  | base => exact ⟨n,fun _ h _ g => (h.asymm g).elim⟩
  | step i ih =>
    have h : ∀ k, i < k → k < n → theta A n k = theta Ω n k := by
      intro k hk kn
      exact ih k hk (by omega) kn
    funext x
    induction x using WellFoundedLT.induction with
    | ind x r =>
      have w : ∀ y, Hull A n i (theta A n) (theta A n i) x y = Hull Ω n i (theta Ω n) (theta Ω n i) x y := by
        intro y
        funext a
        exact propext ⟨hullUpper s p h r, hullUpper (fun j => (s j).symm) p
          (fun k b c => (h k b c).symm) (fun z hz => (r z hz).symm)⟩
      rw [theta_eq_step l,theta_eq_step (Ω := Ω) l]
      simp only [collapseStep,Candidate,s,w]

variable (L : Ladder Ω) (M : Ladder A) (s : ∀ i, A (i+1) = Ω (i+1))
include L M s
private theorem upperSupLe (p : 0 < i) (l : i < n) : thetaSup A n i ≤ thetaSup Ω n i := by
  by_contra! g
  have a := (T_iff_lt_thetaSup M l (g.trans (thetaSup_lt M l))).mpr g
  unfold T C at a
  have b := hullUpper s p (fun k h u => thetaUpper s (p.trans h) u)
    (fun _ _ => congrFun (thetaUpper s p l) _) a
  rw [s (i+1)] at b
  exact (lt_irrefl _) ((T_iff_lt_thetaSup L l (thetaSup_lt L l)).mp b)

theorem mu_upper_theta (p : 0 < i) : thetaLim A i = thetaLim Ω i := by
  have r : ∀ j, thetaSup A (j+i+2) (i+1) = thetaSup Ω (j+i+2) (i+1) := fun _ =>
    le_antisymm (upperSupLe L M s (Nat.zero_lt_succ _) (by omega))
      (upperSupLe M L (fun j => (s j).symm) (Nat.zero_lt_succ _) (by omega))
  funext x
  unfold thetaLim limIndex
  simp only [r]
  exact congrFun (thetaUpper s p (by omega)) _

omit M s in
private theorem chiLog (e : ω ^ Ω 0 = Ω 0) (l : x < Ω 1) : chi Ω (logend x) = chi Ω x := by
  by_cases h : x = 0
  · rw [logend_eq_zero_iff.mpr (.inl h), h]
  rw [chi_tEnd L h]
  unfold tEnd
  rw [← opow_logend h,chi_opow L e ((logend_le_self _).trans_lt l)]

omit M s in
private theorem zetaRead (e : ω ^ Ω 0 = Ω 0) (v : zetaDeg A x ≠ 0) (l : argE A x < Ω 1) :
    chi Ω (arg0 A x) = chi Ω (zetaDeg A x) := by
  have w : zetaDeg A x = logend (argE A x) := by
    unfold zetaDeg at *
    split <;> simp_all
  have u : argE A x ≠ 0 := fun r => v (w.trans (logend_eq_zero_iff.mpr (.inl r)))
  rw [w,chiLog L e l,← argD_add_argE x,chi_add L _ u]

variable (e : ω ^ Ω 0 = Ω 0) (t : IsTheta0 Ω (A 0)) (d : argD Ω (A 0) ≠ 0)
include e t d
private theorem readZero (l : A 0 < x) (h : x < alphaPlus Ω (A 0)) (p : IsPrincipal (· + ·) x) :
    chi Ω x = if zetaDeg A x = 0 then chi Ω (argD A x) else chi Ω (arg0 A x) := by
  obtain ⟨u,v⟩ := theta_trans L M s t d l h p
  have g := (eps_of_argD_ne_zero L t d).2.trans l
  have z := zetaDeg_trans L M s e t d l h p
  rw [chi_of_isTheta0 L u g,z,argD_trans L M s u v g l]
  split
  · rfl
  · rename_i a
    rw [zetaRead L e (show zetaDeg Ω x ≠ 0 by rw [z]; exact a) ((argE_lt_self L u).trans u.2.2.2),z,
      zetaRead L e a ((argE_lt_self M v).trans u.2.2.2)]

#print axioms mu_upper_theta
