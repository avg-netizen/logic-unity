import LogicUnity.CrossRepo.CodexRecoverFifth

/-!
# Recovery for the sixth left power against the composition square

Pointwise agreement below an ordinal lifts through application up to the
image of that ordinal. This gives an exact formula for the sixth power on
the lower interval. Its values above that interval are strictly dominated
by the composition square.
-/

namespace LogicUnity.CrossRepo.CodexRecoverSixth

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open GeminiRecoverKappaShiftCoinc GeminiRecoverUnrelatedMovers2 GeminiRecoverAtlasSix
open GeminiRecoverLeftPowCompBounds hiding cp
open CodexRecoverOrdinal CodexRecoverFifth
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "N" => num (universeAlgebra ho)
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)
local notation "κ" => kappa (universeAlgebra ho)
local notation "F" => EmbeddingAlgebra.act (universeAlgebra ho)
local notation "H" => horizon ho

private theorem form_agree :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ u : Space o, belongs (y ()) u → objMem u (p 2) →
        ∃ w, Hierarchy.read (p 0) u = w ∧ Hierarchy.read (p 1) u = w) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
  apply Form.exObj
  exact Form.conj (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    (Form.value (Sum.inl (Sum.inl 1)) (Sum.inl (Sum.inr ())) (Sum.inr ()))

/-- Agreement of two ordinal actions below a cut implies agreement of
their images all the way to the image of the cut. -/
theorem app_agree_below (a b c : Self ho) {r : O} (h : ∀ t : O, t < r → F b t = F c t)
    {x : O} (hx : x < F a r) : F ((Alg).app a b) x = F ((Alg).app a c) x := by
  obtain ⟨B,hB⟩ := Horizon.code b.val r
  obtain ⟨C,hC⟩ := Horizon.code c.val r
  have base : ∀ u : Space o, belongs (hierarchy o) u → objMem u (levels o r) →
      ∃ w, Hierarchy.read B u = w ∧ Hierarchy.read C u = w := by
    intro u hu hur
    obtain ⟨t,rfl⟩ := in_hierarchy.mp hu
    refine ⟨levels o (F b t), (hB _ hur).trans (Horizon.point_index b.val _).symm, ?_⟩
    rw [h t (level_lt.mp hur)]
    exact (hC _ hur).trans (Horizon.point_index c.val _).symm
  have step := (Strong.form a.prop (form_agree (o := o)) ![B,C,levels o r]).mp base
  have hx' : objMem (levels o x) (a.val.val (levels o r)) := by
    change (H).inside ((H).point x) (a.val.val ((H).point r))
    rw [← Horizon.point_index]
    exact level_lt.mpr hx
  obtain ⟨w,hb,hc⟩ := step (levels o x) (in_hierarchy.mpr ⟨x,rfl⟩) hx'
  apply (levels o).injective
  have hb' : (Horizon.dot a.val b.val).val (levels o x) = w :=
    (Horizon.represented a.val b.val r B hB _ (level_lt.mpr hx)).symm.trans hb
  have hc' : (Horizon.dot a.val c.val).val (levels o x) = w :=
    (Horizon.represented a.val c.val r C hC _ (level_lt.mpr hx)).symm.trans hc
  exact (Horizon.point_index (Horizon.dot a.val b.val) _).trans
    (hb'.trans (hc'.symm.trans (Horizon.point_index (Horizon.dot a.val c.val) _).symm))

theorem app_below (a b : Self ho) {x : O} (hx : x < (Alg).crit a) :
    F ((Alg).app a b) x = F a (F b x) :=
  (congrArg (F ((Alg).app a b)) ((Alg).crit_fix a x hx).symm).trans ((Alg).act_app a b x)

/-- A local analogue of left distributivity with an unmodified last
argument. Its permitted interval depends only on the named endpoints. -/
theorem app_app_below (a b c : Self ho) {r : O} (hr : F c r ≤ (Alg).crit a)
    {x : O} (hx : x < (Alg).crit a) (hy : x < F ((Alg).app a b) r) :
    F ((Alg).app ((Alg).app a b) c) x = F a (F ((Alg).app b c) x) := by
  have he (t : O) (ht : t < r) : F c t = F ((Alg).app a c) t := by
    have hu := ((Alg).act_strictMono c ht).trans_le hr
    rw [app_below a c (((Alg).act_strictMono c).le_apply.trans_lt hu),
      (Alg).crit_fix a _ hu]
  rw [app_agree_below _ _ _ he hy, ← (Alg).ld]
  exact app_below _ _ hx

theorem fifth_one (z : Self ho) : F (N z 5) (κ z 1) = γ z 3 := by
  have hu : κ z 1 < (Alg).crit (N z 4) := by
    change κ z 1 < γ z 2
    rw [two_eq]
    exact GeminiRecoverCompCoinc.kappa_strictMono z (by decide)
  have e : F (N z 4) (κ z 2) = γ z 3 := by rw [← two_eq,act_num_four_gamma_two]
  exact (app_below _ z hu).trans e

theorem sixth_below (z : Self ho) {x : O} (hx : x < κ z 2) :
    F (N z 6) x = F (N z 4) (F (N z 2) x) := by
  have h₂ : κ z 2 = (Alg).crit (N z 4) := (two_eq z).symm
  have hu : x < F (N z 5) (κ z 1) := by
    rw [fifth_one]
    exact hx.trans (by rw [← two_eq]; exact RealizeAbstractTables.strict Alg z (by decide))
  exact app_app_below (N z 4) z z (r := κ z 1) h₂.le (hx.trans_eq h₂) hu

theorem sixth_below_ne (z : Self ho) {x : O} (hx : κ z 0 ≤ x) (hu : x < κ z 2) :
    F (N z 6) x ≠ F z (F z x) := by
  rw [sixth_below z hu, ← three_two z x]
  intro eq
  obtain ⟨_,he⟩ := (act_app_eq_act_iff (N z 3) z _ _).mp eq
  obtain ⟨h₁,h₂⟩ := (act_app_eq_act_iff z z x _).mp he.symm
  have ex : F (N z 2) x = F z x := he.symm.trans (congrArg (F z) (h₁.trans h₂).symm)
  have fx : x < (Alg).crit (N z 4) := hu.trans_eq (two_eq z).symm
  apply fifth_below z hx hu
  exact (app_below _ z fx).trans
    ((congrArg (F (N z 4)) ex.symm).trans (eq.trans (three_two z x)))

#print axioms app_agree_below
#print axioms app_app_below
#print axioms sixth_below_ne

/-- The sixth power moves the third orbit point strictly below the fourth. -/
theorem sixth_three (z : Self ho) : F (N z 6) (κ z 3) < κ z 4 := by
  have lo : mu z ≤ adj z (γ z 3) :=
    le_of_not_gt fun h => ((act_z_lt_gamma_three_iff z _).mpr h).not_ge (le_act_adj _ _)
  have h₀ : F (N z 4) (γ z 3) = κ z 3 :=
    (act_num_four_gamma_three z).trans (gamma_four_eq_k3 z)
  have h₁ : F (N z 5) (mu z) = F (N z 4) (F z (mu z)) :=
    app_below _ _ ((mu_lt_k2 z).trans_eq (two_eq z).symm)
  rw [← fifth_step]
  apply (act_app_lt_act_iff (N z 5) z _ _).mpr
  apply lt_of_lt_of_le _ (((Alg).act_strictMono (N z 5)).monotone lo)
  rw [h₁,← h₀]
  exact (Alg).act_strictMono _ (three_lt_mu z)

theorem sixth_four (z : Self ho) : F (N z 6) (κ z 4) < κ z 5 := by
  have h₀ : F (N z 5) (κ z 4) = κ z 5 := act_lp_kappa_eq_of_ge z 4 4 le_rfl
  have e : F (N z 6) (κ z 4) = F (N z 5) (F z (γ z 3)) :=
    (congrArg (F (N z 6)) (fifth_step z).symm).trans ((Alg).act_app (N z 5) z _)
  have lt : γ z 3 < κ z 3 :=
    (RealizeAbstractTables.strict Alg z (show 3 < 4 by decide)).trans_eq (gamma_four_eq_k3 z)
  rw [e,← h₀]
  exact (Alg).act_strictMono _ ((Alg).act_strictMono _ lt)

theorem sixth_above (z : Self ho) {x : O} (hx : κ z 2 ≤ x) :
    F (N z 6) x < F z (F z x) := by
  rcases lt_or_ge x (κ z 3) with hu|h₃
  · apply (((Alg).act_strictMono (N z 6) hu).trans (sixth_three z)).trans_le
    exact ((Alg).act_strictMono z).monotone (((Alg).act_strictMono z).monotone hx)
  rcases lt_or_ge x (κ z 4) with hu|h₄
  · apply (((Alg).act_strictMono (N z 6) hu).trans (sixth_four z)).trans_le
    exact ((Alg).act_strictMono z).monotone (((Alg).act_strictMono z).monotone h₃)
  have he : N z 6 = lp z 5 := rfl
  rw [he]
  exact left_lt_square z (m := 4) h₄

theorem sixth_ne_square (z : Self ho) {x : O} (hx : (Alg).crit z ≤ x) :
    F (N z 6) x ≠ F z (F z x) := by
  rcases lt_or_ge x (κ z 2) with hu|h₂
  · exact sixth_below_ne z hx hu
  · exact ne_of_lt (sixth_above z h₂)

theorem sixth_no_coinc (z : Self ho) (w : Code) :
    ¬ ∃ x : O, max (CodexRecoverPairs.cp z (leftPow w 5))
                  (CodexRecoverPairs.cp z (.comp w w)) ≤ x ∧
               atPoint z (leftPow w 5) x = atPoint z (.comp w w) x := by
  rintro ⟨x,hl,he⟩
  have hx := (le_max_right _ _).trans hl
  unfold CodexRecoverPairs.cp CodexRecoverPairs.word at hx
  unfold atPoint at he
  simp only [RealizeQiSource.eval, (Cmp).crit_comp, min_self] at hx
  have ev : RealizeQiSource.eval Cmp z (leftPow w 5) = N (CodexRecoverPairs.word z w) 6 := rfl
  rw [ev] at he
  simp only [RealizeQiSource.eval, (Cmp).act_comp] at he
  exact sixth_ne_square (CodexRecoverPairs.word z w) hx he

theorem two_sixth_square (z : Self ho) (z' : Self ho') (w : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 5,.comp w w} : Set Code) P ↔
    Observes (universeComp ho') z' ({leftPow w 5,.comp w w} : Set Code) P :=
  (CodexRecoverPairs.two_iff_coinc z z' _ _).mpr
    (iff_of_false (sixth_no_coinc z w) (sixth_no_coinc z' w)) P

/-- The seventh left power is strictly bounded by the composition cube. -/
theorem seventh_lt_cube (z : Self ho) {x : O} (hx : (Alg).crit z ≤ x) :
    F (N z 7) x < F z (F z (F z x)) := by
  rcases lt_or_ge x (κ z 1) with hu|h₁
  · have he : F (N z 7) (κ z 1) = κ z 3 := act_lp_six_kappa_one_eq_kappa_three z
    apply (((Alg).act_strictMono (N z 7) hu).trans_eq he).trans_le
    exact ((Alg).act_strictMono z).monotone
      (((Alg).act_strictMono z).monotone (((Alg).act_strictMono z).monotone hx))
  have he : F (N z 7) (F (N z 6) x) = F (N z 6) (F z x) := (Alg).act_app _ _ _
  apply lt_of_le_of_lt _ (sixth_above z (((Alg).act_strictMono z).monotone h₁))
  rw [← he]
  exact ((Alg).act_strictMono (N z 7)).monotone ((Alg).act_strictMono (N z 6)).le_apply

#print axioms sixth_ne_square
#print axioms two_sixth_square
#print axioms seventh_lt_cube
end LogicUnity.CrossRepo.CodexRecoverSixth
