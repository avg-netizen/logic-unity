import LogicUnity.CrossRepo.Wilken2021MuNormal

/-! Algebraic consequences of the normal form. -/
open Ordinal
namespace LogicUnity.CrossRepo.Wilken2021
noncomputable section
variable {Ω A : ℕ → Ordinal.{0}} {α x y : Ordinal.{0}}
variable (L : Ladder Ω) (M : Ladder A) (e : A 0 = α) (t : IsTheta0 Ω α) (d : argD Ω α ≠ 0)

private theorem ltFixed (ey : ω ^ y = y) : ω ^ x < y ↔ x < y := by
  simpa only [ey] using (opow_lt_opow_iff_right (b := x) (c := y) one_lt_omega0)

private theorem plusFinite (ey : ω ^ y = y) (k : ℕ) (h : x < y) : x + ↑k < y :=
  principal_of_eps ey h ((natCast_lt_omega0 k).trans_le (omega0_le_of_opow_self ey))

include L M e t d

omit M e in
private theorem lowExponent {r : Ordinal.{0}} (h : iotaT Ω A (argD Ω α) = α*r) :
    r ≤ iotaT Ω A (argD Ω α) := h.ge.trans' (le_mul_of_one_le_left bot_le
      (one_lt_of_opow_self (eps_of_argD_ne_zero L t d).1).le)

theorem lemma_3_7_bounds : muOp Ω A α < alphaPlus Ω α ∧ muOp Ω A α < oneInf A := by
  obtain ⟨x,k,_,_,h,b⟩ := mu_normal L M e t d
  have f : ∀ {δ}, ω ^ δ = δ → iotaT Ω A (argD Ω α) < δ → muOp Ω A α < δ := by
    intro δ p l
    rw [b,ltFixed p]
    exact plusFinite p _ ((le_self_add.trans (lowExponent L t d h)).trans_lt l)
  have g := Ordinal.le_of_dvd d (show Ω 1 ∣ argD Ω α from lvl_dvd 0 _)
  have j : argD Ω α ≤ arg0 Ω α := by
    exact le_self_add.trans (argD_add_argE α).le
  refine ⟨f ((thetaLim_epsilon_iff L (lt_alphaPlus L t).2).mpr (g.trans (j.trans le_self_add))).1
    (iotaT_argD_lt_alphaPlus L M e t d), f (opow_oneInf M) ?_⟩
  have hi := e.trans_lt ((TLim_zero_iff_lt_oneInf L t.2.2.2).mp t.1)
  have tr := argD_mem_TRestr L t
  rw [← e] at tr
  obtain ⟨_,_,v⟩ := IT.total L M hi (t.2.2.1.trans e.ge) tr
  apply (TLim_zero_iff_lt_oneInf M (iotaT_argD_bounds L M e t (eps_of_argD_ne_zero L t d).2 d).2).mp
  rw [← e,iotaT_eq L M hi v]
  exact (v.facts L M hi).2.1

theorem lemma_3_14b :
    (∀ β ≤ muOp Ω A α, rhoOp A β ≤ lambdaOp Ω A α) ∧
    (∀ β < muOp Ω A α, chi A β = 0 → rhoOp A β + α ≤ lambdaOp Ω A α) := by
  obtain ⟨x,k,z,p,h,b⟩ := mu_normal L M e t d
  have r : x + ↑k < A 1 := (lowExponent L t d h).trans_lt
    (iotaT_argD_bounds L M e t (eps_of_argD_ne_zero L t d).2 d).2
  have g : α * (x+↑k) ≤ lambdaOp Ω A α := by rw [lambdaOp_of_eps d,h]; exact le_self_add
  have a : ∀ β < muOp Ω A α, rhoOp A β ≤ lambdaOp Ω A α ∧
      (chi A β = 0 → rhoOp A β + α ≤ lambdaOp Ω A α) := by
    intro β l
    have u := lemma_3_12 (Ω := A) β
    rw [e] at u
    have v : logend β < x + ↑(k + chi A x) := by
      rw [b] at l
      rcases eq_or_ne β 0 with rfl|n
      · have j := logend_eq_zero_iff.mpr (Or.inl (rfl : (0 : Ordinal.{0}) = 0))
        rw [j,Nat.cast_add,← add_assoc]
        exact (pos_of_ne_zero p).trans_le le_self_add
      exact (opow_lt_opow_iff_right one_lt_omega0).mp (by rw [opow_logend n]; exact (lastSplit_snd_le_self β).trans_lt l)
    rcases lt_or_ge (logend β) (x+↑k) with m|m
    · have w : rhoOp A β + α ≤ lambdaOp Ω A α := by
        apply le_trans _ g
        apply le_trans (add_le_add_left u α)
        simpa only [mul_add,mul_one] using mul_le_mul_right (Order.add_one_le_iff.mpr m) α
      exact ⟨le_self_add.trans w,fun _ => w⟩
    have c : chi A x = 1 := by
      have cl := chi_le_one (Ω := A) x
      by_contra h0
      rw [show chi A x = 0 by omega, Nat.add_zero] at v
      exact m.not_gt v
    rw [c,Nat.cast_add,Nat.cast_one,← add_assoc] at v
    have j := le_antisymm (Order.lt_add_one_iff.mp v) m
    rw [j] at u
    refine ⟨u.trans g,fun ch => ?_⟩
    cases k with
    | zero =>
      simp only [Nat.cast_zero,add_zero] at j r p
      have n : β ≠ 0 := fun lz => p (j.symm.trans (logend_eq_zero_iff.mpr (.inl lz)))
      have w := chi_tEnd M n
      unfold tEnd at w
      rw [← opow_logend n,j,chi_opow M (by rw [e]; exact (eps_of_argD_ne_zero L t d).1) r,c,ch] at w
      contradiction
    | succ k =>
      rw [rhoOp_eq z j,c,e,Nat.succ_sub_one]
      apply le_trans _ g
      rw [Nat.cast_succ,← add_assoc,mul_add α _ 1,mul_one]
  exact ⟨fun β l => (lt_or_eq_of_le l).elim (fun j => (a β j).1) (fun j => by
      rw [j,(lemma_3_14a L M e t d).2]; exact le_self_add),fun β l => (a β l).2⟩

omit M e in
private theorem lambdaSmall {δ : Ordinal.{0}} (f : ω ^ δ = δ) (l : α < δ) (u : x < δ) {k : ℕ}
    (h : iotaT Ω A (argD Ω α) = α * (x + ↑k)) : lambdaOp Ω A α < δ := by
  rw [lambdaOp_of_eps d,h]
  exact principal_of_eps f (mu_mul_closed f l (plusFinite f _ u))
    (((zetaDeg_le_argE α).trans_lt (argE_lt_self L t)).trans l)

theorem lemma_3_14c :
    (muOp Ω A α < α → α ≤ lambdaOp Ω A α ∧ lambdaOp Ω A α < α * α) ∧
    (α ≤ muOp Ω A α → ∀ δ : Ordinal.{0}, ω ^ δ = δ → (δ ≤ muOp Ω A α ↔ δ ≤ lambdaOp Ω A α)) := by
  obtain ⟨x,k,_,_,h,b⟩ := mu_normal L M e t d
  have ea := eps_of_argD_ne_zero L t d
  have g : iotaT Ω A (argD Ω α) ≤ lambdaOp Ω A α := by rw [lambdaOp_of_eps d]; exact le_self_add
  have lo := (iotaT_argD_bounds L M e t ea.2 d).1.trans g
  constructor
  · intro s
    rw [b,ltFixed ea.1] at s
    refine ⟨lo,?_⟩
    rw [lambdaOp_of_eps d,h]
    have u := plusFinite ea.1 k (le_self_add.trans_lt s : x < α)
    have v := principal_of_eps ea.1 u (one_lt_of_opow_self ea.1)
    have w := mul_lt_mul_of_pos_left v (zero_lt_one.trans (one_lt_of_opow_self ea.1))
    rw [mul_add,mul_one] at w
    exact (add_lt_add_right ((zetaDeg_le_argE α).trans_lt (argE_lt_self L t)) _).trans w
  intro s δ f
  rcases le_or_gt δ α with l|l
  · exact iff_of_true (l.trans s) (l.trans lo)
  rw [← not_lt,← not_lt, not_iff_not,b,ltFixed f]
  exact ⟨fun u => lambdaSmall L t d f l (le_self_add.trans_lt u) h,
    fun u => plusFinite f _ ((le_self_add.trans ((lowExponent L t d h).trans g)).trans_lt u)⟩

theorem lemma_3_14d (f : ω ^ lambdaOp Ω A α = lambdaOp Ω A α) (l : α < lambdaOp Ω A α) :
    muOp Ω A α = if chi A (lambdaOp Ω A α) = 1 then lambdaOp Ω A α * ω else lambdaOp Ω A α := by
  obtain ⟨x,k,_,_,h,b⟩ := mu_normal L M e t d
  have g : iotaT Ω A (argD Ω α) ≤ lambdaOp Ω A α := by rw [lambdaOp_of_eps d]; exact le_self_add
  have w := (lowExponent L t d h).trans g
  have j : x = lambdaOp Ω A α := le_antisymm (le_self_add.trans w) (le_of_not_gt fun u =>
    (lt_irrefl _) (lambdaSmall L t d f l u h))
  have z : k = 0 := by
    rw [← j] at w
    by_contra p
    exact w.not_gt (lt_add_of_pos_right _ (by exact_mod_cast Nat.pos_of_ne_zero p))
  rw [b,z,zero_add,j]
  split
  · rename_i h1; rw [h1,Nat.cast_one,opow_add,f,opow_one]
  · rename_i h1
    have u := chi_le_one (Ω := A) (lambdaOp Ω A α)
    rw [show chi A (lambdaOp Ω A α) = 0 by omega,Nat.cast_zero,add_zero,f]

#print axioms lemma_3_7_bounds
#print axioms lemma_3_14b
#print axioms lemma_3_14c
#print axioms lemma_3_14d
