import LogicUnity.CrossRepo.Wilken2021Thm336Uncond
import LogicUnity.CrossRepo.Wilken2021Log

namespace LogicUnity.CrossRepo.Wilken2021W22Witness
open Ordinal Cardinal Order
open LogicUnity.CrossRepo.Wilken2021
noncomputable section

section Generic
variable {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
include L

theorem low_theta_least (m : ℕ) {η z : Ordinal.{0}}
    (hη : η < Ω (m+1)) (hP : IsPrincipal (· + ·) z) (h₀ : Ω m ≤ z)
    (hηz : η < z) (ht : ∀ ξ<η, thetaLim Ω m ξ < z) :
    thetaLim Ω m η ≤ z := by
  have hd : η < thetaLimSup Ω (m+1) := hη.trans (Omega_lt_thetaLimSup L m)
  rcases lt_or_ge z (Ω (m+1)) with hz | hz
  swap
  · exact (thetaLim_lt (k := m) L hd).le.trans hz
  obtain ⟨n₀,hn⟩ := eventually_dom L hd
  obtain ⟨hn,hdn⟩ := hn n₀ le_rfl
  have ha : ∀ ξ≤η, thetaLim Ω m ξ = theta Ω n₀ m ξ := fun _ hx =>
    thetaLim_eq_of_lt_dom L hn (hx.trans_lt hdn)
  rw [ha η le_rfl]
  refine theta_le_of_candidate hn ⟨hz,?_ ,Hull.lowβ hηz⟩
  intro x hx
  induction hx with
  | lowΩ h => exact fun _ => h.trans_le h₀
  | lowβ h => exact fun _ => h
  | add _ _ ih1 ih2 =>
    exact fun hxΩ => hP (ih1 (le_self_add.trans_lt hxΩ)) (ih2 (le_add_self.trans_lt hxΩ))
  | @high k ξ hk hkn _ _ _ =>
    exact fun hxΩ => absurd hxΩ (not_lt.2
      ((L.strictMono.monotone (Nat.succ_le_of_lt hk)).trans (Omega_le_theta hkn L)))
  | self hξ _ _ =>
    exact fun _ => by rw [← ha _ hξ.le]; exact ht _ hξ

theorem low_theta_eq_opow (m : ℕ) : ∀ η : Ordinal.{0}, η < Ω (m+1) →
    thetaLim Ω m η = ω ^ expoT (log ω (Ω m)) η := by
  intro η
  induction η using WellFoundedLT.induction with
  | _ η IH => ?_
  intro hη
  have hτ : ω ^ log ω (Ω m) = Ω m := by
    obtain ⟨a,ha⟩ := Ladder.eq_opow L m
    rw [←ha,log_opow one_lt_omega0]
  have hd : η < thetaLimSup Ω (m+1) := hη.trans (Omega_lt_thetaLimSup L m)
  refine le_antisymm ?_ ?_
  · refine low_theta_least L m hη (isPrincipal_add_omega0_opow _) ?_ (lt_opow_expoT _ η) ?_
    · calc Ω m = ω ^ log ω (Ω m) := hτ.symm
           _ ≤ _ := opow_le_opow_right omega0_pos (le_expoT _ η)
    · intro ξ hξ
      rw [IH ξ hξ (hξ.trans hη)]
      exact (opow_lt_opow_iff_right one_lt_omega0).2 (expoT_strictMono _ hξ)
  · obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1
      (thetaLim_principal L m η)).resolve_left (thetaLim_pos L m η).ne'
    have he' : ω ^ e = thetaLim Ω m η := he
    rw [←he']
    refine (opow_le_opow_iff_right one_lt_omega0).2 (expoT_least _ ?_ ?_ ?_)
    · exact (opow_le_opow_iff_right one_lt_omega0).1
        (by rw [hτ,he']; exact Omega_le_thetaLim L m η)
    · have H : η < thetaLim Ω m η := by
        obtain ⟨n, hn⟩ := thetaLim_eventually L hd
        obtain ⟨hm, _, eq⟩ := hn n le_rfl
        rw [eq]
        exact lt_theta hm L hη
      rwa [←he'] at H
    · intro ξ hξ
      have ηθ : η < thetaLim Ω m η := by
        obtain ⟨n, hn⟩ := thetaLim_eventually L hd
        obtain ⟨hm, _, eq⟩ := hn n le_rfl
        rw [eq]
        exact lt_theta hm L hη
      have star := starLim_le_self (m := m) L (.lowΩ (hξ.trans hη)) (hξ.trans hη)
      have H := (thetaLim_lt_thetaLim_iff L (hξ.trans hd) hd).2
        (.inl ⟨hξ,star.trans_lt (hξ.trans ηθ)⟩)
      rw [IH ξ hξ (hξ.trans hη),←he'] at H
      exact (opow_lt_opow_iff_right one_lt_omega0).1 H

theorem omega_hi_eps (m : ℕ) : ω ^ Ω (m+1) = Ω (m+1) := by
  apply opow_eq_self_of_closed (isSuccLimit_of_isPrincipal_add (L.one_lt m) (L.principal (m+1)))
  intro x hx
  rw [← L.card_ord m]
  apply Cardinal.lt_ord.mpr
  apply (card_opow_le _ _).trans_lt
  rw [card_omega0]
  exact max_lt (L.aleph0_lt m) (max_lt (L.aleph0_lt m) (L.card_lt_of_lt hx))

theorem mul_lt_next (m : ℕ) {x y : Ordinal.{0}} (hx : x < Ω (m+1)) (hy : y < Ω (m+1)) :
    x*y < Ω (m+1) := by
  rw [← L.card_ord m]
  exact Cardinal.lt_ord.mpr (by
    rw [card_mul]
    exact Cardinal.mul_lt_of_lt (L.aleph0_lt m).le (L.card_lt_of_lt hx) (L.card_lt_of_lt hy))

def block (Ω : ℕ → Ordinal.{0}) (m : ℕ) : Ordinal.{0} := Ω m * Ω m * ω

theorem block_lt (m : ℕ) : block Ω m < Ω (m+1) := by
  have w : ω < Ω (m+1) := by rw [← L.card_ord m,← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.mpr (L.aleph0_lt m)
  exact mul_lt_next L m (mul_lt_next L m (L.lt_succ m) (L.lt_succ m)) w

theorem block_ge (m : ℕ) : Ω m ≤ block Ω m := by
  have h := (one_le_iff_pos.mpr (L.pos m))
  exact (le_mul_of_one_le_right bot_le h).trans (le_mul_of_one_le_right bot_le one_lt_omega0.le)

theorem thetaLim_argument_Omega_succ (m : ℕ) :
    thetaLim Ω (m+1) (Ω (m+1)+1)=block Ω (m+1) := by
  have E := omega_hi_eps L m
  have ht := L.add_one_lt (L.lt_succ (m+1))
  have logeq : log ω (Ω (m+1)) = Ω (m+1) := by conv_lhs => rw [←E]; rw [log_opow one_lt_omega0]
  have nt : ¬ EpsTail (Ω (m+1)) (Ω (m+1)+1) := by
    rintro ⟨δ,n,δeps,lo,eq⟩
    have d : δ ≤ Ω (m+1)+1 := eq ▸ le_self_add
    have lt := (isSuccLimit_of_eps δeps).succ_lt lo
    exact lt.not_ge d
  rw [low_theta_eq_opow L (m+1) _ ht,logeq,expoT_of_not_tail (by rwa [E]),
    ←add_assoc,opow_add,opow_add,E,opow_one,block]

theorem block_TLim (m : ℕ) : TLim Ω 1 (block Ω (m+1)) := by
  rw [← thetaLim_argument_Omega_succ L m]
  apply TLim.high (by omega) ((L.add_one_lt (L.lt_succ (m+1))).trans (L.lt_succ (m+2)))
  apply TLim.add
  · rw [←thetaLim_zero L (m+1)]
    exact TLim.high (by omega) (L.pos _) (.lowΩ (L.pos 1))
  · exact .lowΩ (L.one_lt 0)

theorem block_plus_one_TLim (m : ℕ) : TLim Ω 1 (block Ω (m+1)+1) :=
  .add (block_TLim L m) (.lowΩ (L.one_lt 0))

theorem IT_Omega_shift {A : ℕ → Ordinal.{0}} (La : Ladder A) (m : ℕ) :
    IT Ω A 1 (Ω (m+1)) (A m) := by
  have h : IT Ω A 1 (thetaLim Ω (m+1) 0) (thetaLim A m 0) :=
    IT.theta (n := 0) (k := m) ((L.pos (m+2)).trans (Omega_lt_thetaLimSup L (m+1)))
      (IT.par (La.pos 0))
  rwa [thetaLim_zero L,thetaLim_zero La] at h

theorem IT_block_shift {A : ℕ → Ordinal.{0}} (La : Ladder A)
    (active : A 0 < oneInf Ω) (base : 1 < A 0) (m : ℕ) :
    ∃ n, IT Ω A n (block Ω (m+2)) (block A (m+1)) := by
  have h := IT_Omega_shift L La (m+1)
  obtain ⟨n,d⟩ := IT.add_dom L La active 1 h (IT.par base)
  have p : Ω (m+2)+1 < thetaLimSup Ω (m+3) :=
    (L.add_one_lt (L.lt_succ (m+2))).trans (Omega_lt_thetaLimSup L (m+2))
  have r := IT.theta (k := m+1) p d
  exact ⟨n+1,by rw [←thetaLim_argument_Omega_succ L (m+1),←thetaLim_argument_Omega_succ La m]; exact r⟩

def leadY (Ω : ℕ → Ordinal.{0}) := thetaLim Ω 1 (block Ω 2+1)
def preY (Ω : ℕ → Ordinal.{0}) := thetaLim Ω 2 (block Ω 3+1)
def liftY (Ω : ℕ → Ordinal.{0}) := thetaLim Ω 1 (preY Ω)
def leadC (Ω : ℕ → Ordinal.{0}) := thetaLim Ω 1 (block Ω 2 + liftY Ω)

theorem domain_block_one (m : ℕ) :
    block Ω (m+1)+1 < thetaLimSup Ω (m+1) := by
  apply (lt_thetaLimSup_iff_TLim (k := m) L).2
  exact ⟨TLim_mono L (block_plus_one_TLim L m) _ (by omega),L.add_one_lt (block_lt L (m+1))⟩

theorem leadY_dom : block Ω 2+1 < thetaLimSup Ω 2 := domain_block_one L 1
theorem preY_dom : block Ω 3+1 < thetaLimSup Ω 3 := domain_block_one L 2

theorem leadY_eps : ω ^ leadY Ω = leadY Ω ∧ Ω 1 < leadY Ω :=
  (thetaLim_epsilon_iff L (leadY_dom L)).2 (le_self_add.trans' (block_ge L 2))
theorem preY_eps : ω ^ preY Ω = preY Ω ∧ Ω 2 < preY Ω :=
  (thetaLim_epsilon_iff L (preY_dom L)).2 (le_self_add.trans' (block_ge L 3))

theorem liftY_dom : preY Ω < thetaLimSup Ω 2 := by
  apply (lt_thetaLimSup_iff_TLim (k := 1) L).2
  exact ⟨TLim.high (by omega) ((preY_dom L).trans (thetaLimSup_lt L 3))
    (TLim_mono L (block_plus_one_TLim L 2) _ (by omega)),
    thetaLim_lt L (preY_dom L)⟩

theorem leadC_dom : block Ω 2 + liftY Ω < thetaLimSup Ω 2 := by
  have lt : liftY Ω < Ω 2 := thetaLim_lt L (liftY_dom L)
  apply (lt_thetaLimSup_iff_TLim (k := 1) L).2
  exact ⟨.add (TLim_mono L (block_TLim L 1) _ (by omega)) (.lowΩ lt),
    L.principal 3 (block_lt L 2) (lt.trans (L.lt_succ 2))⟩

theorem leadC_eps : ω ^ leadC Ω = leadC Ω ∧ Ω 1 < leadC Ω :=
  (thetaLim_epsilon_iff L (leadC_dom L)).2 (le_self_add.trans' (block_ge L 2))

theorem leadY_lowdom : leadY Ω < thetaLimSup Ω 1 := by
  apply (lt_thetaLimSup_iff_TLim (k := 0) L).2
  exact ⟨TLim.high (by omega) ((leadY_dom L).trans (thetaLimSup_lt L 2)) (block_plus_one_TLim L 1),
    thetaLim_lt L (leadY_dom L)⟩

theorem leadC_lowdom : leadC Ω < thetaLimSup Ω 1 := by
  apply (lt_thetaLimSup_iff_TLim (k := 0) L).2
  have blo := (leadC_dom L).trans (thetaLimSup_lt L 2)
  have termLift : TLim Ω 1 (liftY Ω) := TLim.high (by omega)
    ((liftY_dom L).trans (thetaLimSup_lt L 2))
    (TLim.high (by omega) ((preY_dom L).trans (thetaLimSup_lt L 3)) (block_plus_one_TLim L 2))
  exact ⟨TLim.high (by omega) blo (.add (block_TLim L 1) termLift),thetaLim_lt L (leadC_dom L)⟩

theorem IT_shift_preY {A : ℕ → Ordinal.{0}} (La : Ladder A)
    (hA : A 0 < oneInf Ω) (h1 : 1<A 0) :
    ∃ n, IT Ω A n (preY Ω) (leadY A) := by
  obtain ⟨n,d⟩ := IT_block_shift L La hA h1 1
  obtain ⟨n',d'⟩ := IT.add_dom L La hA 1 d (IT.par h1)
  exact ⟨_,IT.theta (k := 1) (preY_dom L) d'⟩

theorem IT_shift_leadY {A : ℕ → Ordinal.{0}} (La : Ladder A)
    (hA : A 0 < oneInf Ω) (h1 : 1<A 0) :
    ∃ n, IT Ω A n (leadY Ω) (thetaLim A 0 (block A 1+1)) := by
  obtain ⟨n,d⟩ := IT_block_shift L La hA h1 0
  obtain ⟨n',d'⟩ := IT.add_dom L La hA 1 d (IT.par h1)
  exact ⟨_,IT.theta (k := 0) (leadY_dom L) d'⟩

theorem IT_shift_leadC {A : ℕ → Ordinal.{0}} (La : Ladder A)
    (hA : A 0 < oneInf Ω) (h1 : 1<A 0) :
    ∃ n, IT Ω A n (leadC Ω) (thetaLim A 0 (block A 1 + thetaLim A 0 (leadY A))) := by
  obtain ⟨n,d⟩ := IT_shift_preY L La hA h1
  have r := IT.theta (k := 0) (liftY_dom L) d
  obtain ⟨m,e⟩ := IT_block_shift L La hA h1 0
  obtain ⟨_,p⟩ := IT.add_dom L La hA (liftY Ω) e r
  exact ⟨_,IT.theta (k := 0) (leadC_dom L) p⟩

/-- Certified upper-level syntax with all low principal subterms below a chosen floor. -/
inductive UpperClosed (Ω : ℕ → Ordinal.{0}) (m : ℕ) : Ordinal.{0} → Prop
  | small {x} : x≤1 → UpperClosed Ω m x
  | sum {x y} : UpperClosed Ω m x → UpperClosed Ω m y → UpperClosed Ω m (x+y)
  | theta {k x} : m<k → x<thetaLimSup Ω (k+1) → UpperClosed Ω m x →
      UpperClosed Ω m (thetaLim Ω k x)

theorem sub_small {x b : Ordinal.{0}} {j : ℕ} (sb : Sub Ω j b x) (hx : x≤1) : b≤1 := by
  induction sb with
  | refl => exact hx
  | summand _ hl _ ih => exact ih (hl.le.trans hx)
  | @app k z _ _ _ ih =>
      by_cases k0 : k = 0
      · subst k
        have az : z<Ω 1 := by
          by_contra! zz
          have E := (thetaLim_epsilon_iff L ‹z<thetaLimSup Ω (0+1)›).2 zz
          exact (one_lt_of_eps E.1).not_ge hx
        have lt : z < thetaLim Ω 0 z := by
          obtain ⟨n, hn⟩ := thetaLim_eventually L ‹z<thetaLimSup Ω (0+1)›
          obtain ⟨hh,_,eq⟩ := hn n le_rfl
          rw [eq]
          exact lt_theta hh L az
        exact ih (lt.le.trans hx)
      · have k1 : 1≤k := by omega
        exact ((L.one_lt 0).trans_le ((L.strictMono.monotone k1).trans
          (Omega_le_thetaLim L k z))).not_ge hx |>.elim

theorem UpperClosed.principal_sub_le {m : ℕ} {x β : Ordinal.{0}} (h : UpperClosed Ω m x)
    {j : ℕ} (sub : Sub Ω j β x) (p : IsPrincipal (· + ·) β)
    (low : β<Ω (m+1)) : β≤1 := by
  induction h with
  | @small x s =>
      exact sub_small L sub s
  | @sum x y _ _ ih1 ih2 =>
    rcases Sub.add_cases L sub with eq | hx | hy
    · rw [eq] at p
      rcases principal_add_cases p with e | e
      · exact ih1 (eq.trans e ▸ Sub.refl)
      · exact ih2 (eq.trans e ▸ Sub.refl)
    · exact ih1 hx
    · exact ih2 hy
  | @theta k x km hx _ ih =>
    rcases Sub.app_cases L sub hx with rfl | ⟨_,s⟩
    · exact (low.not_ge ((L.strictMono.monotone (show m+1≤k by omega)).trans
        (Omega_le_thetaLim L k x))).elim
    · exact ih s

theorem UpperClosed.star_le {m : ℕ} {x : Ordinal.{0}} (h : UpperClosed Ω m x)
    (t : TLim Ω (m+1) x) : starLim Ω m x ≤ 1 := by
  rcases starLim_mem L t with z | p
  · simp [z]
  · exact h.principal_sub_le L p.1 p.2.1 p.2.2.2

theorem UpperClosed.omega {m k : ℕ} (mk : m<k) : UpperClosed Ω m (Ω k) := by
  rw [←thetaLim_zero L k]
  exact .theta mk ((L.pos _).trans (Omega_lt_thetaLimSup L k)) (.small zero_le_one)

theorem UpperClosed.block {m n : ℕ} (mn : m<n+1) : UpperClosed Ω m (block Ω (n+1)) := by
  rw [←thetaLim_argument_Omega_succ L n]
  exact .theta mn ((L.add_one_lt (L.lt_succ (n+1))).trans
    (Omega_lt_thetaLimSup L (n+1))) (.sum (UpperClosed.omega L mn) (.small le_rfl))

theorem UpperClosed.leadY {m : ℕ} (hm : m=0) : UpperClosed Ω m (leadY Ω) := by
  subst m
  exact .theta (by decide) (leadY_dom L) (.sum (UpperClosed.block L (n := 1) (by decide)) (.small le_rfl))

theorem UpperClosed.leadC : UpperClosed Ω 0 (leadC Ω) :=
  .theta (by decide) (leadC_dom L) (.sum (UpperClosed.block L (n := 1) (by decide))
    (.theta (by decide) (liftY_dom L) (.theta (by decide) (preY_dom L)
      (.sum (UpperClosed.block L (n := 2) (by decide)) (.small le_rfl)))))

theorem UpperClosed.tlimZero {m : ℕ} {x : Ordinal.{0}} (h : UpperClosed Ω m x) : TLim Ω 0 x := by
  induction h with
  | small hs =>
    rcases (hs.trans (one_le_Omega0 L)).lt_or_eq with h | eq
    · exact .lowΩ h
    · exact eq ▸ (isTheta0_Omega0 L).1
  | sum _ _ ih1 ih2 => exact .add ih1 ih2
  | theta hk hx _ ih => exact .high (by omega) (hx.trans (thetaLimSup_lt L _)) ih
end Generic

theorem theta0_data {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) {d : Ordinal.{0}}
    (dom : d<thetaLimSup Ω 1) (td : TLim Ω 0 d) :
    IsTheta0 Ω (thetaLim Ω 0 d) ∧ thetaLim Ω 0 d < oneInf Ω := by
  have T : TLim Ω 0 (thetaLim Ω 0 d) := .high le_rfl ((dom0_iff L).1 dom).2 td
  have v := thetaLim_lt (k := 0) L dom
  exact ⟨⟨T,thetaLim_principal L 0 d,Omega_le_thetaLim L 0 d,v⟩,(TLim_zero_iff_lt_oneInf L v).1 T⟩

theorem theta0_argD {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) {d s : Ordinal.{0}}
    (dom : d+s<thetaLimSup Ω 1) (div : Ω 1 ∣ d) (slt : s<Ω 1) :
    argD Ω (thetaLim Ω 0 (d+s)) = d := by
  unfold argD
  rw [arg0_thetaLim L dom]
  exact (lvl_split0 L div slt).1

theorem eps_absorb_mul {x z : Ordinal.{0}} (E : ω ^ z=z)
    (xexpr : ω ^ x=x) (xz : x<z) : x*z=z := by
  calc
    x*z = (ω ^ x)*(ω ^ z) := by rw [xexpr,E]
    _ = ω ^ (x+z) := (opow_add _ _ _).symm
    _ = z := by rw [(principal_of_eps E).add_eq_right xz,E]

theorem eps_omega_dvd {z : Ordinal.{0}} (E : ω ^ z=z) : ω ∣ z := by
  exists z
  calc
    z=ω^(1+z) := by rw [(principal_of_eps E).add_eq_right (one_lt_of_eps E),E]
    _=ω*z := by rw [opow_add,opow_one,E]

def c : Ordinal.{0} := thetaLim stdΩ 0 (leadC stdΩ)
def A : ℕ → Ordinal.{0} := baseΩ c
def y : Ordinal.{0} := thetaLim A 0 (leadY A)
def B : ℕ → Ordinal.{0} := baseΩ y
def u : Ordinal.{0} := thetaLim A 0 (block A 1+y)
def w : Ordinal.{0} := ω ^ (u*ω)

theorem c_data : IsEps c ∧ 1<c ∧ IsTheta0 stdΩ c ∧ c<oneInf stdΩ := by
  have h := (thetaLim_epsilon_iff stdLadder (leadC_lowdom stdLadder)).2
    (leadC_eps stdLadder).2.le
  have H := theta0_data stdLadder (leadC_lowdom stdLadder) ((UpperClosed.leadC stdLadder).tlimZero stdLadder)
  exact ⟨h.1,h.2,H.1,H.2⟩

theorem LA : Ladder A := baseLadder (.inr c_data.1)
theorem y_data : IsEps y ∧ c<y ∧ IsTheta0 A y ∧ y<oneInf A := by
  have h := (thetaLim_epsilon_iff LA (leadY_lowdom LA)).2 (leadY_eps LA).2.le
  have H := theta0_data LA (leadY_lowdom LA) ((UpperClosed.leadY LA rfl).tlimZero LA)
  exact ⟨h.1,h.2,H.1,H.2⟩

theorem LB : Ladder B := baseLadder (.inr y_data.1)
theorem hcy : oneInf A = oneInf stdΩ := by
  change infOp c = oneInf stdΩ
  rw [←infOp_one]
  exact infOp_eq_of_mem_Ico (.inl rfl) (.inr c_data.1) c_data.2.1.le (infOp_one.symm ▸ c_data.2.2.2)

theorem upperA (m : ℕ) : A (m+1) = stdΩ (m+1) :=
  baseΩ_succ_of_lt_omega1 (c_data.2.2.2.trans (stdΩ_one ▸ oneInf_lt stdLadder)) _
theorem upperB (m : ℕ) : B (m+1) = stdΩ (m+1) :=
  baseΩ_succ_of_lt_omega1 (by have h := y_data.2.2.2; rw [hcy] at h; exact h.trans (stdΩ_one ▸ oneInf_lt stdLadder)) _

theorem u_dom : block A 1+y < thetaLimSup A 1 := by
  apply (dom0_iff LA).2
  have l := y_data.2.2.1.2.2.2
  exact ⟨.add (block_TLim LA 0) (.lowΩ l),LA.principal 2 (block_lt LA 1) (l.trans (LA.lt_succ 1))⟩

theorem u_data : IsEps u ∧ c<u ∧ IsTheta0 A u ∧ u<oneInf A := by
  have h := (thetaLim_epsilon_iff LA u_dom).2 ((block_ge LA 1).trans le_self_add)
  have H := theta0_data LA u_dom (.add ((UpperClosed.block LA (m := 0) (n := 0) (by decide)).tlimZero LA) y_data.2.2.1.1)
  exact ⟨h.1,h.2,H.1,H.2⟩

theorem c_argD : argD stdΩ c=leadC stdΩ := by
  have e := leadC_eps stdLadder
  have div : stdΩ 1 ∣ leadC stdΩ := ⟨_,(eps_absorb_mul e.1 (omega_hi_eps stdLadder 0) e.2).symm⟩
  have h := theta0_argD stdLadder (s := 0) (by simpa using leadC_lowdom stdLadder) div (stdLadder.pos 1)
  simpa [c] using h

theorem y_argD : argD A y=leadY A := by
  have e := leadY_eps LA
  have div : A 1 ∣ leadY A := ⟨_,(eps_absorb_mul e.1 (omega_hi_eps LA 0) e.2).symm⟩
  have h := theta0_argD LA (s := 0) (by simpa using leadY_lowdom LA) div (LA.pos 1)
  simpa [y] using h

theorem u_argD : argD A u=block A 1 :=
  theta0_argD LA u_dom ⟨A 1*ω,by simp [block,mul_assoc]⟩ y_data.2.2.1.2.2.2

theorem iota_c_exact : iotaT stdΩ A (argD stdΩ c)=u := by
  rw [c_argD]
  obtain ⟨n,t⟩ := IT_shift_leadC stdLadder LA c_data.2.2.2 c_data.2.1
  exact iotaT_eq stdLadder LA c_data.2.2.2 t

theorem u_lt_c_plus : u<alphaPlus stdΩ c := by
  have nd : argD stdΩ c≠0 := by rw [c_argD]; exact ((stdLadder.pos 1).trans (leadC_eps stdLadder).2).ne'
  have h := iotaT_argD_lt_alphaPlus stdLadder LA (α := c) rfl c_data.2.2.1 nd
  rwa [iota_c_exact] at h

theorem c_mu_exact : muBase 1 c=ω^(u+↑(chi A u)) := by
  unfold muBase
  rw [baseΩ_one]
  change muOp stdΩ A c = _
  have e := leadC_eps stdLadder
  have h : argD stdΩ c=stdΩ 1*(leadC stdΩ+(0:ℕ)) := by
    simp only [Nat.cast_zero,add_zero,c_argD]
    exact (eps_absorb_mul e.1 (omega_hi_eps stdLadder 0) e.2).symm
  rw [muOp_eq stdLadder (eps_omega_dvd e.1) h, Nat.cast_zero,add_zero,←c_argD,iota_c_exact]

theorem Sub.add_eps_right {Ω : ℕ → Ordinal.{0}} {j : ℕ}
    (d z : Ordinal.{0}) (ez : IsEps z) : Sub Ω j z (d+z) := by
  have h := Sub.of_summand (Ω := Ω) (j := j) (summand_add_opow d z) (Sub.refl (β := ω^z))
  have E : ω^z=z := ez
  rwa [E] at h

theorem y_lt_u : y<u := by
  apply (thetaLim_lt_thetaLim_iff LA (leadY_lowdom LA) u_dom).2
  apply Or.inr
  exact le_starLim LA ((dom0_iff LA).1 u_dom).1
    ⟨Sub.add_eps_right (Ω := A) (block A 1) y y_data.1,principal_of_eps y_data.1,
      y_data.2.1.le,y_data.2.2.1.2.2.2⟩

theorem block_lt_larger_eps {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (m : ℕ)
    {z : Ordinal.{0}} (E : IsEps z) (big : Ω (m+1)<z) : block Ω (m+1)<z := by
  have P := principal_of_eps E
  have exp : Ω (m+1)+Ω (m+1)+1<z := P (P big big) (one_lt_of_eps E)
  have op : ω ^ (Ω (m+1)+Ω (m+1)+1)<z := E ▸ (opow_lt_opow_iff_right one_lt_omega0).2 exp
  simpa [opow_add,opow_one,omega_hi_eps L m,block] using op

theorem leadY_lt_leadC {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) : leadY Ω < leadC Ω := by
  apply thetaLim_lt_of_lt L (leadY_dom L) (leadC_dom L)
  · apply (isNormal_add_right _).strictMono
    exact (L.one_lt 0).trans_le (Omega_le_thetaLim L 1 (preY Ω))
  · have c : UpperClosed Ω 1 (block Ω 2+1) :=
      .sum (UpperClosed.block L (n := 1) (by decide)) (.small le_rfl)
    exact (c.star_le L ((lt_thetaLimSup_iff_TLim (k := 1) L).1 (leadY_dom L)).1).trans_lt
      ((L.one_lt 0).trans (leadC_eps L).2)

theorem plus_repr_of_closed {Ω A : ℕ → Ordinal.{0}} (L : Ladder Ω) (M : Ladder A)
    (upper : ∀ i, A (i+1)=Ω (i+1)) (t : IsTheta0 Ω (A 0))
    (E : IsEps (A 0)) (D : Ordinal.{0}) (DVD : Ω 1 ∣ D) (Dpos : 0<D)
    (Dlo : D<argD Ω (A 0)) (dterm : TLim Ω 1 D)
    (dc : UpperClosed Ω 0 D) :
    thetaLim Ω 0 (D+A 0) = thetaLim A 0 D := by
  have a1 : A 0<Ω 1 := t.2.2.2
  have Dd : D < thetaLimSup Ω 1 := (Dlo.trans_le (Ordinal.mul_div_le (arg0 Ω (A 0)) (Ω 1))).trans (t.spec L).1
  have DA0 : D+A 0 < thetaLimSup Ω 1 := by
    apply (dom0_iff L).2
    exact ⟨.add dterm (.lowΩ a1), L.principal 2 (Dd.trans (thetaLimSup_lt L 1)) (a1.trans (L.lt_succ 1))⟩
  let x := thetaLim Ω 0 (D+A 0)
  have A0x : A 0<x := by
    have aa := (t.spec L).2.2
    apply lt_of_le_of_lt aa.symm.le
    apply (thetaLim_lt_thetaLim_iff L (t.spec L).1 DA0).2
    -- Select the star branch because A 0 is a visible right summand.
    rw [aa]
    exact Or.inr (le_starLim L ((dom0_iff L).1 DA0).1
      ⟨Sub.add_eps_right (Ω := Ω) D (A 0) E,principal_of_eps E,t.2.2.1,a1⟩)
  have upperArg : D+A 0 < arg0 Ω (A 0)+1 := by
    -- A lower multiple followed by a small remainder is below the higher multiple.
    have dNext : D+Ω 1 ≤ argD Ω (A 0) := by
      obtain ⟨d,rd⟩ := DVD
      obtain ⟨e,re⟩ := lvl_dvd (Ω := Ω) 0 (arg0 Ω (A 0))
      change argD Ω (A 0)=Ω 1*e at re
      have dl : d<e := by
        apply (isNormal_mul_right (L.pos 1)).strictMono.lt_iff_lt.mp
        exact rd ▸ re ▸ Dlo
      calc
        D+Ω 1 = Ω 1*(d+1) := by rw [rd,mul_add,mul_one]
        _ ≤ Ω 1*e := (isNormal_mul_right (L.pos 1)).monotone ((add_one_le_iff).mpr dl)
        _ = argD Ω (A 0) := re.symm
    exact ((isNormal_add_right D).strictMono a1).trans_le
      (dNext.trans ((Ordinal.mul_div_le _ _).trans (lt_add_one _).le))
  have ah : A 0 < alphaPlus Ω (A 0) := (lt_alphaPlus L t).1
  have bound : x<alphaPlus Ω (A 0) := by
    apply thetaLim_lt_of_lt L DA0 (lt_alphaPlus L t).2 upperArg
    apply (starLim_add_le L dterm (.lowΩ a1)).trans_lt
    exact max_lt ((dc.star_le L dterm).trans_lt ((one_lt_of_eps E).trans ah))
      ((starLim_le_self L (.lowΩ a1) a1).trans_lt ah)
  have nd : argD Ω (A 0)≠0 := (Dpos.trans Dlo).ne'
  have H := theta0_data L DA0 (.add (dc.tlimZero L) t.1)
  have argDx : argD Ω x=D := theta0_argD L DA0 DVD a1
  have argEx : argE Ω x=A 0 := by
    unfold argE
    rw [arg0_thetaLim L DA0]
    exact (lvl_split0 L DVD a1).2
  have axp := H.1.2.1
  obtain ⟨c,hcase,_,es,hrep⟩ := tail_trans L M upper t nd A0x bound axp (argDx.symm ▸ Dpos.ne')
  have thetaDlt : thetaLim Ω 0 D<A 0 := by
    have aa := (t.spec L).2.2
    refine (thetaLim_lt_of_lt L Dd (t.spec L).1
      (Dlo.trans_le (Ordinal.mul_div_le _ _)) ?_).trans_eq aa
    exact (dc.star_le L dterm).trans_lt ((one_lt_of_eps E).trans_eq aa.symm)
  have cval : c=A 0 := by
    rcases hcase with zero | eq
    · exfalso
      obtain ⟨_,hiA⟩ := theta_trans L M upper t nd A0x bound axp
      have eqD := argD_trans L M upper H.1 hiA (t.2.2.1.trans_lt A0x) A0x
      have Darg : D=argD A x := argDx.symm.trans eqD
      have domD : D<thetaLimSup A 1 := Darg ▸ ((Ordinal.mul_div_le (arg0 A x) (A 1)).trans_lt
        (hiA.spec M).1)
      have high : A 1≤D := by
        rw [upper 0]
        exact Ordinal.le_of_dvd Dpos.ne' DVD
      have yx := (thetaLim_epsilon_iff M domD).2 high
      have hh := hrep 0 zero_le
      rw [zero,add_zero,add_zero,argDx,←Darg,add_zero] at hh
      exact thetaDlt.not_ge (hh.symm ▸ yx.2.le)
    · exact eq
  have eqD := argD_trans L M upper H.1 (theta_trans L M upper t nd A0x bound axp).2
      (t.2.2.1.trans_lt A0x) A0x
  have hh := hrep 0 zero_le
  rw [cval,add_zero,argDx,←eqD,argDx,add_zero] at hh
  exact hh

theorem u_repr_B : thetaLim B 0 (block B 1)=u := by
  have ups : ∀ i, B (i+1)=A (i+1) := fun i => (upperB i).trans (upperA i).symm
  have d : A 1 ∣ block A 1 := ⟨A 1*ω,by simp [block,mul_assoc]⟩
  have lt := block_lt_larger_eps LA 0 (leadY_eps LA).1 (leadY_eps LA).2
  have eq := plus_repr_of_closed LA LB ups y_data.2.2.1 y_data.1
    (block A 1) d ((LA.pos 1).trans_le (block_ge LA 1))
    (y_argD.symm ▸ lt) (block_TLim LA 0) (UpperClosed.block LA (n := 0) (by decide))
  have e : block A 1=block B 1 := by simp only [block,ups 0]
  calc _ = thetaLim B 0 (block A 1) := by rw [e]
       _ = u := eq.symm

theorem oneInf_B : oneInf B=oneInf stdΩ := by
  change infOp y=_
  rw [←infOp_one]
  exact infOp_eq_of_mem_Ico (.inl rfl) (.inr y_data.1) (c_data.2.1.trans y_data.2.1).le
    (by rw [infOp_one,← hcy]; exact y_data.2.2.2)

theorem u_B_dom : block B 1<thetaLimSup B 1 :=
  (dom0_iff LB).2 ⟨block_TLim LB 0,block_lt LB 1⟩
theorem uprime_dom : block B 1+1<thetaLimSup B 1 :=
  (dom0_iff LB).2 ⟨block_plus_one_TLim LB 0,LB.add_one_lt (block_lt LB 1)⟩
def uprime := thetaLim B 0 (block B 1+1)

theorem uprime_eps : IsEps uprime :=
  ((thetaLim_epsilon_iff LB uprime_dom).2 ((block_ge LB 1).trans le_self_add)).1
theorem u_lt_uprime : u<uprime := by
  rw [←u_repr_B]
  have h := thetaLim_add_lt LB (Ω := B) (Δ := block B 1) (σ := 0) (σ' := 1)
    (show B 1 ∣ block B 1 from ⟨B 1*ω,by simp [block,mul_assoc]⟩)
    zero_lt_one (LB.one_lt 0) uprime_dom
  simpa [uprime] using h

theorem y_lt_oneInf : y<oneInf stdΩ := hcy ▸ y_data.2.2.2
theorem u_lt_oneInf : u<oneInf stdΩ := hcy ▸ u_data.2.2.2

theorem y_mu_exact : muBase 1 y=ω^(uprime+↑(chi B uprime)) := by
  have yInf : y < infOp 1 := infOp_one.symm ▸ y_lt_oneInf
  rw [muBase_between (.inl rfl) c_data.1 y_data.1 c_data.2.1 y_data.2.1 yInf]
  change muOp A B y = _
  have e := leadY_eps LA
  have h : argD A y=A 1*(leadY A+(0:ℕ)) := by
    simp only [Nat.cast_zero,add_zero,y_argD]
    exact (eps_absorb_mul e.1 (omega_hi_eps LA 0) e.2).symm
  obtain ⟨_,it⟩ := IT_shift_leadY LA LB y_data.2.2.2 (c_data.2.1.trans y_data.2.1)
  rw [muOp_eq LA (eps_omega_dvd e.1) h, Nat.cast_zero,add_zero,iotaT_eq LA LB y_data.2.2.2 it]
  rfl

theorem thetaLim_one_general {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) (m : ℕ) :
    thetaLim Ω m 1=Ω m*ω := by
  have d := (L.one_lt m).trans (Omega_lt_thetaLimSup L m)
  obtain ⟨n,hn⟩ := thetaLim_eventually L d
  obtain ⟨hm,_,eq⟩ := hn n le_rfl
  rw [eq,theta_one hm L]

def U : ℕ → Ordinal.{0} := baseΩ u
theorem LU : Ladder U := baseLadder (.inr u_data.1)

theorem omega_mul_lt_larger_eps {x z : Ordinal.{0}} (ex : IsEps x) (ez : IsEps z) (h : x<z) :
    x*ω<z := by
  have e : x*ω=ω^(x+1) := by rw [opow_add,ex,opow_one]
  rw [e]
  exact ((opow_lt_opow_iff_right one_lt_omega0).2 ((isSuccLimit_of_eps ez).succ_lt h)).trans_eq ez

theorem u_mu_exact : muBase 1 u=ω^(u*ω+↑(chi U (u*ω))) := by
  rw [muBase_between (.inl rfl) y_data.1 u_data.1 (c_data.2.1.trans y_data.2.1) y_lt_u
    (infOp_one.symm ▸ u_lt_oneInf)]
  change muOp B U u = _
  have hu : argD B u=block B 1 := by
    rw [←u_repr_B]
    have d : B 1 ∣ block B 1 := ⟨B 1*ω,by simp [block,mul_assoc]⟩
    have H := theta0_argD LB (s := 0) (by simpa using u_B_dom) d (LB.pos 1)
    simpa using H
  have h : argD B u=B 1*(B 1*ω+(0 : ℕ)) := by simp [hu,block,mul_assoc]
  have muldiv : ω ∣ B 1*ω := by
    refine ⟨B 1*ω,?_⟩
    have e : ω ^ B 1 = B 1 := omega_hi_eps LB 0
    have H : ω*B 1=B 1 := by
      calc ω*B 1 = (ω : Ordinal.{0})^(1 : Ordinal.{0}) * ω^(B 1) :=
           (congrArg₂ (· * ·) (opow_one (ω : Ordinal.{0})) e).symm
           _=B 1 := by rw [←opow_add,(principal_of_eps e).add_eq_right (LB.one_lt 0),e]
    rw [←mul_assoc,H]
  have it : IT B U 1 (B 1*ω) (u*ω) := by
    rw [←thetaLim_one_general LB 1,← show U 0=u from rfl,←thetaLim_one_general LU 0]
    exact IT.theta ((LB.one_lt 1).trans (Omega_lt_thetaLimSup LB 1))
      (IT.par (y_lt_u.trans' (c_data.2.1.trans y_data.2.1)))
  have ub : u<oneInf B := oneInf_B.symm ▸ u_lt_oneInf
  rw [muOp_eq LB muldiv h,Nat.cast_zero,add_zero,iotaT_eq LB LU ub it]

theorem w_data : u<w ∧ IsMultPrincipal w ∧ IsAddPrincipal w ∧ w < infOp 1 := by
  have uo : u*ω=ω^(u+1) := by rw [opow_add,u_data.1,opow_one]
  have uu : u<u*ω := by
    rw [uo]
    exact ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one u)).trans_eq' u_data.1
  have W : w=ω^ω^(u+1) := by rw [w,uo]
  refine ⟨uu.trans_le (right_le_opow _ one_lt_omega0),?_ ,
    ⟨isPrincipal_add_omega0_opow _,(opow_pos _ omega0_pos).ne'⟩,?_⟩
  · rw [W]
    exact ⟨isPrincipal_mul_omega0_opow_opow _, one_lt_opow.mpr
      ⟨one_lt_omega0,(opow_pos _ omega0_pos).ne'⟩⟩
  · rw [infOp_one,w]
    exact opow_lt_oneInf stdLadder (omega_mul_lt_larger_eps u_data.1 (opow_oneInf stdLadder) u_lt_oneInf)

theorem mu_order : u≤muBase 1 c ∧ muBase 1 c<w ∧ w≤muBase 1 y ∧ w≤muBase 1 u := by
  rw [c_mu_exact,y_mu_exact,u_mu_exact]
  have uc : u+(↑(chi A u) : Ordinal.{0})≤u+1 :=
    (isNormal_add_right _).monotone (by exact_mod_cast chi_le_one (Ω := A) u)
  have ht : u+1<u*ω := by
    have hu : 1<u := one_lt_of_eps u_data.1
    calc u+1 < u+u := (isNormal_add_right _).strictMono hu
         _ = u*(1+1) := by rw [mul_add,mul_one]
         _ < u*ω := (isNormal_mul_right (zero_lt_one.trans hu)).strictMono (by exact_mod_cast (Ordinal.natCast_lt_omega0 2))
  refine ⟨?_ ,?_ ,?_ ,?_⟩
  · conv_lhs => rw [←u_data.1]
    exact opow_le_opow_right omega0_pos le_self_add
  · exact (opow_lt_opow_iff_right one_lt_omega0).2 (uc.trans_lt ht)
  · exact opow_le_opow_right omega0_pos
      ((omega_mul_lt_larger_eps u_data.1 uprime_eps u_lt_uprime).le.trans le_self_add)
  · exact opow_le_opow_right omega0_pos le_self_add

section High
variable {Ω A : ℕ → Ordinal.{0}}
private theorem hull_move (s : ∀ i, A (i+1) = Ω (i+1)) {n m : ℕ}
    (hm : 0 < m) {H g a b x} (h : Hull Ω n m H g a b x) : Hull A n m H g a b x := by
  induction h with
  | lowΩ h =>
    apply Hull.lowΩ
    cases m with
    | zero => omega
    | succ i => rwa [s]
  | lowβ h => exact Hull.lowβ h
  | add _ _ i j => exact Hull.add i j
  | @high k x hk hn hx _ ih => exact Hull.high hk hn (by rwa [s]) ih
  | self hx _ ih => exact Hull.self hx ih

private theorem highTheta (s : ∀ i, A (i+1) = Ω (i+1)) (n m : ℕ) (hm : 0 < m) :
    theta Ω n m = theta A n m := by
  rw [theta.eq_1, theta.eq_1 A]
  split
  · unfold collapseLevel
    congr 1
    funext a ih
    unfold collapseStep Candidate
    rw [s]
    have he : (fun k => if _ : m < k then theta Ω n k else fun _ => 0) =
        (fun k => if _ : m < k then theta A n k else fun _ => 0) := by
      funext k
      split
      · exact highTheta s n k (by omega)
      · rfl
    have hh : ∀ H g, Hull Ω n m H g = Hull A n m H g := by
      intro H g
      funext x y z
      exact propext ⟨hull_move s hm, hull_move (fun i => (s i).symm) hm⟩
    rw [he, hh]
  · rfl
termination_by n - m

private theorem highBig (s : ∀ i, A (i+1) = Ω (i+1)) (n k m : ℕ) (hm : 0 < m) :
    bigTheta Ω n k m = bigTheta A n k m := by
  rw [bigTheta.eq_1, bigTheta.eq_1 A, highTheta s n m hm]
  split
  · rw [highBig s n k (m+1) (by omega)]
  · rfl
termination_by n - m

private theorem highSup (s : ∀ i, A (i+1) = Ω (i+1)) (m : ℕ) :
    thetaLimSup Ω (m+1) = thetaLimSup A (m+1) := by
  unfold thetaLimSup thetaSup
  simp only [highBig s _ _ (m+1) (Nat.succ_pos m)]

private theorem highLim (s : ∀ i, A (i+1) = Ω (i+1)) (m : ℕ) :
    thetaLim Ω (m+1) = thetaLim A (m+1) := by
  funext x
  unfold thetaLim limIndex thetaSup
  simp only [highBig s _ _ (m+1+1) (Nat.succ_pos _), highTheta s _ (m+1) (Nat.succ_pos _)]


end High
theorem leadY_std_eq_A : leadY stdΩ = leadY A := by
  unfold leadY
  have b : block stdΩ 2=block A 2 := by simp only [block,upperA 1]
  rw [b, highLim upperA 0]

theorem y_repr_std : thetaLim stdΩ 0 (leadY stdΩ+c)=y := by
  have P := leadY_eps stdLadder
  have dvd : stdΩ 1 ∣ leadY stdΩ :=
    ⟨_,(eps_absorb_mul P.1 (omega_hi_eps stdLadder 0) P.2).symm⟩
  have eq := plus_repr_of_closed stdLadder LA upperA c_data.2.2.1 c_data.1
    (leadY stdΩ) dvd ((stdLadder.pos 1).trans P.2) (c_argD.symm ▸ leadY_lt_leadC stdLadder)
    ((dom0_iff stdLadder).1 (leadY_lowdom stdLadder)).1 (UpperClosed.leadY stdLadder rfl)
  exact eq.trans (congrArg (thetaLim A 0) leadY_std_eq_A)

theorem locNext_max {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) {a base z : Ordinal.{0}}
    (t : IsTheta0 Ω a) (lo : base<a) (mem : z∈PSet Ω 0 0 a) (bz : base<z)
    (mx : ∀ s∈PSet Ω 0 0 a, base<s → arg0 Ω s ≤ arg0 Ω z) :
    locNext Ω a base=z := by
  obtain ⟨tm,tr,ge⟩ := locNext_spec L t lo
  exact eq_of_arg0_eq L (IsTheta0.of_PSet L t.1 tm) (IsTheta0.of_PSet L t.1 mem)
    (le_antisymm (mx _ tm tr) (ge _ mem bz))

theorem locLen_one_of_next {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω) {a : Ordinal.{0}}
    (t : IsTheta0 Ω a) (lt : Ω 0<a) (h : locNext Ω a (Ω 0)=a) :
    locLen Ω a=1 := by
  refine le_antisymm ?_ (one_le_locLen L t lt)
  apply Nat.sInf_le
  exact (loc_succ_of_lt (i := 0) lt).trans h

theorem locLen_two_of_next {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
    {a z : Ordinal.{0}} (t : IsTheta0 Ω a) (lo : Ω 0<a) (zl : z<a)
    (h : locNext Ω a (Ω 0)=z) (e : locNext Ω a z=a) : locLen Ω a=2 := by
  have loc1 : loc Ω a 1=z := (loc_succ_of_lt (i := 0) lo).trans h
  have loc2 : loc Ω a 2=a := by
    rw [loc_succ_of_lt (i := 1) (loc1.symm ▸ zl),loc1,e]
  have bound : locLen Ω a≤2 := Nat.sInf_le loc2
  apply le_antisymm bound
  have p := one_le_locLen L t lo
  by_contra! r
  have n : locLen Ω a=1 := by omega
  have x := loc_locLen L t
  rw [n,loc1] at x
  exact zl.ne x

theorem theta_closed_cases {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
    {d b : Ordinal.{0}} (h : UpperClosed Ω 0 d) (dd : d<thetaLimSup Ω 1)
    (sub : Sub Ω 0 b (thetaLim Ω 0 d)) (p : IsPrincipal (· + ·) b) (hi : b<Ω 1) :
    b=thetaLim Ω 0 d ∨ b≤1 := by
  rcases Sub.app_cases L sub dd with z | ⟨_,s⟩
  · exact .inl z
  · exact .inr (h.principal_sub_le L s p hi)

theorem theta_closed_sum_cases {Ω : ℕ → Ordinal.{0}} (L : Ladder Ω)
    {d x b : Ordinal.{0}} (h : UpperClosed Ω 0 d) (lo : Ω 1≤d)
    (dd : d+x<thetaLimSup Ω 1)
    (sub : Sub Ω 0 b (thetaLim Ω 0 (d+x))) (p : IsPrincipal (· + ·) b) (hi : b<Ω 1) :
    b=thetaLim Ω 0 (d+x) ∨ b≤1 ∨ Sub Ω 0 b x := by
  rcases Sub.app_cases L sub dd with z | ⟨_,s⟩
  · exact .inl z
  rcases Sub.add_cases L s with z | sd | sx
  · exact (hi.not_ge (z.symm ▸ lo.trans le_self_add)).elim
  · exact .inr (.inl (h.principal_sub_le L sd p hi))
  · exact .inr (.inr sx)

theorem y_loc_in_A : locLen A y=1 := by
  apply locLen_one_of_next LA y_data.2.2.1 y_data.2.1
  apply locNext_max LA y_data.2.2.1 y_data.2.1 y_data.2.2.1.self_mem y_data.2.1
  intro z mem lt
  rcases theta_closed_cases LA (UpperClosed.leadY LA rfl) (leadY_lowdom LA)
      mem.1 mem.2.1 mem.2.2.2 with eq | small
  · exact (eq ▸ le_rfl)
  · exact (lt.not_ge (small.trans c_data.2.1.le)).elim

theorem u_loc_in_A : locLen A u=2 := by
  have uY : y∈PSet A 0 0 u := ⟨Sub.app (by omega) u_dom
    (Sub.add_eps_right (Ω := A) (block A 1) y y_data.1),principal_of_eps y_data.1,
      y_data.2.1.le,y_data.2.2.1.2.2.2⟩
  have casesU (z : Ordinal.{0}) (mem : z∈PSet A 0 0 u) (lo : c<z) : z=u ∨ z=y := by
    rcases theta_closed_sum_cases LA (UpperClosed.block LA (n := 0) (by decide))
       (block_ge LA 1) u_dom mem.1 mem.2.1 mem.2.2.2 with h | h | h
    · exact .inl h
    · exact (lo.not_ge (h.trans c_data.2.1.le)).elim
    · rcases theta_closed_cases LA (UpperClosed.leadY LA rfl) (leadY_lowdom LA) h mem.2.1 mem.2.2.2 with e | s
      · exact .inr e
      · exact (lo.not_ge (s.trans c_data.2.1.le)).elim
  have arg : arg0 A u < arg0 A y := by
    rw [show u=thetaLim A 0 (block A 1+y) from rfl, arg0_thetaLim LA u_dom, show y=thetaLim A 0 (leadY A) from rfl,
      arg0_thetaLim LA (leadY_lowdom LA)]
    exact (principal_of_eps (leadY_eps LA).1)
      (block_lt_larger_eps LA 0 (leadY_eps LA).1 (leadY_eps LA).2)
      (y_data.2.2.1.2.2.2.trans (leadY_eps LA).2)
  apply locLen_two_of_next LA u_data.2.2.1 u_data.2.1 y_lt_u
  · apply locNext_max LA u_data.2.2.1 u_data.2.1 uY y_data.2.1
    intro z n lo
    rcases casesU z n lo with rfl | rfl
    · exact arg.le
    · exact le_rfl
  · apply locNext_max LA u_data.2.2.1 y_lt_u u_data.2.2.1.self_mem y_lt_u
    intro z n lo
    rcases casesU z n (y_data.2.1.trans lo) with rfl | rfl
    · exact le_rfl
    · exact (lt_irrefl _ lo).elim

theorem y_std_dom : leadY stdΩ+c<thetaLimSup stdΩ 1 := by
  apply (dom0_iff stdLadder).2
  have K := (dom0_iff stdLadder).1 (leadY_lowdom stdLadder)
  have C := c_data.2.2.1.2.2.2
  exact ⟨.add K.1 (.lowΩ C),stdLadder.principal 2 K.2 (C.trans (stdLadder.lt_succ 1))⟩

theorem y_std_theta : IsTheta0 stdΩ y := by
  rw [← y_repr_std]
  exact (theta0_data stdLadder y_std_dom
    (.add ((UpperClosed.leadY stdLadder rfl).tlimZero stdLadder) c_data.2.2.1.1)).1

theorem y_std_penultimate : loc stdΩ y (locLen stdΩ y-1)=c := by
  have EC : c∈PSet stdΩ 0 0 y := by
    rw [←y_repr_std]
    exact ⟨Sub.app (by omega) y_std_dom (Sub.add_eps_right (leadY stdΩ) c c_data.1),
      principal_of_eps c_data.1,c_data.2.1.le,c_data.2.2.1.2.2.2⟩
  have arg : arg0 stdΩ y<arg0 stdΩ c := by
    rw [←y_repr_std,arg0_thetaLim stdLadder y_std_dom,
      show c=thetaLim stdΩ 0 (leadC stdΩ) from rfl,arg0_thetaLim stdLadder (leadC_lowdom stdLadder)]
    exact (principal_of_eps (leadC_eps stdLadder).1)
      (leadY_lt_leadC stdLadder) (c_data.2.2.1.2.2.2.trans (leadC_eps stdLadder).2)
  have p (z : Ordinal.{0}) (mem : z∈PSet stdΩ 0 0 y) (lt : z<y) : z≤c := by
    have sub : Sub stdΩ 0 z (thetaLim stdΩ 0 (leadY stdΩ+c)) := by rw [y_repr_std]; exact mem.1
    rcases theta_closed_sum_cases stdLadder (UpperClosed.leadY stdLadder rfl)
       (leadY_eps stdLadder).2.le y_std_dom sub mem.2.1 mem.2.2.2 with e | small | s
    · exact (lt.ne (e.trans y_repr_std)).elim
    · exact small.trans c_data.2.1.le
    · exact PSet_le_self stdLadder c_data.2.2.1 ⟨s,mem.2.1,mem.2.2.1,mem.2.2.2⟩
  let n := locLen stdΩ y
  have hn : 1≤n := one_le_locLen stdLadder y_std_theta (c_data.2.1.trans y_data.2.1)
  have zl := loc_lt_of_lt_locLen stdLadder y_std_theta (i := n-1) (by omega)
  have zc : loc stdΩ y (n-1)≤c := by
    rcases Nat.eq_zero_or_pos (n-1) with ez | pn
    · rw [ez,loc_zero]; exact c_data.2.1.le
    · exact p _ (loc_mem_PSet stdLadder y_std_theta pn) zl
  apply le_antisymm zc
  by_contra! h
  have q := (locNext_spec stdLadder y_std_theta zl).2.2 _ EC h
  have eq := (loc_succ_of_lt zl).symm
  rw [show n-1+1=n by omega,loc_locLen stdLadder y_std_theta] at eq
  exact arg.not_ge (eq ▸ q)

def rW : Ordinal.{0} := u*ω

theorem rW_eq : rW=ω^(u+1) := by rw [rW,opow_add,u_data.1,opow_one]
theorem rW_pr : IsPrincipal (· + ·) rW := rW_eq ▸ isPrincipal_add_omega0_opow (u+1)
theorem u_lt_rW : u<rW := by
  rw [rW_eq]
  exact ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one u)).trans_eq' u_data.1
theorem rW_lt_w : rW<w := by
  change rW<ω^rW
  have h : u+1 < rW := by
    have hu := one_lt_of_eps u_data.1
    calc u+1 < u+u := (isNormal_add_right _).strictMono hu
         _ = u*(1+1) := by rw [mul_add,mul_one]
         _ < rW := (isNormal_mul_right (zero_lt_one.trans hu)).strictMono (by exact_mod_cast (Ordinal.natCast_lt_omega0 2))
  exact ((opow_lt_opow_iff_right one_lt_omega0).2 h).trans_eq' rW_eq.symm

theorem uppU (m : ℕ) : U (m+1)=stdΩ (m+1) :=
  baseΩ_succ_of_lt_omega1 (u_lt_oneInf.trans (stdΩ_one ▸ oneInf_lt stdLadder)) _
theorem rW_lt_std_one : rW<stdΩ 1 := by
  have h : rW<oneInf stdΩ := rW_lt_w.trans (infOp_one ▸ w_data.2.2.2)
  exact h.trans (oneInf_lt stdLadder)
theorem rW_Bdom : rW<thetaLimSup B 1 :=
  (rW_lt_std_one.trans_eq (upperB 0).symm).trans (Omega_lt_thetaLimSup LB 0)
theorem rW_Udom : rW<thetaLimSup U 1 :=
  (rW_lt_std_one.trans_eq (uppU 0).symm).trans (Omega_lt_thetaLimSup LU 0)

theorem rW_repr_B : thetaLim B 0 u=rW := by
  have E : EpsTail (ω^log ω (B 0)) u := by
    have g := opow_log_Omega0 LB
    rw [g]
    exact ⟨u,0,u_data.1,y_lt_u,by simp⟩
  have bo : u<B 1 := u_lt_rW.trans (rW_lt_std_one.trans_eq (upperB 0).symm)
  rw [low_theta_eq_opow LB 0 u bo,expoT_of_tail E,←rW_eq]

theorem rW_repr_U : thetaLim U 0 1=rW := thetaLim_one_general LU 0

theorem no_tail_rW {x : Ordinal.{0}} (h : u≤x) : ¬ EpsTail x rW := by
  rintro ⟨z,n,ez,xz,f⟩
  exact (omega_mul_lt_larger_eps u_data.1 ez (h.trans_lt xz)).not_ge (by change z≤rW; rw [f]; exact le_self_add)

theorem w_repr_B : thetaLim B 0 rW=w := by
  have lo := rW_lt_std_one.trans_eq (upperB 0).symm
  have lg : log ω (B 0)=y := by change log ω y=y; conv_lhs => rw [←y_data.1]; rw [log_opow one_lt_omega0]
  have n : ¬ EpsTail (ω^log ω (B 0)) rW := by
    rw [opow_log_Omega0 LB]
    rintro ⟨z,n,ez,yz,f⟩
    -- A larger epsilon than y but no larger than u may exist. If z≤u, finite addition
    -- stays below u·ω; if u<z, the entire epsilon lies above u·ω.
    by_cases zu : z≤u
    · have ow : ω≤u := by
        have h : 1 ≤ u := (one_lt_of_eps u_data.1).le
        calc ω = ω^(1 : Ordinal.{0}) := (opow_one _).symm
             _ ≤ ω^u := opow_le_opow_right omega0_pos h
             _ = u := u_data.1
      have nn : (n : Ordinal.{0}) < rW := ((Ordinal.natCast_lt_omega0 n).trans_le ow).trans u_lt_rW
      have ze : z+(n:Ordinal.{0})<rW := rW_pr (zu.trans_lt u_lt_rW) nn
      exact ze.ne f.symm
    · exact (omega_mul_lt_larger_eps u_data.1 ez (lt_of_not_ge zu)).not_ge (by change z≤rW; rw [f]; exact le_self_add)
  rw [low_theta_eq_opow LB 0 rW lo,expoT_of_not_tail n,lg,
    rW_pr.add_eq_right (y_lt_u.trans u_lt_rW)]
  rfl

theorem w_repr_U : thetaLim U 0 rW=w := by
  have lo := rW_lt_std_one.trans_eq (uppU 0).symm
  have lg : log ω (U 0)=u := by change log ω u=u; conv_lhs => rw [←u_data.1]; rw [log_opow one_lt_omega0]
  have n : ¬ EpsTail (ω^log ω (U 0)) rW := by
    rw [opow_log_Omega0 LU]
    exact no_tail_rW le_rfl
  rw [low_theta_eq_opow LU 0 rW lo,expoT_of_not_tail n,lg,rW_pr.add_eq_right u_lt_rW]
  rfl

theorem w_in_B : IsTheta0 B w := by
  have td : TLim B 0 rW := by
    rw [←rW_repr_B]
    have U0 : TLim B 0 u := by
      rw [←u_repr_B]
      exact (theta0_data LB u_B_dom ((UpperClosed.block LB (m := 0) (n := 0) (by decide)).tlimZero LB)).1.1
    exact .high le_rfl ((u_lt_rW.trans (rW_lt_std_one.trans_eq (upperB 0).symm)).trans (LB.lt_succ 1)) U0
  rw [←w_repr_B]
  exact (theta0_data LB rW_Bdom td).1

theorem w_in_U : IsTheta0 U w := by
  have one : 1<U 0 := (one_lt_of_eps u_data.1)
  have td : TLim U 0 rW := by
    rw [←rW_repr_U]
    exact .high le_rfl ((LU.one_lt 1)) (.lowΩ one)
  rw [←w_repr_U]
  exact (theta0_data LU rW_Udom td).1

theorem w_loc_U : locLen U w=1 := by
  have lo := w_data.1
  apply locLen_one_of_next LU w_in_U lo
  apply locNext_max LU w_in_U lo w_in_U.self_mem lo
  intro z h up
  have sub := h.1
  rw [←w_repr_U] at sub
  rcases Sub.app_cases LU sub rW_Udom with ez | ⟨_,sub⟩
  · exact ez.trans w_repr_U ▸ le_rfl
  rw [←rW_repr_U] at sub
  rcases Sub.app_cases LU sub ((LU.one_lt 0).trans (Omega_lt_thetaLimSup LU 0)) with ez | ⟨_,sub⟩
  · rw [ez,←w_repr_U,arg0_thetaLim LU rW_Udom,
      arg0_thetaLim LU ((LU.one_lt 0).trans (Omega_lt_thetaLimSup LU 0))]
    exact ((one_lt_of_eps u_data.1).trans u_lt_rW).le
  · exact (up.not_ge ((sub_small LU sub le_rfl).trans (one_lt_of_eps u_data.1).le)).elim

theorem w_loc_B : locLen B w=2 := by
  have lo : y<w := y_lt_u.trans w_data.1
  have uT : IsTheta0 B u := by
    rw [←u_repr_B]
    exact (theta0_data LB u_B_dom ((UpperClosed.block LB (m := 0) (n := 0) (by decide)).tlimZero LB)).1
  have idom : u<thetaLimSup B 1 :=
    (u_lt_rW.trans (rW_lt_std_one.trans_eq (upperB 0).symm)).trans (Omega_lt_thetaLimSup LB 0)
  have memu : u∈PSet B 0 0 w := by
    refine ⟨?_,principal_of_eps u_data.1,y_lt_u.le,uT.2.2.2⟩
    rw [←w_repr_B]
    refine .app (by omega) rW_Bdom ?_
    rw [←rW_repr_B]
    exact .app (by omega) idom .refl
  have casesW (z : Ordinal.{0}) (h : z∈PSet B 0 0 w) (lt : y<z) : z=w ∨ z=rW ∨ z=u := by
    have sub := h.1
    rw [←w_repr_B] at sub
    rcases Sub.app_cases LB sub rW_Bdom with e | ⟨_,s⟩
    · exact .inl (e.trans w_repr_B)
    rw [←rW_repr_B] at s
    rcases Sub.app_cases LB s idom with e | ⟨_,t⟩
    · exact .inr (.inl (e.trans rW_repr_B))
    rw [←u_repr_B] at t
    rcases theta_closed_cases LB (UpperClosed.block LB (n := 0) (by decide)) u_B_dom
      t h.2.1 h.2.2.2 with e | small
    · exact .inr (.inr (e.trans u_repr_B))
    · exact (lt.not_ge (small.trans (c_data.2.1.trans y_data.2.1).le)).elim
  have wu : arg0 B w<arg0 B u := by
    rw [←w_repr_B,arg0_thetaLim LB rW_Bdom,←u_repr_B,arg0_thetaLim LB u_B_dom]
    exact (rW_lt_std_one.trans_eq (upperB 0).symm).trans_le (block_ge LB 1)
  have ru : arg0 B rW<arg0 B u := by
    conv_lhs => rw [←rW_repr_B,arg0_thetaLim LB idom]
    conv_rhs => rw [←u_repr_B,arg0_thetaLim LB u_B_dom]
    exact (u_lt_rW.trans (rW_lt_std_one.trans_eq (upperB 0).symm)).trans_le (block_ge LB 1)
  have rw' : arg0 B rW<arg0 B w := by
    conv_lhs => rw [←rW_repr_B,arg0_thetaLim LB idom]
    conv_rhs => rw [←w_repr_B,arg0_thetaLim LB rW_Bdom]
    exact u_lt_rW
  apply locLen_two_of_next LB w_in_B lo w_data.1
  · apply locNext_max LB w_in_B lo memu y_lt_u
    intro z h lt
    rcases casesW z h lt with rfl | rfl | rfl
    · exact wu.le
    · exact ru.le
    · exact le_rfl
  · apply locNext_max LB w_in_B w_data.1 w_in_B.self_mem w_data.1
    intro z h lt
    rcases casesW z h (y_lt_u.trans lt) with rfl | rfl | rfl
    · exact le_rfl
    · exact rw'.le
    · exact (lt_irrefl _ lt).elim

theorem concrete_eval : EvalConfig c y u w := by
  have m := mu_order
  refine ⟨⟨.inl rfl,c_data.1,y_data.1,u_data.1,c_data.2.1,y_data.2.1,y_lt_u,w_data.1,
    w_data.2.1,w_data.2.2.1,w_data.2.2.2,m.1,m.2.1,m.2.2.1,m.2.2.2,
    y_loc_in_A,w_loc_B⟩,u_loc_in_A,w_loc_U,?_⟩
  simpa [baseΩ_one] using y_std_penultimate

theorem actual_wilken_thm336_failure : ¬ Thm336Full := concrete_eval.thm_3_36_full_fails

theorem w_lt_c_hat : w < hatOp 1 c := by
  let b := hatOp 1 c
  have C := concrete_eval.crux
  have wt : IsTheta0 A w := evalTheta (.inr c_data.1) w_data.2.2.1 C.cw.le
    (by change w<oneInf A; rw [hcy,←infOp_one]; exact C.wInf)
  have hmem : b∈hatSet 1 c := (hatOp_spec (.inl rfl) c_data.1 c_data.2.1 C.cInf).1
  by_contra! bw
  have ub : u<b := C.u_le_c.trans_lt hmem.2.2.2
  have cb : c<b := hmem.2.1
  have mb : IsMultPrincipal b := hmem.1
  have pb : IsAddPrincipal b := by
    refine ⟨isPrincipal_add_of_isPrincipal_mul mb.1 ?_, mb.2.ne_bot⟩
    exact (show (2 : Ordinal.{0})<b from
      (show (2 : Ordinal.{0})≤c from by
        simpa only [succ_eq_add_one,one_add_one_eq_two] using Order.succ_le_of_lt c_data.2.1).trans_lt cb).ne'
  have bi : b < infOp c := by
    change b<oneInf A
    rw [hcy,←infOp_one]
    exact bw.trans_lt w_data.2.2.2
  have bt : IsTheta0 A b := evalTheta (.inr c_data.1) pb cb.le bi
  have sub := C.cov_cuw.sublist (.inr c_data.1) wt
  have um : u ∈ locList c w := sub.subset (by simp)
  obtain ⟨uw,leW⟩ := loc_eq_of_mem (.inr c_data.1) wt um
  let n := locLen A u
  change loc A w n=u at uw
  change n≤locLen A w at leW
  have agr : ∀ i≤n, loc A u i=loc A w i := by
    intro i hi
    have p := (loc_loc LA wt leW).2 i hi
    rwa [uw] at p
  have res := loc_prefix_between LA u_data.2.2.1 bt wt ub.le bw (i := n) le_rfl leW agr
  have u_at : loc A b n=u := (res.2 _ le_rfl).trans uw
  have npos : 0<n := by dsimp [n]; rw [u_loc_in_A]; decide
  have nlt : n<locLen A b := by
    apply res.1.lt_of_ne
    intro z
    have bad := loc_locLen LA bt
    rw [←z,u_at] at bad
    exact ub.ne bad
  have bu : b≤muBase c u :=
    bw.trans (C.w_le_u.trans_eq
      (muBase_between (.inl rfl) c_data.1 u_data.1 c_data.2.1 u_data.2.1 C.uInf))
  have nge : n≤tsIndex c b := by
    unfold tsIndex
    apply Nat.le_findGreatest nlt.le
    exact .inr ⟨nlt,by rw [show loc (baseΩ c) b n=loc A b n from rfl,u_at]; exact bu⟩
  have ne : tsIndex c b≠0 := (npos.trans_le nge).ne'
  have pred := tsIndex_parent (.inr c_data.1) pb cb bi ne
  have e := tsMult_at (i := tsIndex c b) rfl ne pred.2.2.1
  have single := hmem.2.2.1
  rw [tsBase_mult (.inr c_data.1) mb cb bi,e] at single
  have ll := congrArg List.length single
  simp only [List.length_append,List.length_singleton,Nat.add_eq_right] at ll
  exact tsMult_ne_nil _ _ (List.length_eq_zero_iff.mp ll)

theorem w_lt_y_hat : w < hatOp 1 y :=
  concrete_eval.crux.w_le_y.trans_lt
    (hatOp_spec (.inl rfl) y_data.1 concrete_eval.one_y concrete_eval.crux.yInf).1.2.2.2

theorem actual_same_case4 : evalFourth [c,u] w = some (c :: sk w y) ∧
    evalFourth [y,u] w = some (c :: sk w y) :=
  ⟨concrete_eval.fourth_cuw,concrete_eval.fourth_yuw⟩

theorem actual_eval_collision : evalO [c,u,w] = evalO [y,u,w] :=
  concrete_eval.evalO_eq

theorem actual_thm336_2_fails :
    ¬ ∀ s, IsExtTS s → tsExt (evalO s)=s :=
  concrete_eval.thm_3_36_2_fails

theorem actual_thm336_3_fails :
    ¬ ∀ s v, IsExtTS s → IsExtTS v → (SeqLexLT s v ↔ evalO s < evalO v) :=
  concrete_eval.thm_3_36_3_fails

theorem between_one_not_upsilon {a : Ordinal.{0}} (al : 1<a) (au : a < infOp 1) :
    a ∉ Set.range upsilon := by
  rintro ⟨i,rfl⟩
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ i) with h | h
  · subst i
    simp [upsilon_zero] at al
  · have io : 1 ≤ i := one_le_iff_pos.mpr h
    exact au.not_ge (upsilon_one ▸ upsilon_strictMono.monotone io)

theorem both_printed_h_guards :
    c ∉ Set.range upsilon ∧ y ∉ Set.range upsilon ∧
    c<w ∧ y<w ∧ w<hatOp 1 c ∧ w<hatOp 1 y :=
  ⟨between_one_not_upsilon c_data.2.1 concrete_eval.crux.cInf,
   between_one_not_upsilon concrete_eval.one_y concrete_eval.crux.yInf,
   concrete_eval.crux.cw,concrete_eval.crux.yw,w_lt_c_hat,w_lt_y_hat⟩

theorem concrete_cover {a : Ordinal.{0}} (P : c<a) (Q : a<w) (ea : IsEps a)
    (ca : a≤muBase 1 c) (aw : w≤muBase 1 a) :
    IsMuCover 1 c w [c,a,w] := by
  let E := concrete_eval
  have wi : w < infOp c := E.crux.infOp_c ▸ E.crux.wInf
  have ai : a < infOp c := Q.trans wi
  have am : w≤muBase c a :=
    aw.trans_eq (muBase_between (.inl rfl) c_data.1 ea c_data.2.1 P (Q.trans E.crux.wInf))
  refine ⟨.inl rfl,c_data.1,c_data.2.1,E.crux.cInf,E.crux.pw,P.le.trans Q.le,wi,
    .inr ⟨a,[w],rfl,rfl,?_,P,ca⟩⟩
  rw [IsTS,max_eq_left c_data.2.1.le]
  exact Tracking.more (.first P ea ai) E.crux.pw E.one_w wi am

theorem concrete_cover_pair :
    IsMuCover 1 c w (mts 1 c w) ∧ IsMuCover 1 c w [c,u,w] ∧
      SeqLexLT (mts 1 c w) [c,u,w] ∧ (mts 1 c w).length=3 := by
  let E := concrete_eval
  rw [E.crux.mts_cw]
  exact ⟨concrete_cover E.crux.cy E.crux.yw E.crux.ey E.crux.y_le_c E.crux.w_le_y,
    concrete_cover (E.crux.cy.trans E.crux.yu) E.crux.uw E.crux.eu E.crux.u_le_c E.crux.w_le_u,
    List.Lex.cons (List.Lex.rel E.crux.yu),rfl⟩

theorem no_shorter_literal_cover (s : List Ordinal.{0}) (h : IsMuCover 1 c w s) : 3≤s.length := by
  rcases h.2.2.2.2.2.2.2 with ⟨_,cw⟩ | ⟨z,r,rfl,l,_,_,zμ⟩
  · exact (concrete_eval.crux.cw.ne cw).elim
  · cases r with
    | nil =>
      simp at l
      exact (concrete_eval.crux.c_lt_w.not_ge (l ▸ zμ)).elim
    | cons p r => simp

theorem actual_W20_hypotheses_fail : ¬ MuCruxAll ∧ ¬ MtsRejectAll ∧ ¬ MtsLexMaxAll :=
  crux_hypotheses_fail_of_config concrete_eval.toCrux

end
end LogicUnity.CrossRepo.Wilken2021W22Witness
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.low_theta_eq_opow
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.IT_shift_leadC
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.iota_c_exact
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.c_mu_exact
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.mu_order
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.y_loc_in_A
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.u_loc_in_A
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.w_loc_B
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.w_loc_U
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.y_std_penultimate
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.concrete_eval
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.both_printed_h_guards
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.actual_same_case4
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.actual_eval_collision
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.actual_thm336_2_fails
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.actual_thm336_3_fails
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.actual_wilken_thm336_failure
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.concrete_cover_pair
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.no_shorter_literal_cover
#print axioms LogicUnity.CrossRepo.Wilken2021W22Witness.actual_W20_hypotheses_fail
