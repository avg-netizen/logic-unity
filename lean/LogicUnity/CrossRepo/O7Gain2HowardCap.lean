import LogicUnity.CrossRepo.O7Gain2Spine
import LogicUnity.CrossRepo.O5Gain2NextEps

/-! The old bills are cofinal, but a single old bill suffices after
re-pricing the spine. Reflection now gives strictness. -/
namespace LogicUnity.CrossRepo.O7Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.CrossRepo.O6Gain2
open LogicUnity.CrossRepo.O3Gain2Bound (Invariant N N_least)
open LogicUnity.CrossRepo.O4Gain2OpAction (nextEps nextEps_spec)
open LogicUnity.CrossRepo.O5Gain2NextEps (jump)
open LogicUnity.Lanes.AstraA2.Operators (Op)
open LogicUnity.Lanes.OpusA (B)
open scoped Ordinal
variable {a b x : O} {k F : Op}

theorem first (e : E a) : bandTower a 1 = a^ω := by
  simp only [bandTower,B,←epsilon_mul_omega_as_power e,←epsilon_omega_power_as_power e]

theorem principal (e : E a) : IsPrincipal (·+·) (a^ω) := by
  rw [←first e]; exact isPrincipal_add_omega0_opow _

theorem pair_lt (pr : IsPrincipal (·+·) b) (h : R k a < b) : block k 0 a < b := by
  simp only [block,mul_zero,zero_add]; exact pr h h

theorem depth_lt (e : E a) (j : ℕ) : depth j a < a^ω := by
  have h := epsilon_lt_omega_power e
  exact principal e (principal e h h) (pair_lt (principal e) (key_lt e j))

theorem second_lt (e : E a) (j : ℕ) : block (expK (depth j)) 0 a < bandTower a 2 := by
  apply pair_lt (isPrincipal_add_omega0_opow _)
  exact double_lt ((depth_lt e j).trans_eq (first e).symm)

theorem bill_lt_bandTower (e : E a) (K : ℕ) : bill K a < bandTower a 2 := by
  have pr : IsPrincipal (·+·) (bandTower a 2) := isPrincipal_add_omega0_opow _
  have h := ((depth_code 0).low e (ep e)).trans_lt ((depth_lt e 0).trans_eq (first e).symm)
  have l : a < bandTower a 2 := by simpa only [e] using! double_lt h
  exact pr (pr (pr l l) (second_lt e 0)) (second_lt e (K+1))

theorem tower_invariant : Invariant (towerMinimum 2) := by
  obtain ⟨e,h⟩ := (towerMinimum_least 2).1
  exact ⟨ep e,fun K => Z_cost K e (ep e) (down h ((bill_code K).low e (ep e))
    (bill_lt_bandTower e K).le)⟩

theorem tower_lt_howard (k : ℕ) : towerMinimum k < howardThreshold :=
  (towerMinimum_strictMono (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup towerMinimum (k+1))

theorem cap : (⨆ n, LevelReachOps.Λ n 0) < N ∧ N ≤ towerMinimum 2 ∧ N < howardThreshold :=
  ⟨O5Gain2Level2.sup_Λ_lt_N,N_least.2 tower_invariant,
    (N_least.2 tower_invariant).trans_lt (tower_lt_howard 2)⟩

/-- The K-dependent O6 bills cannot be reflected as one strictly smaller test. -/
theorem bill_sup (e : E a) : (⨆ K : ℕ, bill K a) = bandTower a 2 := by
  refine le_antisymm (Ordinal.iSup_le fun K => (bill_lt_bandTower e K).le) ?_
  change (ω:O) ^ ω ^ (bandTower a 1) ≤ _
  have eq : a^ω = ⨆ i : ℕ, a^(i:O) := by
    rw [←Order.IsNormal.map_iSup (isNormal_opow (big e)) Ordinal.bddAbove_of_small,Ordinal.iSup_natCast]
  rw [first e,eq]
  rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
  rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun K => le_trans ?_ (Ordinal.le_iSup (fun i => bill i a) K)
  have low : a ^ (K:O) ≤ R (key (K+1)) a := by
    change _ ≤ TransfinitePowers.px a _
    rw [TransfinitePowers.px_eq_opow e,Nat.cast_succ]
    exact (isNormal_opow (big e)).monotone ((le_self_add.trans le_self_add).trans le_add_self)
  have d : a ^ (K:O) ≤ depth (K+1) a := low.trans (le_add_self.trans le_add_self)
  have m := (isNormal_opow one_lt_omega0).monotone ((isNormal_opow one_lt_omega0).monotone d)
  exact m.trans (le_add_self.trans le_add_self)

theorem price_lt_bill (e : E a) (K j : ℕ) : price K a < bill j a := by
  have k : a*ω ≤ depth (j+1) a := by
    have l : R (key 0) a = a*a := by
      simp only [key,R,TransfinitePowers.kx,Nat.cast_zero,zero_add,mul_one,opow_add,e]
    exact (mul_le_mul_right (omega_lt_of_epsilon e).le a).trans (l.ge.trans
      ((keyMono e (Nat.zero_le (j+1))).trans (le_add_self.trans le_add_self)))
  have d : a^ω ≤ expK (depth (j+1)) a := by
    rw [epsilon_omega_power_as_power e]
    exact (isNormal_opow one_lt_omega0).monotone k
  apply gap _ e (ep e)
  exact (principal e (principal e (epsilon_lt_omega_power e)
    (pair_lt (principal e) (key_lt e (K+2)))) (epsilon_lt_omega_power e)).le.trans d

theorem uniform (e : E a) (j : ℕ) (h : Hit a (bill j a)) : Invariant a :=
  ⟨ep e,fun K => price_Z K e (ep e) (down h ((price_code K).low e (ep e))
    (price_lt_bill e K j).le)⟩

theorem reflect_invariant (e : E a) (h : Hit a (bandTower a 2)) (hx : x < a) :
    ∃ b < a, x < b ∧ Invariant b := by
  obtain ⟨b,eb,_,xb,ba,hb⟩ := reflect (bill_code 0) e (ep e) h (bill_lt_bandTower e 0) x hx
  exact ⟨b,ba,xb,uniform eb 0 hb⟩

theorem strict : N < towerMinimum 2 := by
  obtain ⟨e,h⟩ := (towerMinimum_least 2).1
  obtain ⟨b,ba,_,hb⟩ := reflect_invariant e h (ep e)
  exact (N_least.2 hb).trans_lt ba

/-- Repeated reflection protects first individual epsilon steps, then
whole jumps, and finally their supremum. -/
def Dense (P : O → Prop) (a : O) := ∀ x < a, ∃ b < a, x < b ∧ P b

theorem closedJump {P : O → Prop} (d : Dense P a) {g : Op}
    (step : ∀ {b x}, P b → x < b → g x < b) (xa : x < a) :
    (⨆ i : ℕ, g^[i] x) < a := by
  obtain ⟨b,ba,xb,hb⟩ := d x xa
  refine lt_of_le_of_lt (Ordinal.iSup_le fun i => le_of_lt ?_) ba
  induction i with
  | zero => exact xb
  | succ i ih => rw [Function.iterate_succ_apply']; exact step hb ih

theorem epsStep (h : Dense E a) (xa : x < a) : nextEps x < a := by
  obtain ⟨b,ba,xb,hb⟩ := h x xa
  exact ((nextEps_spec x).2 ⟨xb,hb⟩).trans_lt ba

theorem denseStep {P : O → Prop} (f : Code 0 F) (e : E a) (r : Hit a b) (lt : F a < b)
    (s : ∀ {d}, E d → Hit d (F d) → P d) : Dense P a := by
  intro x xa
  obtain ⟨d,ed,_,xd,da,hd⟩ := reflect f e (ep e) r lt x xa
  exact ⟨d,da,xd,s ed hd⟩

theorem bill_inc (e : E a) (i : ℕ) : bill i a < bill (i+1) a := by
  refine spend_gap _ (depth_code _) e (ep e) (ep e) ((isNormal_add_right _).strictMono ?_)
  simp only [block,mul_zero,zero_add]
  have h : R (key (i+1)) a + R (key (i+1)) a < R (key (i+1+1)) a := by
    rw [key_step e (i+1)]
    have l := (isNormal_mul_right (bpos (key (i+1)) a)).strictMono (plus e (big e) (big e))
    simpa only [mul_add,mul_one] using l
  exact h.trans_le le_self_add

theorem jump_cap (e : E a) (r : Hit a (bill 3 a)) (xa : x < a) :
    (⨆ j : ℕ, jump^[j] x) < a := by
  have d1 {b} (eb : E b) (h : Hit b (bill 1 b)) : Dense E b :=
    denseStep (bill_code 0) eb h (bill_inc eb 0) (fun ed _ => ed)
  have d2 {b} (eb : E b) (h : Hit b (bill 2 b)) : Dense (Dense E) b :=
    denseStep (bill_code 1) eb h (bill_inc eb 1) d1
  exact closedJump (denseStep (bill_code 2) e r (bill_inc e 2) d2)
    (fun h y => closedJump h epsStep y) xa

theorem placement : (⨆ n, LevelReachOps.Λ n 0) < N ∧ N < (⨆ j : ℕ, jump^[j] N) ∧
    (⨆ j : ℕ, jump^[j] N) < towerMinimum 2 ∧ towerMinimum 2 < howardThreshold := by
  obtain ⟨e,h⟩ := (towerMinimum_least 2).1
  exact ⟨cap.1,(O5Gain2NextEps.iter_lt_jump N 0).trans_le
    (Ordinal.le_iSup (fun j => jump^[j] N) 1),jump_cap e (down h
      ((bill_code 3).low e (ep e)) (bill_lt_bandTower e 3).le) strict,tower_lt_howard 2⟩

#print axioms bill_lt_bandTower
#print axioms tower_invariant
#print axioms tower_lt_howard
#print axioms cap
#print axioms bill_sup
#print axioms price_lt_bill
#print axioms uniform
#print axioms reflect_invariant
#print axioms strict
#print axioms jump_cap
#print axioms placement
end LogicUnity.CrossRepo.O7Gain2
