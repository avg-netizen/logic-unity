import LogicUnity.CrossRepo.DotWilkenBridgePowerStarts
import LogicUnity.CrossRepo.DotWilkenHeightCyclePower
import LogicUnity.CrossRepo.DotWilkenBridgeOmegaTerminal

namespace LogicUnity.CrossRepo.DotWilkenBridgeHighStarts
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight DotWilkenBridgeBlockFold

open DotWilkenBridgePowerStarts (nuVal_grid_lower)

/-- The exact positive-power start across the first repeating
high corridor. μ itself may already exceed the whole first corridor. -/
theorem nuVal_power_exact_through_first_cycles {R : Rows} (hR : presents (·≤2) false R)
    {α η : O} (aA : α<A) (ep : (ω:O)^α=α) (cycle : η≤α*ω)
    (ηp : 0<η) (ηm : (ω:O)^η≤muVal R α) :
    nuVal R α ((ω:O)^η)=kappaVal R α*(ω:O)^η := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal R α
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  apply le_antisymm _ (nuVal_grid_lower hR aA ep ηm)
  revert cycle ηp ηm
  induction η using Ordinal.limitRecOn with
  | zero => intro _ h; exact (lt_irrefl _ h).elim
  | add_one i ih =>
    intro cycle _ hm
    let D : O := (ω:O)^i
    have Dp : 0<D := opow_pos _ omega0_pos
    have im : D≤muVal R α := (opow_le_opow_right omega0_pos (lt_add_one i).le).trans hm
    have Goal : D*ω≤muVal R α := by
      change (ω:O)^i*ω≤muVal R α
      rwa [←opow_add_one]
    let B := k*D*4
    have Bω : B*ω=k*(D*ω) := by
      change (k*D*4)*ω = _
      rw [mul_assoc (k*D), (show (4:O)*ω=ω from Ordinal.natCast_mul_omega0 (n:=4) (by decide)),mul_assoc]
    have iwidth : i<α*ω := (lt_add_one i).trans_le cycle
    have Dk : nuVal R α D≤k*D*2 := by
      rcases eq_zero_or_pos i with rfl|p
      · have N := nuVal_succ_eq_lh2_add_kappa hR a1 aA ai
          (muVal_pos_of_epsilon hR aA ep)
        simpa only [D,opow_zero,mul_one,Ordinal.mul_two,zero_add,lh2_nuVal_zero hR a1 aA ai]
          using N.le
      · have L : nuVal R α D≤k*D := ih iwidth.le p im
        exact L.trans ((mul_one (k*D)).symm.le.trans (mul_le_mul_right (by norm_num : (1:O)≤2) _))
    have DnatLT (n : ℕ) : D*(n:O)<D*ω :=
      (Ordinal.isNormal_mul_right Dp).strictMono (natCast_lt_omega0 n)
    have ub : ∀ n : ℕ, nuVal R α (D*(n:O))≤ B*((n:O)+1) := by
      intro n
      induction n with
      | zero =>
        have one : k≤k*D := (mul_one k).symm.le.trans
          (mul_le_mul_right (Order.one_le_iff_pos.2 Dp) k)
        have two : (1:O)≤4 := by norm_num
        simpa only [Nat.cast_zero,mul_zero,zero_add,mul_one,nuVal_zero hR a1 aA ai] using
          one.trans ((mul_one (k*D)).symm.le.trans (mul_le_mul_right two (k*D)))
      | succ n hn =>
        rcases eq_zero_or_pos i with rfl|ip
        · have nω : (n:O)<muVal R α := by
            exact (natCast_lt_omega0 n).trans_le (by simpa only [D,opow_zero,one_mul] using Goal)
          have l2 : lh2 R (nuVal R α (n:O)) = nuVal R α (n:O) := by
            cases n with
            | zero =>
              simpa only [Nat.cast_zero,nuVal_zero hR a1 aA ai] using
                (lh2_nuVal_zero hR a1 aA ai)
            | succ t =>
              rw [Nat.cast_succ]
              exact lh2_nuVal_succ_eq_self hR a1 aA ai ((lt_add_one _).trans nω)
          have hn' : nuVal R α (n:O) ≤ B*((n:O)+1) := by
            simpa only [D,opow_zero,one_mul] using hn
          have bK : k≤B := by
            simpa only [B,D,opow_zero,mul_one] using
              (mul_le_mul_right (by norm_num : (1:O)≤4) k : k*1≤k*4)
          change nuVal R α ((ω:O)^0 * (↑(n+1):O)) ≤ B*(↑(n+1)+1)
          rw [opow_zero,one_mul,Nat.cast_succ,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai nω,
            l2,mul_add_one]
          exact add_le_add hn' bK
        · have uP : (1:O)<D := by
            rw [←opow_zero ω]
            exact (opow_lt_opow_iff_right one_lt_omega0).2 ip
          have absorb : (1:O)+D=D := (isPrincipal_add_omega0_opow i).add_eq_right uP
          have yn : D*(n:O)<muVal R α := (DnatLT n).trans_le Goal
          have E : nuVal R α (D*(↑(n+1):O))=
              lh2 R (nuVal R α (D*(n:O)))+nuVal R α D := by
            rw [Nat.cast_succ,mul_add_one,←absorb,←add_assoc,absorb]
            have J := nuVal_add_succ hR a1 aA ai yn im
            simpa only [add_assoc,absorb] using J
          have Bl : lh2 R (nuVal R α (D*(n:O)))≤nuVal R α (D*(n:O))+k*D*2 := by
            cases n with
            | zero =>
              rw [Nat.cast_zero,mul_zero,lh2_nuVal_zero hR a1 aA ai,nuVal_zero hR a1 aA ai]
              exact le_self_add
            | succ p =>
              have E' : D*(↑(p+1):O)=D*((p:O)+1) := by rw [Nat.cast_succ]
              have xn : D*(↑(p+1):O)<muVal R α := by simpa only [Nat.cast_succ] using yn
              have dl : (ω:O)^i≤D*(↑(p+1):O) := by
                rw [E',mul_add_one]
                exact le_add_self
              have pp : 0<D*(↑(p+1):O) := mul_pos Dp (by exact_mod_cast (Nat.succ_pos p))
              have cap := powerCap_first_cycles hR aA ep iwidth (dl.trans_lt xn)
              have G : logend (D*(↑(p+1):O))=i :=
                (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective
                  ((opow_logend pp.ne').trans
                    (tEnd_eq (isPrincipal_add_omega0_opow i) Dp.ne' E'))
              have leq := native_lh2_from_powerCap_at_exponent hR aA ep xn pp G cap
              rw [G] at leq
              rw [leq]
              exact add_le_add_right
                ((mul_le_mul_right (right_le_opow i one_lt_omega0) k).trans
                  ((mul_one (k*D)).symm.le.trans (mul_le_mul_right (by norm_num : (1:O)≤2) _))) _
          rw [E,Nat.cast_succ,mul_add_one]
          have C : k*D*2+k*D*2=B := by
            change k*D*2+k*D*2=k*D*4
            rw [←mul_add]
            norm_num
          exact (add_le_add Bl Dk).trans (by rw [add_assoc,C]; exact add_le_add_left hn _)
    have hCof : ∀ x < D*ω, ∃ n : ℕ, x < D*((n:O)+1) := by
      intro x xx
      have dvd : x/D<ω := (Ordinal.lt_mul_iff_div_lt Dp.ne').1 xx
      obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 dvd
      refine ⟨n,?_⟩
      rw [←N,mul_add_one]
      conv_lhs => rw [←Ordinal.div_add_mod x D]
      exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt x Dp.ne')
    have Q : (ω:O)^(i+1)=D*ω := by rw [opow_add_one]
    rw [Q,nuVal_isLimit_eq_iSup hR a1 aA ai
      (Q ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow (zero_le.trans_lt (lt_add_one i))) Goal]
    apply Ordinal.iSup_le
    intro g
    obtain ⟨n,L⟩ := hCof _ g.2
    have hn : D*((n:O)+1)≤muVal R α := by
      rw [←Nat.cast_succ]
      exact (DnatLT _).le.trans Goal
    have H := (nuVal_le_nuVal_iff hR a1 aA ai (L.le.trans hn) hn).2 L.le
    have t := ub (n+1)
    rw [Nat.cast_succ] at t
    exact H.trans (t.trans (((Ordinal.isNormal_mul_right
      (mul_pos (mul_pos kp Dp) (by norm_num : (0:O)<4))).monotone
        ((show ((n:O)+1)+1<ω by
          rw [←Nat.cast_succ,←Nat.cast_succ]; exact natCast_lt_omega0 _)).le).trans_eq Bω))
  | limit η L ih =>
    intro cycle _ hm
    have le := RnCarlsonRecurrence.isSuccLimit_omega0_opow L.bot_lt
    rw [nuVal_isLimit_eq_iSup hR a1 aA ai le hm]
    apply Ordinal.iSup_le
    intro g
    obtain ⟨δ,δt,gδ⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt L).1 g.2
    let δ' := δ+1
    have δ't : δ'<η := L.add_one_lt δt
    have Dm := ((opow_lt_opow_iff_right one_lt_omega0).2 δ't).le.trans hm
    have gD := gδ.trans_le (opow_le_opow_right omega0_pos (lt_add_one δ).le)
    exact ((nuVal_le_nuVal_iff hR a1 aA ai (gD.le.trans Dm) Dm).2 gD.le).trans
      ((ih δ' δ't (δ't.le.trans cycle) (zero_le.trans_lt (lt_add_one δ)) Dm).trans
        (mul_le_mul_right ((opow_lt_opow_iff_right one_lt_omega0).2 δ't).le k))

set_option pp.fullNames true in
#print axioms nuVal_power_exact_through_first_cycles
/-- Exact native row-two wall in every nonterminal block of
the first high corridor. -/
theorem native_lh2_before_cycle_limit {R : Rows} (hR : presents (·≤2) false R)
    {α ξ : O} (aA : α<A) (ep : (ω:O)^α=α) (p : 0<ξ)
    (nt : ξ<muVal R α) (b : ξ<(ω:O)^(α*ω)) :
    lh2 R (nuVal R α ξ)=nuVal R α ξ+kappaVal R α*logend ξ := by
  have l : (ω:O)^logend ξ≤ξ := (opow_logend p.ne').trans_le (tEnd_le p.ne')
  have e := (opow_lt_opow_iff_right one_lt_omega0).1 (l.trans_lt b)
  exact native_lh2_from_powerCap_at_exponent hR aA ep nt p rfl
    (powerCap_first_cycles hR aA ep e (l.trans_lt nt))

/-- Exact native accumulation for positive ordinals when appending
one positive-power term; it is generally not ordinary κ-scaling. -/
theorem native_nu_add_power_before_cycle_limit {R : Rows} (hR : presents (·≤2) false R)
    {α ξ η : O} (aA : α<A) (ep : (ω:O)^α=α) (p : 0<ξ)
    (b : ξ<(ω:O)^(α*ω)) (ηb : η≤α*ω) (h : ξ+(ω:O)^η≤muVal R α) :
    nuVal R α (ξ+(ω:O)^η)=nuVal R α ξ+kappaVal R α*(logend ξ+(ω:O)^η) := by
  have ηm : (ω:O)^η≤muVal R α := le_add_self.trans h
  have nt : ξ<muVal R α := (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_le h
  have W := native_lh2_before_cycle_limit hR aA ep p nt b
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  rcases eq_zero_or_pos η with rfl|ηp
  · rw [opow_zero,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai nt,W,mul_add_one,add_assoc]
  have H := nuVal_power_exact_through_first_cycles hR aA ep ηb ηp ηm
  have absorb : (1:O)+(ω:O)^η=(ω:O)^η :=
    (isPrincipal_add_omega0_opow η).add_eq_right
      ((opow_zero (ω:O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 ηp))
  calc
    nuVal R α (ξ+(ω:O)^η)=nuVal R α ((ξ+1)+(ω:O)^η) := by rw [add_assoc,absorb]
    _ = _ := by rw [nuVal_add_succ hR a1 aA ai nt ηm,W,H,mul_add,add_assoc]

/-- At the critical exponent α, coefficient n+1 is carried to 2n+1.
The exact ν-start formula at powers alone does not license linear
scaling of all ν-indices. -/
theorem native_nu_exact_critical_coefficients {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (n : ℕ)
    (h : α*((n+1:ℕ):O)≤muVal R α) :
    nuVal R α (α*((n+1:ℕ):O))=kappaVal R α*α*((2*n+1:ℕ):O) := by
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have ac : α≤α*ω := Ordinal.le_mul_left _ omega0_pos
  induction n with
  | zero =>
    simpa only [Nat.zero_add,Nat.mul_zero,Nat.cast_one,mul_one,ep] using
      nuVal_power_exact_through_first_cycles hR aA ep ac p (ep.symm ▸ (by
        simpa only [Nat.zero_add,Nat.cast_one,mul_one] using h : α≤muVal R α))
  | succ n IH =>
    let ξ : O := α*((n+1:ℕ):O)
    have ξp : 0<ξ := mul_pos p (by exact_mod_cast (Nat.succ_pos n))
    have ξb : ξ<(ω:O)^(α*ω) := by
      have C : ξ<α*ω := (Ordinal.isNormal_mul_right p).strictMono (natCast_lt_omega0 _)
      exact C.trans_le (right_le_opow _ one_lt_omega0)
    have H : ξ+α≤muVal R α := by
      simpa only [ξ,Nat.cast_succ,mul_add_one] using h
    have G : logend ξ=α :=
      (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective
        ((opow_logend ξp.ne').trans (tEnd_eq (c:=(n:O)) (isPrincipal_add_omega0_opow α)
          (opow_pos α omega0_pos).ne' (by rw [ep]; exact (show α*((n+1:ℕ):O)=α*((n:O)+1) by rw [Nat.cast_succ]))))
    have Rec := native_nu_add_power_before_cycle_limit hR aA ep ξp ξb ac
      (by rw [ep]; exact H)
    rw [ep,G,IH (le_self_add.trans H)] at Rec
    have E : ((2*(n+1)+1:ℕ):O) = ((2*n+1:ℕ):O)+(2:O) := by
      rw [show 2*(n+1)+1=(2*n+1)+2 by omega, Nat.cast_add, Nat.cast_ofNat]
    have X : α*((n+1+1:ℕ):O)=ξ+α := by
      rw [Nat.cast_succ,mul_add_one]
    rw [X,Rec,E, mul_add (kappaVal R α*α), Ordinal.mul_two, mul_add]

set_option pp.fullNames true in
#print axioms native_lh2_before_cycle_limit
set_option pp.fullNames true in
#print axioms native_nu_add_power_before_cycle_limit
set_option pp.fullNames true in
#print axioms native_nu_exact_critical_coefficients
end LogicUnity.CrossRepo.DotWilkenBridgeHighStarts
