import LogicUnity.CrossRepo.DotWilkenBridgeFiniteGuardReflection
import LogicUnity.CrossRepo.DotWilkenBridgePacketFanCofinality
import LogicUnity.CrossRepo.DotWilkenBridgeCarryNormalForm
import LogicUnity.CrossRepo.DotWilkenBridgeAlignedPhase
import LogicUnity.CrossRepo.DotWilkenBridgeCofinalFanLimit

namespace LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnCarlsonRecurrence
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold
open DotWilkenBridgeMarkedNativeCut
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeAlignedPhase
open DotWilkenBridgeRelativeGridChainTowers (grid_sub)
open DotWilkenBridgePolyPhase (phase phase_power scale)
open DotWilkenBridgePacketDescent DotWilkenBridgePacketFanMinimum
open DotWilkenBridgeFiniteGuardReflection DotWilkenBridgePacketFanCofinality
open Wilken2021 (IsEps one_lt_of_eps)
open private no_grid_between_consecutive translate_grid_cell_local_iso from
  LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
noncomputable section
set_option maxHeartbeats 2200000

def Disjoint (R : Rows) (n : Nat) (r d : O) : Prop :=
  ∃ x y : Fin n→O,
    (∀ i, r<x i ∧ x i<y i ∧ y i≤d ∧
      R 2 r (x i) ∧ R 2 r (y i) ∧ R 1 (x i) (y i)) ∧
    ∀ i j, i<j → y i<x j

theorem disjoint_finite_guard {R : Rows} {n : Nat} (N : 0<n) : FiniteGuard R (Disjoint R n) := by
  intro r d F
  obtain ⟨x,y,W,G⟩ := F
  let S := insert r (insert d ((Finset.univ.image x) ∪ (Finset.univ.image y)))
  have RS : r∈S := by simp [S]
  have DS : d∈S := by simp [S]
  have XS (i : Fin n) : x i∈S := by simp [S]
  have YS (i : Fin n) : y i∈S := by simp [S]
  have rd : r≤d := by
    let i : Fin n := ⟨0,N⟩
    exact ((W i).1.trans (W i).2.1).le.trans (W i).2.2.1
  refine ⟨S,RS,DS,?_,?_⟩
  · intro p PS
    rcases Finset.mem_insert.1 PS with rfl|PS
    · exact ⟨le_rfl,rd⟩
    rcases Finset.mem_insert.1 PS with rfl|PS
    · exact ⟨rd,le_rfl⟩
    rcases Finset.mem_union.1 PS with P|P
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 P
      exact ⟨(W i).1.le,(W i).2.1.le.trans (W i).2.2.1⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 P
      exact ⟨((W i).1.trans (W i).2.1).le,(W i).2.2.1⟩
  · intro f F
    refine ⟨f∘x,f∘y,?_,fun i j H=>F.1 _ (YS i) _ (XS j) (G i j H)⟩
    intro i
    obtain ⟨L,M,B,R1,R2,R3⟩ := W i
    have B' : f (y i)≤f d := by
      rcases B.lt_or_eq with q|q
      · exact (F.1 _ (YS i) _ DS q).le
      · rw [q]
    exact ⟨F.1 _ RS _ (XS i) L,F.1 _ (XS i) _ (YS i) M,B',
      (F.2.2 _ RS _ (XS i)).1 R1,(F.2.2 _ RS _ (YS i)).1 R2,
      (F.2.1 _ (XS i) _ (YS i)).1 R3⟩

theorem raw_disjoint_at_nu_forces_phase {R : Rows} (hR : presents (·≤2) false R)
    {a i d : O} (aA : a<A) (E : IsEps a) (I : i≤muVal R a) {n : Nat} (N : 0<n)
    (F : Disjoint R n (nuVal R a i) d) : phase a n 1≤muVal R a := by
  let v := nuVal R a i
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR aA E).pos
  obtain ⟨x,y,H,G⟩ := F
  have Rvx (j : Fin n) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 (H j).2.2.2.1
  have Rvy (j : Fin n) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 (H j).2.2.2.2.1
  have V := (nuVal_mem_nuSet hR a1 aA ai I).2.1
  have DX (j : Fin n) := grid_sub kp (Rvx j).2 V (H j).1.le
  have DY (j : Fin n) := grid_sub kp (Rvy j).2 V ((H j).1.trans (H j).2.1).le
  let u (j : Fin n) := (DX j).choose
  let w (j : Fin n) := (DY j).choose
  have UX (j : Fin n) : cutGrid R a i (u j)=x j := by
    have Q : x j-v=kappaVal R a*u j := (DX j).choose_spec
    exact (congrArg (v+·) Q.symm).trans (Ordinal.add_sub_cancel_of_le (H j).1.le)
  have WY (j : Fin n) : cutGrid R a i (w j)=y j := by
    have Q : y j-v=kappaVal R a*w j := (DY j).choose_spec
    exact (congrArg (v+·) Q.symm).trans
      (Ordinal.add_sub_cancel_of_le ((H j).1.trans (H j).2.1).le)
  have mono : StrictMono (cutGrid R a i) := fun _ _ L=>
    (add_lt_add_iff_left _).2 ((isNormal_mul_right kp).strictMono L)
  have U0 (j : Fin n) : 0<u j := by
    apply mono.lt_iff_lt.1
    have Z : cutGrid R a i 0=v := by simp [cutGrid,v]
    exact Z.trans_lt ((H j).1.trans_eq (UX j).symm)
  have U1 (j : Fin n) : u j<w j := mono.lt_iff_lt.1 ((UX j).trans_lt ((H j).2.1.trans_eq (WY j).symm))
  have Sep (j k : Fin n) (L : j<k) : w j<u k :=
    mono.lt_iff_lt.1 ((WY j).trans_lt ((G j k L).trans_eq (UX k).symm))
  have A2 (j : Fin n) : R 2 v (cutGrid R a i (w j)) := (WY j).symm ▸ (H j).2.2.2.2.1
  have A1 (j : Fin n) : R 1 (cutGrid R a i (u j)) (cutGrid R a i (w j)) := by
    rw [UX,WY]; exact (H j).2.2.2.2.2
  have P := native_disjoint_grid_carries_force_finite_power hR aA E I N u w U0 U1 Sep A2 A1
  have R : (ω:O)^(a*(n:O))=scale a n := by
    simpa only [phase,opow_zero,mul_one,add_zero] using (phase_power E n 0).symm
  exact next_phase_at_aligned hR aA E N (R.symm ▸ P)

def DisjointDecorated (R : Rows) (D : O→O→Prop) (n : Nat) (d : O) : Prop :=
  ∃ r x e, Packet R r x e d ∧ Disjoint R n r d ∧ D x e

def PhaseDonor (R : Rows) (n : Nat) (t a : O) : Prop :=
  t<a ∧ a<nativeChainIndex 1 ∧ IsEps a ∧ phase a n 1≤muVal R a

theorem disjoint_decorated_yields_earlier_phase_donor {R : Rows}
    (hR : presents (·≤2) false R) {D : O→O→Prop} (D0 : FiniteRootedDemand R D)
    {t : O} (T : IsLeast {e | ∃ x, D x e} t) {b d : O} (BH : b≤nativeChainIndex 1)
    (DB : d<b) {n : Nat} (N : 0<n) (U : DisjointDecorated R D n d) :
    ∃ a<b, PhaseDonor R n t a := by
  obtain ⟨r,x,e,P,F,W⟩ := U
  obtain ⟨a,ab,E,i,I,f,g,L,VL,_,G,GB⟩ := packet_descends_with_outer_chart hR BH DB P
  have aA := ab.trans (BH.trans_lt (nativeChainIndex_lt_A 1))
  obtain ⟨S,rS,dS,SB,SC⟩ := disjoint_finite_guard (R:=R) N r d F
  have C (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    L p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have FF : Disjoint R n (f r) (f d) := SC _ ⟨fun p pS q qS=>(C p pS q qS).1.2,
    fun p pS q qS=>(C p pS q qS).2.1.symm,fun p pS q qS=>(C p pS q qS).2.2.symm⟩
  rw [VL] at FF
  obtain ⟨V,xV,eV,VB,VC⟩ := D0.2 x e W
  have Z (p : O) (pS : p∈V) (q : O) (qS : q∈V) :=
    G p q (VB p pS).1 (VB p pS).2 (VB q qS).1 (VB q qS).2
  have WW : D (g x) (g e) := VC _ ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  have AT := (T.2 ⟨g x,WW⟩).trans_lt (GB e P.2.1 le_rfl).2
  exact ⟨a,ab,AT,ab.trans_le BH,E,raw_disjoint_at_nu_forces_phase hR aA E I N FF⟩

/-- Strict μ at a finite degree fits the guarded, disjoint fan and
its signed payload strictly below the host wall. All carries are
placed together in the same actual successor-power ν block. -/
theorem strict_phase_supplies_disjoint_packet {R : Rows} (hR : presents (·≤2) false R)
    {a x t : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    {n : Nat} (_N : 0<n) (H : phase a n 1<muVal R a)
    (X : 0<x) (XT : x≤t) (TA : t<a) (RT : R 1 x t) :
    ∃ r d, a≤r ∧ d<lhVal a ∧ Packet R r (r+x) (r+t) d ∧
      LocalIso R x t (r+·) ∧ Disjoint R n r d := by
  let η := a*(n:O)
  let q := (ω:O)^(η+1)
  let v := nuVal R a q
  let g := cutGrid R a q
  let d := g (η+1)
  have HQ : q<muVal R a := (phase_power E n 1).symm.trans_lt H
  have prev : (ω:O)^η<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one η)).trans HQ
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  have kp := (native_kappa_gt_one hR aA E).pos
  have ηω : η<a*ω := (isNormal_mul_right ap).strictMono (natCast_lt_omega0 n)
  have P := powerCap_first_cycles hR aA E ηω prev
  have XX : powerWidthIdx R a η=η+1 := mul_left_cancel₀ ap.ne' P
  have W : nuWidth R a ((ω:O)^η)=kappaVal R a*(η+1) := by
    rw [←powerWidthIdx_mul hR aA E prev,XX]
  have W' := successor_power_exact_width_nonterminal hR aA E HQ
  rw [W] at W'
  have Top := nuWidth_endpoint hR aA E HQ
  rw [W',←add_assoc] at Top
  have dl : d<nuVal R a (q+1) := (lt_add_of_pos_right _ kp).trans_eq Top
  have DH : d<lhVal a := dl.trans_le
    (nuVal_mem_nuSet hR a1 aA ai (add_one_le_of_lt HQ)).1.2
  have gv : g 0=v := by simp [g,cutGrid,v]
  have gm : StrictMono g := fun _ _ L=>(add_lt_add_iff_left _).2 ((isNormal_mul_right kp).strictMono L)
  have B (p : O) (L : p≤η+1) : g p∈blockJBar R a q := by
    rw [blockJBar,if_pos HQ]
    exact ⟨gv.symm.trans_le (gm.monotone zero_le),(gm.monotone L).trans_lt dl⟩
  have V := nuVal_mem_nuSet hR a1 aA ai HQ.le
  have D2 (p : O) (L : p≤η+1) : R 2 v (g p) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai HQ.le).2
      ⟨B p L,dvd_add V.2.1 (dvd_mul_right _ _)⟩
  obtain ⟨k,VK⟩ := V.2.1
  have vK : v=kappaVal R a*k := VK
  have S : LocalIso R x t (v+·) := by
    simpa only [←vK] using translate_grid_cell_local_iso (j:=k) hR aA E X (TA.trans_eq K.symm)
  have Neg : ¬R 2 v (v+x) := by
    intro U
    have Xd := ((rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai HQ.le).1 U).2
    have Bb : v+x<kappaVal R a*(k+1) := by
      rw [mul_add_one,←vK,K]
      exact (add_lt_add_iff_left _).2 (XT.trans_lt TA)
    exact no_grid_between_consecutive kp (vK.symm.trans_lt (lt_add_of_pos_right _ X)) Bb Xd
  have vd : v+a≤d := by
    have J : (1:O)≤η+1 := (Order.one_le_iff_pos.2 (zero_le.trans_lt (lt_add_one η)))
    simpa only [g,d,cutGrid,mul_one,K] using (gm.monotone J)
  have C : Packet R v (v+x) (v+t) d :=
    ⟨lt_add_of_pos_right _ X,(add_le_add_iff_left _).2 XT,
      ((add_le_add_iff_left _).2 TA.le).trans vd,D2 _ le_rfl,
      (S x t le_rfl XT XT le_rfl).2.1.2 RT,Neg⟩
  let u (i : Fin n) := a*((i.val+1:ℕ):O)
  have uη (i : Fin n) : u i≤η := (isNormal_mul_right ap).monotone
    (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
  refine ⟨v,d,K.symm.trans_le V.1.1,DH,C,S,g∘u,fun i=>g (u i+1),?_,?_⟩
  · intro i
    have up : 0<u i := mul_pos ap (by exact_mod_cast Nat.succ_pos i.val)
    have U : u i+1≤η+1 := add_le_add_left (uη i) 1
    exact ⟨gv.symm.trans_lt (gm up),gm (lt_add_one _),gm.monotone U,
       D2 _ ((lt_add_one _).le.trans U),D2 _ U,
       (native_marked_carry_at_restart hR aA E HQ.le i.val (B _ U)).1⟩
  · intro i j L
    apply gm
    have A : u i≤a*(j.val:O) := (isNormal_mul_right ap).monotone
      (by exact_mod_cast Nat.succ_le_of_lt L)
    change u i+1<a*((j.val+1:ℕ):O)
    rw [Nat.cast_succ,mul_add_one]
    exact (add_le_add_left A 1).trans_lt ((add_lt_add_iff_left _).2 a1)

theorem strict_phase_has_earlier_guard {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D) {a t : O}
    (AH : a≤nativeChainIndex 1) (E : IsEps a) (TA : t<a)
    (T : IsLeast {e | ∃ x, D x e} t) {n : Nat} (N : 0<n)
    (Strict : phase a n 1<muVal R a) : ∃ b<a, PhaseDonor R n t b := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨x,W⟩ := T.1
  obtain ⟨X,XT,XR⟩ := D0.1 x t W
  obtain ⟨r,d,Ra,Da,P,L,G⟩ := strict_phase_supplies_disjoint_packet hR aA E K N Strict X XT TA XR
  obtain ⟨S,_,_,SB,SC⟩ := D0.2 x t W
  have Z (p : O) (pS : p∈S) (q : O) (qS : q∈S) :=
    L p q (SB p pS).1 (SB p pS).2 (SB q qS).1 (SB q qS).2
  have WW : D (r+x) (r+t) := SC _ ⟨fun p pS q qS=>(Z p pS q qS).1.2,
    fun p pS q qS=>(Z p pS q qS).2.1.symm,fun p pS q qS=>(Z p pS q qS).2.2.symm⟩
  obtain ⟨u,UA,U⟩ := reflect_finite_guard_before_host hR D0 aA K Ra Da
    (disjoint_finite_guard N) P G WW
  exact disjoint_decorated_yields_earlier_phase_donor hR D0 T AH UA N U

/-- At a least guarded finite-degree donor, any strict surplus would
reflect the complete disjoint witness and its bounded seed earlier. -/
theorem first_guarded_disjoint_phase_exact {R : Rows} (hR : presents (·≤2) false R)
    {D : O→O→Prop} (D0 : FiniteRootedDemand R D) {a t : O}
    (T : IsLeast {e | ∃ x, D x e} t) {n : Nat} (N : 0<n)
    (M : IsLeast {a | PhaseDonor R n t a} a) : muVal R a=phase a n 1 := by
  obtain ⟨Ta,AH,E,Low⟩ := M.1
  refine Low.antisymm' (le_of_not_gt fun H=>?_ )
  obtain ⟨b,B,B0⟩ := strict_phase_has_earlier_guard hR D0 AH.le E Ta T N H
  exact B.not_ge (M.2 B0)

/-- An exact native finite degree occurs cofinally below every epsilon
whose μ strictly exceeds that degree. This uses arbitrary ordinal
cutoffs from finite canonical markers, not a fixed sequence of anchors. -/
theorem strict_disjoint_phase_has_cofinal_exact_donors {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    {n : Nat} (N : 0<n) (H : phase a n 1<muVal R a) :
    ∀ z<a, ∃ b, z<b ∧ b<a ∧ IsEps b ∧ muVal R b=phase b n 1 := by
  intro z Z
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨Y,t,TA,ZT,T⟩ := finite_roofed_marker_between hR aA E K Z
  have D := roofed_seed_is_finite hR Y
  obtain ⟨b0,B0,D0⟩ := strict_phase_has_earlier_guard hR D AH E TA T N H
  obtain ⟨b,B⟩ := (show ∃ b, IsLeast {b | PhaseDonor R n t b} b from
    ⟨_,isLeast_csInf ⟨b0,D0⟩⟩)
  exact ⟨b,ZT.trans B.1.1,(B.2 D0).trans_lt B0,B.1.2.2.1,
    first_guarded_disjoint_phase_exact hR D T N B⟩

open DotWilkenBridgePolyPhase (exponent_lt_corridor)

/-- Cycle-size width is exactly simultaneous accumulation of the
sharp shifted finite-width degrees. The forward direction already
fixes the exact μ values at the donor bases. -/
theorem cycle_size_iff_cofinal_exact_finite_degrees {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) :
    a^ω≤muVal R a ↔ ∀ n : Nat, 0<n → ∀ z<a,
      ∃ b, z<b ∧ b<a ∧ IsEps b ∧ muVal R b=phase b n 1 := by
  constructor
  · intro H n N
    have P : phase a n 1<a^ω := by
      rw [phase_power E n 1,←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,E]]
      exact (isNormal_opow one_lt_omega0).strictMono (exponent_lt_corridor E n (one_lt_of_eps E))
    exact strict_disjoint_phase_has_cofinal_exact_donors hR AH E N (P.trans_le H)
  · intro D
    apply DotWilkenBridgeCofinalFanLimit.cofinal_native_fans_force_infinite_carry hR E AH
    intro m z Z
    obtain ⟨b,B,BA,EB,H⟩ := D (m+1) (Nat.succ_pos m) z Z
    have X : scale b m=(ω:O)^(b*(m:O)) := by
      simpa only [phase,opow_zero,mul_one,add_zero] using phase_power EB m 0
    have L : b*(m:O)≤b*((m+1:Nat):O)+1 := (mul_le_mul_right
      (show (m:O)≤((m+1:Nat):O) by exact_mod_cast Nat.le_succ m) b).trans le_self_add
    refine ⟨b,B,BA,EB,?_⟩
    exact X.trans_le (((isNormal_opow one_lt_omega0).monotone L).trans_eq
      ((phase_power EB (m+1) 1).symm.trans H.symm))

#print axioms disjoint_finite_guard
#print axioms raw_disjoint_at_nu_forces_phase
#print axioms disjoint_decorated_yields_earlier_phase_donor
#print axioms strict_phase_supplies_disjoint_packet
#print axioms strict_phase_has_earlier_guard
#print axioms first_guarded_disjoint_phase_exact
#print axioms strict_disjoint_phase_has_cofinal_exact_donors
#print axioms cycle_size_iff_cofinal_exact_finite_degrees
end
end LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
