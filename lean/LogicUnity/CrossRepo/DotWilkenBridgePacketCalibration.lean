import LogicUnity.CrossRepo.DotWilkenBridgePacketDescent
import LogicUnity.CrossRepo.DotWilkenBridgeOmegaTerminal
import LogicUnity.CrossRepo.DotWilkenBridgeNativeMu

namespace LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
open Ordinal OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenHeight DotWilkenBridgePacketDescent
open DotWilkenBridgeOmegaTerminal
open DotWilkenBridgeNativeCellFold (bar_bounds)
open HeightStopsTerminalCaps (nextEps nextEps_isEps nextEps_le_of_lt_eps lt_nextEps)
open RnSerialCalibration (rows_le)
open Wilken2021 (IsEps epsMult₁₉ one_lt_of_eps)
noncomputable section
set_option maxHeartbeats 2200000

private theorem no_grid_between_consecutive {k j p : O} (K : 0<k)
    (P : k*j<p) (U : p<k*(j+1)) : ¬k∣p := by
  rintro ⟨i,rfl⟩
  have N : j < i := ((isNormal_mul_right K).strictMono.lt_iff_lt).1 P
  exact U.not_ge ((isNormal_mul_right K).monotone (Order.add_one_le_of_lt N))

/-- At μ=ω no finite ν cell has a proper grid target; the terminal
proper target is at least the first grid following its root. -/
theorem proper_nu_target_mu_omega_lower {R : Rows} (hR : presents (·≤2) false R)
    {a i d : O} (aA : a<A) (E : IsEps a) (M : muVal R a=ω)
    (I : i≤muVal R a) (L : nuVal R a i<d) (RD : R 2 (nuVal R a i) d) :
    kappaVal R a*(ω+1)≤d := by
  let k := kappaVal R a
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR aA E).pos
  have T := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 RD
  rcases I.lt_or_eq with J|J
  · have Iω : i<(ω:O) := J.trans_eq M
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 Iω
    rw [finite_native_nu_at_mu_omega hR aA E M] at L
    have B := T.1
    rw [blockJBar,if_pos J] at B
    have N := finite_native_nu_at_mu_omega hR aA E M (n+1)
    rw [Nat.cast_succ] at N
    exact (no_grid_between_consecutive kp L (B.2.trans_eq N) T.2).elim
  · have W : nuVal R a i=k*ω := by rw [J,M,native_nu_omega_exact hR aA E M]
    obtain ⟨j,B⟩ := T.2
    have S : k*ω<k*j := W.symm.trans_lt (L.trans_eq B)
    have U : (ω:O)<j := ((isNormal_mul_right kp).strictMono.lt_iff_lt).1 S
    exact ((isNormal_mul_right kp).monotone (Order.add_one_le_of_lt U)).trans_eq B.symm

private theorem translate_grid_cell_local_iso {R : Rows}
    (hR : presents (·≤2) false R) {a j x e : O}
    (aA : a<A) (E : IsEps a) (X : 0<x) (U : e<kappaVal R a) :
    LocalIso R x e (fun p=>kappaVal R a*j+p) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  intro p q XP PE XQ QE
  refine ⟨add_lt_add_iff_left _,?_⟩
  by_cases O : p≤q
  · exact smallInterval_recurrence hR a1 aA ai j p q (X.trans_le XP) O (QE.trans U.le)
  · have L : ¬ kappaVal R a*j+p≤kappaVal R a*j+q :=
      fun h=>O ((add_le_add_iff_left _).1 h)
    exact ⟨iff_of_false (fun h=>L (rows_le hR (by decide) h)) (fun h=>O (rows_le hR (by decide) h)),
      iff_of_false (fun h=>L (rows_le hR (by decide) h)) (fun h=>O (rows_le hR (by decide) h))⟩

/-- A signed packet is a calibrated operation on physical payload
demands: if t is the least payload top, then its first enclosing
proper ν-packet has exact roof nextEps(t)·(ω+1). The claim applies to
any rooted demand invariant under signed copies of its interval. -/
theorem first_signed_packet_roof {R : Rows} (hR : presents (·≤2) false R)
    (Demand : O→O→Prop)
    (Valid : ∀ x e, Demand x e → 0<x ∧ x≤e ∧ R 1 x e)
    (Copy : ∀ f x e, LocalIso R x e f → 0<f x → Demand x e → Demand (f x) (f e))
    {t : O} (T : IsLeast {e | ∃ x, Demand x e} t)
    (Cap : nextEps t*(ω+1)≤nativeChainIndex 1) :
    IsLeast {d | ∃ r x e, Packet R r x e d ∧ Demand x e}
      (nextEps t*(ω+1)) := by
  let a := nextEps t
  let r : O := a*ω
  let d : O := a*(ω+1)
  have E := nextEps_isEps t
  have ap := (one_lt_of_eps E).pos
  have ad : a≤d := by
    change a ≤ a*(ω+1)
    have j : (1:O)≤ω+1 := (one_lt_omega0.trans (lt_add_one _)).le
    exact (mul_one a).symm.trans_le (mul_le_mul_right j a)
  have aH := ad.trans Cap
  have aA := aH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH E
  have μ := DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps hR ((lt_nextEps t).trans aA)
  have R2 : R 2 r d := by
    simpa only [K,r,d] using native_pair_at_mu_omega hR aA E μ
  have V : nuVal R a ω=r := (native_nu_omega_exact hR aA E μ).trans (congrArg (·*ω) K)
  refine ⟨?_,?_⟩
  · obtain ⟨s,S⟩ := T.1
    obtain ⟨s0,st,sr⟩ := Valid s t S
    have tlt : t<kappaVal R a := (lt_nextEps t).trans_eq K.symm
    have L : LocalIso R s t (r+·) := by
      simpa only [K,r] using translate_grid_cell_local_iso (j:=ω) hR aA E s0 tlt
    have dr : d=r+a := mul_add_one a ω
    have H : r+s<d := ((add_lt_add_iff_left r).2 (st.trans_lt (lt_nextEps t))).trans_eq dr.symm
    have hd : r+t<d := ((add_lt_add_iff_left r).2 (lt_nextEps t)).trans_eq dr.symm
    have rs := lt_add_of_pos_right r s0
    have N : ¬ R 2 r (r+s) := by
      intro RR
      have J := ((rowTwo_nuVal_iff_mem_bar_dvd hR (admissible_epsilon E).1 aA
        (admissible_epsilon E).2 μ.ge).1 (V.symm ▸ RR)).2
      rw [K,V] at J
      exact no_grid_between_consecutive ap rs H J
    exact ⟨r,r+s,r+t,⟨rs,(add_le_add_iff_left r).2 st,hd.le,R2,
      (L s t le_rfl st st le_rfl).2.1.2 sr,N⟩,Copy _ s t L (zero_le.trans_lt rs) S⟩
  · rintro q ⟨v,x,e,P,S⟩
    by_contra! Q
    have qH := Q.trans_le Cap
    obtain ⟨b,bH,EB,i,I,f,g,F,VF,FD,G,GB⟩ :=
      packet_descends_with_outer_chart hR (b:=nativeChainIndex 1) le_rfl qH P
    have GX := GB x le_rfl P.2.1
    have U : t<b := (T.2 ⟨g x,Copy _ x e G GX.1 S⟩).trans_lt (GB e P.2.1 le_rfl).2
    have ab : a≤b := nextEps_le_of_lt_eps U EB
    have bA := bH.trans (nativeChainIndex_lt_A 1)
    have kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bH.le EB
    have vr : v<q := P.1.trans_le (P.2.1.trans P.2.2.1)
    have Flt := (F v q le_rfl vr.le vr.le le_rfl).1.2 vr
    have FR := (F v q le_rfl vr.le vr.le le_rfl).2.2.2 P.2.2.2.1
    have RR := nuVal_mem_nuSet hR (admissible_epsilon EB).1 bA (admissible_epsilon EB).2 I
    rcases ab.lt_or_eq with ab|eq
    · have wb : (ω:O)<b := by
        have J := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps EB)
        rwa [opow_one,EB] at J
      have wb1 : (ω:O)+1<b := (NativeMuFirstLevel.eps_limit EB (one_lt_of_eps EB).pos).add_one_lt wb
      have db : d<b := (epsMult₁₉ EB).1 ab wb1
      have bv : b≤f v := by
        have J : kappaVal R b≤nuVal R b i := RR.1.1
        simpa only [kb,←VF] using J
      exact Q.not_ge (db.le.trans (bv.trans (Flt.le.trans FD)))
    · have MB : muVal R b=ω := eq ▸ μ
      have GF : nuVal R b i<f q := VF ▸ Flt
      have GR : R 2 (nuVal R b i) (f q) := VF ▸ FR
      have Lo := proper_nu_target_mu_omega_lower hR bA EB MB I GF GR
      rw [kb,←eq] at Lo
      exact Q.not_ge (Lo.trans FD)

open DotWilkenBridgeLeastPureTail (Tail4 least_tail_absolute_value_at_first_host)
open DotWilkenBridgeTernaryCutoffExact (ternary_is_least_native_tail)
open RnTernaryVeblen (phiOmega00)

def PacketIter (R : Rows) : Nat → O → O → Prop
  | 0,x,e => ∃ y z, Tail4 R x y z e
  | n+1,r,d => ∃ x e, Packet R r x e d ∧ PacketIter R n x e

private theorem proper_source_pos {R : Rows} (hR : presents (·≤2) false R)
    {x y : O} (L : x<y) (H : R 1 x y) : 0<x := by
  by_contra! N
  have X : x=0 := nonpos_iff_eq_zero.1 N
  have W := (kappaVal_spec hR ((zero_le.trans_lt (nativeChainIndex_lt_A 1)) : 0<A)).2.1
  rw [kappaVal_zero hR,lhVal_zero] at W
  exact (show 0<y from X ▸ L).not_ge (W.2 (X ▸ H))

theorem packet_iter_valid {R : Rows} (hR : presents (·≤2) false R) :
    ∀ n x e, PacketIter R n x e → 0<x ∧ x≤e ∧ R 1 x e
  | 0,x,e,⟨y,z,xy,yz,ze,R1,_,S1⟩=>by
    have L := xy.trans (yz.trans ze)
    have h := (RnKappaIndex.laws hR).trans (RnSerialCalibration.rows2_rows1 hR R1) S1
    exact ⟨proper_source_pos hR L h,L.le,h⟩
  | _+1,r,d,⟨x,e,⟨R,X,E,H,_,_⟩,_⟩=>by
    have L := R.trans_le (X.trans E)
    have h := RnSerialCalibration.rows2_rows1 hR H
    exact ⟨proper_source_pos hR L h,L.le,h⟩

theorem packet_iter_copy {R : Rows} :
    ∀ n f x e, LocalIso R x e f → 0<f x → PacketIter R n x e → PacketIter R n (f x) (f e)
  | 0,f,x,e,L,_,⟨y,z,xy,yz,ze,Ry,Rz,Re⟩=>by
    have xz := xy.trans yz
    have xe := xz.trans ze
    have ye := yz.trans ze
    exact ⟨f y,f z,(L x y le_rfl xe.le xy.le ye.le).1.2 xy,
      (L y z xy.le ye.le xz.le ze.le).1.2 yz,
      (L z e xz.le ze.le xe.le le_rfl).1.2 ze,
      (L x y le_rfl xe.le xy.le ye.le).2.2.2 Ry,
      (L x z le_rfl xe.le xz.le ze.le).2.2.2 Rz,
      (L y e xy.le ye.le xe.le le_rfl).2.1.2 Re⟩
  | n+1,f,r,d,L,Fpos,⟨x,e,P,T⟩=>by
    have RX : r≤x := P.1.le
    have ED : e≤d := P.2.2.1
    have pos : 0<f x := Fpos.trans_le (L.le le_rfl RX (P.2.1.trans ED))
    have L' : LocalIso R x e f :=
      fun p q P1 P2 Q1 Q2=>L p q (RX.trans P1) (P2.trans ED) (RX.trans Q1) (Q2.trans ED)
    exact ⟨f x,f e,P.map L,packet_iter_copy n f x e L' pos T⟩

def packetEpsilon : Nat→O
  | 0=>phiOmega00
  | n+1=>nextEps (packetEpsilon n)

def packetRoof : Nat→O
  | 0=>phiOmega00*phiOmega00^ω+phiOmega00*(phiOmega00*ω+1)+1
  | n+1=>packetEpsilon (n+1)*(ω+1)

private theorem packet_epsilon_fixed : ∀ n, IsEps (packetEpsilon n)
  | 0=>RnTernaryVeblen.omega0_opow_phiOmega00
  | n+1=>nextEps_isEps (packetEpsilon n)

private theorem roof_between : ∀ n, packetEpsilon n≤packetRoof n ∧
    packetRoof n<packetEpsilon (n+1) := by
  intro n
  have E := packet_epsilon_fixed (n+1)
  have L : packetEpsilon n<packetEpsilon (n+1) := lt_nextEps _
  have e1 := one_lt_of_eps E
  have w : (ω:O)<packetEpsilon (n+1) := by
    have R := (isNormal_opow one_lt_omega0).strictMono e1
    rwa [opow_one,E] at R
  have w1 := (NativeMuFirstLevel.eps_limit E e1.pos).add_one_lt w
  have W : (1:O)≤ω+1 := (one_lt_omega0.trans (lt_add_one _)).le
  cases n with
  | zero =>
    let a := phiOmega00
    change a ≤ a*a^ω+a*(a*ω+1)+1 ∧ a*a^ω+a*(a*ω+1)+1 < packetEpsilon 1
    have A := RnTernaryVeblen.omega0_opow_phiOmega00
    have ap := one_lt_of_eps A
    have LL : (1:O)≤a^ω := ap.le.trans ((opow_one a).symm.trans_le
      ((isNormal_opow ap).monotone one_lt_omega0.le))
    have P : a^ω<packetEpsilon 1 := by
      rw [←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,A]]
      exact ((isNormal_opow one_lt_omega0).strictMono ((epsMult₁₉ E).1 L w)).trans_eq E
    exact ⟨((mul_one a).symm.trans_le (mul_le_mul_right LL a)).trans (le_self_add.trans le_self_add),
      Wilken2021.principal_of_eps E (Wilken2021.principal_of_eps E ((epsMult₁₉ E).1 L P)
        ((epsMult₁₉ E).1 L (Wilken2021.principal_of_eps E ((epsMult₁₉ E).1 L w) e1))) e1⟩
  | succ n =>
    change packetEpsilon (n+1)≤packetEpsilon (n+1)*(ω+1) ∧
      packetEpsilon (n+1)*(ω+1)<packetEpsilon (n+2)
    exact ⟨(mul_one _).symm.trans_le (mul_le_mul_right W _),(epsMult₁₉ E).1 L w1⟩

private theorem packet_epsilon_lt_first_host {R : Rows} (hR : presents (·≤2) false R) :
    ∀ n, packetEpsilon n<nativeChainIndex 1 := by
  intro n
  induction n with
  | zero =>
    obtain ⟨a,H,L,_⟩ := least_tail_absolute_value_at_first_host hR
    have E := ternary_is_least_native_tail hR
    have I : a=phiOmega00 := (H.2 E.1).antisymm (E.2 H.1)
    exact L.trans_eq' I
  | succ n IH =>
    change nextEps (packetEpsilon n)<nativeChainIndex 1
    have H := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
    refine (nextEps_le_of_lt_eps IH H.2.1).lt_of_ne ?_
    intro eq
    have M := DotWilkenBridgeNativeMu.pureMu_eq_omega_at_nextEps hR
      (IH.trans (nativeChainIndex_lt_A 1))
    rw [eq] at M
    have ew : (ω:O)<nextEps (nativeChainIndex 1) := by
      have E := nextEps_isEps (nativeChainIndex 1)
      have J := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E)
      rwa [opow_one,E] at J
    exact ew.not_ge (H.2.2.trans_eq M)

private theorem next_epsilon_of_packet_roof (n : Nat) :
    nextEps (packetRoof n)=packetEpsilon (n+1) := by
  obtain ⟨L,U⟩ := roof_between n
  refine (nextEps_le_of_lt_eps U (packet_epsilon_fixed (n+1))).antisymm ?_
  change nextEps (packetEpsilon n)≤nextEps (packetRoof n)
  exact nextEps_le_of_lt_eps (L.trans_lt (lt_nextEps _)) (nextEps_isEps _)

/-- Exact least roofs for all finite iterates of the signed packet
constructor applied to the ternary tail. -/
theorem first_iterated_ternary_packet_roof {R : Rows}
    (hR : presents (·≤2) false R) :
    ∀ n, IsLeast {d | ∃ r, PacketIter R n r d} (packetRoof n) := by
  intro n
  induction n with
  | zero =>
    obtain ⟨a,H,_,_,L⟩ := least_tail_absolute_value_at_first_host hR
    have E := ternary_is_least_native_tail hR
    have I : a=phiOmega00 := (H.2 E.1).antisymm (E.2 H.1)
    subst a
    exact L
  | succ n IH =>
    have C : nextEps (packetRoof n)*(ω+1)≤nativeChainIndex 1 := by
      rw [next_epsilon_of_packet_roof]
      exact ((roof_between (n+1)).2.trans (packet_epsilon_lt_first_host hR (n+2))).le
    have J := first_signed_packet_roof hR (PacketIter R n) (packet_iter_valid hR n)
      (packet_iter_copy n) IH C
    rwa [next_epsilon_of_packet_roof] at J

theorem supremum_of_packet_roofs : (⨆ n : Nat,packetRoof n)=(⨆ n : Nat,packetEpsilon n) := by
  exact (Ordinal.iSup_le fun n=>(roof_between n).2.le.trans (Ordinal.le_iSup _ (n+1))).antisymm
    (Ordinal.iSup_le fun n=>(roof_between n).1.trans (Ordinal.le_iSup _ n))

#print axioms proper_nu_target_mu_omega_lower
#print axioms first_signed_packet_roof
#print axioms first_iterated_ternary_packet_roof
#print axioms supremum_of_packet_roofs
end
end LogicUnity.CrossRepo.DotWilkenBridgePacketCalibration
