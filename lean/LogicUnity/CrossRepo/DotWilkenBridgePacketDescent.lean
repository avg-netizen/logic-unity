import LogicUnity.CrossRepo.DotWilkenBridgeSignedPacketRoof
import LogicUnity.CrossRepo.HeightChainReachUpsilon
import LogicUnity.CrossRepo.HeightStopsThroughChain3
import LogicUnity.CrossRepo.DotWilkenBridgeTailIntrinsicRank

namespace LogicUnity.CrossRepo.DotWilkenBridgePacketDescent
open Ordinal OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open Alexander313.Carlson (coreBound)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnCarlsonRecurrence (min1_shift_iff lhVal_add_opow CompI exists_add_opow_last)
open RnKappaIndex (laws Min1)
open DotWilkenHeight DotWilkenBridgeSignedPacketRoof
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open RnSerialCalibration (rows_le rows2_rows1 rows_refl)
open RnChainVeblenCube (chainValue)
open Proofs.N27 Proofs.N61
open Wilken2021 (IsEps)

noncomputable section
set_option maxHeartbeats 2200000

def LocalIso (R : Rows) (l u : O) (f : O→O) : Prop :=
  ∀ p q, l≤p → p≤u → l≤q → q≤u →
  (f p<f q ↔ p<q) ∧ (R 1 (f p) (f q) ↔ R 1 p q) ∧ (R 2 (f p) (f q) ↔ R 2 p q)

theorem LocalIso.le {R : Rows} {l u : O} {f : O→O} (C : LocalIso R l u f)
    {p q : O} (L : l≤p) (M : p≤q) (U : q≤u) : f p≤f q := by
  rcases M.lt_or_eq with h|rfl
  · exact ((C p q L (M.trans U) (L.trans M) U).1.2 h).le
  · exact le_rfl

theorem subtract_min_root_local_iso {R : Rows} (hR : presents (·≤2) false R)
    {c r d : O} (C : Min1 (R 1) c) (Rlo : c<r) : LocalIso R r d (·-c) := by
  intro p q P PU Q QU
  let f (x : O) := x-c
  have FP : c+f p=p := Ordinal.add_sub_cancel_of_le (Rlo.le.trans P)
  have FQ : c+f q=q := Ordinal.add_sub_cancel_of_le (Rlo.le.trans Q)
  have pos : 0<f p := by
    by_contra! L
    have eq := nonpos_iff_eq_zero.1 L
    exact (Rlo.trans_le P).ne' (by simpa only [eq,add_zero] using FP.symm)
  have Gate (h : f p<f q) : p<q :=
    FP.symm.trans_lt (((add_lt_add_iff_left c).2 h).trans_eq FQ)
  have inverse (h : p<q) : f p<f q :=
    (add_lt_add_iff_left c).1 (FP.trans_lt (h.trans_eq FQ.symm))
  refine ⟨⟨Gate,inverse⟩,?_⟩
  by_cases B : p≤q
  · have J := (add_le_add_iff_left c).1 (FP.trans_le (B.trans_eq FQ.symm))
    have G := min1_shift_iff hR C pos J
    rw [FP,FQ] at G
    exact ⟨G.1.symm,G.2.symm⟩
  · have N : ¬ f p≤f q := fun h=>B (FP.symm.trans_le
      (((add_le_add_iff_left c).2 h).trans_eq FQ))
    exact ⟨iff_of_false (fun h=>N (rows_le hR (by decide) h)) (fun h=>B (rows_le hR (by decide) h)),
      iff_of_false (fun h=>N (rows_le hR (by decide) h)) (fun h=>B (rows_le hR (by decide) h))⟩

/-- One signed rooted interval with a proper row-two roof and a
nongrid payload (detected by its negative row-two incidence). -/
def Packet (R : Rows) (r x e d : O) : Prop :=
  r<x ∧ x≤e ∧ e≤d ∧ R 2 r d ∧ R 1 x e ∧ ¬R 2 r x

theorem Packet.map {R : Rows} {r x e d : O} {f : O→O}
    (P : Packet R r x e d) (L : LocalIso R r d f) :
    Packet R (f r) (f x) (f e) (f d) := by
  obtain ⟨RX,XE,ED,RD,XE1,RX2⟩ := P
  have xd := XE.trans ED
  have rd := RX.le.trans xd
  exact ⟨(L r x le_rfl rd RX.le xd).1.2 RX,L.le RX.le XE ED,
    L.le (RX.le.trans XE) ED le_rfl,
    (L r d le_rfl rd rd le_rfl).2.2.2 RD,
    (L x e RX.le xd (RX.le.trans XE) ED).2.1.2 XE1,
    fun t=>RX2 ((L r x le_rfl rd RX.le xd).2.2.1 t)⟩

theorem no_proper_three_chain_below_native_first_host {R : Rows}
    (hR : presents (·≤2) false R) {l r d : O}
    (D : d<nativeChainIndex 1) (L : l<r) (V : r<d) (A1 : R 2 l r) (A2 : R 2 r d) : False := by
  let f : Fin 3→O := ![l,r,d]
  have F : StrictMono f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f,Fin.lt_def]
    exact L.trans V
  have Rel : ∀ i j, i≤j → R 2 (f i) (f j) := by
    intro i j h
    rcases h.lt_or_eq with h|rfl
    · fin_cases i <;> fin_cases j <;> simp_all [f,Fin.lt_def]
      exact presented_row_trans hR (by decide) A1 A2
    · exact rows_refl hR (k:=2) (by decide) (by decide) _
  have Rel0 (i j : Fin 3) (H : i≤j) : RnWilken313.rows 2 (f i) (f j) := by
    change Alexander313.Wilken.PureRelations.R2 (f i) (f j)
    rw [←(RnWilken313.agree hR).2]
    exact Rel i j H
  have K : chainValue 3≤d := by
    simpa [f] using (HeightChainReachUpsilon.chainValue_le_top_of_chain (n:=3) (by decide) f F Rel0)
  have F1 := (HeightStopsThroughChain3.lhVal_nativeChainIndex_one_eq_chainValue_three hR).1
  have F2 := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
  have H := nativeChainIndex_lt_A 1
  have W : nativeChainIndex 1≤chainValue 3 := F2 ▸ (F1 ▸ (kappaVal_le_lhVal hR H))
  exact D.not_ge (W.trans K)

/-- Any signed packet wholly below the three-chain host has a compressed
payload inside an earlier epsilon-sized interval. The outer packet may
first have to be reduced through several strictly earlier copies. -/
theorem packet_descends_with_outer_chart {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (BH : b≤nativeChainIndex 1) :
    ∀ {r x e d : O}, d<b → Packet R r x e d →
      ∃ a<b, IsEps a ∧ ∃ i≤muVal R a, ∃ f g : O→O,
        LocalIso R r d f ∧ f r=nuVal R a i ∧ f d≤d ∧ LocalIso R x e g ∧
        ∀ p, x≤p → p≤e → 0<g p ∧ g p<a := by
  suffices ∀ d : O, ∀ {r x e}, d<b → Packet R r x e d →
      ∃ a<b, IsEps a ∧ ∃ i≤muVal R a, ∃ f g : O→O,
        LocalIso R r d f ∧ f r=nuVal R a i ∧ f d≤d ∧ LocalIso R x e g ∧
        ∀ p, x≤p → p≤e → 0<g p ∧ g p<a from fun {_ _ _ d}=>this d
  intro d
  induction d using Ordinal.lt_wf.induction with
  | h d IH =>
    intro r x e D P
    obtain ⟨RX,XE,ED,RD,XE1,RX2⟩ := P
    have xd := XE.trans ED
    have rd := RX.trans_le xd
    have dh := D.trans_le BH
    have hA := nativeChainIndex_lt_A 1
    have hK := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
    have rC : r<coreBound := rd.trans (dh.trans (hK ▸ kappaVal_lt_coreBound hR hA))
    let a := kIndex r
    have aA : a<A := (kIndex_spec_of_lt_coreBound rC).1
    have rc : r∈CompI R a := (kIndex_eq_iff_mem_compI hR aA).1 rfl
    let k := kappaVal R a
    have ar : a≤r := (le_kappaVal hR aA).trans rc.1
    have ab : a<b := ar.trans_lt (rd.trans D)
    have rr : R 1 k r := (laws hR).between (kappaVal_spec hR aA).2.1.1 rc.1 rc.2
    have rD : R 1 r d := rows2_rows1 hR RD
    have dL : d≤lhVal a := (kappaVal_spec hR aA).2.1.2 ((laws hR).trans rr rD)
    have recurse (f : O→O) (L : LocalIso R r d f) (U : f d<d) :
        ∃ q<b, IsEps q ∧ ∃ i≤muVal R q, ∃ k g : O→O,
          LocalIso R r d k ∧ k r=nuVal R q i ∧ k d≤d ∧ LocalIso R x e g ∧
          ∀ p, x≤p → p≤e → 0<g p ∧ g p<q := by
      obtain ⟨a',A',E',i,I,k,g,K,V,KD,G,GB⟩ := IH (f d) U (U.trans D)
        (Packet.map (show Packet R r x e d from ⟨RX,XE,ED,RD,XE1,RX2⟩) L)
      refine ⟨a',A',E',i,I,k∘f,g∘f,?_,V,KD.trans U.le,?_,?_⟩
      · intro p q P1 P2 Q1 Q2
        have P1' := L.le le_rfl P1 P2
        have P2' := L.le P1 P2 le_rfl
        have Q1' := L.le le_rfl Q1 Q2
        have Q2' := L.le Q1 Q2 le_rfl
        obtain ⟨L1,L2,L3⟩ := L p q P1 P2 Q1 Q2
        obtain ⟨K1,K2,K3⟩ := K (f p) (f q) P1' P2' Q1' Q2'
        exact ⟨K1.trans L1,K2.trans L2,K3.trans L3⟩
      · intro p q P1 P2 Q1 Q2
        have P1' := L.le RX.le P1 (P2.trans ED)
        have P2' := L.le (RX.le.trans P1) P2 ED
        have Q1' := L.le RX.le Q1 (Q2.trans ED)
        have Q2' := L.le (RX.le.trans Q1) Q2 ED
        obtain ⟨L1,L2,L3⟩ := L p q (RX.le.trans P1) (P2.trans ED) (RX.le.trans Q1) (Q2.trans ED)
        obtain ⟨G1,G2,G3⟩ := G (f p) (f q) P1' P2' Q1' Q2'
        exact ⟨G1.trans L1,G2.trans L2,G3.trans L3⟩
      · intro p P1 P2
        exact GB (f p) (L.le RX.le P1 (P2.trans ED)) (L.le (RX.le.trans P1) P2 ED)
    by_cases E : IsEps a
    · by_cases G : k∣r
      · obtain ⟨a1,ai⟩ := admissible_epsilon E
        obtain ⟨i,I,J⟩ := (mem_compI_iff_exists_blockJBar hR a1 aA ai).1 rc
        have V := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).2 ⟨J,G⟩
        have N : nuVal R a i=r := (in_bar_lower J).antisymm (le_of_not_gt fun s=>
          no_proper_three_chain_below_native_first_host hR dh s rd V RD)
        have Ka := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
          (ab.trans_le BH).le E
        have U : nuVal R a i≤x := N.symm ▸ RX.le
        rw [←N] at RD RX2
        obtain ⟨g,GB,GG⟩ := signed_nu_packet_compresses_below_epsilon_base hR aA E I U xd RD RX2 XE1
        refine ⟨a,ab,E,i,I,id,g,fun _ _ _ _ _ _=>⟨Iff.rfl,Iff.rfl,Iff.rfl⟩,N.symm,le_rfl,GG,?_⟩
        intro p P Q
        simpa only [Ka] using GB p P Q
      · obtain ⟨g,GB,GG⟩ := signed_payload_compresses_below_epsilon_base hR aA E G rD
        exact recurse g GG ((GB d rd.le le_rfl).2.trans_le (rc.1.trans rd.le))
    · have ap : 0<a := by
        by_contra! ap
        have eq : a=0 := nonpos_iff_eq_zero.1 ap
        exact (zero_le.trans_lt rd).not_ge (dL.trans_eq (eq ▸ lhVal_zero))
      obtain ⟨p,q,J,W⟩ := exists_add_opow_last a ap
      have qa : q<a := by
        have le : q≤a := (Ordinal.right_le_opow q one_lt_omega0).trans W
        refine le.lt_of_ne fun T=>E ?_
        rw [←T]
        exact (W.trans_eq T.symm).antisymm (Ordinal.right_le_opow q one_lt_omega0)
      have Wall : lhVal a=k+lhVal q := by
        dsimp only [k]; rw [J]; exact lhVal_add_opow hR (J ▸ aA)
      have kr : k<r := rc.1.lt_of_ne (fun kEq =>
        RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
          (kEq ▸ (kappaVal_spec hR aA).1) rd RD)
      let f (s : O) := s-k
      have L := subtract_min_root_local_iso (d:=d) hR (kappaVal_spec hR aA).1 kr
      have FD : k+f d=d := Ordinal.add_sub_cancel_of_le (kr.le.trans rd.le)
      have FDL : f d≤lhVal q :=
        (add_le_add_iff_left k).1 (FD.trans_le (dL.trans_eq Wall))
      exact recurse f L (FDL.trans_lt ((lhVal_lt_kappaVal_of_lt hR qa aA).trans (kr.trans rd)))

theorem packet_descends_to_earlier_epsilon {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (BH : b≤nativeChainIndex 1) {r x e d : O} (D : d<b)
    (P : Packet R r x e d) :
    ∃ a<b, IsEps a ∧ ∃ f : O→O, LocalIso R x e f ∧
      ∀ p, x≤p → p≤e → 0<f p ∧ f p<a := by
  obtain ⟨a,B,E,_,_,_,g,_,_,_,G,GB⟩ := packet_descends_with_outer_chart hR BH D P
  exact ⟨a,B,E,g,G,GB⟩

open DotWilkenBridgeLeastPureTail (Tail4 TailEnd least_tail_absolute_value_at_first_host)
open DotWilkenBridgeTernaryCutoffExact (ternary_is_least_native_tail)
open RnTernaryVeblen (phiOmega00)
open HeightStopsTerminalCaps (nextEps nextEps_le_of_lt_eps)

/-- The intrinsic ternary tail cannot be seen at a non-grid payload
position in any packet below the next epsilon after τ. This rules out
arbitrary earlier packet encodings, not just the first chosen ν bar. -/
theorem no_ternary_tail_packet_below_next_epsilon {R : Rows}
    (hR : presents (·≤2) false R) {r x y z e d : O}
    (D : d<nextEps phiOmega00) (H : d<nativeChainIndex 1)
    (P : Packet R r x e d) (T : Tail4 R x y z e) : False := by
  let b := min (nextEps phiOmega00) (nativeChainIndex 1)
  have B : d<b := lt_min D H
  obtain ⟨a,aB,E,f,F,FB⟩ := packet_descends_to_earlier_epsilon hR
    (min_le_right (nextEps phiOmega00) (nativeChainIndex 1)) B P
  have A : a≤phiOmega00 := le_of_not_gt fun L=>
    (aB.trans_le (min_le_left _ _)).not_ge (nextEps_le_of_lt_eps L E)
  obtain ⟨xy,yz,ze,ry,rz,re⟩ := T
  have xz := xy.trans yz
  have xe := xz.trans ze
  have yE := yz.trans ze
  have Bxy := F x y le_rfl xe.le xy.le yE.le
  have Byz := F y z xy.le yE.le xz.le ze.le
  have Bze := F z e xz.le ze.le xe.le le_rfl
  have Bxz := F x z le_rfl xe.le xz.le ze.le
  have Bye := F y e xy.le yE.le xe.le le_rfl
  have T' : TailEnd R (f e) := ⟨f x,f y,f z,Bxy.1.2 xy,Byz.1.2 yz,Bze.1.2 ze,
    Bxy.2.2.2 ry,Bxz.2.2.2 rz,Bye.2.1.2 re⟩
  obtain ⟨c,C,_,_,HC⟩ := least_tail_absolute_value_at_first_host hR
  have U := ternary_is_least_native_tail hR
  have cτ : c=phiOmega00 := (C.2 U.1).antisymm (U.2 C.1)
  subst c
  have Low : phiOmega00 ≤ phiOmega00*phiOmega00^ω+phiOmega00*(phiOmega00*ω+1)+1 := by
    have τ1 := Wilken2021.one_lt_of_eps RnTernaryVeblen.omega0_opow_phiOmega00
    have W : (1:O)≤phiOmega00^ω := τ1.le.trans ((opow_one phiOmega00).symm.trans_le
      ((isNormal_opow τ1).monotone one_lt_omega0.le))
    calc
      _ = phiOmega00*1 := (mul_one _).symm
      _ ≤ phiOmega00*phiOmega00^ω := mul_le_mul_right W _
      _ ≤ _ := le_self_add.trans le_self_add
  exact ((FB e xe.le le_rfl).2.trans_le A).not_ge (Low.trans (HC.2 T'))

#print axioms no_proper_three_chain_below_native_first_host
#print axioms packet_descends_with_outer_chart
#print axioms packet_descends_to_earlier_epsilon
#print axioms no_ternary_tail_packet_below_next_epsilon
end
end LogicUnity.CrossRepo.DotWilkenBridgePacketDescent
