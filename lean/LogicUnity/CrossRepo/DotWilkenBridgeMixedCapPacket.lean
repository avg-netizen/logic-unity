import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapRealize
import LogicUnity.CrossRepo.DotWilkenBridgeLimitCapMarker

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapPacket
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open AnswerCoreFirstChainThreshold
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 4500000

theorem mixed_point_lt_later_grid {R : Rows} {a ξ c β d : O}
    (_aP : 0<a) (P : lhVal β<a) (CD : c<d) :
    mixedPoint R a ξ c β < nuVal R a ξ+cutGrid a d := by
  have C : cutExp a c+1≤cutExp a d := add_one_le_of_lt ((add_lt_add_iff_left (a*ω)).2 CD)
  unfold mixedPoint
  apply lt_of_lt_of_le ((_ : _ < (nuVal R a ξ+cutGrid a c)+a)) _
  · exact (add_lt_add_iff_left _).2 P
  · rw [cutGrid,add_assoc,←mul_add_one]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right C a)

theorem actual_word_read {R : Rows} (hR : presents (·≤2) false R)
    {a Δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (W : ω≤Δ) (B : Δ<a)
    (Q : mixedIndex a Δ≤muVal R a)
    {u : Tag} {w : List Tag} {c s : O} (C : c+wordValue (u::w)=Δ)
    (S : s<nuVal R a (mixedIndex a Δ)+cutGrid a (c+(ω:O)^u.1))
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    WordRead R (nuVal R a (mixedIndex a Δ)) (u::w) s
      (mixedPoint R a (mixedIndex a Δ) Δ (lastRank (u::w))) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := mixedIndex a Δ
  let v := nuVal R a q
  have VV := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Vd : a∣v := K ▸ VV
  induction w generalizing u c s with
  | nil =>
    have F : c+(ω:O)^u.1=Δ := by simpa only [wordValue,add_zero] using C
    have T := mixed_point_bar_and_reach hR AH E W B F.le Q
    let p := v+cutGrid a (c+(ω:O)^u.1)
    let t := mixedPoint R a q (c+(ω:O)^u.1) u.1
    have Pt : p≤t := le_self_add
    have Prev : v≤p := le_self_add
    have d : a∣p := dvd_add Vd (dvd_mul_right a _)
    have H : lhVal u.1<a := (lhVal_lt_kappaVal_of_lt hR
      (((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (F.trans_lt B)) AA).trans_eq K
    change WordRead R v [u] s (mixedPoint R a q Δ u.1)
    rw [←F]
    refine ⟨p,t,S,Pt,le_rfl,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Prev Pt,K.symm ▸ d⟩, T.2.1,⟨(p+·),?_,?_⟩,le_rfl⟩
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U=>⟨(Seeds u (by simp) y U).1,(Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩
  | cons t w IH =>
    let c' := c+(ω:O)^u.1
    have F : c'+wordValue (t::w)=Δ := by simpa only [c',wordValue,add_assoc] using C
    have Fp : c'<Δ := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have Cu : u.1<a := ((Ordinal.right_le_opow u.1 one_lt_omega0).trans le_add_self).trans_lt (Fp.trans B)
    let p := v+cutGrid a c'
    let e := mixedPoint R a q c' u.1
    have H : lhVal u.1<a := (lhVal_lt_kappaVal_of_lt hR Cu AA).trans_eq K
    have Pt : p≤e := le_self_add
    have Pv : v≤p := le_self_add
    have T := mixed_point_bar_and_reach hR AH E W B Fp.le Q
    have d : a∣p := dvd_add Vd (dvd_mul_right a _)
    have Gap := mixed_point_lt_later_grid (R:=R) (ξ:=q) a1.pos H (lt_add_of_pos_right c' (opow_pos t.1 omega0_pos))
    have J := IH F Gap (fun z Z=>Seeds z (List.mem_cons_of_mem _ Z))
    change WordRead R v (u::t::w) s (mixedPoint R a q Δ (lastRank (t::w)))
    refine ⟨p,e,S,Pt,Gap.le.trans ?_,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Pv Pt,K.symm ▸ d⟩,T.2.1,⟨(p+·),?_,?_⟩,J⟩
    · -- The next designated grid lies before the final crest by monotonicity.
      have QQ : c'+(ω:O)^t.1≤Δ := by rw [←F,wordValue,←add_assoc]; exact le_self_add
      have G' : cutGrid a (c'+(ω:O)^t.1)≤cutGrid a Δ :=
        mul_le_mul_right ((add_le_add_iff_left _).2 QQ) a
      exact ((add_le_add_iff_left _).2 G').trans le_self_add
    · exact shift_positive_seed_at_grid hR AA E K d
        (fun y U=>⟨(Seeds u (by simp) y U).1,(Seeds u (by simp) y U).2.trans_lt H⟩)
    · intro y U
      exact ⟨lt_add_of_pos_right _ (Seeds u (by simp) y U).1,
        (add_le_add_iff_left _).2 (Seeds u (by simp) y U).2⟩

theorem word_split_last {u : Tag} {w : List Tag} :
    ∃ c,wordValue (u::w)=c+(ω:O)^lastRank (u::w) := by
  induction w generalizing u with
  | nil => exact ⟨0,by simp [wordValue,lastRank]⟩
  | cons t w IH =>
    obtain ⟨c,C⟩ := IH (u:=t)
    exact ⟨(ω:O)^u.1+c,by rw [wordValue,lastRank,C,add_assoc]⟩

def mixedCrest (R : Rows) (a : O) (w : List Tag) : O :=
  mixedPoint R a (mixedIndex a (wordValue w)) (wordValue w) (lastRank w)

theorem actual_mixed_packet {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    {u : Tag} {w : List Tag} (UP : 0<u.1)
    (B : wordValue (u::w)<a) (Q : mixedIndex a (wordValue (u::w))≤muVal R a)
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1)
    (Z : Finset O) (ZB : ∀ z∈Z,0<z ∧ z<a) :
    (∃ x,0<x ∧ WordPacket R (u::w) Z x (mixedCrest R a (u::w))) ∧
      mixedCrest R a (u::w)≤lhVal a ∧
      (mixedIndex a (wordValue (u::w))<muVal R a → mixedCrest R a (u::w)<lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let Δ := wordValue (u::w)
  let q := mixedIndex a Δ
  let v := nuVal R a q
  let e := mixedCrest R a (u::w)
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0<v := a1.pos.trans_le (K.symm.trans_le VX.1.1)
  have W := word_at_least_omega (w:=w) UP
  obtain ⟨c,C⟩ := word_split_last (u:=u) (w:=w)
  have T := mixed_point_bar_and_reach hR AH E W B C.symm.le Q
  rw [←C] at T
  have EB : e∈blockJBar R a q := T.1
  have EL := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨q,Q,EB⟩).2
  let y := v+a*(a*ω)
  let z := v+a*(a*ω+1)
  let s := z+1
  let d := v+a*(a*ω+2)
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have yz : y<z := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono (lt_add_one _))
  have zs : z<s := lt_add_one z
  have sd : s<d := by
    have J : z+a=d := by
      change v+a*(a*ω+1)+a=v+a*(a*ω+2)
      rw [add_assoc,←mul_add_one,add_assoc (a*ω),one_add_one_eq_two]
    exact ((add_lt_add_iff_left z).2 a1).trans_eq J
  have dp : d<v+cutGrid a (0+(ω:O)^u.1) := (add_lt_add_iff_left v).2
    ((isNormal_mul_right ap).strictMono ((add_lt_add_iff_left (a*ω)).2
      ((by simpa only [Nat.cast_two] using natCast_lt_omega0 2 : (2:O)<ω).trans_le
      (by simpa only [opow_one,zero_add] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 UP)))))
  have CP : (0:O)+wordValue (u::w)=Δ := zero_add _
  have Read := actual_word_read hR AH E W B Q CP dp Seeds
  have DE : d≤e := word_read_start_le Read
  have Grid (i : O) (Ii : v+a*i≤e) : R 2 v (v+a*i) := by
    have P := bar_bounds EB le_self_add Ii
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨P,K.symm ▸ dvd_add (K ▸ VX.2.1) (dvd_mul_right a i)⟩
  have RS : R 1 y s := by
    have SB := bar_bounds EB (vy.trans (yz.trans zs)).le (sd.le.trans DE)
    have SS : v+kappaVal R a*(a*ω+1)+1∈blockJBar R a q := by rwa [K]
    have S0 := (native_grid_to_residual hR AA E Q (i:=a*ω) (mul_pos ap omega0_pos)
      (native_kappa_gt_one hR AA E) SS).1.2
    obtain ⟨_,W,_⟩ := relative_first_cycle_limit_exact_lh E
    simp only [relative_first_cycle_limit_ordinal E] at W
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at S0
    simpa only [K] using S0 W.1
  have RT := bar_rowone hR a1 AA ai Q EB
  refine ⟨⟨v,vp,y,z,s,d,⟨vy,yz,zs,sd,Grid _ (yz.le.trans (zs.le.trans (sd.le.trans DE))),
    Grid _ (zs.le.trans (sd.le.trans DE)),Grid _ DE,RS⟩,Read,RT,(v+·),
    shift_positive_seed_at_grid hR AA E K (K ▸ VX.2.1) ZB,?_⟩,EL,T.2.2⟩
  intro z P
  have V0 : a≤cutGrid a Δ := by
    simpa only [cutGrid,cutExp,Δ,mul_one] using (mul_le_mul_right
      (one_le_iff_pos.2 (zero_le.trans_lt (lt_add_of_pos_right (a*ω) (omega0_pos.trans_le W)))) a)
  exact ⟨lt_add_of_pos_right _ (ZB z P).1,((add_le_add_iff_left _).2 ((ZB z P).2.le.trans V0)).trans le_self_add⟩

#print axioms actual_word_read
#print axioms actual_mixed_packet
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapPacket
