import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomRead

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomDemand
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapDivisibility DotWilkenBridgeMixedCapWord
open DotWilkenBridgeMixedCapNormalize DotWilkenBridgeMixedCapPacket DotWilkenBridgeMixedCapRealize
open DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeLimitWeakNormalize
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomRecurrence (seed_map_through_local_chart)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000

def MarkRoomPacket (R : Rows) (w : List Tag) (Y Z : Finset O) (x e : O) : Prop :=
  ∃ y z s d p,BeyondCyclePat R x y z s d ∧ MarkRead R x p w d e ∧ R 1 x e ∧
    (∃ f : O→O,SeedMap R Y f ∧ ∀ u∈Y,p<f u ∧ f u≤e) ∧
    ∃ g : O→O,SeedMap R Z g ∧ ∀ u∈Z,x<g u ∧ g u≤e

theorem reflect_mark_room_packet {R : Rows} (hR : presents (·≤2) false R)
    {a t L : O} {w : List Tag} {Y Z : Finset O}
    (NE : w≠[]) (H : R 1 a L) (T : t<L) (J : ∃ x,0<x ∧ MarkRoomPacket R w Y Z x t) :
    ∃ e<a,∃ x,0<x ∧ MarkRoomPacket R w Y Z x e := by
  obtain ⟨x,X,y,z,s,d,p,F,W,RT,⟨f,FY,BY⟩,g,G,Q⟩ := J
  have xd := F.1.trans (F.2.1.trans (F.2.2.1.trans F.2.2.2.1))
  have xp := xd.trans (mark_read_gives_grid NE W).1
  obtain ⟨U,UX,UD,UT,UP,UB,M⟩ := mark_read_support xd.le W
  let D : Finset O := {0,y,z,s}
  let S := ((D ∪ U) ∪ Z.image g) ∪ Y.image f
  have incl {p : O} (P : p∈U) : p∈S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ P))
  have inclD {p : O} (P : p∈D) : p∈S :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ P))
  have mem0 : (0:O)∈S := inclD (by simp [D])
  have memx := incl UX
  have memy : y∈S := inclD (by simp [D])
  have memz : z∈S := inclD (by simp [D])
  have mems : s∈S := inclD (by simp [D])
  have memd := incl UD
  have memp := incl (UP NE)
  have memt := incl UT
  have gS (u) (U : u∈Z) : g u∈S :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ U))
  have fS (u) (U : u∈Y) : f u∈S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ U)
  have SL (u : O) (U0 : u∈S) : u<L := by
    simp only [S,Finset.mem_union,Finset.mem_image] at U0
    rcases U0 with (((U0|U0)|⟨u,U0,rfl⟩)|⟨u,U0,rfl⟩)
    · simp only [D,Finset.mem_insert,Finset.mem_singleton] at U0
      have D0 := ((UB _ UD).2).trans_lt T
      have S1 := F.2.2.2.1.trans D0
      have Z1 := F.2.2.1.trans S1
      have Y1 := F.2.1.trans Z1
      rcases U0 with rfl|rfl|rfl|rfl
      · exact X.trans (F.1.trans Y1)
      · exact Y1
      · exact Z1
      · exact S1
    · exact (UB _ U0).2.trans_lt T
    · exact (Q _ U0).2.trans_lt T
    · exact (BY _ U0).2.trans_lt T
  obtain ⟨h,C,HA,HL⟩ := covering_lt_of_rowOne hR H SL
  have h0 := (HL _ mem0).antisymm zero_le
  have hx : 0<h x := by simpa only [h0] using C.1 _ mem0 _ memx X
  have N {u v : O} (U : u∈S) (V : v∈S) (L : u≤v) : h u≤h v := by
    rcases L.lt_or_eq with J|rfl
    · exact (C.1 _ U _ V J).le
    · exact le_rfl
  have Compose {V : Finset O} {k : O→O} (F : SeedMap R V k) (KV : ∀ u∈V,k u∈S) :
      SeedMap R V (h∘k) := ⟨
    (fun u U v V J=>C.1 _ (KV u U) _ (KV v V) (F.1 u U v V J)),
    (fun u U v V J L=>C.2.1 _ (KV u U) _ (KV v V) (F.2.1 u U v V J L)),
    (fun u U v V J L=>C.2.2 _ (KV u U) _ (KV v V) (F.2.2 u U v V J L))⟩
  refine ⟨h t,HA _ memt,h x,hx,h y,h z,h s,h d,h p,?_,
    M h ⟨(fun p P q Q=>C.1 p (incl P) q (incl Q)),
      (fun p P q Q=>C.2.1 p (incl P) q (incl Q)),
      (fun p P q Q=>C.2.2 p (incl P) q (incl Q))⟩,
    C.2.1 _ memx _ memt RT,⟨h∘f,Compose FY fS,
      (fun u U=>⟨C.1 _ memp _ (fS u U) (BY u U).1,N (fS u U) memt (BY u U).2⟩)⟩,
    h∘g,Compose G gS,fun u U=>⟨C.1 _ memx _ (gS u U) (Q u U).1,N (gS u U) memt (Q u U).2⟩⟩
  exact ⟨C.1 _ memx _ memy F.1,C.1 _ memy _ memz F.2.1,C.1 _ memz _ mems F.2.2.1,
      C.1 _ mems _ memd F.2.2.2.1,C.2.2 _ memx _ memy F.2.2.2.2.1,
      C.2.2 _ memx _ memz F.2.2.2.2.2.1,C.2.2 _ memx _ memd F.2.2.2.2.2.2.1,
      C.2.1 _ memy _ mems F.2.2.2.2.2.2.2⟩

theorem mark_read_end_mono {R : Rows} {x p s e t : O} {w : List Tag}
    (M : MarkRead R x p w s e) (T : e≤t) : MarkRead R x p w s t := by
  induction w generalizing s with
  | nil => exact (show s≤e from M).trans T
  | cons u w IH =>
    obtain ⟨q,f,S,Q,F,R2,R1,⟨g,G,GB⟩,Last,Rest⟩ := M
    exact ⟨q,f,S,Q,F.trans T,R2,R1,⟨g,G,GB⟩,Last,IH Rest⟩

open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)

theorem actual_mark_room_packet {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    {u : Tag} {w : List Tag} (UP : 0<u.1)
    (B : wordValue (u::w)<a) (Q : mixedIndex a (wordValue (u::w))≤muVal R a)
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1)
    {r : O} (R0 : lhVal (lastRank (u::w))≤r) (Room : MixedRoom R a (wordValue (u::w)) r)
    (Y Z : Finset O) (YB : ∀ y∈Y,0<y ∧ y≤r) (ZB : ∀ z∈Z,0<z ∧ z<a) :
    ∃ x,0<x ∧ MarkRoomPacket R (u::w) Y Z x (mixedGrid R a (wordValue (u::w))+r) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let Δ := wordValue (u::w)
  let q := mixedIndex a Δ
  let v := nuVal R a q
  let p := mixedGrid R a Δ
  let e := p+r
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0<v := a1.pos.trans_le (K.symm.trans_le VX.1.1)
  have W := word_at_least_omega (w:=w) UP
  have EB : e∈blockJBar R a q := by
    simpa only [e,p,mixedGrid,mixedOffset,add_assoc] using
      mixed_room_in_bar hR AA E K B W Q Room (le_rfl : mixedOffset a Δ r≤mixedOffset a Δ r)
  have Crest : mixedCrest R a (u::w)≤e := (add_le_add_iff_left p).2 R0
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
  have Read := mark_read_end_mono (actual_mark_read hR AH E W B Q CP dp Seeds) Crest
  have DE : d≤e := word_read_start_le (mark_read_to_word Read)
  have Grid (i : O) (Ii : v+a*i≤e) : R 2 v (v+a*i) := by
    have P := bar_bounds EB le_self_add Ii
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨P,K.symm ▸ dvd_add (show a∣v from K ▸ VX.2.1) (dvd_mul_right a i)⟩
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
  have Pd : a∣p := dvd_add (show a∣v from K ▸ VX.2.1) (dvd_mul_right a (cutExp a Δ))
  refine ⟨v,vp,y,z,s,d,p,⟨vy,yz,zs,sd,Grid _ (yz.le.trans (zs.le.trans (sd.le.trans DE))),
    Grid _ (zs.le.trans (sd.le.trans DE)),Grid _ DE,RS⟩,Read,RT,
    ⟨(p+·),shift_positive_seed_at_grid hR AA E K Pd
      (fun y Y=>⟨(YB y Y).1,(YB y Y).2.trans_lt Room.1⟩),?_⟩,
    (v+·),shift_positive_seed_at_grid hR AA E K (K ▸ VX.2.1) ZB,?_⟩
  · intro y U
    exact ⟨lt_add_of_pos_right _ (YB y U).1,(add_le_add_iff_left _).2 (YB y U).2⟩
  · intro z P
    have V0 : a≤cutGrid a Δ := by
      simpa only [cutGrid,cutExp,Δ,mul_one] using (mul_le_mul_right
        (one_le_iff_pos.2 (zero_le.trans_lt (lt_add_of_pos_right (a*ω) (omega0_pos.trans_le W)))) a)
    exact ⟨lt_add_of_pos_right _ (ZB z P).1,((add_le_add_iff_left _).2 ((ZB z P).2.le.trans V0)).trans le_self_add⟩

#print axioms reflect_mark_room_packet
#print axioms actual_mark_room_packet
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomDemand
