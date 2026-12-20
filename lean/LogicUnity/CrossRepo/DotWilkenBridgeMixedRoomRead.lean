import LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomCopy
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapComparison

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomRead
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
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000

def MarkRead (R : Rows) (x p : O) : List Tag → O → O → Prop
  | [],s,e => s≤e
  | u::w,s,e =>
    ∃ q t,s<q ∧ q≤t ∧ t≤e ∧ R 2 x q ∧ R 1 q t ∧
      (∃ f : O→O,SeedMap R u.2 f ∧ ∀ y∈u.2,q<f y ∧ f y≤t) ∧
      (w=[] → q=p) ∧ MarkRead R x p w t e

theorem mark_read_to_word {R : Rows} {x p t e : O} {l : List Tag}
    (M : MarkRead R x p l t e) : WordRead R x l t e := by
  induction l generalizing t with
  | nil => exact M
  | cons u l IH =>
    obtain ⟨q,t,S,Q,T,R2,R1,Seed,_,Rest⟩ := M
    exact ⟨q,t,S,Q,T,R2,R1,Seed,IH Rest⟩

theorem mark_read_gives_grid {R : Rows} {x p s e : O} {l : List Tag}
    (N : l≠[]) (M : MarkRead R x p l s e) : s<p ∧ p≤e ∧ R 2 x p := by
  induction l generalizing s with
  | nil => exact (N rfl).elim
  | cons u l IH =>
    obtain ⟨q,t,S,Q,T,R2,_,_,Eq,Rest⟩ := M
    by_cases L : l=[]
    · rw [Eq L] at S Q R2
      exact ⟨S,Q.trans T,R2⟩
    · obtain ⟨T',PE,R⟩ := IH L Rest
      exact ⟨S.trans_le (Q.trans T'.le),PE,R⟩
theorem mark_read_support {R : Rows} {x p s e : O} {w : List Tag}
    (XS : x≤s) (H : MarkRead R x p w s e) :
    ∃ Y : Finset O,x∈Y ∧ s∈Y ∧ e∈Y ∧ (w≠[] → p∈Y) ∧ (∀ y∈Y,x≤y ∧ y≤e) ∧
      ∀ f : O→O,IsCovering R Y f→MarkRead R (f x) (f p) w (f s) (f e) := by
  classical
  induction w generalizing s with
  | nil =>
    let Y : Finset O := {x,s,e}
    have X : x∈Y := by simp [Y]
    have S : s∈Y := by simp [Y]
    have E : e∈Y := by simp [Y]
    have H : s≤e := H
    refine ⟨Y,X,S,E,(fun h=>(h rfl).elim),?_,?_⟩
    · intro p P
      simp only [Y,Finset.mem_insert,Finset.mem_singleton] at P
      rcases P with rfl|rfl|rfl
      · exact ⟨le_rfl,XS.trans H⟩
      · exact ⟨XS,H⟩
      · exact ⟨XS.trans H,le_rfl⟩
    · intro f C
      change f s≤f e
      rcases H.lt_or_eq with H|rfl
      · exact (C.1 s S e E H).le
      · exact le_rfl
  | cons u w IH =>
    obtain ⟨q,t,SP,PT,TE,RP,RT,⟨g,G,B⟩,Last,U⟩ := H
    obtain ⟨D,DX,DT,DE,DP,Bounds,M⟩ := IH (XS.trans (SP.le.trans PT)) U
    let Y := insert s (insert q (D ∪ u.2.image g))
    have incl {z : O} (Z : z∈D) : z∈Y :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ Z))
    have gY (y) (Y0 : y∈u.2) : g y∈Y := Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ Y0)))
    have SY : s∈Y := Finset.mem_insert_self _ _
    have PY : q∈Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have TY := incl DT
    have XY := incl DX
    have EY := incl DE
    have PY0 : p∈Y := by
      by_cases EQ : w=[]
      · exact (Last EQ) ▸ PY
      · exact incl (DP EQ)
    refine ⟨Y,XY,SY,EY,(fun _=>PY0),?_,?_⟩
    · intro q Q
      simp only [Y,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at Q
      rcases Q with rfl|rfl|Q|⟨y,U,rfl⟩
      · exact ⟨XS,SP.le.trans (PT.trans TE)⟩
      · exact ⟨XS.trans SP.le,PT.trans TE⟩
      · exact Bounds _ Q
      · exact ⟨(XS.trans SP.le).trans (B y U).1.le,(B y U).2.trans TE⟩
    · intro f C
      have mono {u v : O} (U : u∈Y) (V : v∈Y) (L : u≤v) : f u≤f v := by
        rcases L.lt_or_eq with J|rfl
        · exact (C.1 _ U _ V J).le
        · exact le_rfl
      refine ⟨f q,f t,C.1 _ SY _ PY SP,mono PY TY PT,mono TY EY TE,C.2.2 _ XY _ PY RP,
        C.2.1 _ PY _ TY RT,⟨f∘g,⟨?_,?_,?_⟩,?_⟩,
        (fun EQ =>congrArg f (Last EQ)),M f ⟨(fun p P q Q=>C.1 p (incl P) q (incl Q)),
          (fun p P q Q=>C.2.1 p (incl P) q (incl Q)),
          (fun p P q Q=>C.2.2 p (incl P) q (incl Q))⟩⟩
      · intro p P q Q J
        exact C.1 _ (gY p P) _ (gY q Q) (G.1 p P q Q J)
      · intro p P q Q J R
        exact C.2.1 _ (gY p P) _ (gY q Q) (G.2.1 p P q Q J R)
      · intro p P q Q J R
        exact C.2.2 _ (gY p P) _ (gY q Q) (G.2.2 p P q Q J R)
      · intro p P
        exact ⟨C.1 _ PY _ (gY p P) (B p P).1,mono (gY p P) TY (B p P).2⟩

open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
theorem actual_mark_read {R : Rows} (hR : presents (·≤2) false R)
    {a Δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (W : ω≤Δ) (B : Δ<a)
    (Q : mixedIndex a Δ≤muVal R a)
    {u : Tag} {w : List Tag} {c s : O} (C : c+wordValue (u::w)=Δ)
    (S : s<nuVal R a (mixedIndex a Δ)+cutGrid a (c+(ω:O)^u.1))
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    MarkRead R (nuVal R a (mixedIndex a Δ)) (nuVal R a (mixedIndex a Δ)+cutGrid a Δ) (u::w) s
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
    change MarkRead R v (v+cutGrid a Δ) [u] s (mixedPoint R a q Δ u.1)
    rw [←F]
    refine ⟨p,t,S,Pt,le_rfl,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Prev Pt,K.symm ▸ d⟩, T.2.1,⟨(p+·),?_,?_⟩,(fun _=>rfl),le_rfl⟩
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
    change MarkRead R v (v+cutGrid a Δ) (u::t::w) s (mixedPoint R a q Δ (lastRank (t::w)))
    refine ⟨p,e,S,Pt,Gap.le.trans ?_,(rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds T.1 Pv Pt,K.symm ▸ d⟩,T.2.1,⟨(p+·),?_,?_⟩,(fun h=>(List.cons_ne_nil _ _ h).elim),J⟩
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

open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgePowerCapBaseChange DotWilkenBridgeRankedCapWidth
open DotWilkenBridgeFiniteBranchWallsCap DotWilkenBridgeGridCoordinates RnWilken2006Veblen
open DotWilkenBridgeMixedRoomCopy

theorem earlier_mixed_bar_width_le {R : Rows} (hR : presents (·≤2) false R)
    {a Δ ξ : O} (AA : a<A) (E : IsEps a) (HP : ω≤Δ) (HB : Δ<a)
    (Q : mixedIndex a Δ≤muVal R a) (X : ξ<mixedIndex a Δ) :
    nuWidth R a ξ≤kappaVal R a*cutExp a Δ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let k := kappaVal R a
  let cap := cutExp a Δ
  have kp : 0<k := (DotAnswerCoreWall.native_kappa_gt_one hR AA E).pos
  let lim := cutExp a ω
  have Lam : IsSuccLimit lim := cutExp_limit a isSuccLimit_omega0
  have LC : lim ≤ cap := (add_le_add_iff_left _).2 HP
  have Delta : Δ<a := HB
  have I := X.trans_le Q
  rcases eq_zero_or_pos ξ with rfl|P
  · have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai I
    have E0 := nuWidth_endpoint hR AA E I
    rw [lh2_nuVal_zero hR a1 AA ai] at V
    rw [nuVal_zero hR a1 AA ai] at E0
    have EQ := add_left_cancel (E0.trans V)
    rw [EQ]
    have O1 := Lam.add_one_lt Lam.pos
    rw [zero_add] at O1
    exact (mul_one k).symm.trans_le ((isNormal_mul_right kp).monotone (O1.le.trans LC))
  · obtain ⟨ζ,f,F⟩ := exact_last_power P
    have D : (ω:O)^ζ ≤ ξ := by
      rw [F]
      conv_lhs => rw [←mul_one ((ω:O)^ζ)]
      exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one f).bot_lt) _
    have N := D.trans_lt I
    have ζB : ζ<cap := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (D.trans_lt X)
    have W : nuWidth R a ξ=k*powerWidthIdx R a ζ := by
      have H : ξ=(ω:O)^ζ*f+(ω:O)^ζ := F.trans (mul_add_one _ _)
      rw [H,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (H ▸ I),
        ←powerWidthIdx_mul hR AA E N]
    rw [W]
    apply (isNormal_mul_right kp).monotone
    rcases lt_or_ge ζ (a*ω) with Z|Z
    · have C := powerCap_first_cycles hR AA E Z N
      have J : powerWidthIdx R a ζ=ζ+1 := mul_left_cancel₀ a1.pos.ne' C
      rw [J]
      have W : ζ<lim := Z.trans (lt_add_of_pos_right _ omega0_pos)
      exact (Lam.add_one_lt W).le.trans LC
    · obtain ⟨r,RR⟩ := exists_add_of_le Z
      have RA : r<a := ((add_lt_add_iff_left _).1 (RR.symm.trans_lt ζB)).trans Delta
      have H : mixedIndex a r<muVal R a := by
        change (ω:O)^cutExp a r<muVal R a
        simpa only [cutExp,←RR] using N
      rcases lt_or_ge r ω with R0|R0
      · have T := transfinite_tail_powerCap_bound hR AA E r RA H
        have C : powerWidthIdx R a ζ≤ζ+2 := by
          have T' : a*powerWidthIdx R a ζ≤a*(ζ+2) := by
            change powerCap R a ζ≤a*(ζ+2)
            simpa only [cutExp,←RR] using T
          exact (mul_le_mul_iff_right₀ a1.pos).1 T'
        have ZL : ζ<lim := RR.trans_lt ((add_lt_add_iff_left _).2 R0)
        exact C.trans (by
          rw [←one_add_one_eq_two,←add_assoc]
          exact (Lam.add_one_lt (Lam.add_one_lt ZL)).le.trans LC)
      · have H := mixed_powerCap_exact hR AA E r R0 RA H
        have J : powerWidthIdx R a ζ=ζ+1 := by
          have J : a*powerWidthIdx R a ζ=a*(ζ+1) := by
            change powerCap R a ζ=a*(ζ+1)
            simpa only [cutGrid,cutExp,←RR,mul_add_one] using H
          exact mul_left_cancel₀ a1.pos.ne' J
        rw [J]
        exact add_one_le_of_lt ζB
theorem marked_read_lower_grid {R : Rows} (hR : presents (·≤2) false R)
    {b Δ ξ e endGrid : O} (BH : b≤nativeChainIndex 1) (E : IsEps b)
    (W : ω≤Δ) (B : Δ<b) (Cut : phaseIndex b 0≤muVal R b)
    (Small : muVal R b≤mixedIndex b Δ) (Q : ξ≤muVal R b) (EW : e≤lhVal b)
    {w : List Tag} (NE : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ t∈w,t.1<b) {s c : O}
    (Prefix : ∀ u∈w,(ω:O)^u.1∣c)
    (Start : nuVal R b ξ+b*(b*ω+c)≤s) (Read : MarkRead R (nuVal R b ξ) endGrid w s e) :
    nuVal R b ξ+b*(b*ω+(c+wordValue w))≤endGrid := by
  have AA := BH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH E
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  induction w generalizing s c with
  | nil => exact (NE rfl).elim
  | cons u w IH =>
    obtain ⟨p,t,SP,PT,TE,RP,RT,⟨g,G,GB⟩,Last,Tail⟩ := Read
    have PP := (rowTwo_nuVal_iff_mem_bar_dvd hR b1 AA bi Q).1 RP
    obtain ⟨j,J⟩ := on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR b1 AA bi Q).2.1 PP.2 (in_bar_lower PP.1)
    have D1 : Δ+1<b := (NativeMuFirstLevel.eps_limit E b1.pos).add_one_lt B
    have U : mixedIndex b Δ<mixedIndex b (Δ+1) := (isNormal_opow one_lt_omega0).strictMono
      ((add_lt_add_iff_left (b*ω)).2 (lt_add_one Δ))
    have JL := grid_coefficient_bounds_for_small_mixed_mu hR AA E
      (W.trans (lt_add_one Δ).le) D1 Cut (Small.trans_lt U) Q PP.1 J
    rw [cutExp_succ] at JL
    have JL := lt_add_one_iff.1 JL
    have Jb : p=nuVal R b ξ+b*j := J.trans (congrArg (fun v : O=>nuVal R b ξ+v*j) K)
    have C : b*ω+c<j := (mul_lt_mul_iff_right₀ b1.pos).1 ((add_lt_add_iff_left _).1
      ((Start.trans_lt SP).trans_eq Jb))
    obtain ⟨d,D⟩ := exists_add_of_le ((le_self_add : b*ω≤b*ω+c).trans C.le)
    have CD : c<d := (add_lt_add_iff_left _).1 (C.trans_eq D)
    have DL : d≤Δ := (add_le_add_iff_left _).1 (D.symm.trans_le JL)
    have Ud : u∈u::w := List.mem_cons_self
    have Div := grid_rank_seed_forces_local_divisor hR BH E (Exps u Ud) (zero_le.trans_lt CD)
      (DL.trans_lt B) D Q PT (TE.trans EW) RT J RP G GB (Rank u Ud)
    have Next := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u Ud) Div CD
    have NewStart : nuVal R b ξ+b*(b*ω+(c+(ω:O)^u.1))≤t := by
      calc
        _ ≤ nuVal R b ξ+b*(b*ω+d) := (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
        _ = p := (Jb.trans (congrArg (fun v : O=>nuVal R b ξ+b*v) D)).symm
        _ ≤ t := PT
    change nuVal R b ξ+b*(b*ω+(c+((ω:O)^u.1+wordValue w)))≤endGrid
    rw [←add_assoc c ((ω:O)^u.1) (wordValue w)]
    by_cases L : w=[]
    · rw [L,wordValue,add_zero,←Last L,Jb,D]
      exact (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2 Next) b)
    · have Desc' := List.pairwise_cons.1 Desc
      apply IH L Desc'.2 (fun q H=>Rank q (List.mem_cons_of_mem _ H))
        (fun q H=>Exps q (List.mem_cons_of_mem _ H)) _ NewStart Tail
      intro q H
      exact dvd_add (Prefix q (List.mem_cons_of_mem _ H)) (opow_dvd_opow ω (Desc'.1 q H))

#print axioms mark_read_support
#print axioms actual_mark_read
#print axioms earlier_mixed_bar_width_le
#print axioms marked_read_lower_grid
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedRoomRead
