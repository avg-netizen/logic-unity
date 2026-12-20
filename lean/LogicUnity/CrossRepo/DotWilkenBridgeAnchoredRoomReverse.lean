import LogicUnity.CrossRepo.DotWilkenBridgeRawRoomDemandRank
import LogicUnity.CrossRepo.DotWilkenBridgeNativeResidualUsesEarlierWall
import LogicUnity.CrossRepo.DotWilkenBridgeLeastNativeRoomWall
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly

namespace LogicUnity.CrossRepo.DotWilkenBridgeAnchoredRoomReverse
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one rel1)
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeNativeCellFold RnTernaryVeblen
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open DotWilkenBridgeInclusiveRoomDemand DotWilkenBridgeNativeResidualUsesEarlierWall
open DotWilkenBridgeLeastNativeRoomWall DotWilkenBridgeSeededTailNormalize
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeNativeCycleLimitAssembly
open DotWilkenBridgeLeastPureTail DotWilkenBridgePureLimitTail
open AnswerCoreFirstChainThreshold
open RnCanonicalValueLimit Proofs.N27 Proofs.N61
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 3200000

/-- In addition to a seed in the terminal residual, put a separate least-top
anchor strictly above the tail root. Both seeds survive normalization. -/
def AnchoredTail (R : Rows) (Y Z : Finset O) (t : O) : Prop :=
  ∃ x u v s, Tail4 R x u v s ∧ s≤t ∧ R 1 x t ∧
    ∃ f : O→O, SeedMap R Y f ∧ (∀ p∈Y,s≤f p ∧ f p≤t) ∧
      ∃ g : O→O, SeedMap R Z g ∧ ∀ p∈Z,x<g p ∧ g p≤t

private theorem strip_anchored_tail {R : Rows} {Y Z : Finset O} {k x u v s t : O} {f : O→O}
    (kx : k<x) (T : Tail4 R x u v s) (st : s≤t) (xt : R 1 x t)
    (F : SeedMap R Y f) (B : ∀ p∈Y,s≤f p ∧ f p≤t)
    {g : O→O} (G : SeedMap R Z g) (U : ∀ p∈Z,x<g p ∧ g p≤t)
    (Shift : ∀ α β : O,0<α → α<β → k+β≤t →
      (R 1 (k+α) (k+β) → R 1 α β) ∧ (R 2 (k+α) (k+β) → R 2 α β)) :
    AnchoredTail R Y Z (t-k) := by
  have ex (p : O) (xp : x≤p) : k+(p-k)=p := Ordinal.add_sub_cancel_of_le (kx.le.trans xp)
  have lt' {p q : O} (xp : x≤p) (L : p<q) : p-k<q-k :=
    (add_lt_add_iff_left _).1 ((ex p xp).trans_lt (L.trans_eq (ex q (xp.trans L.le)).symm))
  have le' {p q : O} (xp : x≤p) (L : p≤q) : p-k≤q-k :=
    (add_le_add_iff_left _).1 ((ex p xp).trans_le (L.trans_eq (ex q (xp.trans L)).symm))
  have cmp {p q : O} (xp : x≤p) (L : p<q) (qt : q≤t) :
      (R 1 p q → R 1 (p-k) (q-k)) ∧ (R 2 p q → R 2 (p-k) (q-k)) := by
    have pos : 0<p-k := pos_iff_ne_zero.2 (fun z=>by
      have e := ex p xp
      rw [z,add_zero] at e
      exact kx.not_ge (xp.trans_eq e.symm))
    have W := Shift (p-k) (q-k) pos (lt' xp L) ((ex q (xp.trans L.le)).trans_le qt)
    rwa [ex p xp,ex q (xp.trans L.le)] at W
  obtain ⟨xu,uv,vs,Ru,Rv,Rs⟩ := T
  have xs := xu.trans (uv.trans vs)
  have xt' := xs.trans_le st
  have below (p) (P : p∈Y) : x≤f p := xs.le.trans (B p P).1
  refine ⟨x-k,u-k,v-k,s-k,⟨lt' le_rfl xu,lt' xu.le uv,lt' (xu.trans uv).le vs,
    (cmp le_rfl xu ((uv.trans vs).le.trans st)).2 Ru,
    (cmp le_rfl (xu.trans uv) (vs.le.trans st)).2 Rv,
    (cmp xu.le (uv.trans vs) st).1 Rs⟩,le' xs.le st,
    (cmp le_rfl xt' le_rfl).1 xt,fun p=>f p-k,⟨?_,?_,?_⟩,?_,fun p=>g p-k,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact lt' (below p P) (F.1 p P q Q L)
  · intro p P q Q L H
    exact (cmp (below p P) (F.1 p P q Q L) (B q Q).2).1 (F.2.1 p P q Q L H)
  · intro p P q Q L H
    exact (cmp (below p P) (F.1 p P q Q L) (B q Q).2).2 (F.2.2 p P q Q L H)
  · intro p P
    exact ⟨le' xs.le (B p P).1,le' (below p P) (B p P).2⟩

  · intro p P q Q L
    exact lt' (U p P).1.le (G.1 p P q Q L)
  · intro p P q Q L H
    exact (cmp (U p P).1.le (G.1 p P q Q L) (U q Q).2).1 (G.2.1 p P q Q L H)
  · intro p P q Q L H
    exact (cmp (U p P).1.le (G.1 p P q Q L) (U q Q).2).2 (G.2.2 p P q Q L H)
  · intro p P
    exact ⟨lt' le_rfl (U p P).1,le' (U p P).1.le (U p P).2⟩


theorem least_anchored_tail_normalizes {R : Rows} (hR : presents (·≤2) false R)
    {Y Z : Finset O} {e : O} (B : e<nativeChainIndex 1) (M : IsLeast {u | AnchoredTail R Y Z u} e) :
    ∃ a<nativeChainIndex 1, IsEps a ∧ a<A ∧ e≤lhVal a ∧ kappaVal R a<e ∧
      ∃ x y z s, x∈CompI R a ∧ kappaVal R a∣x ∧ Tail4 R x y z s ∧ s≤e ∧
        ∃ f : O→O, SeedMap R Y f ∧ (∀ p∈Y,s≤f p ∧ f p≤e) ∧
          ∃ g : O→O, SeedMap R Z g ∧ ∀ p∈Z,x<g p ∧ g p≤e := by
  obtain ⟨x,y,z,s,T,se,rt,f,F,S,g,G,U0⟩ := M.1
  have xe := (T.1.trans (T.2.1.trans T.2.2.1)).trans_le se
  have hA := nativeChainIndex_lt_A 1
  have Kh := (NativeMuFirstLevel.nativeChainIndex_one_data hR).1
  have xC : x<coreBound := (xe.trans B).trans (Kh ▸ kappaVal_lt_coreBound hR hA)
  let a := kIndex x
  have aA := (kIndex_spec_of_lt_coreBound xC).1
  have X : x∈CompI R a := (kIndex_eq_iff_mem_compI hR aA).1 rfl
  have aH : a<nativeChainIndex 1 := by
    by_contra! G
    have H : kappaVal R (nativeChainIndex 1)≤kappaVal R a := by
      rcases G.lt_or_eq with l|l
      · exact (kappaVal_strictMono hR l aA).le
      · rw [l]
    exact (xe.trans B).not_ge (Kh ▸ H.trans X.1)
  have K := (kappaVal_spec hR aA).2.1
  have rx := (laws hR).between K.1 X.1 X.2
  have ed : e≤lhVal a :=
    K.2 ((laws hR).trans rx rt)
  have kx : kappaVal R a<x := X.1.lt_of_ne (fun h=>
    RnCarlsonWilkenTracking.not_rowTwo_of_min1 hR (by decide) (by decide)
      (h ▸ (kappaVal_spec hR aA).1) T.1 T.2.2.2.1)
  have ap : 0<a := by
    by_contra! z0
    have a0 : a=0 := nonpos_iff_eq_zero.1 z0
    rw [a0,lhVal_zero] at ed
    exact xe.not_ge (ed.trans (zero_le (a:=x)))
  have E : IsEps a := by
    by_contra N
    obtain ⟨g,b,H,P⟩ := exists_add_opow_last a ap
    have bL : b<a := by
      have J := (Ordinal.right_le_opow b one_lt_omega0).trans P
      refine J.lt_of_ne ?_
      intro U
      exact N (by rw [←U]; exact (P.trans_eq U.symm).antisymm (Ordinal.right_le_opow b one_lt_omega0))
    have I : lhVal a=kappaVal R a+lhVal b := by rw [H]; exact lhVal_add_opow hR (H ▸ aA)
    have U : e-kappaVal R a≤lhVal b := (add_le_add_iff_left _).1
      ((Ordinal.add_sub_cancel_of_le (kx.le.trans xe.le)).trans_le (ed.trans_eq I))
    have sh (p q : O) (p0 : 0<p) (pq : p<q) (_Q : kappaVal R a+q≤e) :=
      min1_shift_iff hR (kappaVal_spec hR aA).1 p0 pq.le
    have G := strip_anchored_tail kx T se rt F S G U0 (fun p q P Q H=>⟨(sh p q P Q H).1.1,(sh p q P Q H).2.1⟩)
    exact ((U.trans_lt (lhVal_lt_kappaVal_of_lt hR bL aA)).trans (kx.trans xe)).not_ge (M.2 G)
  have grid : kappaVal R a∣x := by
    by_contra N
    let k := kappaVal R a
    let j := x/k
    let d := k*j
    let r := x%k
    have kp := (native_kappa_gt_one hR aA E).pos
    have rp : 0<r := pos_iff_ne_zero.2 (fun O=>N (Ordinal.dvd_iff_mod_eq_zero.2 O))
    have rk : r<k := Ordinal.mod_lt x kp.ne'
    have T0 : d+r=x := Ordinal.div_add_mod x k
    have dx : d<x := (lt_add_of_pos_right _ rp).trans_eq T0
    have eD : e<d+k := positive_residual_cannot_leave_cell hR aA E rp rk
      (T0.symm ▸ rt)
    obtain ⟨a1,ai⟩ := admissible_epsilon E
    have sh (p q : O) (p0 : 0<p) (pq : p<q) (Q : d+q≤e) :=
      smallInterval_recurrence hR a1 aA ai j p q p0 pq.le
        ((add_lt_add_iff_left d).1 (Q.trans_lt eD)).le
    have G := strip_anchored_tail dx T se rt F S G U0 (fun p q P Q H=>⟨(sh p q P Q H).1.1,(sh p q P Q H).2.1⟩)
    have U : e-d<k := (add_lt_add_iff_left d).1
      ((Ordinal.add_sub_cancel_of_le (dx.le.trans xe.le)).trans_lt eD)
    exact (U.trans (kx.trans xe)).not_ge (M.2 G)
  exact ⟨a,aH,E,aA,ed,X.1.trans_lt xe,x,y,z,s,X,grid,T,se,f,F,S,g,G,U0⟩


theorem reflect_anchored_tail_below_reaching_root {R : Rows}
    (hR : presents (·≤2) false R) {Y Z : Finset O} {a t L : O}
    (H : R 1 a L) (T : t<L) (J : AnchoredTail R Y Z t) :
    ∃ e<a, AnchoredTail R Y Z e := by
  obtain ⟨x,u,v,s,F,st,xt,f,G,Q,f₀,G₀,Q₀⟩ := J
  classical
  let S := insert x (insert u (insert v (insert s (insert t (Y.image f ∪ Z.image f₀)))))
  have xS : x∈S := by simp [S]
  have uS : u∈S := by simp [S]
  have vS : v∈S := by simp [S]
  have sS : s∈S := by simp [S]
  have tS : t∈S := by simp [S]
  have fS (p) (P : p∈Y) : f p∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨p,P,rfl⟩)))))
  have fS₀ (p) (P : p∈Z) : f₀ p∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨p,P,rfl⟩)))))
  have SL (p) (P : p∈S) : p<L := by
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at P
    rcases P with rfl|rfl|rfl|rfl|rfl|(⟨p,P,rfl⟩|⟨p,P,rfl⟩)
    · exact F.1.trans (F.2.1.trans (F.2.2.1.trans_le st)) |>.trans T
    · exact F.2.1.trans (F.2.2.1.trans_le st) |>.trans T
    · exact F.2.2.1.trans_le st |>.trans T
    · exact st.trans_lt T
    · exact T
    · exact (Q p P).2.trans_lt T
    · exact (Q₀ p P).2.trans_lt T
  obtain ⟨g,C,Ga,_⟩ := covering_lt_of_rowOne hR H SL
  have mono {p q : O} (P : p∈S) (Q : q∈S) (L : p≤q) : g p≤g q := by
    rcases L.lt_or_eq with R|rfl
    · exact (C.1 p P q Q R).le
    · exact le_rfl
  refine ⟨g t,Ga _ tS,g x,g u,g v,g s,⟨C.1 _ xS _ uS F.1,
    C.1 _ uS _ vS F.2.1,C.1 _ vS _ sS F.2.2.1,C.2.2 _ xS _ uS F.2.2.2.1,
    C.2.2 _ xS _ vS F.2.2.2.2.1,C.2.1 _ uS _ sS F.2.2.2.2.2⟩,
    mono sS tS st,C.2.1 _ xS _ tS xt,g ∘ f,⟨?_,?_,?_⟩,?_,g ∘ f₀,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact C.1 _ (fS p P) _ (fS q Q) (G.1 p P q Q L)
  · intro p P q Q L U
    exact C.2.1 _ (fS p P) _ (fS q Q) (G.2.1 p P q Q L U)
  · intro p P q Q L U
    exact C.2.2 _ (fS p P) _ (fS q Q) (G.2.2 p P q Q L U)
  · intro p P
    exact ⟨mono sS (fS p P) (Q p P).1,mono (fS p P) tS (Q p P).2⟩


  · intro p P q Q L
    exact C.1 _ (fS₀ p P) _ (fS₀ q Q) (G₀.1 p P q Q L)
  · intro p P q Q L U
    exact C.2.1 _ (fS₀ p P) _ (fS₀ q Q) (G₀.2.1 p P q Q L U)
  · intro p P q Q L U
    exact C.2.2 _ (fS₀ p P) _ (fS₀ q Q) (G₀.2.2 p P q Q L U)
  · intro p P
    exact ⟨C.1 _ xS _ (fS₀ p P) (Q₀ p P).1,mono (fS₀ p P) tS (Q₀ p P).2⟩
theorem normalized_anchored_demand_reads_native_residue {R : Rows}
    (hR : presents (·≤2) false R) {Y Z : Finset O} {e m : O}
    (EB : e < FirstChartBeyondCycle R) (ME : IsLeast {u | AnchoredTail R Y Z u} e)
    (F : ∀ f : O→O, SeedMap R Y f → (∀ p∈Y,0<f p) →
      ∀ t : O,(∀ p∈Y,f p≤t) → m≤t) :
    ∃ a < FirstChartBeyondCycle R, IsEps a ∧ muVal R a=a^ω ∧ Room R a m ∧
      crest R a+m≤e ∧ e≤lhVal a ∧
      ∃ g : O→O, SeedMap R Z g ∧ ∀ p∈Z,0<g p ∧ g p≤e := by
  have bH := firstChartBeyondCycle_lt_nativeChainIndex_one hR
  obtain ⟨a,aH,E,aA,eL,Ka,x,y,z,s,xC,d,T,se,f,G,P,g₀,G₀,P₀⟩ :=
    least_anchored_tail_normalizes hR (EB.trans bH) ME
  have aB : a < FirstChartBeyondCycle R := by
    by_contra! N
    have K : kappaVal R (FirstChartBeyondCycle R)≤kappaVal R a := by
      rcases N.lt_or_eq with J|J
      · exact (kappaVal_strictMono hR J aA).le
      · rw [J]
    rw [(firstChartBeyondCycle_is_native_wall hR).1] at K
    exact EB.not_ge (K.trans Ka.le)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have lo := (grid_root_pure_limit_tail_gate hR aA E).2 ⟨x,xC,d,y,z,s,T⟩
  have hi : muVal R a ≤ idx a := le_of_not_gt (fun O=>
    aB.not_ge ((firstChartBeyondCycle_spec hR).2 ⟨aA,E,O⟩))
  have M := hi.antisymm lo
  let w := crest R a
  have Ws : w+1≤s := by
    have W := exact_power_tail_lower hR aA E M xC d T
    rw [K,M] at W
    simpa only [w,crest,offset,add_zero] using W
  have we : w≤e := (le_self_add.trans Ws).trans se
  have WC : lhVal a<w+a := by
    obtain ⟨j,jA,_,W,_⟩ := ordinary_cycle_wall_residual_is_earlier_wall hR aB E (M.trans (idx_power E))
    have jL := (lhVal_lt_kappaVal_of_lt hR jA aA).trans_eq K
    have ν := nu_limit_power hR aA E K M.ge
    have JJ : lhVal a=w+lhVal j := by simpa only [w,crest,offset,add_zero,ν] using W
    exact JJ.trans_lt ((add_lt_add_iff_left w).2 jL)
  have wl : e-w<a := (add_lt_add_iff_left w).1
    ((Ordinal.add_sub_cancel_of_le we).trans_lt (eL.trans_lt WC))
  have wd : a∣w := by
    have nv := (nuVal_mem_nuSet hR (one_lt_of_eps E) aA (admissible_epsilon E).2 M.ge).2.1
    rw [K] at nv
    change a∣nuVal R a (idx a)+offset a 0
    rw [offset,add_zero]
    exact dvd_add nv (dvd_mul_right _ _)
  obtain ⟨j,J⟩ := wd
  let g (p : O) : O := f p-w
  have gE (p : O) (P' : p∈Y) : w+g p=f p :=
    Ordinal.add_sub_cancel_of_le ((le_self_add.trans Ws).trans (P p P').1)
  have gL (p : O) (P' : p∈Y) : g p≤e-w :=
    (add_le_add_iff_left w).1 ((gE p P').trans_le
      ((P p P').2.trans_eq (Ordinal.add_sub_cancel_of_le we).symm))
  have g0 (p : O) (P' : p∈Y) : 0<g p :=
    (add_lt_add_iff_left w).1 (by
      rw [add_zero,gE p P']
      exact (lt_add_one w).trans_le (Ws.trans (P p P').1))
  have g_lt (p : O) (P' : p∈Y) (q : O) (Q : q∈Y) (L : p<q) : g p<g q :=
    (add_lt_add_iff_left w).1 ((gE p P').trans_lt ((G.1 p P' q Q L).trans_eq (gE q Q).symm))
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have GG : SeedMap R Y g := by
    refine ⟨g_lt,?_,?_⟩
    · intro p P' q Q L V
      have U := G.2.1 p P' q Q L V
      rw [←gE p P',←gE q Q,J,←K] at U
      exact (smallInterval_recurrence hR a1 aA ai j _ _ (g0 p P') (g_lt p P' q Q L).le
        ((gL q Q).trans_lt wl |>.le.trans_eq K.symm)).1.1 U
    · intro p P' q Q L V
      have U := G.2.2 p P' q Q L V
      rw [←gE p P',←gE q Q,J,←K] at U
      exact (smallInterval_recurrence hR a1 aA ai j _ _ (g0 p P') (g_lt p P' q Q L).le
        ((gL q Q).trans_lt wl |>.le.trans_eq K.symm)).2.1 U
  have me : m≤e-w := F g GG g0 _ gL
  have W : w+m≤e := (add_le_add_iff_left w).2 me |>.trans_eq (Ordinal.add_sub_cancel_of_le we)
  exact ⟨a,aB,E,M.trans (idx_power E),⟨me.trans_lt wl,
    by simpa only [w,crest,offset,add_zero,add_assoc] using W.trans eL⟩,W,eL,g₀,G₀,fun p P=>⟨zero_le.trans_lt (P₀ p P).1,(P₀ p P).2⟩⟩

theorem exact_cycle_realizes_anchored_tail_demand {R : Rows}
    (hR : presents (·≤2) false R) {a r : O} (aA : a<A) (E : IsEps a)
    (K : kappaVal R a=a) (Top : muVal R a=a^ω) (S : Room R a r) (rp : 0<r)
    (Y Z : Finset O) (YB : ∀ p∈Y,0<p ∧ p≤r)
    (ZB : ∀ p∈Z,0<p ∧ p<a) :
    AnchoredTail R Y Z (crest R a+r) := by
  let ξ : O := (ω:O)^(a*ω)
  let v := nuVal R a ξ
  let y := v+a*(a*ω)
  let w := v+a*(a*ω+1)
  obtain ⟨b1,bi⟩ := admissible_epsilon E
  have ap := b1.pos
  have M : ξ=muVal R a := (idx_power E).trans Top.symm
  have J : ξ≤muVal R a := M.le
  have Id : idx a=ξ := rfl
  have Rm : w+r≤lhVal a := by simpa only [Room,Id,offset,w,add_assoc] using S.2
  have r1 : 1≤r := one_le_iff_pos.2 rp
  have vw : v≤w := le_self_add
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have eq : w=y+a := by simp [w,y,mul_add_one,add_assoc]
  have yw : y<w := eq.symm ▸ lt_add_of_pos_right _ ap
  have bnd : w+1≤lhVal a := ((add_le_add_iff_left w).2 r1).trans Rm
  have Bar {u : O} (V : v≤u) (U : u≤w+1) : u∈blockJBar R a ξ := by
    unfold blockJBar
    rw [if_neg M.not_lt]
    exact ⟨V,U.trans bnd⟩
  have r2 (j : O) (Q : v+a*j≤w+1) : R 2 v (v+a*j) := by
    apply (rowTwo_nuVal_iff_mem_bar_dvd hR b1 aA bi J).2
    exact ⟨Bar le_self_add Q,dvd_add (nuVal_mem_nuSet hR b1 aA bi J).2.1 (K.symm ▸ dvd_mul_right _ _)⟩
  have dy : R 2 v y := r2 (a*ω) (yw.trans (lt_add_one w)).le
  have dw : R 2 v w := r2 (a*ω+1) le_self_add
  have lead : R 1 y (w+1) := by
    obtain ⟨_,T,_⟩ := relative_first_cycle_limit_exact_lh (α:=a) E
    rw [relative_first_cycle_limit_ordinal E] at T
    have T' : rel1 a (a*(a*ω)) (a*(a*ω+1)+1) := by
      have F := T.1
      change rel1 a (a*(a*ω)) (a*(a*ω)+a+1) at F
      simpa only [mul_add_one] using F
    have C0 : liftChart R a v (a*(a*ω))=y := by
      rw [←add_zero (a*(a*ω)),lift_mul_add ap,kappaVal_zero hR,add_zero,K]
    have C1 : liftChart R a v (a*(a*ω+1)+1)=w+1 := by
      rw [lift_mul_add b1,K]
      have oneA : (0:O)+1<A := by simpa using b1.trans aA
      have K1 : kappaVal R 1=1 := by simpa only [zero_add,lhVal_zero] using kappaVal_succ hR oneA
      rw [K1]
    have B : liftChart R a v (a*(a*ω+1)+1)∈blockJBar R a ξ := by
      rw [C1]
      exact Bar (vw.trans le_self_add) le_rfl
    have F := (chart_order_reduction_bar hR aA E J (mul_pos ap (mul_pos ap omega0_pos))
      B (in_bar_below_core hR aA E J B)).1.1 T'
    rwa [C0,C1] at F

  let t := w+r
  let f := fun p : O=>w+p
  have st : w+1≤t := (add_le_add_iff_left _).2 r1
  have rt : R 1 v t := bar_rowone hR b1 aA bi J
    (by rw [blockJBar,if_neg M.not_lt]; exact ⟨vw.trans le_self_add,Rm⟩)
  have wd : a∣w := dvd_add (K ▸ (nuVal_mem_nuSet hR b1 aA bi J).2.1) (dvd_mul_right _ _)
  obtain ⟨j,J'⟩ := wd
  have J'' : w=kappaVal R a*j := K.symm ▸ J'
  rw [crest,offset,add_zero]
  change AnchoredTail R Y Z t
  refine ⟨v,y,w,w+1,⟨vy,yw,lt_add_one _,dy,dw,lead⟩,st,rt,f,⟨?_,?_,?_⟩,?_,fun p=>v+p,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact (add_lt_add_iff_left _).2 L
  · intro p P q Q L U
    change R 1 (w+p) (w+q)
    rw [J'']
    exact (smallInterval_recurrence hR b1 aA bi j p q (YB p P).1 L.le
      (((YB q Q).2.trans S.1.le).trans_eq K.symm)).1.2 U
  · intro p P q Q L U
    change R 2 (w+p) (w+q)
    rw [J'']
    exact (smallInterval_recurrence hR b1 aA bi j p q (YB p P).1 L.le
      (((YB q Q).2.trans S.1.le).trans_eq K.symm)).2.2 U
  · intro p P
    exact ⟨(add_le_add_iff_left _).2 (one_le_iff_pos.2 (YB p P).1),
      (add_le_add_iff_left _).2 (YB p P).2⟩
  · intro p P q Q L
    exact (add_lt_add_iff_left _).2 L
  · intro p P q Q L U
    obtain ⟨i,J⟩ := (nuVal_mem_nuSet hR b1 aA bi J).2.1
    rw [show v=kappaVal R a*i from J]
    exact (smallInterval_recurrence hR b1 aA bi i p q (ZB p P).1 L.le
      ((ZB q Q).2.le.trans_eq K.symm)).1.2 U
  · intro p P q Q L U
    obtain ⟨i,J⟩ := (nuVal_mem_nuSet hR b1 aA bi J).2.1
    rw [show v=kappaVal R a*i from J]
    exact (smallInterval_recurrence hR b1 aA bi i p q (ZB p P).1 L.le
      ((ZB q Q).2.le.trans_eq K.symm)).2.2 U
  · intro p P
    have q : (1:O)≤a*ω := (one_le_iff_pos.2 ap).trans
      (by simpa only [mul_one] using mul_le_mul_right one_lt_omega0.le a)
    have x : v+p≤y := (add_le_add_iff_left _).2 ((ZB p P).2.le.trans
      (by simpa only [mul_one] using mul_le_mul_right q a))
    exact ⟨lt_add_of_pos_right _ (ZB p P).1,x.trans (yw.le.trans (le_self_add.trans st))⟩


/-- Genuine reverse: the upper endpoint of the native wall supplies
cofinally many earlier exact-cycle hosts with the prescribed room.
The lower cutoff is forced by a separate native least-top seed, not
by pretending that a normalization map fixes the lower cutoff. -/
theorem canonical_room_successor_reflects_cofinally {R : Rows}
    (hR : presents (·≤2) false R) {a r : O}
    (aB : a<FirstChartBeyondCycle R) (E : IsEps a)
    (M : muVal R a=a^ω) (rp : 0<r) (rC : r ∈ canonicalRange 2)
    (S : Room R a (r+1)) :
    ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=b^ω ∧ Room R b r := by
  intro z za
  have aH := aB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have za' : z+1<a := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt za
  have zA := za'.trans aA
  have lz : lhVal (z+1)<a := (lhVal_lt_kappaVal_of_lt hR za' aA).trans_eq K
  obtain ⟨Z,ZB,LZ⟩ := canonical_positive_seed_rank hR (lhVal_mem zA) lz
  have rA := (lt_add_one r).trans S.1
  obtain ⟨Y,YB,LY⟩ :=
    canonical_positive_seed_rank hR rC (lt_add_one r)
  let t := crest R a+r
  have U : Room R a r := ⟨rA,(add_le_add_right (add_le_add_right (lt_add_one r).le _) _).trans S.2⟩
  have UL : t<lhVal a := by
    change crest R a+r<lhVal a
    calc
      crest R a+r < crest R a+(r+1) := (add_lt_add_iff_left _).2 (lt_add_one r)
      _ ≤ lhVal a := by simpa only [crest,offset,add_zero,add_assoc] using S.2
  have T : AnchoredTail R Y Z t := exact_cycle_realizes_anchored_tail_demand hR aA E K M U rp Y Z
    (fun p P=>⟨(YB p P).1,Order.lt_add_one_iff.1 (YB p P).2⟩) ZB
  have C : R 1 (kappaVal R a) (lhVal a) := (kappaVal_spec hR aA).2.1.1
  rw [K] at C
  obtain ⟨e,ea,J⟩ := reflect_anchored_tail_below_reaching_root hR C UL T
  let u := sInf {u | AnchoredTail R Y Z u}
  have P : IsLeast {u | AnchoredTail R Y Z u} u := isLeast_csInf ⟨e,J⟩
  have ua := (P.2 J).trans_lt ea
  obtain ⟨b,bB,B,MB,SB,LB,VL,g,G,Gp⟩ :=
    normalized_anchored_demand_reads_native_residue hR (ua.trans aB) P LY
  have br : b<a := by
    by_contra! nb
    have bA := bB.trans ((firstChartBeyondCycle_lt_nativeChainIndex_one hR).trans (nativeChainIndex_lt_A 1))
    have KB := (nuVal_mem_nuSet hR (one_lt_of_eps B) bA (admissible_epsilon B).2
      (show idx b≤muVal R b from (idx_power B).trans_le MB.ge)).1.1
    have Kb := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      (bB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)).le B
    have bc : b≤crest R b := (Kb.symm.trans_le KB).trans le_self_add
    exact ua.not_ge (nb.trans (bc.trans (le_self_add.trans LB)))
  have L := LZ g G (fun p P=> (Gp p P).1) u (fun p P=> (Gp p P).2)
  have bz : z<b := by
    by_contra! bz
    have bA := br.trans aA
    have V := lhVal_strictMono (bz.trans_lt (lt_add_one z)) zA
    exact V.not_ge (L.trans VL)
  exact ⟨b,bz,br,B,MB,SB⟩

#print axioms canonical_room_successor_reflects_cofinally

theorem exact_cycle_room_successor_iff_cofinal {R : Rows}
    (hR : presents (·≤2) false R) {a r : O}
    (aB : a<FirstChartBeyondCycle R) (E : IsEps a)
    (M : muVal R a=a^ω) (rp : 0<r) (ra : r<a) (rC : r ∈ canonicalRange 2) :
    Room R a (r+1) ↔
      ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=b^ω ∧ Room R b r := by
  refine ⟨canonical_room_successor_reflects_cofinally hR aB E M rp rC,?_⟩
  intro D
  have aH := aB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have H : idx a≤muVal R a := (idx_power E).trans_le M.ge
  have donors (z s : O) (za : z<a) (sr : s≤r) :
      ∃ b,z<b ∧ b<a ∧ IsEps b ∧ kappaVal R b=b ∧
        idx b≤muVal R b ∧ Room R b s := by
    obtain ⟨b,Z,B,eb,mb,rb⟩ := D z za
    refine ⟨b,Z,B,eb,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one
      hR (B.trans aH).le eb,(idx_power eb).trans_le mb.ge,sr.trans_lt rb.1,?_⟩
    exact (add_le_add_right (add_le_add_right sr _) _).trans rb.2
  have L (s : O) : s≤r → Room R a s := by
    induction s using Ordinal.lt_wf.induction with
    | h s IH =>
      intro sr
      rcases Ordinal.zero_or_succ_or_isSuccLimit s with R0|⟨c,R1⟩|Lim
      · subst s
        exact ⟨zero_le.trans_lt ra,
          (add_le_add_right (add_le_add_right (show (0:O)≤1 from zero_le) _) _).trans
            (room_of_one hR aA E K H).2⟩
      · subst s
        have u : c≤r := (Order.lt_succ c).le.trans sr
        simpa only [Order.succ_eq_add_one] using cycle_limit_room_succ_of_cofinal hR aA E K H
          (IH c (Order.lt_succ c) u) (fun z Z=>donors z c Z u)
      · refine ⟨sr.trans_lt ra,?_⟩
        rw [offset,←add_assoc,(Ordinal.isNormal_add_right _).apply_of_isSuccLimit Lim]
        exact Ordinal.iSup_le fun q=>by simpa only [offset,add_assoc] using
          (IH q.1 q.2 (q.2.le.trans sr)).2
  exact cycle_limit_room_succ_of_cofinal hR aA E K H (L r le_rfl) (fun z Z=>donors z r Z le_rfl)

/-- The successor operation on native wall indices is literally the
order-derived-set operation, restricted to exact-cycle carriers. -/
theorem exact_cycle_wall_index_successor_iff_cofinal {R : Rows}
    (hR : presents (·≤2) false R) {a x : O}
    (aB : a<FirstChartBeyondCycle R) (E : IsEps a)
    (M : muVal R a=a^ω) (xp : 0<x) (xa : x<a) :
    Room R a (kappaVal R (x+1)) ↔
      ∀ z<a, ∃ b,z<b ∧ b<a ∧ IsEps b ∧ muVal R b=b^ω ∧ Room R b (kappaVal R x) := by
  have aH := aB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aA := aH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR aH.le E
  have W : lhVal x<a := (lhVal_lt_kappaVal_of_lt hR xa aA).trans_eq K
  have rx := xp.trans_le (le_kappaVal hR (xa.trans aA)) |>.trans_le (kappaVal_le_lhVal hR (xa.trans aA))
  have xA := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt xa |>.trans aA
  rw [kappaVal_succ hR xA]
  refine (exact_cycle_room_successor_iff_cofinal hR aB E M rx W (lhVal_mem (xa.trans aA))).trans ?_
  constructor
  · intro C z za
    obtain ⟨b,Z,B,Bε,Bμ,S⟩ := C z za
    have xa' : x<b := (le_kappaVal hR (xa.trans aA)).trans
      (kappaVal_le_lhVal hR (xa.trans aA)) |>.trans_lt S.1
    exact ⟨b,Z,B,Bε,Bμ,(room_at_native_root_iff_room_at_native_wall
      hR (B.trans aB) Bε Bμ xp xa').2 S⟩
  · intro C z za
    obtain ⟨b,Z,B,Bε,Bμ,S⟩ := C z za
    have xa' : x<b := (le_kappaVal hR (xa.trans aA)).trans_lt S.1
    exact ⟨b,Z,B,Bε,Bμ,(room_at_native_root_iff_room_at_native_wall
      hR (B.trans aB) Bε Bμ xp xa').1 S⟩

#print axioms exact_cycle_room_successor_iff_cofinal
#print axioms exact_cycle_wall_index_successor_iff_cofinal
end
end LogicUnity.CrossRepo.DotWilkenBridgeAnchoredRoomReverse
