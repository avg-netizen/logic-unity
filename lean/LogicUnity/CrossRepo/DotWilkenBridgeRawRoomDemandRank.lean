import LogicUnity.CrossRepo.DotWilkenBridgeInclusiveRoomDemand
import LogicUnity.CrossRepo.DotWilkenBridgeNativeResidualUsesEarlierWall
import LogicUnity.CrossRepo.DotWilkenBridgeLeastNativeRoomWall
import LogicUnity.CrossRepo.DotWilkenBridgeNativeCycleLimitAssembly

namespace LogicUnity.CrossRepo.DotWilkenBridgeRawRoomDemandRank
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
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

theorem reflect_inclusive_tail_below_reaching_root {R : Rows}
    (hR : presents (·≤2) false R) {Y : Finset O} {a t L : O}
    (H : R 1 a L) (T : t<L) (J : InclusivePostTail R Y t) :
    ∃ e<a, InclusivePostTail R Y e := by
  obtain ⟨x,u,v,s,F,st,xt,f,G,Q⟩ := J
  classical
  let S := insert x (insert u (insert v (insert s (insert t (Y.image f)))))
  have xS : x∈S := by simp [S]
  have uS : u∈S := by simp [S]
  have vS : v∈S := by simp [S]
  have sS : s∈S := by simp [S]
  have tS : t∈S := by simp [S]
  have fS (p) (P : p∈Y) : f p∈S := by
    simp only [S,Finset.mem_insert,Finset.mem_image]
    exact .inr (.inr (.inr (.inr (.inr ⟨p,P,rfl⟩))))
  have SL (p) (P : p∈S) : p<L := by
    simp only [S,Finset.mem_insert,Finset.mem_image] at P
    rcases P with rfl|rfl|rfl|rfl|rfl|⟨p,P,rfl⟩
    · exact F.1.trans (F.2.1.trans (F.2.2.1.trans_le st)) |>.trans T
    · exact F.2.1.trans (F.2.2.1.trans_le st) |>.trans T
    · exact F.2.2.1.trans_le st |>.trans T
    · exact st.trans_lt T
    · exact T
    · exact (Q p P).2.trans_lt T
  obtain ⟨g,C,Ga,_⟩ := covering_lt_of_rowOne hR H SL
  have mono {p q : O} (P : p∈S) (Q : q∈S) (L : p≤q) : g p≤g q := by
    rcases L.lt_or_eq with R|rfl
    · exact (C.1 p P q Q R).le
    · exact le_rfl
  refine ⟨g t,Ga _ tS,g x,g u,g v,g s,⟨C.1 _ xS _ uS F.1,
    C.1 _ uS _ vS F.2.1,C.1 _ vS _ sS F.2.2.1,C.2.2 _ xS _ uS F.2.2.2.1,
    C.2.2 _ xS _ vS F.2.2.2.2.1,C.2.1 _ uS _ sS F.2.2.2.2.2⟩,
    mono sS tS st,C.2.1 _ xS _ tS xt,g ∘ f,⟨?_,?_,?_⟩,?_⟩
  · intro p P q Q L
    exact C.1 _ (fS p P) _ (fS q Q) (G.1 p P q Q L)
  · intro p P q Q L U
    exact C.2.1 _ (fS p P) _ (fS q Q) (G.2.1 p P q Q L U)
  · intro p P q Q L U
    exact C.2.2 _ (fS p P) _ (fS q Q) (G.2.2 p P q Q L U)
  · intro p P
    exact ⟨mono sS (fS p P) (Q p P).1,mono (fS p P) tS (Q p P).2⟩

theorem normalized_room_demand_reads_native_residue {R : Rows}
    (hR : presents (·≤2) false R) {Y : Finset O} {e m : O}
    (EB : e < FirstChartBeyondCycle R) (ME : IsLeast {u | InclusivePostTail R Y u} e)
    (F : ∀ f : O→O, SeedMap R Y f → (∀ p∈Y,0<f p) →
      ∀ t : O,(∀ p∈Y,f p≤t) → m≤t) :
    ∃ a < FirstChartBeyondCycle R, IsEps a ∧ muVal R a=a^ω ∧ Room R a m ∧
      crest R a+m≤e := by
  have bH := firstChartBeyondCycle_lt_nativeChainIndex_one hR
  obtain ⟨a,aH,E,aA,eL,Ka,x,y,z,s,xC,d,T,se,f,G,P⟩ :=
    least_inclusive_tail_normalizes hR (EB.trans bH) ME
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
    by simpa only [w,crest,offset,add_zero,add_assoc] using W.trans eL⟩,W⟩

/-- Every positive canonical demand, finite or infinite, has an exact
raw diagram minimum equal to the complete first-attainment wall. -/
theorem raw_room_demand_minimum_of_seed {R : Rows} (hR : presents (·≤2) false R)
    {m : O} (mp : 0<m) (M : m < FirstChartBeyondCycle R)
    (Y : Finset O) (Y' : ∀ p∈Y,0<p ∧ p≤m)
    (F : ∀ f : O→O, SeedMap R Y f → (∀ p∈Y,0<f p) →
      ∀ t : O,(∀ p∈Y,f p≤t) → m≤t) :
    let b := leastRoomHost R m
    IsLeast {u | InclusivePostTail R Y u} (crest R b+m) ∧
      lhVal b=crest R b+m := by
  let b := leastRoomHost R m
  let t := crest R b+m
  have B : ExactCycleRoom R m b := (least_room_host hR M).1
  have BB := (firstChartBeyondCycle_spec hR).1.1
  have bh := B.1.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have bA := B.1.trans BB
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR bh.le B.2.1
  have tL : t≤lhVal b := by simpa only [t,crest,offset,add_zero,add_assoc] using B.2.2.2.2
  have tB : t < FirstChartBeyondCycle R := tL.trans_lt
    ((lhVal_lt_kappaVal_of_lt hR B.1 BB).trans_eq (firstChartBeyondCycle_is_native_wall hR).1)
  have J := exact_cycle_realizes_inclusive_tail_demand hR bA B.2.1 K B.2.2.1 B.2.2.2 mp Y Y'
  let e := sInf {u | InclusivePostTail R Y u}
  have ME : IsLeast {u | InclusivePostTail R Y u} e := isLeast_csInf ⟨t,J⟩
  obtain ⟨a,ab,E,T,S,L⟩ := normalized_room_demand_reads_native_residue hR
    ((ME.2 J).trans_lt tB) ME F
  have ba : b≤a := (least_room_host hR M).2 ⟨ab,E,T,S⟩
  have AB : a≤b := by
    by_contra! H
    have aa := ab.trans BB
    have ak := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
      (ab.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)).le E
    have C := (lhVal_lt_kappaVal_of_lt hR H aa).trans_eq ak
    have Nav : a≤nuVal R a (idx a) := ak.symm.trans_le
      (nuVal_mem_nuSet hR (one_lt_of_eps E) aa (admissible_epsilon E).2
        ((idx_power E).trans_le T.ge)).1.1
    have X : a≤crest R a+m := Nav.trans (le_self_add.trans le_self_add)
    exact (C.trans_le X).not_ge (L.trans ((ME.2 J).trans tL))
  have ab' : a=b := AB.antisymm ba
  have et : t=e := by
    rw [ab'] at L
    exact L.antisymm (ME.2 J)
  have E0 : IsLeast {u | InclusivePostTail R Y u} t := et.symm ▸ ME
  refine ⟨E0,?_⟩
  refine tL.antisymm' (le_of_not_gt fun O=>?_)
  have base : R 1 (kappaVal R b) (lhVal b) := (kappaVal_spec hR bA).2.1.1
  rw [K] at base
  obtain ⟨u,ub,U⟩ := reflect_inclusive_tail_below_reaching_root hR base O J
  have bw : b≤t := by
    have V := (nuVal_mem_nuSet hR (one_lt_of_eps B.2.1) bA (admissible_epsilon B.2.1).2
      ((idx_power B.2.1).trans_le B.2.2.1.ge)).1.1
    exact (K.symm.trans_le V).trans (le_self_add.trans le_self_add)
  exact (ub.trans_le bw).not_ge (et.trans_le (ME.2 U))

theorem raw_room_demand_minimum {R : Rows} (hR : presents (·≤2) false R)
    {m : O} (mp : 0<m) (M : m < FirstChartBeyondCycle R) (Cm : m∈canonicalRange 2) :
    let b := leastRoomHost R m
    ∃ Y : Finset O, IsLeast {u | InclusivePostTail R Y u} (crest R b+m) ∧
      lhVal b=crest R b+m := by
  obtain ⟨Y,YB,F⟩ := canonical_positive_seed_rank hR Cm (lt_add_one m)
  exact ⟨Y,raw_room_demand_minimum_of_seed hR mp M Y
    (fun p P=>⟨(YB p P).1,Order.le_of_lt_succ (YB p P).2⟩) F⟩

#print axioms normalized_room_demand_reads_native_residue
#print axioms raw_room_demand_minimum_of_seed
#print axioms raw_room_demand_minimum
end
end LogicUnity.CrossRepo.DotWilkenBridgeRawRoomDemandRank
