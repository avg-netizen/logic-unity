import LogicUnity.CrossRepo.DotWilkenBridgeSeededDisjointRank
import LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
import LogicUnity.CrossRepo.DotWilkenBridgeCycleSignedCell
import LogicUnity.CrossRepo.DotWilkenBridgePolyDerivative

namespace LogicUnity.CrossRepo.DotWilkenBridgeTailSeededSection
open Ordinal Order OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open Alexander313.Carlson (coreBound)
open RnTernaryVeblen (sec sec_normal sec_pos sec_succ_eq tveb deriv_split phiOmega00
  omega0_opow_tveb)
open DotWilkenBridgeSeededDisjointRank
open DotWilkenBridgeDisjointRankReflection (Q)
open DotWilkenBridgeTailAtomLanguage (TailHead)
open DotWilkenBridgeTailNestedRank
open DotWilkenBridgeLeastPureTail (Tail4)
open DotWilkenBridgeCycleSignedCell
open RnCarlsonRecurrence (CompI)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnKappaIndex (root root_mem root_le root_le_of laws)
open RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow lt_root_of_canonical_lt
  succ_valueIndex_le_idxBelow idxBelow_lt_of_lt_root idxBelow_eq_root idxBelow_eq_valueIndex)
open RnDepthTwo (opow_dvd_of_forall_lt opow_succ_dvd_of_cofinal Ex.reflect Ex.lift)
open RnCanonicalValueLimit (valueIndex)
open RnSerialCalibration (rows2_rows1)
open RnAnFamily (rows1_between)
open Wilken2021 (IsEps one_lt_of_eps)
noncomputable section
set_option maxHeartbeats 2500000

theorem tau_fixed_by_every_finite_section (n : Nat) : sec n phiOmega00=phiOmega00 := by
  have T := DotWilkenBridgePolyDerivative.ternary_limit_fixed_section_diagonal n
  have P := veblenWith_veblenWith_of_lt (sec_normal n) (show 0<phiOmega00 from
    (one_lt_of_eps RnTernaryVeblen.omega0_opow_phiOmega00).pos) 0
  simpa only [T,veblenWith_zero] using P

theorem cofinal_seeded_language_bounds_idx {R : Rows}
    (hR : presents (·≤2) false R) {c d γ : O} (C : c<coreBound) (CD : c<d) (RD : R 2 c d)
    (H : ∀ β<γ, ∃ s : TTm, β≤val s ∧ ∀ u<c, ∃ z<c, Cov R s u z) :
    (ω:O)^γ∣idxBelow c := by
  refine opow_dvd_of_forall_lt fun β B=>opow_succ_dvd_of_cofinal fun u U=>?_
  have RD1 := rows2_rows1 hR RD
  obtain ⟨w,wc,uw⟩ := exists_lt_of_lt_idxBelow U
  have wr := lt_root_of_canonical_lt hR wc
  obtain ⟨s,S,L⟩ := H β B
  obtain ⟨z,zd,Z⟩ := (Cov.ex s).lift hR RD L c CD
  have cz := (laws hR).between RD1 Z.le zd.le
  have rootD := (laws hR).trans (root_mem (laws hR) c) RD1
  obtain ⟨e,er,x,wx,T,R1⟩ := wrap_reflect_at hR rootD (root_le (laws hR) c) zd Z cz w.1 wr
  have xr := T.le.trans_lt er
  have xc := (xr.trans_le (root_le (laws hR) c)).trans C
  exact ⟨idxBelow x,uw.trans_le (succ_valueIndex_le_idxBelow wx),
    idxBelow_lt_of_lt_root hR C xr,
    (DotWilkenBridgeFirstBandTails.opow_dvd_opow_of_le S).trans (rank_idx hR _ s rfl x e xc R1 T)⟩

theorem cofinal_tau_leaf_of_tail_below_row_two {R : Rows} (hR : presents (·≤2) false R)
    {c d x y z e : O} (RX : c<x) (T : Tail4 R x y z e)
    (E : e<d) (RD : R 2 c d) :
    ∀ u<c,∃ w<c,Cov R (.atom .nil) u w := by
  intro u U
  have F : Cov R (.atom .nil) u e := ⟨e,⟨x,y,z,U.trans RX,T⟩,le_rfl⟩
  exact (Cov.ex (.atom .nil)).reflect hR (rows2_rows1 hR RD) U ⟨e,E,F⟩

/-- A disjoint fan with a bounded four-point tail inside its span
forces the *next* point of its section above τ. This is the seeded
bound, not the older unseeded minimum at index zero. -/
theorem seeded_fan_source_index_divisible_by_next_section {R : Rows}
    (hR : presents (·≤2) false R) {c d x y z e : O} (C : c<coreBound)
    (RX : c<x) (T : Tail4 R x y z e) (E : e<d) {n : Nat}
    (F : Q R (n+1) c d) :
    sec (n+1) (phiOmega00+1) ∣ idxBelow c := by
  let a := phiOmega00
  let F0 := fun α : O=>tveb n α 0
  have N := isNormal_veblenWith_zero (sec_normal n) (sec_pos n)
  have Eq := sec_succ_eq n
  have Afix : deriv F0 a=a := by
    have S := tau_fixed_by_every_finite_section (n+1)
    rwa [Eq] at S
  have M : Monotone F0 := N.monotone
  have C0 := cofinal_tau_leaf_of_tail_below_row_two hR RX T E F.rowTwo
  let s0 : TTm := appTm (.atom .nil) (.zeroNode .nil .nil)
  have S0 : val s0=a+1 := by simp [s0,val_appTm,val,a]
  have C1 : ∀ u<c, ∃ w<c, Cov R s0 u w :=
    cov_add_one_cofinal hR (RnTernaryVeblen.isSuccLimit_of_rowTwo_left hR F.lt F.rowTwo) C0
  have Bound : IsEps (sec (n+1) (a+1)) :=
    DotWilkenBridgePolyDerivative.positive_section_epsilon n _
  rw [←(show (ω:O)^sec (n+1) (a+1)=sec (n+1) (a+1) from Bound)]
  apply cofinal_seeded_language_bounds_idx hR C F.lt F.rowTwo
  intro β B
  have B0 : β<deriv F0 (a+1) := B.trans_eq (congrFun Eq _)
  have witness : ∃ k, β<F0^[k] (a+1) := by
    rcases deriv_split N (a+1) β B0 with ⟨k,L⟩|⟨ν,V,k,L⟩
    · exact ⟨k,L.trans_le ((M.iterate k) zero_le)⟩
    · have Gν : deriv F0 ν≤a := by
        have J : deriv F0 ν≤deriv F0 a :=
          (isNormal_deriv F0).monotone (Order.lt_add_one_iff.1 V)
        exact J.trans_eq Afix
      exact ⟨k,L.trans_le ((M.iterate k) (add_le_add_left Gν 1))⟩
  obtain ⟨k,J⟩ := witness
  have θ := iter_tveb_le_val_iterDiag n s0 k
  have JJ : β≤val (iterDiag n k s0) := J.le.trans (S0 ▸ θ)
  exact ⟨iterDiag n k s0,JJ,iterDiag_cofinal hR F C1 k⟩

/-- A later native cycle contains the actual mixed finite witnesses
whose source index is divisible by the next point in every finite
Veblen section, rather than merely the least point of the section. -/
theorem later_cycle_bounds_next_finite_sections {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a<nativeChainIndex 1) (EA : IsEps a) (TA : phiOmega00<a)
    (M : muVal R a=a^ω) (n : Nat) :
    sec (n+1) (phiOmega00+1)≤a := by
  have aA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le EA
  obtain ⟨x,e,XP,EA',T⟩ := nested_tail_realized_below_each_later_fixed_epsilon hR aA EA K TA 0
  obtain ⟨y,z,T⟩ := T
  obtain ⟨v,w,d,_,VC,Q,_,_,_,R2,B,L1,L2,_⟩ := cycle_bar_preserves_full_signed_payload hR AH EA M n
  have xp := XP
  have yp := XP.trans T.1
  have zp := yp.trans T.2.1
  have ye := (T.2.1.trans T.2.2.1).le
  have xy := (add_lt_add_iff_left w).2 T.1
  have yz := (add_lt_add_iff_left w).2 T.2.1
  have ze := (add_lt_add_iff_left w).2 T.2.2.1
  have T' : Tail4 R (w+x) (w+y) (w+z) (w+e) :=
    ⟨xy,yz,ze,(L2 x y XP T.1.le (ye.trans_lt EA')).2 T.2.2.2.1,
      (L2 x z XP (T.1.trans T.2.1).le (T.2.2.1.trans EA')).2 T.2.2.2.2.1,
      (L1 y e yp ye EA').2 T.2.2.2.2.2⟩
  have Q' := Q.extend (show w≤d from (B x XP ((T.1.trans (T.2.1.trans T.2.2.1)).trans EA')).1.le.trans
    (B x XP ((T.1.trans (T.2.1.trans T.2.2.1)).trans EA')).2.1.le) R2
  have Vx := Q.lt.trans (lt_add_of_pos_right w XP)
  have ed := (B e (zp.trans T.2.2.1) EA').2.1
  have vC := VC.2.trans_lt (lhVal_lt_coreBound aA)
  have Div := seeded_fan_source_index_divisible_by_next_section hR vC Vx T' ed Q'
  have H := kappaVal_spec hR aA
  have RV := (laws hR).between H.2.1.1 VC.1 VC.2
  have RL := root_le_of RV
  have EQ : root (R 1) v=kappaVal R a := RL.antisymm (le_of_not_gt fun P=>
    H.1 _ P ((laws hR).between (RnKappaIndex.root_mem (laws hR) v) RL VC.1))
  have V : idxBelow v=a := by
    rw [idxBelow_eq_root hR v,EQ,kappaVal_eq_root_lhVal R aA,←idxBelow_eq_root hR (lhVal a),
      idxBelow_eq_valueIndex ⟨lhVal a,lhVal_mem aA⟩]
    exact valueIndex_lhVal aA
  rw [V] at Div
  exact Ordinal.le_of_dvd (one_lt_of_eps EA).pos.ne' Div

open DotWilkenBridgeNativeSecondTower (G G_normal G_diagonal)
open FiniteArityVeblen (Sec)
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates)

private theorem finite_diagonal_fixes_later_section {k n : Nat} (H : k<n) (s : O) :
    tveb k (sec n s) 0=sec n s := by
  have M : sec n s∈Set.range (Sec 1 RnTernaryVeblen.F (n:O)) := ⟨s,rfl⟩
  have P := (mem_range_finiteVeblen_leading 0 RnTernaryVeblen.F_normal
    RnTernaryVeblen.F_pos (Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt H))).1 M
      (k:O) (by exact_mod_cast H)
  simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,Sec,FiniteArityVeblen.V,
    leadingCoordinates,LogicUnity.Lanes.AstraA6.finiteVeblen] using P

private theorem finite_section_fixes_later_section {k n : Nat} (H : k<n) (s : O) :
    sec k (sec n s)=sec n s := by
  have E : 0<sec n s := (RnTernaryVeblen.sec_pos n).trans_le ((sec_normal n).monotone zero_le)
  have F := finite_diagonal_fixes_later_section H s
  have P := veblenWith_veblenWith_of_lt (sec_normal k) E (0:O)
  change tveb k 0 (tveb k (sec n s) 0)=tveb k (sec n s) 0 at P
  rw [F] at P
  simpa only [tveb,veblenWith_zero] using P

/-- The next ordinary ternary point is the exact supremum of the next
point above τ in each finite section. -/
theorem next_ordinary_is_sup_seeded_sections :
    G 1=(⨆ n : Nat,sec (n+1) (phiOmega00+1)) := by
  let s := phiOmega00+1
  let b := ⨆ n : Nat,sec (n+1) s
  have G0 : G 0=phiOmega00 := by
    simp [G,RnTernaryVeblen.phiOmega00,FiniteArityVeblen.V,
      FiniteArityVeblen.sec_zero_len,veblenWith_zero]
  have TB : phiOmega00<b := ((tau_fixed_by_every_finite_section 1).symm.trans_lt
    ((sec_normal 1).strictMono (lt_add_one phiOmega00))).trans_le
      (Ordinal.le_iSup (fun n : Nat=>sec (n+1) s) 0)
  have fixed (k : Nat) : tveb k b 0=b := by
    let h (x : O) := tveb k x 0
    have N : IsNormal h := isNormal_veblenWith_zero (sec_normal k) (sec_pos k)
    refine le_antisymm ?_ N.strictMono.le_apply
    change h (⨆ n : Nat,sec (n+1) s)≤b
    rw [N.map_iSup Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun m=>?_ 
    let j := max m k + 1
    have Mj : m+1<j+1 := Nat.succ_lt_succ ((le_max_left m k).trans_lt (Nat.lt_succ_self _))
    have Kj : k<j+1 := (le_max_right m k).trans_lt (Nat.lt_succ_of_le (Nat.le_succ _))
    have W := (sec_normal (m+1)).monotone ((sec_normal (j+1)).strictMono.le_apply (x:=s))
    have W' : sec (m+1) s≤sec (j+1) s :=
      W.trans_eq (finite_section_fixes_later_section Mj s)
    exact ((N.monotone W').trans_eq (finite_diagonal_fixes_later_section Kj s)).trans
      (Ordinal.le_iSup (fun n : Nat=>sec (n+1) s) j)
  have BM : b∈Set.range G := by
    unfold G Sec
    rw [mem_range_finiteVeblen_leading 0 RnTernaryVeblen.F_normal
      RnTernaryVeblen.F_pos omega0_ne_zero]
    intro x X
    obtain ⟨k,rfl⟩ := Ordinal.lt_omega0.1 X
    simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,Sec,FiniteArityVeblen.V,
      leadingCoordinates,LogicUnity.Lanes.AstraA6.finiteVeblen] using fixed k
  obtain ⟨j,J⟩ := BM
  have j1 : (1:O)≤j := Order.one_le_iff_pos.2
    (G_normal.strictMono.lt_iff_lt.1 (G0.trans_lt (TB.trans_eq J.symm)))
  refine ((G_normal.monotone j1).trans_eq J).antisymm ?_
  refine Ordinal.iSup_le fun n=>?_
  have P : phiOmega00<G 1 := G0.symm.trans_lt (G_normal.strictMono zero_lt_one)
  have L : s≤G 1 := Order.add_one_le_of_lt P
  have S : sec (n+1) (G 1)=G 1 := by
    have E := G_diagonal (n+1) 1
    have F := veblenWith_veblenWith_of_lt (sec_normal (n+1)) P.pos (0:O)
    rw [E] at F
    simpa only [veblenWith_zero] using F
  exact ((sec_normal (n+1)).monotone L).trans_eq S

/-- The first ordinary successor gap contains no extra native cycle.
The lower certification is by finite enriched tail patterns. -/
theorem no_native_cycle_in_first_ordinary_gap {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (AH : a<nativeChainIndex 1)
    (EA : IsEps a) (TA : phiOmega00<a) (M : muVal R a=a^ω) : G 1≤a := by
  rw [next_ordinary_is_sup_seeded_sections]
  exact Ordinal.iSup_le fun n=>later_cycle_bounds_next_finite_sections hR AH EA TA M n

#print axioms cofinal_seeded_language_bounds_idx
#print axioms seeded_fan_source_index_divisible_by_next_section
#print axioms later_cycle_bounds_next_finite_sections
#print axioms next_ordinary_is_sup_seeded_sections
#print axioms no_native_cycle_in_first_ordinary_gap
end
end LogicUnity.CrossRepo.DotWilkenBridgeTailSeededSection
