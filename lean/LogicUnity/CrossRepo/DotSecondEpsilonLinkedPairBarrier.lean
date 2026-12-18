import LogicUnity.CrossRepo.DotRelativeTripleExceptional
import LogicUnity.CrossRepo.DotRelativePartialReach

namespace LogicUnity.CrossRepo.DotSecondEpsilonLinkedPairBarrier
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel1_refl rel1_spec rel1_laws rel2_le_rel1 proper_rel1_dvd)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift RelativeRowTwoMSL
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeRowTwoSkeleton RelativeRowTwoSmallIntervals
open DotRelativeTripleWall DotRelativeSecondEpsilon DotRelativeSecondEpsilonTriple DotSecondEpsilonLong
open DotSecondEpsilonGrid DotSecondEpsilonRail DotSecondEpsilonPair DotRelativeGridDerivative
open DotRelativePartialReach HeightStopsTerminalCaps NativeMuFirstLevel

structure LinkedPairs (ρ a b c t : O) : Prop where
  ab : a<b
  bc : b<c
  ct : c<t
  first : rel2 ρ a b
  second : rel2 ρ c t
  link : rel1 ρ a t

theorem firstEps_small_intervals_real {ρ d : O} (hρ : AddIndec ρ) (H : NextEps ρ d) :
    RelSmallIntervals ρ d := by
  let e := nextEps d
  have J := nextEps_spec d
  have p := hρ.pos
  have d0 := p.trans H.1
  have ⟨K,fix⟩ := relKappa_nextEps hρ H
  have R := (first_relative_component_wall hρ H).1
  have two : d+d≤d*(ω+1) := by
    rw [←Ordinal.mul_two]
    apply mul_le_mul_right _ _
    exact (Ordinal.lt_omega0.2 ⟨2,by simp⟩).le.trans le_self_add
  have dbl := relative_first_between le_self_add two R
  have D := proper_rel1_dvd p (lt_add_of_pos_right _ d0) dbl
  apply smallIntervals_of_witnesses p D d0 (fix ▸ relKappa_min1 K) dbl
  intro u ud
  have j := (eps_isSuccLimit H.2.1).add_one_lt ud
  obtain ⟨B,z,W,_,_⟩ := secondEps_data_below hρ H J (j.trans J.1)
  have gt := (lt_add_one u).trans_le ((le_relKappa B).trans (relKappa_le_relLh p z))
  exact ⟨_,gt,(relLh_lt_relKappa_of_lt p K j).trans_eq fix,W⟩

/-- Two linked strict pairs force genuinely more than the first
exceptional component. A least example in a short component would
shift down; in the first long component the pair is unique. -/
theorem no_linked_pairs_below_second {ρ d e a b c t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (F : LinkedPairs ρ a b c t) : e≤t := by
  by_contra! te
  have p := hρ.pos
  let S := {z : O | ∃ x y w,LinkedPairs ρ x y w z}
  have tm : t∈S := ⟨a,b,c,F⟩
  let z := sInf S
  have zm : z∈S := csInf_mem ⟨t,tm⟩
  have ze : z<e := (csInf_le' (s:=S) tm).trans_lt te
  obtain ⟨x,y,w,G⟩ := zm
  let m := relRoot ρ z
  have M := relRoot_minimal (ρ:=ρ) (b:=z) p
  have R := relRoot_reaches ρ z
  have mx : m≤x := relRoot_le G.link
  have mX : m<x := mx.lt_of_ne (fun eq=>G.ab.ne (rel2_eq_of_min1 p (eq ▸ M) G.first))
  have my := mX.le.trans G.ab.le
  have mw := my.trans G.bc.le
  have mz := mw.trans G.ct.le
  have D := proper_rel1_dvd p (mX.trans (G.ab.trans (G.bc.trans G.ct))) R
  have E (s : O) (ms : m≤s) : m+(s-m)=s := Ordinal.add_sub_cancel_of_le ms
  have shift (s u : O) (ms : m<s) (su : s≤u) :
      (rel1 ρ s u ↔ rel1 ρ (s-m) (u-m)) ∧ (rel2 ρ s u ↔ rel2 ρ (s-m) (u-m)) := by
    have p0 : 0<s-m := (add_lt_add_iff_left m).1 (by rwa [add_zero,E s ms.le])
    have V := min1_shift p D M (u-m) (s-m) p0
    rwa [E _ ms.le,E _ (ms.le.trans su)] at V
  have X : x-m<y-m := (add_lt_add_iff_left m).1 (by rw [E _ mX.le,E _ my]; exact G.ab)
  have Y : y-m<w-m := (add_lt_add_iff_left m).1 (by rw [E _ my,E _ mw]; exact G.bc)
  have W : w-m<z-m := (add_lt_add_iff_left m).1 (by rw [E _ mw,E _ mz]; exact G.ct)
  have zS : z-m∈S := ⟨x-m,y-m,w-m,X,Y,W,(shift _ _ mX G.ab.le).2.1 G.first,
    (shift _ _ (mX.trans (G.ab.trans G.bc)) G.ct.le).2.1 G.second,
    (shift _ _ mX (G.ab.trans (G.bc.trans G.ct)).le).1.1 G.link⟩
  have Z : z-m=z := (Ordinal.sub_le_self _ _).antisymm (csInf_le' zS)
  have abs : m+z=z := (congrArg (m+·) Z.symm).trans (E _ mz)
  have long : rel1 ρ m (m+m) := relative_first_between le_self_add
    (((add_le_add_iff_left m).2 mz).trans_eq abs) R
  obtain ⟨i,im,I⟩ := exists_isKappaIndex_of_min1 M
  have ki := relKappa_eq_of_isKappaIndex I
  have ie := (im.trans mz).trans_lt ze
  by_cases id : i=d
  · have md : m=d := ki.symm.trans (id.symm ▸ (relKappa_nextEps hρ H).2)
    have Rm : rel1 ρ m z := R
    have lim := (first_relative_component_wall hρ H).2 (md ▸ Rm)
    have first := (DotRelativeFirstPairResolved.firstPair_nextEps hρ H).2 _ _ ⟨G.ab,G.first⟩
    have second := (DotRelativeFirstPairResolved.firstPair_nextEps hρ H).2 _ _ ⟨G.ct,G.second⟩
    have zT : z=d*(ω+1) := lim.antisymm second.2
    have wD := dvd1_of_shift p (p.trans H.1) (md ▸ M) (firstEps_small_intervals_real hρ H)
      (zT.symm ▸ dvd_mul_right _ _) (rel2_le_rel1 G.second)
    rw [zT,mul_add_one] at G
    have up : w≤d*ω := le_mul_of_dvd_lt_add wD G.ct
    exact (first.1.trans_lt (G.ab.trans G.bc)).not_ge up
  · have F := secondEps_data_below hρ H J ie
    have mm : rel1 ρ (relKappa ρ i) (relKappa ρ i+relKappa ρ i) := by rw [ki]; exact long
    have B := (relLh_spec p F.2.1).2 mm
    rcases short_below_secondEps_except hρ H J ie id with eq|lt
    · rw [eq,ki] at B
      exact (lt_add_of_pos_right _ (relRoot_pos p (zero_le.trans_lt (G.ab.trans (G.bc.trans G.ct))))).not_ge B
    · exact lt.not_ge B

theorem no_cross_after_secondEps_first_pair {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) : NoAcross ρ (e*(ω+1)) := by
  let S := e*ω
  let T := e*(ω+1)
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have M := (secondEps_long hρ H J).1
  have Small := secondEps_smallIntervals hρ H J
  intro x xT y Ty R
  have D := dvd1_of_shift p e0 M Small (show e∣T from dvd_mul_right _ _)
    (relative_first_between xT Ty.le (rel2_le_rel1 R))
  have lim := strict_grid_source_limit p e0 M Small D (xT.trans_lt Ty) R
  have divEq : T/e=ω+1 := Ordinal.mul_div_cancel _ e0.ne'
  rcases lt_trichotomy x S with small|eq|gt
  · have q := (Ordinal.lt_mul_iff_div_lt e0.ne').1 small
    obtain ⟨n,en⟩ := Ordinal.lt_omega0.1 q
    rw [en] at lim
    cases n with
    | zero => exact lim.ne_bot rfl
    | succ n => exact (lt_irrefl _ (by simpa only [Nat.cast_succ] using lim.add_one_lt (by rw [Nat.cast_succ]; exact lt_add_one (n:O))))
  · have Ry : rel2 ρ (e*ω) y := by rwa [←show S=e*ω from rfl,←eq]
    exact Ty.not_ge ((secondEps_omega_pair_exact hρ H J).2 Ry)
  · have D' := le_mul_of_dvd_lt_add D
        (show x<e*ω+e from by
          by_contra! N
          have X : x=T := xT.antisymm ((mul_add_one _ _).trans_le N)
          rw [X,divEq] at lim
          exact (lt_irrefl _ (lim.add_one_lt (lt_add_one ω))).elim)
    exact gt.not_ge D'

/-- A hard quantitative bound, not an assumed calibration of μ.
Going beyond the second linked pair would reflect it below e, where
such a diagram cannot occur. -/
theorem secondEps_row_one_bound {ρ d e : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) :
    ∀ y,rel1 ρ e y → y≤e*(ω+1)+e*(ω+1) := by
  let S := e*ω
  let T := e*(ω+1)
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have D := secondEps_divisible hρ H J
  have Sd : e∣S := dvd_mul_right _ _
  have Td : e∣T := dvd_mul_right _ _
  have Small := secondEps_smallIntervals hρ H J
  have P := secondEps_omega_pair hρ H J
  have NS := no_cross_after_secondEps_first_pair hρ H J
  have c0 : 0<S := mul_pos e0 omega0_pos
  have P' := (na_shift p (D.trans Td) NS T S c0).2.2 P.2
  intro y reach
  by_contra! yy
  have eS : e≤S := by
    change e≤e*ω
    nth_rw 1 [←mul_one e]
    exact mul_le_mul_right one_lt_omega0.le _
  have STT : S≤T+T := P.1.le.trans le_self_add
  have left := reach_up_to_any_endpoint p D reach (eS.trans_lt (STT.trans_lt yy)) Small eS
    (STT.trans yy.le) Sd (omega_grid_min2 hρ H J)
  have linked := relative_first_between STT yy.le left
  let Y : Finset O := {S,T,T+S,T+T}
  have YB (z : O) (zm : z∈Y) : e≤z ∧ z<y := by
    rcases (show z=S∨z=T∨z=T+S∨z=T+T by simpa [Y] using zm) with rfl|rfl|rfl|rfl
    · exact ⟨eS,STT.trans_lt yy⟩
    · exact ⟨eS.trans P.1.le,le_self_add.trans_lt yy⟩
    · exact ⟨eS.trans (P.1.le.trans le_self_add),((add_lt_add_iff_left T).2 P.1).trans yy⟩
    · exact ⟨eS.trans STT,yy⟩
  have YC : IsRhoClosed ρ (↑((∅:Finset O)∪Y):Set O) := by
    rw [Finset.empty_union]
    apply (lemma_2_2_3_f0 p).2
    intro z zm
    have zd : e∣z := by
      rcases (show z=S∨z=T∨z=T+S∨z=T+T by simpa [Y] using zm) with rfl|rfl|rfl|rfl
      · exact Sd
      · exact Td
      · exact dvd_add Td Sd
      · exact dvd_add Td Td
    rwa [(fOp_zero_eq_self_iff_dvd p).2 (D.trans zd)]
  obtain ⟨f,F,_,bnd,_⟩ := (rel1_spec.1 reach).2 ∅ Y (by simp) YB YC
  have sY : S∈(∅:Finset O)∪Y := by simp [Y]
  have tY : T∈(∅:Finset O)∪Y := by simp [Y]
  have cY : T+S∈(∅:Finset O)∪Y := by simp [Y]
  have dY : T+T∈(∅:Finset O)∪Y := by simp [Y]
  have Z : LinkedPairs ρ (f S) (f T) (f (T+S)) (f (T+T)) :=
    ⟨F.1.2.1.1 sY tY P.1,F.1.2.1.1 tY cY (lt_add_of_pos_right _ c0),
      F.1.2.1.1 cY dY ((add_lt_add_iff_left T).2 P.1),
      (F.1.2.2 _ sY _ tY).2 P.2,(F.1.2.2 _ cY _ dY).2 P',
      (F.1.2.2 _ sY _ dY).1 linked⟩
  exact (bnd _ (by simp [Y])).not_ge (no_linked_pairs_below_second hρ H J Z)

theorem secondEps_never_hosts_triple {ρ d e t : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (T : RelativeChainTop ρ 1 t) : ¬rel1 ρ e t := by
  intro r
  obtain ⟨a,b,F⟩ := (chainTop_one_iff hρ.pos).1 T
  have lb := (triple_secondEps_source_omega_sq hρ H J F).2.trans (F.1.trans F.2.1).le
  have ub := secondEps_row_one_bound hρ H J _ r
  have e0 := hρ.pos.trans (H.1.trans J.1)
  have small : e*(ω+1)+e*(ω+1)<e*(ω:O)^2 := by
    rw [←mul_add,pow_two]
    apply (Ordinal.isNormal_mul_right e0).strictMono
    have o : (1:O)+ω=ω := (show IsPrincipal (·+·) (ω:O) from by
      simpa using Ordinal.isPrincipal_add_omega0_opow (1:O)).add_eq_right one_lt_omega0
    rw [←add_assoc,add_assoc ω 1 ω,o]
    have x : ω+ω+1<ω*(3:O) := by
      have u : ω*(2:O)=ω+ω := Ordinal.mul_two _
      rw [←u,show (3:O)=2+1 from by norm_num,mul_add_one]
      exact (add_lt_add_iff_left _).2 one_lt_omega0
    exact x.trans ((Ordinal.isNormal_mul_right omega0_pos).strictMono (Ordinal.lt_omega0.2 ⟨3,by simp⟩))
  exact small.not_ge (lb.trans ub)

#print axioms no_linked_pairs_below_second
#print axioms no_cross_after_secondEps_first_pair
#print axioms secondEps_row_one_bound
#print axioms secondEps_never_hosts_triple
end LogicUnity.CrossRepo.DotSecondEpsilonLinkedPairBarrier
