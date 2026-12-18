import LogicUnity.CrossRepo.DotSecondEpsilonPair

namespace LogicUnity.CrossRepo.DotRelativeGridDerivative
open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel2_le_rel1 rel2_spec)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeRowTwoSkeleton RelativeRowTwoLaws
open DotRelativeTripleWall DotRelativeSecondEpsilonTriple DotSecondEpsilonLong
open DotSecondEpsilonGrid DotSecondEpsilonRail DotSecondEpsilonPair

/-- n actual proper row-two edges starting at a, with no ambient bound. -/
def ChainFrom (ρ : O) : ℕ → O → Prop
  | 0,_ => True
  | n+1,a => ∃ b, a<b ∧ rel2 ρ a b ∧ ChainFrom ρ n b

/-- A covering that preserves the initial finite diagram retains the
shortened chain, while its last omitted point remains a real endpoint
of the original row-two edge. -/
theorem remove_last_grid_vertex {ρ e : O} (p : 0<ρ) (E : 0<e)
    (T : RelSmallIntervals ρ e) :
    ∀ n a, e∣a → ChainFrom ρ (n+1) a →
      ∃ t, a<t ∧ rel2 ρ a t ∧ ∃ Y : Finset O, a∈Y ∧
        (∀ y∈Y, a≤y ∧ y<t ∧ e∣y) ∧
        ∀ f : O → O, StrictMonoOn f (↑Y:Set O) →
          (∀ x∈Y, ∀ y∈Y, rel2 ρ x y → rel2 ρ (f x) (f y)) →
          ChainFrom ρ n (f a) := by
  intro n
  induction n with
  | zero =>
    intro a ad C
    have ⟨b,ab,r,_⟩ := C
    refine ⟨b,ab,r,{a},by simp,?_,fun _ _ _=>trivial⟩
    intro y ym
    rw [Finset.mem_singleton.1 ym]
    exact ⟨le_rfl,ab,ad⟩
  | succ n ih =>
    intro a ad C
    obtain ⟨b,ab,r,F⟩ := C
    have bd := dvd2_of_noAcross E T ad r
    obtain ⟨t,bt,s,Y,bm,YB,YR⟩ := ih b bd F
    refine ⟨t,ab.trans bt,relative_second_trans p r s,insert a Y,by simp,?_,?_⟩
    · intro y ym
      rcases Finset.mem_insert.1 ym with rfl|ym
      · exact ⟨le_rfl,ab.trans bt,ad⟩
      · exact ⟨ab.le.trans (YB y ym).1,(YB y ym).2⟩
    · intro f G H
      have liftY : (↑Y:Set O)⊆(↑(insert a Y):Set O) :=
        fun _ z=>Finset.mem_insert_of_mem z
      exact ⟨f b,G (by simp) (liftY bm) ab,
        H a (by simp) b (liftY bm) r,
        YR f (G.mono liftY) (fun x xm y ym=>H x (liftY xm) y (liftY ym))⟩

/-- A source of n+1 edges is approached, along row one and on its own
grid, by sources of n edges. This is the actual backward covering side
condition; taking only limits of ordinal coordinates would not prove it. -/
theorem cofinal_shorter_grid_chain {ρ e a : O} (p : 0<ρ) (E : 0<e)
    (D : ρ∣e) (M : Min1 (rel1 ρ) e) (T : RelSmallIntervals ρ e)
    (ad : e∣a) {n : ℕ} (C : ChainFrom ρ (n+1) a) (u : O) (ua : u<a) :
    ∃ w, u<w ∧ w<a ∧ e∣w ∧ rel1 ρ w a ∧ ChainFrom ρ n w := by
  obtain ⟨t,aLt,rt,Y,am,YB,YR⟩ := remove_last_grid_vertex p E T n a ad C
  let X : Finset O := {u,fOp ρ 0 u}
  have xB : ∀ x∈X,x<a := by
    intro x xm
    rcases (show x=u ∨ x=fOp ρ 0 u by simpa [X] using xm) with rfl|rfl
    · exact ua
    · exact (fOp_zero_le ρ u).trans_lt ua
  have yC : IsRhoClosed ρ (↑Y:Set O) := by
    apply (lemma_2_2_3_f0 p).2
    intro y ym
    have eq := (fOp_zero_eq_self_iff_dvd p).2 (D.trans (YB y ym).2.2)
    rwa [eq]
  have cl : IsRhoClosed ρ (↑(X∪Y):Set O) := by
    rw [Finset.coe_union]
    exact lemma_2_2_4_union (floor_pair_closed p u) yC
  obtain ⟨f,F,sep,bnd,side⟩ := (rel2_spec.1 rt).2.2 X Y xB
    (fun y ym=>⟨(YB y ym).1,(YB y ym).2.1⟩) cl
  have R := side a am (rel2_le_rel1 rt)
  have Ysub : (↑Y:Set O)⊆(↑(X∪Y):Set O) := fun _ z=>Finset.mem_union_right _ z
  exact ⟨f a,sep u (by simp [X]) a am,bnd a am,dvd1_of_shift p E M T ad R,R,
    YR f (F.1.2.1.1.mono Ysub) (fun x xm y ym=>(F.1.2.2 x (Ysub xm) y (Ysub ym)).2)⟩

theorem mul_omega_dvd_of_cofinal {k a : O} (k0 : 0<k) (a0 : 0<a)
    (C : ∀ u<a, ∃ w,u<w ∧ w<a ∧ k∣w) : (k*ω)∣a := by
  let q := a/k
  have E : k*q=a := by
    apply le_antisymm (Ordinal.mul_div_le a k)
    by_contra! lt
    obtain ⟨w,kw,wa,wd⟩ := C (k*q) lt
    have bound := RelativeRowTwoReach.next_multiple_le wd kw
    have rem := Ordinal.mod_lt a k0.ne'
    have A : a<k*q+k := by
      change a<k*(a/k)+k
      conv_lhs => rw [←Ordinal.div_add_mod a k]
      exact (add_lt_add_iff_left _).2 rem
    exact A.not_ge (bound.trans wa.le)
  have P : Order.IsSuccPrelimit q := by
    intro j jq
    have v := (((Ordinal.isNormal_mul_right k0).strictMono.lt_iff_lt).2 jq.lt).trans_eq E
    obtain ⟨w,vw,wa,wd⟩ := C (k*j) v
    have z := (RelativeRowTwoReach.next_multiple_le wd vw).trans_lt wa
    rw [←mul_add_one,←E] at z
    exact jq.2 (lt_add_one j) (((Ordinal.isNormal_mul_right k0).strictMono.lt_iff_lt).1 z)
  obtain ⟨t,Q⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.1 P
  exact ⟨t,by rw [mul_assoc,←Q,E]⟩

/-- A uniform all-length obstruction. If a source on a grid has n
proper row-two edges ahead, it is on the omega-to-the-n subgrid. -/
theorem chain_source_dvd_grid_pow {ρ e : O} (p : 0<ρ) (E : 0<e)
    (D : ρ∣e) (M : Min1 (rel1 ρ) e) (T : RelSmallIntervals ρ e) :
    ∀ n a, e∣a → ChainFrom ρ n a → (e*(ω:O)^(n:O))∣a := by
  intro n
  induction n with
  | zero => intro a ad _; simpa using ad
  | succ n ih =>
    intro a ad C
    have ⟨b,ab,r,_⟩ := C
    have a0 := strict_rel1_pos p ab (rel2_le_rel1 r)
    rw [Nat.cast_succ,Ordinal.opow_add_one,←mul_assoc]
    apply mul_omega_dvd_of_cofinal (mul_pos E (Ordinal.opow_pos _ omega0_pos)) a0
    intro u ua
    obtain ⟨w,uw,wa,wd,_,C'⟩ := cofinal_shorter_grid_chain p E D M T ad C u ua
    exact ⟨w,uw,wa,ih w wd C'⟩

/-- In particular the next relative chain cannot start on the ordinary
limit rail e·ω, or even anywhere below e·ω². -/
theorem triple_secondEps_source_omega_sq {ρ d e a b c : O} (hρ : AddIndec ρ)
    (H : NextEps ρ d) (J : NextEps d e) (F : Triple ρ a b c) :
    (e*(ω:O)^2)∣a ∧ e*(ω:O)^2≤a := by
  have D := (triple_secondEps_limit_grid hρ H J F).1
  have B := chain_source_dvd_grid_pow hρ.pos (hρ.pos.trans (H.1.trans J.1))
    (secondEps_divisible hρ H J) (secondEps_long hρ H J).1 (secondEps_smallIntervals hρ H J)
    2 a D (show ChainFrom ρ 2 a from ⟨b,F.1,F.2.2.1,c,F.2.1,F.2.2.2,trivial⟩)
  have ha := (hρ.pos.trans (H.1.trans J.1)).trans_le (secondEps_le_triple_source hρ H J F)
  have D' : (e*(ω:O)^2)∣a := by exact_mod_cast B
  exact ⟨D',Ordinal.le_of_dvd ha.ne' D'⟩

theorem secondEps_omega_pair_exact {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d) (J : NextEps d e) :
    IsGreatest {t : O | rel2 ρ (e*ω) t} (e*(ω+1)) := by
  let S := e*ω
  let t := e*(ω+1)
  have E := hρ.pos.trans (H.1.trans J.1)
  have T := secondEps_smallIntervals hρ H J
  have M := (secondEps_long hρ H J).1
  have F := secondEps_omega_pair hρ H J
  refine ⟨F.2,?_⟩
  intro b R
  by_contra! tb
  let Y : Finset O := {S,t}
  have Sd : e∣S := ⟨_,rfl⟩
  have td : e∣t := ⟨_,rfl⟩
  have D := secondEps_divisible hρ H J
  have cl : IsRhoClosed ρ (↑((∅:Finset O)∪Y):Set O) := by
    simpa [Y,Set.pair_comm] using lemma_2_2_4_union (single_closed hρ.pos (D.trans Sd)) (single_closed hρ.pos (D.trans td))
  have yB : ∀ y∈Y,S≤y ∧ y<b := by
    intro y ym
    rcases (show y=S ∨ y=t by simpa [Y] using ym) with rfl|rfl
    · exact ⟨le_rfl,F.1.trans tb⟩
    · exact ⟨F.1.le,tb⟩
  obtain ⟨f,G,_,bnd,side⟩ := (rel2_spec.1 R).2.2 ∅ Y (by simp) yB cl
  have sm : S∈Y := by simp [Y]
  have tm : t∈Y := by simp [Y]
  have L := side S sm (rel2_le_rel1 R)
  have fd := dvd1_of_shift hρ.pos E M T Sd L
  have gp := (G.1.2.1.1 (Finset.mem_union_right _ sm) (Finset.mem_union_right _ tm) F.1)
  have gr := (G.1.2.2 S (Finset.mem_union_right _ sm) t (Finset.mem_union_right _ tm)).2 F.2
  exact no_strict_second_to_omega_grid hρ.pos E M T
    (dvd2_of_noAcross E T fd gr) (bnd t tm).le gp gr

#print axioms cofinal_shorter_grid_chain
#print axioms chain_source_dvd_grid_pow
#print axioms triple_secondEps_source_omega_sq
#print axioms secondEps_omega_pair_exact
end LogicUnity.CrossRepo.DotRelativeGridDerivative
