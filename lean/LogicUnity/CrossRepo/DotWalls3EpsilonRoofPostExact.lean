import LogicUnity.CrossRepo.DotWalls3EpsilonRoofNoPostGlued
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open DotWallsPositiveCode Walls3GlobalBoundBarrier
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open scoped Ordinal
variable {R:Rows} {n q m l:ℕ} {D:PosDemand n q} {A L d:O}
theorem PostNested.of_geometry (F:PostGeometry R n L H A l)
    (count:m≤l) (nest:Nested R n q D A (A+L*ω)):
    PostNested R n q D m A (A+postWidth L m):=by
  induction m with
  | zero=>
    exact ⟨A+L*ω,nest,by simp [postWidth,←add_assoc],by simpa [postWidth,←add_assoc] using F.peak.M_succ⟩
  | succ m ih=>
    refine ⟨A+postWidth L m,ih (by omega),?_,F.targets _ (by omega) count⟩
    rw [postWidth_succ,←add_assoc];exact lt_add_of_pos_right _ F.peak.base.pos

local notation "S" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB S C
local notation "w" => lhB S C
local notation "k" => kappaB S C

/-- Exact signed-positive WALLS3 roof. The induction is
uniform over every finite Veblen level and every transfinite
derivative depth below the index. -/
theorem post_stage_depth_exact (hn:2≤n) (r:ℕ) (d:O) {i:O} (di:d < i) (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (H:MarkDepth (PostMarker r) d i)
    (N:¬MarkDepth (PostMarker r) (d+1) i):
    w i=postPeriodCap (k i) (r+1)+w d ∧ w i∈canonicalRange n := by
  have hR:presents (·≤n) false S:=presents_canon _ _
  have one:1≤n:=by omega
  induction r using Nat.strong_induction_on generalizing d i with
  | h r level =>
    induction d using WellFoundedLT.induction generalizing i with
    | ind d ih =>
      have fix:=markDepth_mark H
      obtain ⟨b,bi,gap⟩:=markDepth_gap H N
      let c:=max b d
      have ci:c < i:=max_lt bi di
      have dc:d≤c:=le_max_right _ _
      have gap':∀ j,c < j→j < i→¬MarkDepth (PostMarker r) d j:=fun j cj ji=>gap j ((le_max_left _ _).trans_lt cj) ji
      have B:=post_period_supply hn r i hi earlier fix
      have F:=B.next_full
      have bound:=post_stage_depth_lower hn r di hi earlier H
      have dL:w d < k i:=lhB_lt_kappaB_of_lt hR one di hi
      have pos:w c∈PosMinSet S n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier c ci
      have posd:w d∈PosMinSet S n:=by rw [posMinSet_eq_canonicalRange one hR];exact earlier d di
      obtain ⟨q,D,hD⟩:=pos
      obtain ⟨p,E,hE,u,us,u0,ul⟩:=anchored_demand posd
      obtain ⟨t,ts,tl⟩:=hD.1
      let L:=k i
      let Q:=postPeriodCap L r*ω
      let Cap:=postPeriodCap L (r+1)
      have tL:∀ a,t a < L:=fun a=>((ts.1.monotone (Fin.le_last _)).trans_eq tl).trans_lt (lhB_lt_kappaB_of_lt hR one ci hi)
      have nested:Nested S n q D Q (Q+L*ω):=by
        refine ⟨F.geometry.peak.M_rowTwo,fun a=>Q+(1+t a),⟨?_,?_⟩,?_,?_⟩
        · intro a b ab;exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (ts.1 ab))
        · intro a b j demand
          have rel:=ts.2 a b j demand
          have le:=rowsN_le hR (by omega) rel
          have sh:=(F.geometry.peak.frames 1).shift 0 (by omega) (1+t a) (1+t b) ((add_le_add_iff_left _).2 le)
            (B.period.base.one_add_lt (tL b)).le (Or.inr (zero_lt_one.trans_le le_self_add)) (j.val+1) (by omega) (by omega)
          exact (by simpa only [Nat.cast_zero,mul_zero,add_zero] using sh :
            S (j.val+1) (Q+(1+t a)) (Q+(1+t b))↔S (j.val+1) (1+t a) (1+t b)).2
            ((hardWall_shiftN hR hn B.period.base.wall_one le (by omega) (by omega)).2 rel)
        · exact lt_add_of_pos_right _ (zero_lt_one.trans_le le_self_add)
        · have cap:Q+L<Q+L*ω:=by simpa [Q,L] using F.geometry.peak.cap_lt 1
          exact ((add_lt_add_iff_left Q).2 (B.period.base.one_add_lt (tL _))).trans cap
      have many:PostNested S n q D (r+1) Q Cap:=PostNested.of_geometry F.geometry le_rfl nested
      have top:PostGlued S n q p D E (r+1) Q Cap (Cap+w d):=by
        refine ⟨many,⟨fun a=>Cap+u a,⟨?_,?_⟩,by simp [u0],congrArg (fun a=>Cap+a) ul⟩,
          post_depth_tail_reach hn (fun _ h=>postMarker_epsilon h) (post_period_supply hn r) d di hi earlier H⟩
        · intro a b ab;exact (add_lt_add_iff_left _).2 (us.1 ab)
        · intro a b j demand
          have rel:=us.2 a b j demand
          exact (B.global_shift (rowsN_le hR (by omega) rel) (by omega) (by omega)).2 rel
      obtain ⟨v,vp,⟨x,z,T⟩,low⟩:=post_glued_value hn ⟨_,_,_,top⟩
      have vw:v≤w i:=(low _ _ _ top).trans bound
      have eq:v=w i:=by
        rcases vw.lt_or_eq with vv|vv
        · have wall:=signedMinSet_subset_hardWall hR one (posMinSet_subset_signedMinSet S n vp)
          obtain ⟨j,hj,ej⟩:=exists_index_of_mem_wallsBelow (rows:=S) (B:=C) ⟨vv.trans (lhB_lt_B hi),wall⟩
          have ji:j < i:=by
            by_contra! h
            rcases h.lt_or_eq with l|rfl
            · exact (lhB_strictMono l hj).not_gt (ej.symm ▸ vv)
            · exact vv.ne ej.symm
          have exLevel:∀ l < r,∀ m j:O,j < I→m < j→(∀ t < j,w t∈canonicalRange n)→
              MarkDepth (PostMarker l) m j→¬MarkDepth (PostMarker l) (m+1) j→w j=postPeriodCap (k j) (l+1)+w m:=
            fun l lr m j jj mj pe HD ND=>(level l lr m mj jj pe HD ND).1
          have exLower:∀ m < d,∀ j < I,m < j→(∀ t < j,w t∈canonicalRange n)→
              MarkDepth (PostMarker r) m j→¬MarkDepth (PostMarker r) (m+1) j→w j=postPeriodCap (k j) (r+1)+w m:=
            fun m md j jj mj pe HD ND=>(ih m md mj jj pe HD ND).1
          exact False.elim (no_post_glued hn r dc ci hi exLevel exLower earlier gap' hD hE v x z ⟨j,ji,ej.ge⟩ T)
        · exact vv
      exact ⟨le_antisymm (eq ▸ low _ _ _ top) bound,eq ▸ (by rw [←posMinSet_eq_canonicalRange one hR];exact vp)⟩

#print axioms post_stage_depth_exact
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
