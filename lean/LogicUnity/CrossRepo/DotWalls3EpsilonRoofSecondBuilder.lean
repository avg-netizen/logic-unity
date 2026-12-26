import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondPeriods
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralCoreHierarchy RnGeneralKappaRecursion RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L H:O}
namespace SecondPeriods
theorem mul_lt (B:SecondPeriods R n L H) (m:ℕ):L*(m:O)< secondRoot L:=by
  induction m with
  | zero=>simpa using B.pos
  | succ m ih=>rw [mul_succ_right];exact B.add_lt ih B.LQ

theorem builder (B:SecondPeriods R n L H) (r:ℕ):MultiBuilder R n L H (secondRoot L) r:=by
  refine ⟨B.base,(B.all 0).period.one,(B.all 0).period.greatest,B.LQ.le,B.QH,B.profile,B.incoming,?_⟩
  intro m mr b bQ
  obtain ⟨j,hj⟩:=B.cofinal bQ
  let k:=max j m
  let P:=postPeriodCap L k
  have K:=B.all k
  have bP:b < P:=hj.trans_le (B.strictMono.monotone (le_max_left _ _))
  obtain ⟨A,cap,F⟩:=K.ordinary m
  have G:=F.shift_strict_period K.period 1
  let Z:=P+A
  have zEq:P*(1:ℕ)+A=Z:=by simp [Z]
  have zQ:Z < secondRoot L:=B.add_lt (B.period_lt k) ((le_self_add.trans cap).trans_lt (B.period_lt k))
  have fit:∀ a < L*(m:O)+secondRoot L,Z+a < secondRoot L:=by
    intro a ha
    apply B.add_lt zQ
    rcases lt_or_ge a (L*(m:O)) with low|high
    · exact low.trans (B.mul_lt m)
    · obtain ⟨c,rfl⟩:=exists_add_of_le high
      exact B.add_lt (B.mul_lt m) ((add_lt_add_iff_left _).1 ha)
  have G':FullAnchor R n L H Z m:=by simpa only [Nat.cast_one,mul_one] using G
  exact ⟨Z,bP.trans_le le_self_add,G'.profile,G'.open_frame B.base.hR B.base.hn (fun a ha=>(fit a ha).le.trans B.QH),fit⟩

theorem infinite_fork (B:SecondPeriods R n L H):InfiniteFork R n L H (secondRoot L):=⟨B.builder⟩

theorem post_geometry (B:SecondPeriods R n L H) (m:ℕ):PostGeometry R n L H (secondRoot L) m:=by
  induction m with
  | zero=>exact PostGeometry.init B.infinite_fork B.reach
  | succ m ih=>
    have builder:SectionBuilder R n L H (secondRoot L) (postWidth L m):=by
      refine ⟨B.base,(B.all 0).period.one,(B.all 0).period.greatest,B.LQ.le,B.QH,ih.stems m le_rfl,?_⟩
      intro b bQ
      obtain ⟨j,hj⟩:=B.cofinal bQ
      let k:=max j m
      let P:=postPeriodCap L k
      have K:=B.all k
      have bP:b<P:=hj.trans_le (B.strictMono.monotone (le_max_left _ _))
      obtain ⟨A,cap,F⟩:=K.anchors m (le_max_right _ _)
      have G:=F.full.shift_period K.period 1
      let Z:=P+A
      have zQ:Z<secondRoot L:=B.add_lt (B.period_lt k) ((le_self_add.trans cap).trans_lt (B.period_lt k))
      have fit:∀ a<postWidth L m+secondRoot L,Z+a<secondRoot L:=by
        intro a ha
        apply B.add_lt zQ
        have wQ:postWidth L m<secondRoot L:=(le_add_self.trans cap).trans_lt (B.period_lt k)
        rcases lt_or_ge a (postWidth L m) with low|high
        · exact low.trans wQ
        · obtain ⟨c,rfl⟩:=exists_add_of_le high
          exact B.add_lt wQ ((add_lt_add_iff_left _).1 ha)
      have G':FullSection R n Z (postWidth L m) H:=by simpa only [Nat.cast_one,mul_one] using G
      have eq:SectionEq R n (secondRoot L) A (postWidth L m):=ih.eq_on F.geometry m le_rfl le_rfl
      have shift:SectionEq R n A Z (postWidth L m):=by
        simpa only [Nat.cast_one,mul_one] using (SectionEq.period K.period 1 (A:=A) (W:=postWidth L m)).symm
      exact ⟨Z,bP.trans_le le_self_add,G',eq.trans shift,fit⟩
    exact ih.extend builder

#print axioms builder
#print axioms post_geometry
end SecondPeriods

variable {n:ℕ}
local notation "S" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB S C
local notation "w" => lhB S C
local notation "k" => kappaB S C

theorem second_periods_of_common_fixed (hn:2≤n) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (fix:SecondCommonMarker i):
    SecondPeriods S n (k i) (w i):=
  ⟨fun r=>post_period_supply hn r i hi earlier (fix r)⟩

#print axioms second_periods_of_common_fixed
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
