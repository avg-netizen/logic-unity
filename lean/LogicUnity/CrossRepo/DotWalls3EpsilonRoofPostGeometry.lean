import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPeakSection
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n m l:ℕ} {L H A A':O}
noncomputable def postWidth (L:O) (m:ℕ):O:=L*ω+1+L*(m:O)
theorem postWidth_succ (L:O) (m:ℕ):postWidth L (m+1)=postWidth L m+L:=by
  unfold postWidth;rw [mul_succ_right,←add_assoc]
theorem postWidth_mono (L:O):Monotone (postWidth L):=fun a b ab=>
  (add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast ab) L)

structure PostGeometry (R:Rows) (n:ℕ) (L H A:O) (m:ℕ):Prop where
  peak:InfiniteFork R n L H A
  rootReach:R 1 A H
  stems:∀ k≤m,Section R n A (postWidth L k) H
  opens:∀ k < m,OpenSection R n A (postWidth L k) H L
  shifts:∀ k < m,∀ a b,a≤b→b≤L→∀ j,1≤j→j≤n→
    (R j (A+postWidth L k+a) (A+postWidth L k+b)↔R j a b)
  targets:∀ k:ℕ,0 < k→k≤m→R 2 A (A+postWidth L k)

namespace PostGeometry
theorem init (B:InfiniteFork R n L H A) (reach:R 1 A H):PostGeometry R n L H A 0:=by
  refine ⟨B,reach,?_,?_,?_,?_⟩
  · intro k hk
    have e:k=0:=by omega
    subst k;simpa [postWidth] using B.peak_section reach
  · intro k hk;omega
  · intro k hk;omega
  · intro k kp km;omega
theorem extend (F:PostGeometry R n L H A m) (B:SectionBuilder R n L H A (postWidth L m)):
    PostGeometry R n L H A (m+1):=by
  refine ⟨F.peak,F.rootReach,?_,?_,?_,?_⟩
  · intro k hk
    rcases lt_or_ge m k with high|low
    · have e:k=m+1:=by omega
      rw [e,postWidth_succ];exact B.next_section
    · exact F.stems k low
  · intro k hk
    rcases lt_trichotomy k m with low|eq|high
    · exact F.opens k low
    · subst k;exact B.open_section le_rfl (fun b bd=>B.extend_reach b bd.le)
    · omega
  · intro k hk a b ab bl j j1 jn
    rcases lt_trichotomy k m with low|eq|high
    · exact F.shifts k low a b ab bl j j1 jn
    · subst k;exact B.tail_shift ab bl j1 jn
    · omega
  · intro k kp hk
    rcases lt_or_ge m k with high|low
    · have e:k=m+1:=by omega
      rw [e,postWidth_succ,←add_assoc];exact B.next_target
    · exact F.targets k kp low

theorem eq_on (F:PostGeometry R n L H A m) (G:PostGeometry R n L H A' l)
    (k:ℕ) (km:k≤m) (kl:k≤l):SectionEq R n A A' (postWidth L k):=by
  induction k with
  | zero=>simpa [postWidth] using F.peak.peak_eq G.peak
  | succ k ih=>
    rw [postWidth_succ]
    exact sectionEq_advance F.peak.base (F:=F.opens k (by omega)) (G:=G.opens k (by omega))
      (ih (by omega) (by omega)) (by simpa only [postWidth_succ] using F.stems (k+1) km)
      (by simpa only [postWidth_succ] using G.stems (k+1) kl)
      (by simpa only [postWidth_succ,←add_assoc] using F.targets (k+1) (by omega) km)
      (by simpa only [postWidth_succ,←add_assoc] using G.targets (k+1) (by omega) kl)
      (F.shifts k (by omega)) (G.shifts k (by omega))

theorem after_targets (F:PostGeometry R n L H A m) {y:O} (ay:A+postWidth L 0 < y)
    (yt:y≤A+postWidth L m) (rel:R 2 A y):∃ k:ℕ,0 < k∧k≤m∧y=A+postWidth L k:=by
  induction m with
  | zero=>exact False.elim (ay.not_ge yt)
  | succ m ih=>
    rcases le_or_gt y (A+postWidth L m) with low|high
    · have F':PostGeometry R n L H A m:=
        ⟨F.peak,F.rootReach,fun k hk=>F.stems k (by omega),fun k hk=>F.opens k (by omega),
          fun k hk=>F.shifts k (by omega),fun k kp hk=>F.targets k kp (by omega)⟩
      obtain ⟨k,kp,km,eq⟩:=ih F' low
      exact ⟨k,kp,by omega,eq⟩
    · rcases yt.lt_or_eq with low|eq
      · obtain ⟨b,eb⟩:=exists_add_of_le high.le
        have bp:0 < b:=by simpa [eb] using high
        have bl:b < L:=(add_lt_add_iff_left _).1 (by rw [←eb,add_assoc,←postWidth_succ];exact low)
        have openF:=F.opens m (by omega)
        exact False.elim (openF.noafter _ (lt_add_of_pos_right _ bp) ((add_lt_add_iff_left _).2 bl)
          (by rw [←add_assoc,←eb];exact rel))
      · exact ⟨m+1,by omega,le_rfl,eq⟩

end PostGeometry
structure FullPost (R:Rows) (n:ℕ) (L H A:O) (m:ℕ):Prop where
  geometry:PostGeometry R n L H A m
  full:FullSection R n A (postWidth L m) H

theorem LimitPeriods.full_post (B:LimitPeriods R n L H):FullPost R n L H (limitRoot L) 0:=
  ⟨PostGeometry.init ⟨B.builder⟩ B.reach,by simpa [postWidth] using B.full_section⟩

#print axioms PostGeometry.extend
#print axioms PostGeometry.eq_on
#print axioms PostGeometry.after_targets
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
