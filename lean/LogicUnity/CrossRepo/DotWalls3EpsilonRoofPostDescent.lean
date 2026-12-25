import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostInside
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p m r:ℕ} {D:PosDemand n q} {E:PosDemand n p} {L H P x z t:O}
namespace PostPeriod
theorem post_inside_period (B:PostPeriod R n L H P r) (count:r+1≤m)
    (T:PostGlued R n q p D E m x z t) (xQ:x < P*ω):
    ∃ x' z' t',t'≤P∧PostGlued R n q p D E m x' z' t':=by
  have xt:=T.bounds.1.trans_le T.bounds.2
  obtain ⟨k,hk⟩:=Ordinal.lt_omega0.1 ((Ordinal.lt_mul_iff_div_lt B.period.pos.ne').1 xQ)
  have decomp:=Ordinal.div_add_mod x P
  rw [hk] at decomp
  let a:=x%P
  have al:a < P:=Ordinal.mod_lt _ B.period.pos.ne'
  have e:P*(k:O)+a=x:=decomp
  let Z:=P*(k:O)
  have zx:Z≤x:=e ▸ le_self_add
  have tP:t≤P*((k+1:ℕ):O):=by
    by_contra! no
    let b:=t-Z
    have eb:Z+b=t:=Ordinal.add_sub_cancel_of_le (zx.trans xt.le)
    have pb:P < b:=(add_lt_add_iff_left Z).1 (by rw [eb];change P*(k:O)+P < t;rw [←mul_succ_right];exact no)
    have rel:R 1 a b:=(B.period.shift_mul k (al.le.trans pb.le) le_rfl B.period.base.n1).1 (by rw [e,eb];exact T.2.2)
    exact B.count a al b pb rel (PostAt.mono count (PostAt.down_period B.period k (e.symm ▸ T.1.postAt)))
  have U:=T.down_period B.period k zx
  have tp:t-Z≤P:=(add_le_add_iff_left Z).1 (by rw [Ordinal.add_sub_cancel_of_le (zx.trans xt.le),←mul_succ_right P k];exact tP)
  exact ⟨_,_,_,tp,U⟩
end PostPeriod

theorem postMarker_down {a b:ℕ} {i:O} (ab:a≤b) (H:PostMarker b i):PostMarker a i:=by
  induction b with
  | zero=>
    have e:a=0:=by omega
    exact e ▸ H
  | succ b ih=>
    rcases ab.lt_or_eq with lt|eq
    · exact ih (by omega) (postMarker_prev H)
    · exact eq.symm ▸ H

local notation "S" => canon (·≤n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB S C
local notation "w" => lhB S C
local notation "k" => kappaB S C

theorem post_period_inside (hn:2≤n) (r:ℕ) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (marker:PostMarker r i)
    (count:r+1≤m) {s v x z t:O} (sL:s < k i)
    (min:IsPosMinOf S n p E v) (T:PostGlued S n q p D E m x z t)
    (tt:t≤postPeriodCap (k i) r+s):
    ∃ x' z' t',t'< k i∧PostGlued S n q p D E m x' z' t':=by
  induction r generalizing x z t s with
  | zero=>
    have fix:veblen ω i=i:=by simpa [PostMarker] using marker
    exact (limit_periods_of_common_fixed hn hi earlier ((commonMarker_range i).2 ⟨i,fix⟩)).post_inside
      (by omega) sL min T tt
  | succ r ih=>
    have marker':=postMarker_prev marker
    have P:=post_period_supply hn r i hi earlier marker'
    rcases lt_or_ge x (postPeriodCap (k i) r*ω) with low|high
    · obtain ⟨x',z',t',tl,U⟩:=P.post_inside_period (by omega) T low
      exact ih marker' (by omega) P.period.base.pos U (by simpa using tl)
    · exact P.next_full.post_inside (by omega) sL (Or.inl (by omega)) min T high tt

theorem post_next_inside (hn:2≤n) (r:ℕ) {i:O} (hi:i < I)
    (earlier:∀ j < i,w j∈canonicalRange n) (marker:PostMarker r i)
    (count:r+1≤m) {s v x z t:O} (sL:s < k i)
    (block:r+1 < m∨s < v) (min:IsPosMinOf S n p E v)
    (T:PostGlued S n q p D E m x z t) (tt:t≤postPeriodCap (k i) (r+1)+s):
    ∃ x' z' t',t'< k i∧PostGlued S n q p D E m x' z' t':=by
  have P:=post_period_supply hn r i hi earlier marker
  rcases lt_or_ge x (postPeriodCap (k i) r*ω) with low|high
  · obtain ⟨x',z',t',tl,U⟩:=P.post_inside_period (by omega) T low
    exact post_period_inside hn r hi earlier marker count P.period.base.pos min U (by simpa using tl)
  · exact P.next_full.post_inside count sL block min T high tt

#print axioms post_period_inside
#print axioms post_next_inside
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
