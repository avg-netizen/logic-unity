import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondGlobal
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n m:ℕ} {L K H J A A' s:O}

namespace PostSite
theorem local_target_iff (F:PostGeometry R n L H A m) {k:ℕ} {a:O} (kl:k<m) (aL:a<L):
    R 2 A (point A L (.post k a))↔0 < k∧a=0:=by
  have B:=F.peak.base
  have kk:k≤m:=kl.le
  rcases eq_zero_or_pos a with rfl|ap
  · rcases Nat.eq_zero_or_pos k with rfl|kp
    · refine iff_of_false ?_ (by simp)
      intro T
      have lim:=RnAllRowCore313.strict_row_target_isLimit B.hR B.hn le_rfl B.hn
        (lt_add_of_pos_right A (zero_le.trans_lt (lt_add_one (L*ω)))) (by simpa [point,postWidth] using T)
      exact Order.not_isSuccLimit_succ (A+L*ω) (by simpa [←add_assoc,Order.succ_eq_add_one] using lim)
    · exact iff_of_true (by simpa [point] using F.targets k kp kk) ⟨kp,rfl⟩
  · refine iff_of_false ?_ (by simp [ap.ne'])
    intro T
    exact (F.opens k kl).noafter _ (lt_add_of_pos_right _ ap) ((add_lt_add_iff_left _).2 aL) (by simpa [point,←add_assoc] using T)

theorem local_finite_post_edge (F:PostGeometry R n L H A m) {k l:ℕ} {a b:O} (aL:a < L)
    (lm:l<m) (bL:b<L)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (point A L (.finite k a)) (point A L (.post l b))↔(k=0∧a=0)∧(j=1∨j=2∧0 < l∧b=0):=by
  let B:=F.peak
  classical
  by_cases root:k=0∧a=0
  · rw [(root_finite B.base k a).2 root]
    rcases j1.eq_or_lt with rfl|jr
    · exact iff_of_true (by simpa [point,←add_assoc] using (F.opens l lm).reaches _ ((add_lt_add_iff_left _).2 bL)) (by simp [root])
    rcases (show 2≤j by omega).eq_or_lt with rfl|j3
    · simpa [root] using local_target_iff F lm bL
    · exact iff_of_false ((B.builder 0).no3 (by omega) jn (B.Q_lt_M.trans (peak_lt_post L A l b))) (by simp [root,show j≠1 by omega,show j≠2 by omega])
  · have qx:A < point A L (.finite k a):=lt_of_le_of_ne (lower _) (fun e=>root ((root_finite B.base k a).1 e.symm))
    exact iff_of_false (fun T=>B.inner_dead qx (finite_lt B k aL) (peak_lt_post L A l b).le
      (rowsN_mono B.base.hR le_rfl j1 jn T)) (by simp [root])

theorem local_later_edge (F:PostGeometry R n L H A m) {k l:ℕ} {a b:O}
    (uf:MultiFrame.fits L m 0 (k,a)) (vf:MultiFrame.fits L m 0 (l,b))
    (earlier:MultiFrame.Earlier (k,a) (l,b)) {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (point A L (.post k a)) (point A L (.post l b))↔k=l∧R j a b:=by
  have B:=F.peak.base
  rcases earlier with kl|⟨eq,ab⟩
  · have km:k < m:=kl.trans_le vf.1
    have aL:a < L:=uf.2.1 km
    let X:=A+postWidth L k
    have boundary:X+L≤point A L (.post l b):=by
      rw [add_assoc,←postWidth_succ]
      exact ((add_le_add_iff_left _).2 (postWidth_mono L (by omega : k+1≤l))).trans le_self_add
    have xl:point A L (.post k a)< X+L:=(add_lt_add_iff_left _).2 aL
    refine iff_of_false (fun T=>?_ ) (by simp [kl.ne])
    have row:R 1 (X+a) (X+L):=(rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl j1 jn T) xl.le boundary
    rcases eq_zero_or_pos a with rfl|ap
    · exact (F.stems k uf.1).outside X (lt_add_of_pos_right _ (zero_le.trans_lt (lt_add_one _)) |>.trans_le ((add_le_add_iff_left _).2 le_self_add))
        le_rfl _ (lt_add_of_pos_right _ B.pos) (by simpa using row)
    · exact B.m _ aL ((F.shifts k km a L aL.le le_rfl 1 le_rfl B.n1).1 row)
  · change k=l at eq
    change a < b at ab
    subst l
    simp only [true_and]
    rcases uf.1.lt_or_eq with low|eq
    · exact F.shifts k low a b ab.le (vf.2.1 low).le j j1 jn
    · exact False.elim (not_lt_zero (uf.2.2 eq))

#print axioms local_target_iff
#print axioms local_finite_post_edge
#print axioms local_later_edge
end PostSite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
