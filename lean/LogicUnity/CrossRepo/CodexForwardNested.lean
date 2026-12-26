import LogicUnity.CrossRepo.CodexForwardCounter

/-!
# Iterated quarter-price descent

Once an earlier offset takes its critical point at least four times
as far as the cut, pulling it back across each aligned midpoint
cuts the price by another factor of four. The critical point and
its image are retained in the induction to allow this iteration.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (Scale pow_le pow_lt exp_le Triple triple_iff)

variable {N p a c k q d n m : ℕ} {h : LTerm}

theorem pull_quarter (t : Triple (2^c) (2^a) (2^p)) (ca : c < a) (ap : a < p)
    (pn : 2^p < N) (sg : sigN N h = 2^a)
    (leap : 4 * 2^p ≤ actN N h (2^a)) (live : actN N h (2^p) < N) :
    ∃ g, sigN N g = 2^c ∧ 4 * 2^p ≤ actN N g (2^c) ∧
      4 * actN N g (2^p) ≤ actN N h (2^p) := by
  have u := t.transport (pow_lt ca) (pow_lt ap) pn live
  rw [actN_fix ((pow_lt ca).trans_eq sg.symm)] at u
  have an := (actN_mono N h (pow_le ap.le)).trans_lt live
  obtain ⟨g,crit,image,grow⟩ := (triple_iff ((pow_lt (ca.trans ap)).trans pn) an live).mp u
  have x : 2^(p+2) ≤ actN N h (2^a) := by
    rw [pow_add _ p,Nat.mul_comm];exact leap
  have bound := (actN_mono N g x).trans_eq grow
  have gz := actN_fix ((Nat.two_pow_pos _).trans_eq crit.symm)
  have gr := RealizeTapePointwise.growth (p:=p) (n:=2) gz (bound.trans_lt live)
  exact ⟨g,crit,leap.trans_eq image.symm,gr.trans bound⟩

theorem nested_quarter (dv : 2^(k+3) ∣ p) (room : 2^(k+3) ≤ p)
    (pn : 2^p < N) (lo : 2^(p-4) < sigN N h) (hi : sigN N h < 2^p)
    (live : actN N h (2^p) < N) :
    ∃ g, sigN N g = 2^(p-2^(k+3)) ∧ 4 * 2^p ≤ actN N g (2^(p-2^(k+3))) ∧
      2^(2*(k+1)) * actN N g (2^p) ≤ actN N h (2^p) := by
  induction k with
  | zero =>
    change 8 ∣ p at dv
    change 8 ≤ p at room
    have a : 8 ∣ p-8 := Nat.dvd_sub dv (dvd_refl _)
    have b : p-8+8=p := by omega
    have s := cut_quarter_strong (N:=N) (h:=h) a
    rw [b,show p-8+4=p-4 by omega] at s
    exact s pn lo hi live
  | succ k ih =>
    have pow : 2^(k+1+3)=2^(k+3)*2 := pow_succ 2 _
    have pk := Nat.two_pow_pos (k+3)
    have pp := pow_le (show k+3 ≤ k+1+3 by omega)
    obtain ⟨v,c,u,w⟩ := ih ((pow_dvd_pow _ (by omega)).trans dv) (pp.trans room)
    have vp : actN N v (2^p) < N :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (w.trans_lt live)
    let b := p-2^(k+1+3)
    have div : 2^(k+3+1) ∣ b := Nat.dvd_sub dv (dvd_refl _)
    have t := (Scale.divides div).jump
    rw [show b+2^(k+3) = p-2^(k+3) by omega,
      show b+2^(k+3+1) = p by omega] at t
    obtain ⟨g,sg,gj,gp⟩ := pull_quarter t (by omega) (by omega) pn c u vp
    refine ⟨g,sg,gj,?_⟩
    rw [show 2*(k+1+1)=2*(k+1)+2 by omega,pow_add _ _ 2,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ gp).trans w

theorem Frame.cheaper_many (a : Frame q d) (wide : 2^(k+4) ≤ d)
    (lo : 2^(q+d+d-4) < sigN (2^(q+n)+1) h)
    (hi : sigN (2^(q+n)+1) h < 2^(q+d+d))
    (live : actN (2^(q+n)+1) h (2^(q+d+d)) ≤ 2^(q+n)) :
    Affordable q d (n-2*(k+1)) := by
  have gap := a.gap
  have v : 2^(k+3) ∣ d := by
    obtain ⟨i,rfl⟩ := gap
    exact pow_dvd_pow _ (Nat.le_trans (Nat.le_succ _) (exp_le wide))
  have dv : 2^(k+3) ∣ q+d+d := dvd_add (dvd_add (v.trans a.divides) v) v
  have b : 16 ≤ d := (pow_le (show 4 ≤ k+4 by omega)).trans wide
  have e : 2^(k+4) = 2^(k+3)*2 := pow_succ 2 _
  have r : k+3 < 2^(k+3) := Nat.lt_two_pow_self
  have cost := Affordable.cost (n:=n) ⟨h,(pow_lt (by omega)).trans lo,hi,live⟩ a
  have cut : 2^(q+d+d) < 2^(q+(n-2*(k+1)))+1 := Nat.lt_succ_of_le (pow_le (by omega))
  have l : 2^(q+(n-2*(k+1)))+1 ≤ 2^(q+n)+1 := Nat.succ_le_succ (pow_le (by omega))
  obtain ⟨g,c,_,u⟩ := nested_quarter dv (by omega) (cut.trans_le l) lo hi (Nat.lt_succ_of_le live)
  have sg : sigN (2^(q+(n-2*(k+1)))+1) g = 2^(q+d+d-2^(k+3)) := by
    rw [sigN_project l,c,min_eq_right]
    exact (pow_le (by omega)).trans cut.le
  refine ⟨g,(pow_lt (by omega)).trans_eq sg.symm,sg.trans_lt (pow_lt (by omega)),?_⟩
  rw [actN_project l]
  have t : 2^(q+n) = 2^(2*(k+1))*2^(q+(n-2*(k+1))) := by
    rw [←pow_add,show 2*(k+1)+(q+(n-2*(k+1)))=q+n by omega]
  exact (min_le_right ..).trans (Nat.le_of_mul_le_mul_left ((u.trans live).trans_eq t)
    (Nat.two_pow_pos _))

theorem FirstLive.bound_many (s : FirstLive q d n) (a : Frame q d) (wide : 2^(k+4) ≤ d)
    (close : m < n+2*(k+1))
    (hi : sigN (2^(q+m)+1) h < 2^(q+d+d))
    (live : actN (2^(q+m)+1) h (2^(q+d+d)) ≤ 2^(q+m)) :
    sigN (2^(q+m)+1) h ≤ 2^(q+d+d-4) := by
  by_contra! gt
  have := s.2 _ (a.cheaper_many wide gt hi live)
  have := s.1.cost a
  have := a.room
  omega

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.nested_quarter
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.FirstLive.bound_many
