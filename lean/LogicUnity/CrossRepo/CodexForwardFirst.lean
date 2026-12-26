import LogicUnity.CrossRepo.CodexForwardQuarter

/-!
# First live offset over a dyadic cut

At widths at least sixteen a live offset fixing the fourth-last
output would already have been live two steps earlier, using a
cheaper term at the start of the final aligned block of eight.
Consequently at the first affordable height, every matching row
that gives even the last requested output has full residue.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise (pow_le pow_lt exp_le)

variable {q d n m x : ℕ} {h : LTerm}

def Affordable (q d n : ℕ) : Prop :=
  ∃ h, 2^(q+d+1) < sigN (2^(q+n)+1) h ∧
    sigN (2^(q+n)+1) h < 2^(q+d+d) ∧
    actN (2^(q+n)+1) h (2^(q+d+d)) ≤ 2^(q+n)

def FirstLive (q d n : ℕ) : Prop :=
  Affordable q d n ∧ ∀ m, Affordable q d m → n ≤ m

theorem Affordable.cost (s : Affordable q d n) (a : Frame q d) : 4*d ≤ n := by
  obtain ⟨h,lo,hi,live⟩ := s
  have b := a.band_live ((pow_lt (by omega)).trans lo) hi (Nat.lt_succ_of_le live)
  have := exp_le (b.trans live)
  omega

theorem Affordable.higher (s : Affordable q d n) (a : Frame q d) (nm : n ≤ m) :
    Affordable q d m := by
  have cost := s.cost a
  obtain ⟨h,lo,hi,live⟩ := s
  have l : 2^(q+n)+1 ≤ 2^(q+m)+1 := Nat.succ_le_succ (pow_le (by omega))
  rw [sigN_project l] at lo hi
  rw [actN_project l] at live
  have := pow_le (show q+d+d ≤ q+n by omega)
  exact ⟨h,by omega,by omega,by omega⟩

theorem Affordable.hit (s : Affordable q d n) (a : Frame q d) :
    ∃ h, 2^(q+d+1) < sigN (2^(q+n)+1) h ∧
      sigN (2^(q+n)+1) h < 2^(q+d+d) ∧
      actN (2^(q+n)+1) h (2^(q+d+d)) = 2^(q+n) := by
  obtain ⟨h,lo,hi,live⟩ := s
  rcases live.eq_or_lt with e|v
  · exact ⟨h,lo,hi,e⟩
  have R : 2^(q+d+d) < actN (2^(q+n)+1) h (2^(q+d+d)) :=
    (pow_lt (by have := a.room;omega)).trans_le
      (a.band_live ((pow_lt (by omega)).trans lo) hi (v.trans (Nat.lt_succ_self _)))
  obtain ⟨u,c,e⟩ := RealizeTapePointwise.finite_pair v (Nat.lt_succ_self _)
  have sg := sigN_app (2^(q+n)+1) u h
  rw [actN_fix ((hi.trans R).trans_eq c.symm)] at sg
  have t := actN_app (2^(q+n)+1) u h (2^(q+d+d))
  rw [actN_fix (R.trans_eq c.symm),e] at t
  exact ⟨_,lo.trans_eq sg.symm,sg.trans_lt hi,t⟩

theorem Frame.cheaper (a : Frame q d) (wide : 16 ≤ d)
    (lo : 2^(q+d+d-4) < sigN (2^(q+n)+1) h)
    (hi : sigN (2^(q+n)+1) h < 2^(q+d+d))
    (live : actN (2^(q+n)+1) h (2^(q+d+d)) ≤ 2^(q+n)) :
    Affordable q d (n-2) := by
  have cost := Affordable.cost (n:=n) ⟨h,(pow_lt (by omega)).trans lo,hi,live⟩ a
  let p := q+d+d-8
  have dv : 8 ∣ p := Nat.dvd_sub (a.cut_aligned (by omega)) (dvd_refl _)
  have e : q+d+d = p+8 := by omega
  have u : 2^(p+8) < 2^(q+(n-2))+1 := Nat.lt_succ_of_le (pow_le (by omega))
  have l : 2^(q+(n-2))+1 ≤ 2^(q+n)+1 :=
    Nat.succ_le_succ (pow_le (by omega))
  have c : 2^(p+4) < sigN (2^(q+n)+1) h := by
    rwa [show p+4=q+d+d-4 by omega]
  rw [e] at hi live
  obtain ⟨g,sg,price⟩ := cut_quarter dv (u.trans_le l) c hi (Nat.lt_succ_of_le live)
  have sg' : sigN (2^(q+(n-2))+1) g = 2^p := by
    rw [sigN_project l,sg,min_eq_right]
    exact (pow_le (by omega)).trans u.le
  refine ⟨g,(pow_lt (by omega)).trans_eq sg'.symm,sg'.trans_lt (pow_lt (by omega)),?_⟩
  rw [actN_project l,e]
  have v : 2^(q+n) = 2^(q+(n-2))*4 := by
    rw [show q+n=q+(n-2)+2 by omega,pow_add _ _ 2,show (2:ℕ)^2=4 by decide]
  have := live.trans_eq v
  exact (min_le_right ..).trans (by omega)

theorem FirstLive.bound (s : FirstLive q d n) (a : Frame q d) (wide : 16 ≤ d)
    (close : m < n+2)
    (hi : sigN (2^(q+m)+1) h < 2^(q+d+d))
    (live : actN (2^(q+m)+1) h (2^(q+d+d)) ≤ 2^(q+m)) :
    sigN (2^(q+m)+1) h ≤ 2^(q+d+d-4) := by
  by_contra! gt
  have := s.2 _ (a.cheaper wide gt hi live)
  have := s.1.cost a
  omega

theorem FirstLive.full (s : FirstLive q d n) (a : Range q d m) (wide : 16 ≤ d)
    (close : m < n+2) (f : Fits q d m x) (ok : Base q d (d-1) x) :
    2^(2^(q+d+d)) ∣ x - seed q d := by
  by_contra bad
  obtain ⟨lo,hi,t⟩ := a.toFrame.offset_dvd (z:=2^(q+m)) f ok bad
    (pow_le (by have := a.bottom;omega)) le_rfl
  exact lo.not_ge ((s.bound a.toFrame wide close hi (Nat.le_of_lt_succ t)).trans (pow_le (by omega)))

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.Frame.cheaper
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.FirstLive.full
