import LogicUnity.CrossRepo.CodexForwardLive

/-!
# Extracting a shifted triple from any live offset

At the square endpoint a crossing cannot overshoot its middle.
This allows descent through the left halves of aligned dyadic
intervals, followed by rounding on the last right half.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.Raised

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise (Returns Slide Scale pow_le pow_lt Triple triple_iff returns_pow)

variable {p k B M R W N c y L : ℕ} {h : LTerm}

def ExactCut (R W : ℕ) (L : ℕ := 0) : Prop :=
  ∀ {c y}, L < c → c < R → R ≤ y → y < W → Triple c y W → y = R

theorem ExactCut.restrict (ex : ExactCut R W) : ExactCut R W L :=
  fun cp cr ry yw tr => ex ((Nat.zero_le L).trans_lt cp) cr ry yw tr

theorem exact_square (t : Returns (2^(p+k)) (2^p)) :
    ExactCut (2^(p+k)) (2^(p+k+k)) := by
  intro c y cp cr ry yw tr
  have yn := yw.trans (Nat.lt_succ_self _)
  obtain ⟨g,s,_,e⟩ := (triple_iff ((cr.trans_le ry).trans yn) yn
    (Nat.lt_succ_self _)).mp tr
  have b := (actN_mono _ g ry).trans_eq e
  have cut := t.band g (actN_fix (cp.trans_eq s.symm)) (s.trans_lt cr)
    (b.trans_lt (Nat.lt_succ_self _))
  rcases ry.eq_or_lt with v|v
  · exact v.symm
  exact False.elim (cut.not_gt ((actN_strict_active v
    (b.trans_lt (Nat.lt_succ_self _))).trans_eq e))

theorem ExactCut.transport (ex : ExactCut R W L)
    (rn : R < N) (wn : W < N) (live : actN N h R = W)
    (cy : c < y) (yr : y < R) (tr : Triple c y R)
    (lo : L < actN N h c) (hi : actN N h c < R) (atY : R ≤ actN N h y) :
    actN N h y = R ∧ Triple (actN N h c) R W := by
  have b := live.trans_lt wn
  have g := tr.transport cy yr rn b
  rw [live] at g
  have af := (actN_mono N h yr.le).trans_lt b
  have z := ex lo hi atY ((actN_strict_active yr af).trans_eq live) g
  rw [z] at g
  exact ⟨z,g⟩

theorem ExactCut.mid_le (ex : ExactCut R W L) (rw' : R < W)
    (bp : L < B) (bm : B < M) (mr : M < R) (t : Triple B M R)
    (bc : B < c) (cr : c < R) (tr : Triple c R W) : M ≤ c := by
  by_contra! cm
  have rn := rw'.trans (Nat.lt_succ_self _)
  obtain ⟨g,s,a,b⟩ := (triple_iff (cr.trans rn) rn (Nat.lt_succ_self _)).mp tr
  have fix := actN_fix (bc.trans_eq s.symm)
  have rise := a.symm.trans_lt (actN_strict_active cm (a.trans_lt rn))
  have z := ex.transport rn (Nat.lt_succ_self _) b bm mr t
    (bp.trans_eq fix.symm) (fix.trans_lt (bm.trans mr)) rise.le
  exact rise.ne' z.1

theorem exact_double (t : Returns (B+M) B) : ExactCut (B+M) (B+M+M) := by
  intro c y _ cr ry yw tr
  have yn := yw.trans (Nat.lt_succ_self _)
  obtain ⟨g,s,_,e⟩ := (triple_iff ((cr.trans_le ry).trans yn) yn
    (Nat.lt_succ_self _)).mp tr
  have b := (actN_mono _ g ry).trans_eq e
  have cost := t.relative g (s.trans_lt cr) (b.trans_lt (Nat.lt_succ_self _))
  rcases ry.eq_or_lt with v|v
  · exact v.symm
  have z := (actN_strict_active v (b.trans_lt (Nat.lt_succ_self _))).trans_eq e
  omega

theorem ExactCut.step (ex : ExactCut R W L)
    (bp : L < B) (bm : B < M) (mr : M < R) (rw' : R < W) (wn : W < N)
    (mid : Triple B M R) (tail : Returns R M)
    (low : B < sigN N h) (upper : sigN N h < R) (live : actN N h R = W)
    (ih : sigN N h < M → actN N h M = R → ∃ c, B < c ∧ c < M ∧ Triple c M R) :
    ∃ c, B < c ∧ c < R ∧ Triple c R W := by
  have rn : R < N := rw'.trans wn
  have fix := actN_fix low
  have rise {i : ℕ} (bi : B < i) : B < actN N h i :=
    fix.symm.trans_lt (actN_strict_active bi (fix.trans_lt ((bm.trans mr).trans rn)))
  rcases lt_or_ge (actN N h M) R with below|above
  · obtain ⟨i,j,mi,ij,jr,fi,fj,tr⟩ := tail.cross rn upper below
    have bi := rise (bm.trans_le mi)
    have u := ex.transport rn wn live ij jr tr (bp.trans bi) fi fj
    exact ⟨_,bi,fi,u.2⟩
  have image : actN N h M = R := (ex.transport rn wn live bm mr mid
    (bp.trans_eq fix.symm) (fix.trans_lt (bm.trans mr)) above).1
  have hi : sigN N h ≤ M := by
    by_contra! gt
    exact mr.ne ((actN_fix gt).symm.trans image)
  rcases hi.eq_or_lt with ct|lt
  · exact ⟨M,bm,mr,(triple_iff (mr.trans rn) rn wn).mpr ⟨h,ct,image,live⟩⟩
  obtain ⟨c,bc,cm,tr⟩ := ih lt image
  have small := (actN_mono N h cm.le).trans_lt (image.trans_lt rn)
  have cr := (actN_strict_active cm small).trans_eq image
  have g := tr.transport cm mr rn (live.trans_lt wn)
  rw [image,live] at g
  exact ⟨_,rise bc,cr,g⟩

theorem add_return (dv : 2^k ∣ B) : Returns (B+2^k) B := by
  simpa only [Nat.add_zero] using (Slide.divides dv).returns (returns_pow k) le_rfl

theorem ExactCut.inner_add (ex : ExactCut (B+2^k) W L)
    (dv : 2^k ∣ B) (bp : L < B) (rw' : B+2^k < W) (wn : W < N)
    (low : B < sigN N h) (upper : sigN N h < B+2^k)
    (live : actN N h (B+2^k) = W) :
    ∃ c, B < c ∧ c < B+2^k ∧ Triple c (B+2^k) W := by
  induction k generalizing W with
  | zero => rw [pow_zero] at upper;omega
  | succ k ih =>
    have half : 2^k ∣ B := (pow_dvd_pow 2 (Nat.le_succ k)).trans dv
    have sq : B+2^k+2^k = B+2^(k+1) := by rw [pow_succ];omega
    have tail : Returns (B+2^(k+1)) (B+2^k) := by
      rw [←sq]
      exact add_return (dvd_add half (dvd_refl _))
    have step : ExactCut (B+2^k) (B+2^(k+1)) L := by
      rw [←sq]
      exact ExactCut.restrict (exact_double (add_return half))
    exact ex.step bp (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) tail.lt rw' wn
      (Slide.divides dv).jump tail low upper live
      (ih step half tail.lt (rw'.trans wn))

/-- If a live offset fixes the base, some inner source has the cut and
its square as consecutive images. The last descent uses additive
dyadic intervals and also handles critical points below twice the base. -/
theorem ExactCut.inner (ex : ExactCut (2^(p+2^k)) W L)
    (lp : L < 2^p) (dv : 2^k ∣ p) (rw' : 2^(p+2^k) < W) (wn : W < N)
    (low : 2^p < sigN N h) (upper : sigN N h < 2^(p+2^k))
    (live : actN N h (2^(p+2^k)) = W) :
    ∃ c, 2^p < c ∧ c < 2^(p+2^k) ∧ Triple c (2^(p+2^k)) W := by
  induction k generalizing W with
  | zero =>
    rw [pow_zero,pow_succ,Nat.mul_two] at ex rw' upper live ⊢
    exact ex.inner_add (dvd_refl _) lp rw' wn low upper live
  | succ k ih =>
    have half : 2^k ∣ p := (pow_dvd_pow 2 (Nat.le_succ k)).trans dv
    have sq : p+2^k+2^k = p+2^(k+1) := by rw [pow_succ];omega
    have tail : Returns (2^(p+2^(k+1))) (2^(p+2^k)) := by
      rw [←sq]
      exact (Scale.divides (dvd_add half (dvd_refl _))).returns
    have step : ExactCut (2^(p+2^k)) (2^(p+2^(k+1))) L := by
      rw [←sq]
      exact ExactCut.restrict (exact_square (Scale.divides half).returns)
    exact ex.step lp (pow_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)))
      tail.lt rw' wn (Scale.divides dv).jump tail low upper live
      (ih step half tail.lt (rw'.trans wn))

theorem ExactCut.mid (ex : ExactCut (2^(p+2^(k+1))) W L)
    (lp : L < 2^p) (dv : 2^(k+1) ∣ p) (rw' : 2^(p+2^(k+1)) < W)
    (bc : 2^p < c) (cr : c < 2^(p+2^(k+1)))
    (tr : Triple c (2^(p+2^(k+1))) W) :
    Triple (2^(p+2^k)) (2^(p+2^(k+1))) W := by
  have bm : 2^p < 2^(p+2^k) := pow_lt (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))
  have mr : 2^(p+2^k) < 2^(p+2^(k+1)) :=
    pow_lt (Nat.add_lt_add_left (pow_lt (Nat.lt_succ_self _)) _)
  have mc := ex.mid_le rw' lp bm mr (Scale.divides dv).jump bc cr tr
  have half : 2^k ∣ p := (pow_dvd_pow 2 (Nat.le_succ k)).trans dv
  have sq : p+2^k+2^k = p+2^(k+1) := by rw [pow_succ];omega
  have cross : Cross (2^(p+2^k)) (2^(p+2^k+2^k)) W := by
    rw [sq]
    exact ⟨c,mc,cr,_,le_rfl,rw',tr⟩
  obtain ⟨x,rx,xw,t⟩ := cross.round ⟨k,rfl⟩ (dvd_add half (dvd_refl _))
  rw [sq] at rx
  rwa [ex (lp.trans bm) mr rx xw t] at t

end LogicUnity.CrossRepo.RealizeCompletion.Raised

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.ExactCut.inner
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Raised.ExactCut.mid
