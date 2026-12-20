import LogicUnity.CrossRepo.RealizeTapePointwiseWidth

/-!
# Multiplication on intervals ending at multiples of 2^p

The rightmost column of each interval is in a monogenic image.
A width bound on the elements between such endpoints suffices to
recover their entire multiplication by an endpoint on the left.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Width

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {m n p q a b i j k r x y z : ℕ}

def off (p x k : ℕ) := x - 2^p + k

structure Endpt (m p x : ℕ) : Prop where
  val : In m x
  dvd : 2^p ∣ x

structure Start (m p q a : ℕ) : Prop where
  at_level : p ≤ m
  bound : q ≤ p
  pos : 0 < q
  val : In m a
  lt : a < 2^m
  dvd : 2^p ∣ a+1
  hit : Hit m a q

def Inside (m p a : ℕ) : Prop :=
  ∀ k, In p k → k < 2^p → Hit m (off p (a+1) k) p

def Patch (m p q a : ℕ) : Prop :=
  ∀ i j, In q i → In q j → ∀ k, In p k →
    cell m (cell m a i) (off p (cell m a j) k) =
      off p (cell m (cell m a i) (cell m a j)) k

theorem Endpt.low (h : Endpt m p x) : 2^p ≤ x := Nat.le_of_dvd h.val.1 h.dvd

theorem Endpt.inside (h : Endpt m p x) (v : In p k) : In m (off p x k) := by
  have a := h.low
  have u := h.val.2
  obtain ⟨l,r⟩ := v
  unfold off
  constructor <;> omega

theorem Endpt.sum (h : Endpt m p x) (k : ℕ) : off p x k + 2^p = x+k := by
  unfold off
  have := h.low
  omega

theorem Endpt.off_mod (h : Endpt m p x) (k : ℕ) : off p x k ≡ k [MOD 2^p] := by
  have t := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_sub h.dvd (dvd_refl _))
  simpa only [off,Nat.zero_add] using t.add_right k

theorem Endpt.off_red (h : Endpt m p x) (v : In p k) : red p (off p x k) = k :=
  (red_eq (h.inside v).1 v.1 (h.off_mod _)).trans v.fix

theorem Endpt.red (h : Endpt m p x) (l : p ≤ n) : Endpt n p (red n x) :=
  ⟨In.res ..,((red_mod n h.val.1).dvd_iff (pow_dvd_pow 2 l)).mpr h.dvd⟩

theorem Endpt.red_off (h : Endpt m p x) (l : p ≤ n) (v : In p k) :
    Width.red n (off p x k) = off p (Width.red n x) k := by
  apply (In.res ..).mod_eq ((h.red l).inside v)
  have d := Nat.ModEq.sub_right (h.red l).low h.low (red_mod n h.val.1)
  exact (red_mod n (h.inside v).1).trans (d.add_right k).symm

theorem Endpt.eq_mod (h : Endpt m p x) (t : Endpt m p y)
    (d : off p x k ≡ off p y k [MOD 2^n]) : x ≡ y [MOD 2^n] := by
  have b := d.add_right (2^p)
  rw [h.sum,t.sum] at b
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl k) b

theorem Endpt.project (h : Endpt m p x) (l : p ≤ m) (v : In m y) :
    Width.red p (cell m x y) = Width.red p y := by
  rw [reduce l h.val v,show Width.red p x = 2^p from
    (positiveResidue_top_iff (Nat.two_pow_pos _) h.val.1).mpr h.dvd]
  exact (value_source _).top (In.res p y).1 (In.res p y).2

theorem Endpt.one_more (h : Endpt m p x) :
    Width.red p (x+1) = 1 := by
  have t := (Nat.modEq_zero_iff_dvd.mpr h.dvd).add_right 1
  exact (red_eq (by omega) Nat.one_pos t).trans (In.one _).fix

theorem Start.first (s : Start m p q a) : Endpt m p (a+1) :=
  ⟨⟨Nat.succ_pos _,s.lt⟩,s.dvd⟩

theorem Start.endpt (s : Start m p q a) (v : In q i) :
    Endpt m p (cell m a i) := by
  have w := v.mono (s.bound.trans s.at_level)
  have t : p ≤ sigN m (.dot (shiftWord (a-1)) .gen) := by
    rw [sigN_at_table _ s.at_level]
    change 2^p ∣ value (2^m) (evalL m (shiftWord (a-1))) 1
    rw [numeral_at s.val.1 s.val.2,(value_source _).first s.val.1 s.lt]
    exact s.dvd
  have b : p ≤ sigN m (.dot (shiftWord (a-1)) (shiftWord (i-1))) := by
    rw [sigN_app]
    exact t.trans (actN_mono m _ (Nat.zero_le _))
  rw [sigN_at_table _ s.at_level] at b
  simp only [evalL,numeral_at s.val.1 s.val.2,numeral_at w.1 w.2] at b
  exact ⟨s.val.mul w,b⟩

theorem Start.closed (s : Start m p q a) (u : In q i) (v : In q j) :
    cell m (cell m a i) (cell m a j) = cell m a (cell q i j) := by
  have l := s.bound.trans s.at_level
  have u' := u.mono l
  have v' := v.mono l
  rw [←ld s.val u' v',s.hit.period s.val (u'.mul v'),reduce l u' v',u.fix,v.fix]

theorem Start.project (s : Start m p q a) (l : p ≤ n) (u : n ≤ m) :
    Start n p q (red n a) := by
  have v := (s.first.red l).low
  have d : 2^p ∣ red n a+1 := by
    exact (((red_mod n s.val.1).add_right 1).dvd_iff (pow_dvd_pow 2 l)).mpr s.dvd
  have g := (In.res n a).2
  refine ⟨l,s.bound,s.pos,In.res ..,?_,d,s.hit.project u (s.bound.trans l) s.val⟩
  apply lt_of_le_of_ne g
  intro e
  rw [e] at d
  have r := (Nat.dvd_add_iff_right (pow_dvd_pow 2 l)).mpr d
  exact Nat.not_dvd_of_pos_of_lt Nat.one_pos
    (Nat.one_lt_two_pow (show p ≠ 0 by have := s.pos; have := s.bound;omega)) r

theorem within (v : In m x) (l : p ≤ m) (e : red p x = k) :
    ∃ y, Endpt m p y ∧ x = off p y k := by
  have u := (In.res p x).2
  have a : k ≤ x := by
    rw [←e]
    unfold red PositiveResidue
    have t := Nat.mod_le (x-1) (2^p)
    have := v.1
    omega
  have d : 2^p ∣ x-k := (Nat.modEq_iff_dvd' a).mp (e ▸ red_mod p v.1)
  have b := v.2
  have g : 0 < k := e ▸ (In.res p x).1
  have f : 0 < 2^m - (x-k) := by omega
  have h := Nat.le_of_dvd f (Nat.dvd_sub (pow_dvd_pow 2 l) d)
  have := Nat.two_pow_pos p
  exact ⟨x-k+2^p,⟨⟨by omega,by omega⟩,dvd_add d (dvd_refl _)⟩,by unfold off;omega⟩

private theorem follow {F : ℕ → ℕ} (d : 0 < k) (e : k ≤ x)
    (step : ∀ i, 0 < i → i < x → F (i+1) = F i+1) : F k + (x-k) = F x := by
  suffices ∀ j, k ≤ j → j ≤ x → F k + (j-k) = F j from this _ e le_rfl
  intro j l
  induction j,l using Nat.le_induction with
  | base => simp
  | succ j l ih =>
    intro b
    rw [step _ (by omega) (by omega),←ih (by omega)]
    omega

theorem Start.patch (s : Start m p q a)
    (step : ∀ i j, In q i → In q j → cell m a i < 2^m →
      ∀ k, In p k → k < 2^p →
        Hit m (cell m (cell m a i) (off p (cell m a j) k)) p) :
    Patch m p q a := by
  intro i j u v k h
  have x := s.endpt u
  have y := s.endpt v
  have z : Endpt m p (cell m (cell m a i) (cell m a j)) := by
    rw [s.closed u v];exact s.endpt (u.mul v)
  rcases x.val.2.eq_or_lt with l|l
  · rw [l]
    exact ((value_source _).top (y.inside h).1 (y.inside h).2).trans
      (congrArg (fun t => off p t k) ((value_source _).top y.val.1 y.val.2)).symm
  let F := fun r => cell m (cell m a i) (off p (cell m a j) r)
  have t : ∀ r, 0 < r → r < 2^p → F (r+1) = F r+1 := by
    intro r r₀ r₁
    have r' : In p r := ⟨r₀,r₁.le⟩
    have w := y.inside r'
    have g := y.sum r
    have b := y.val.2
    have d : off p (cell m a j) r < 2^m := by omega
    have z' := x.val.mul w
    have h' := step i j u v l r r' r₁
    have o : cell m (cell m a i) (off p (cell m a j) r) < 2^m := by
      have e := (x.project s.at_level w).trans (y.off_red r')
      apply lt_of_le_of_ne z'.2
      intro f
      rw [f,show red p (2^m) = 2^p from
        (positiveResidue_top_iff (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mpr
          (pow_dvd_pow 2 s.at_level)] at e
      omega
    change cell m (cell m a i) (off p (cell m a j) r + 1) = _
    rw [cell,(value_source _).next x.val.1 l w.1 d]
    exact (h'.period z' ⟨Nat.succ_pos _,l⟩).trans
      ((congrArg (cell m (F r)) x.one_more).trans ((value_source _).first z'.1 o))
  have g := follow h.1 h.2 t
  have hy : off p (cell m a j) (2^p) = cell m a j := Nat.sub_add_cancel y.low
  unfold F at g
  rw [hy] at g
  have r := z.sum k
  have := h.2
  omega

end LogicUnity.CrossRepo.RealizeTapePointwise.Width

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.Start.closed
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.Start.patch
