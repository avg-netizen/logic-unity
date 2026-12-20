import LogicUnity.CrossRepo.RealizeTapePointwiseSegments

/-!
# Lifting the endpoint computation through one table

Project one level down to determine the candidate endpoint up to
one bit. Its projected predecessor has width exponent at most q−1,
so the true predecessor has exponent at most q. This places the
unknown interval within the downward induction on addresses.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Width

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {m n p q a b i j k r x y z : ℕ}

theorem short_hit (h : Returns p (p-q)) (v : In m x) (l : p ≤ m) (d : q ≤ p)
    (b : m ≤ p+q) (u : red p x ≠ 2^p) : Hit m x p := by
  let f := shiftWord (x-1)
  have c : sigN m f < p := by
    apply lt_of_not_ge
    rw [sigN_at_table f l,show evalL m f = x from numeral_at v.1 v.2]
    exact mt (positiveResidue_top_iff (Nat.two_pow_pos _) v.1).mpr u
  apply (hit_iff l v).mpr
  have w : actN m f p ≤ m := sigN_le _ _
  by_contra e
  have t : actN m f p < m := lt_of_le_of_ne w e
  have r := h.relative f c t
  omega

theorem Start.short_patch (s : Start m p q a) (h : Returns p (p-q)) (b : m ≤ p+q) :
    Patch m p q a := by
  apply s.patch
  intro i j u v _ k d e
  have x := s.endpt u
  have y := s.endpt v
  apply short_hit h (x.val.mul (y.inside d)) s.at_level s.bound b
  rw [x.project s.at_level (y.inside d),y.off_red d]
  exact e.ne

theorem Start.image_small (s : Start m p q a) (v : In q i) (w : In q j)
    (e : cell m a i < 2^m) :
    Hit m (cell m (cell m a i) (cell m a j) - 1) (q-1) := by
  rw [s.closed v w]
  have z := (s.endpt v).val.lt (s.endpt w).val e
  rw [s.closed v w] at z
  apply s.hit.smaller (s.bound.trans s.at_level) s.pos s.val s.lt (v.mul w)
  have b := (v.mul w).1
  have g := s.val.lt (v.mono (s.bound.trans s.at_level)) s.lt
  by_contra! r
  have d : cell q i j = 1 := by omega
  rw [d,show cell m a 1 = a+1 from (value_source _).first s.val.1 s.lt] at z
  omega

theorem patch_project (l : p ≤ n) (x₀ : Endpt (n+1) p x)
    (y₀ : Endpt (n+1) p y) (z₀ : Endpt (n+1) p (cell (n+1) x y))
    (v : In p k)
    (e : cell n (red n x) (off p (red n y) k) =
      off p (cell n (red n x) (red n y)) k) :
    cell (n+1) x (off p y k) ≡ off p (cell (n+1) x y) k [MOD 2^n] := by
  have f : red n (cell (n+1) x (off p y k)) = red n (off p (cell (n+1) x y) k) := by
    rw [reduce (Nat.le_succ n) x₀.val (y₀.inside v),y₀.red_off l v,z₀.red_off l v,
      reduce (Nat.le_succ n) x₀.val y₀.val,e]
  exact (red_mod n (x₀.val.mul (y₀.inside v)).1).symm.trans
    (f.symm ▸ red_mod n (z₀.inside v).1)

theorem Start.patch_step (s : Start (n+1) p q a) (l : p ≤ n)
    (ih : Patch n p q (red n a))
    (above : ∀ b, a < b → Start (n+1) p q b → Inside (n+1) p b) :
    Patch (n+1) p q a := by
  apply s.patch
  intro i j u v e k d d₁
  have x := s.endpt u
  have y := s.endpt v
  have z : Endpt (n+1) p (cell (n+1) (cell (n+1) a i) (cell (n+1) a j)) := by
    rw [s.closed u v];exact s.endpt (u.mul v)
  have g := s.bound.trans l
  have t : red n (cell (n+1) a i) = cell n (red n a) i := by
    rw [reduce (Nat.le_succ _) s.val (u.mono (s.bound.trans s.at_level)),(u.mono g).fix]
  have r : red n (cell (n+1) a j) = cell n (red n a) j := by
    rw [reduce (Nat.le_succ _) s.val (v.mono (s.bound.trans s.at_level)),(v.mono g).fix]
  have m := patch_project l x y z d (by rw [t,r];exact ih _ _ u v k d)
  have b := (x.project s.at_level (y.inside d)).trans (y.off_red d)
  obtain ⟨w,k₀,a'⟩ := within (x.val.mul (y.inside d)) s.at_level b
  rw [a'] at m
  have c := k₀.eq_mod z m
  have ac : a < w-1 := by
    have r₀ := s.val.lt (u.mono (s.bound.trans s.at_level)) s.lt
    have r₁ := x.val.lt (y.inside d) e
    have r₂ := k₀.sum k
    have r₃ := d.2
    omega
  have wp : 0 < w-1 := by omega
  have w₀ : w-1 < 2^(n+1) := by have := k₀.val.2;omega
  have w₁ : w-1+1 = w := by omega
  have z' := s.image_small u v e
  have z₀ : 0 < cell (n+1) (cell (n+1) a i) (cell (n+1) a j)-1 := by
    have := z.low
    have t' := Nat.one_lt_two_pow (show p ≠ 0 by have := s.pos;have := s.bound;omega)
    omega
  have f := red_eq wp z₀ (Nat.ModEq.sub_right (by omega) (by omega) c)
  have h : Hit n (red n (w-1)) (q-1) := by
    rw [f]
    exact z'.project (Nat.le_succ _) (by omega)
      ⟨z₀,(Nat.sub_le ..).trans z.val.2⟩
  have t₀ : Start (n+1) p q (w-1) := ⟨s.at_level,s.bound,s.pos,⟨wp,w₀.le⟩,w₀,
    w₁.symm ▸ k₀.dvd,h.lift g s.pos ⟨wp,w₀.le⟩⟩
  rw [a',←w₁]
  exact above _ ac t₀ k d d₁

end LogicUnity.CrossRepo.RealizeTapePointwise.Width

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.Start.patch_step
