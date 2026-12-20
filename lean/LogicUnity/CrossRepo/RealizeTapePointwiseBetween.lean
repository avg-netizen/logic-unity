import LogicUnity.CrossRepo.RealizeTapePointwiseTower

/-!
# The price of an intermediate dyadic jump

For consecutive towers q and q² and any x between 2q and q²
(excluding q²), a triple from 1 through x costs strictly more
than a triple from 1 through q². The first image at x forces the
image of q/2 above or at q². Cross q² along the image of a chain
returning to q, and apply the square bound at q².
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {x y n k : ℕ}

theorem tower_double (n : ℕ) : 2*tower n ≤ tower (n+1) := by
  rw [tower_succ]
  exact Nat.mul_le_mul_right _ (returns_tower n).lt

theorem tower_lt (n : ℕ) : tower n < tower (n+1) :=
  (show tower n < 2*tower n by have := (returns_tower n).lt;omega).trans_le (tower_double _)

/-- Skipping a tower gives a strict loss throughout this interval. -/
theorem Triple.between (h : Triple 1 x y) (d : x < y)
    (l : 2*tower n ≤ x) (u : x < tower (n+1)) : tower (n+2) < y := by
  let N := y+1
  have t : y < N := Nat.lt_succ_self _
  have r := returns_tower n
  have z := r.lt
  have a : tower n < x := by omega
  have b := a.trans (d.trans t)
  obtain ⟨f,c,g,m⟩ := (triple_iff (by omega) (d.trans t) t).mp h
  have v := m.trans_lt t
  have s : tower (n+1) ≤ actN N f (tower n - 1) := by
    obtain ⟨j,e,_⟩ := half_route n
    have p := Nat.two_pow_pos j
    have ij : 2^j ≤ tower n-1 := by omega
    have w := stretch (show actN N f 0 + x ≤ actN N f 1 by rw [actN_fix (by omega),g];omega)
      ((actN_mono N f (show 2^j ≤ x by omega)).trans_lt v)
    have k : tower (n+1) ≤ 2^j*x := by
      rw [tower_succ]
      apply le_trans _ (Nat.mul_le_mul_left _ l)
      rw [←Nat.mul_assoc,Nat.mul_comm _ 2,←e]
    exact le_trans (by omega : tower (n+1) ≤ actN N f (2^j)) (actN_mono N f ij)
  obtain ⟨i,j,ip,ij,jq,g₀,g₁,p⟩ := r.cross_at (g.trans_lt u) s
  obtain ⟨w,cw,_,e⟩ := (triple_iff (ij.trans (jq.trans b)) (jq.trans b) b).mp p
  let F := f.dot w
  have k : sigN N F = actN N f i := by unfold F;rw [sigN_app,cw]
  have fp : 0 < sigN N F := by
    rw [k]
    have a₀ := actN_mono N f ip
    omega
  have v' : actN N F (tower (n+1)) < y := by
    have h' : actN N f (tower n) < y :=
      (actN_strict_active a ((actN_mono N _ a.le).trans_lt v)).trans_eq m
    exact (actN_mono N F g₁).trans_lt (by unfold F;rw [actN_app,e];exact h')
  have sq : tower (n+1)*tower (n+1) ≤ actN N F (tower (n+1)) := by
    have j := (Slide.zero (tower (n+1))).square (returns_tower (n+1)) F
      (by simpa [tower] using k.trans_lt g₀)
      (by simpa using (actN_fix fp).trans_lt (Nat.two_pow_pos (2^(n+1))))
      (by simpa [tower] using v'.trans t)
    simpa only [tower,Nat.zero_add] using j
  rw [tower_succ (n+1)]
  exact sq.trans_lt v'

def Aligned (n : ℕ) : Prop := n = 2^n.log2

theorem aligned_iff : Aligned n ↔ ∃ k : ℕ, n = 2^k := by
  refine ⟨fun h => ⟨n.log2,h⟩,?_⟩
  rintro ⟨k,rfl⟩
  simp [Aligned]

theorem between_of_unaligned (a : 1 < 2^n) (h : ¬ Aligned n) :
    2*tower n.log2 ≤ 2^n ∧ 2^n < tower (n.log2+1) := by
  have z : n ≠ 0 := by rintro rfl;exact a.false
  have t : 2^n.log2 < n := lt_of_le_of_ne (Nat.log2_self_le z) (Ne.symm h)
  rw [tower,Nat.mul_comm,←pow_succ]
  exact ⟨Nat.pow_le_pow_right (by decide) t,
    Nat.pow_lt_pow_right (by decide) Nat.lt_log2_self⟩

theorem exact_square_iff (a : 1 < 2^n) :
    Triple 1 (2^n) (2^n*2^n) ↔ Aligned n := by
  constructor
  · intro t
    by_contra h
    obtain ⟨l,u⟩ := between_of_unaligned a h
    have p : 2^n < 2^n*2^n := by
      simpa using Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos n)
    have e := t.between p l u
    rw [tower_succ (n.log2+1)] at e
    exact e.not_ge (Nat.mul_le_mul u.le u.le)
  intro h
  obtain ⟨k,rfl⟩ := aligned_iff.mp h
  exact square_jump ⟨_,rfl⟩ (returns_tower k)

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Triple.between
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.exact_square_iff
