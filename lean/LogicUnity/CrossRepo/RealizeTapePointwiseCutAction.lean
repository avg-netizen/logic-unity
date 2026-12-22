import LogicUnity.CrossRepo.RealizeTapePointwiseCutWindow

/-!
# Exact one-point test for words with positive critical index

Every word with critical index strictly between zero and the
input can be replaced, for this image alone, by a word making the
input the first image of the critical index. The input and output
are unchanged. No infinite action or lifting hypothesis is used.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction

variable {s x y z c p n m N : ℕ} {f : LTerm}

theorem crosses_of_action (l : 0 < sigN N f) (u : sigN N f < s)
    (v : actN N f s < N) : PosCross s (actN N f s) := by
  obtain ⟨p,n,rfl,d⟩ := low_part (s:=s) (by omega)
  rcases Nat.eq_zero_or_pos p with rfl|e
  · rw [Nat.zero_add] at v u ⊢
    obtain ⟨p,k,rfl,a⟩ := low_part (s:=n) (by
      by_contra! g
      rw [show n=0 by omega,pow_zero] at u
      omega)
    apply (PosCross.power_min a).mpr
    have r := ((Scale.divides a).restrict (pow_le (Nat.le_succ k))).returns
    rw [show p+2^(k+1) = p+2^k+2^k by rw [pow_succ];omega]
    exact r.band f (actN_fix l) u v
  apply (PosCross.interval_min e d).mpr
  have r := returns_interval_iff.mpr ((pow_dvd_pow 2 (Nat.le_succ n)).trans d)
  have g := r.relative f u v
  rw [pow_succ]
  omega

theorem posCross_action (b : y < N) :
    PosCross s y ↔ ∃ f, 0 < sigN N f ∧ sigN N f < s ∧ actN N f s = y := by
  constructor
  · intro h
    have t := h.lt
    obtain ⟨c,l,u,a⟩ := posCross_iff.mp h
    obtain ⟨f,k,_,w⟩ := (triple_iff (u.trans (t.trans b)) (t.trans b) b).mp a
    exact ⟨f,l.trans_eq k.symm,k.trans_lt u,w⟩
  rintro ⟨f,l,u,rfl⟩
  exact crosses_of_action l u b

theorem pinned_below (h : ¬PosCross s (actN N f y)) (l : 0 < sigN N f)
    (u : sigN N f < s) (v : actN N f y < N) : y < s := by
  by_contra! e
  have w := actN_mono N f e
  exact h ((crosses_of_action l u (w.trans_lt v)).raise w)

theorem PosCross.transport (h : PosCross s y) (v : actN N f y < N) :
    PosCross (actN N f s) (actN N f y) := by
  have z : y < N := lt_of_not_ge fun g => v.ne (actN_sat g _)
  have b := h.lt
  obtain ⟨c,l,u,t⟩ := posCross_iff.mp h
  have i := (actN_mono N f (u.trans b).le).trans_lt v
  have p := (Nat.zero_le _).trans_lt
    (actN_strict_active l ((actN_mono N f l.le).trans_lt i))
  exact posCross_iff.mpr ⟨_,p,actN_strict_active u i,t.transport u b z v⟩

/-- Pull the cut back by taking the first input whose image
reaches it. A crossing there would give a crossing upstairs. -/
theorem preimage_cut {u x : ℕ}
    (l : actN N f u < s) (w : s ≤ actN N f x) (a : x < y)
    (v : actN N f y < N) (h : ¬PosCross s (actN N f y)) :
    ∃ r, u < r ∧ r ≤ x ∧ s ≤ actN N f r ∧
      (∀ i < r, actN N f i < s) ∧ ¬PosCross r y := by
  have t : ∃ i, s ≤ actN N f i := ⟨x,w⟩
  let r := Nat.find t
  have b : s ≤ actN N f r := Nat.find_spec t
  have e : r ≤ x := Nat.find_min' t w
  have k (i) (z : i < r) : actN N f i < s := lt_of_not_ge (Nat.find_min t z)
  refine ⟨r,lt_of_not_ge (fun d => l.not_ge (b.trans (actN_mono N f d))),e,b,k,?_⟩
  intro d
  have z : y < N := lt_of_not_ge fun g => v.ne (actN_sat g _)
  obtain ⟨c,i,j,g⟩ := posCross_iff.mp d
  have m := e.trans_lt a
  have p := (Nat.zero_le _).trans_lt (actN_strict_active i
    ((actN_mono N f (Nat.zero_le y)).trans_lt v))
  exact h ⟨_,p,k c j,_,b,actN_strict_active m ((actN_mono _ _ m.le).trans_lt v),
    g.transport j m z v⟩

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.posCross_action
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.preimage_cut
