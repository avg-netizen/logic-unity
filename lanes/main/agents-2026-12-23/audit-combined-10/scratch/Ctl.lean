import LogicUnity.CrossRepo.RoadWeakBaseHndSen
/-! Second reading of `RoadWeakBaseHnd*`: the statements in other words. -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.AudH
open LogicUnity.CrossRepo.WeakBase Hnd RCA0
variable {𝔐 : Model.{u}} [RCA0 𝔐]

/-- `MinAtB` in usual words: some c in C such that no c' in C is ≤ c at each place and < c at one place. -/
theorem minAtB_strict {D L : Set 𝔐.N} (l : Lin D L) {B : 𝔐.N} : MinAtB D L B ↔ ∀ y, ClosedB D L B y → ∀ C : Set 𝔐.N, C ∈ 𝔐.sets → (∃ c, c ∈ C) → (∀ c, c ∈ C → CopB D L B y c) →
    ∃ c, c ∈ C ∧ ¬ ∃ c', c' ∈ C ∧ (∀ p, p < len y → LexS L (ent c' p) (ent c p) ∨ ent c' p = ent c p) ∧ ∃ p, p < len y ∧ LexS L (ent c' p) (ent c p) := by
  have o := pw_lin l
  refine forall_congr' fun y => forall_congr' fun hy => forall_congr' fun C => forall_congr' fun hC => forall_congr' fun ne => forall_congr' fun sub => exists_congr fun c => and_congr_right fun hc => ?_
  have F {c : 𝔐.N} (h : c ∈ C) := (sub c h).tup
  have P {c p : 𝔐.N} (h : c ∈ C) (hp : p < len y) : ent c p ∈ Pw D L := (F h).dom p hp
  constructor
  · rintro H ⟨c', h', le, p, hp, lt⟩
    have e := H c' h' fun q hq k => by
      rcases le q hq with a | a
      · exact o.asymm (P hc hq) (P h' hq) (lexL.mpr k) (lexL.mpr a)
      · rw [a] at k; exact o.irr _ (P hc hq) (lexL.mpr k)
    rw [e] at lt; exact o.irr _ (P hc hp) (lexL.mpr lt)
  · intro H c' h' ge
    have le (p) (hp : p < len y) : LexS L (ent c' p) (ent c p) ∨ ent c' p = ent c p := by
      rcases o.tot _ _ (P h' hp) (P hc hp) with a | a | a
      · exact .inl (lexL.mp a)
      · exact .inr a
      · exact absurd (lexL.mp a) (ge p hp)
    refine seq_ext (F h').seq (F hc).seq ((F h').len.trans (F hc).len.symm) fun p hp => ?_
    have hp := (F h').len ▸ hp
    exact (le p hp).resolve_left fun q => H ⟨c', h', le, p, hp, q⟩

/-- How a copy goes down at each place while one exponent goes up: for exponents a' < a and b < b' (and b < a, b' < a') the tuple 0, ω^a', ω^a' + ω^b' is below 0, ω^a, ω^a + ω^b at the places 1 and 2.
So the places cannot be treated each by itself, as the seeds in N(X) can. -/
theorem down_up {L : Set 𝔐.N} {x y x' y' a b a' b' : 𝔐.N} (h1 : len x = 1 ∧ ent x 0 = a) (h2 : len y = 1 + 1 ∧ ent y 0 = a ∧ ent y 1 = b) (h1' : len x' = 1 ∧ ent x' 0 = a') (h2' : len y' = 1 + 1 ∧ ent y' 0 = a' ∧ ent y' 1 = b')
    (d : Less L a' a) (u : Less L b b') : LexS L x' x ∧ LexS L y' y ∧ Less L (ent y 1) (ent y' 1) := by
  have p1 : (0 : 𝔐.N) < 1 := by simpa using lt_succ_self (0 : 𝔐.N)
  have p2 : (0 : 𝔐.N) < 1 + 1 := p1.trans (lt_succ_self _)
  refine ⟨⟨0, h1.1 ▸ p1, zero_le, fun i h => absurd h (not_lt_zero i), .inr ⟨h1'.1 ▸ p1, ?_⟩⟩, ⟨0, h2.1 ▸ p2, zero_le, fun i h => absurd h (not_lt_zero i), .inr ⟨h2'.1 ▸ p2, ?_⟩⟩, ?_⟩
  · rw [h1.2, h1'.2]; exact d
  · rw [h2.2.1, h2'.2.1]; exact d
  · rw [h2.2.2, h2'.2.2]; exact u

/-- For closed sets of names in N(X) the statement has the same form (`MinCop`), word for word with copies of closed patterns and the order of names. -/
theorem minCop_at : MinCop 𝔐 ↔ ∀ D' L : Set 𝔐.N, WO D' L → ∀ D, AxD D → MinAt D' L D := Iff.rfl

#print axioms minAtB_strict
#print axioms down_up
#print axioms min_fix
#print axioms lea_iff_fst
#print axioms lis_iff_fst
#print axioms fst_prv
#print axioms fstL_prv
#print axioms leaF_prv
#print axioms pw_prv
#print axioms minN_prv
#print axioms minBN_prv
#print axioms leaN_prv
#print axioms cmpN_prv
#print axioms occN_prv
#print axioms cmpPN_prv
#print axioms minB_iff
#print axioms min0_iff
#print axioms minB_fix
#print axioms minB_prv
#print axioms leaFB_iff
#print axioms pw_iff
#print axioms all_fix
end LogicUnity.CrossRepo.WeakBase.AudH
