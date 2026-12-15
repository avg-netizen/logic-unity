import LogicUnity.CrossRepo.AppTopLimit

/-! A bounded observation can certify an entire application tail. Arbitrarily
high observations for each finite fragment need not supply that certificate. -/
namespace LogicUnity.CrossRepo.AppObserver

open LaverFBridge AppRank

variable (S : LevelSystem)

/-- Application, read in all the finite tables. -/
def Application (x y : S.T) : Prop :=
  ∃ c, ∀ n, S.val n x = S.val n (S.dot y c)

theorem rises {x y : S.T} (h : Application S x y) {n : ℕ}
    (hx : S.val n x ≠ 0) (hy : S.val n y ≠ 0) :
    S.val n y < S.val n x := by
  obtain ⟨c,hc⟩ := h
  have e := hc n
  rw [S.val_dot] at e
  rcases S.fls n _ _ hy (S.bound n y) (S.bound n c) with z | lt
  · exact (hx (e.trans z)).elim
  · exact e.symm ▸ lt

/-- At one fixed observer the strict value increases along a fragment,
so the fragment cannot contain more nodes than the nonzero table slots. -/
theorem fragment_bound (f : ℕ → S.T) (a len n : ℕ)
    (h : ∀ i < len, Application S (f (a + (i+1))) (f (a+i)))
    (ha : ∀ i ≤ len, S.val n (f (a+i)) ≠ 0) :
    S.val n (f a) + len ≤ S.val n (f (a+len)) ∧ len + 1 < 2^n := by
  have grow : ∀ i ≤ len, S.val n (f a) + i ≤ S.val n (f (a+i)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_of_succ_le hi)
      have h2 := rises S (h i (by omega)) (ha (i+1) hi) (ha i (by omega))
      omega
  have h0 : S.val n (f a) ≠ 0 := by simpa using ha 0 (Nat.zero_le len)
  have hg := grow len le_rfl
  have hb := S.bound n (f (a+len))
  exact ⟨hg, by omega⟩

/-- A hypothetical bad application chain must escape every finite sensor
depth, repeatedly: every suffix has a zero at each specified coordinate. -/
theorem zero_on_each_tail (f : ℕ → S.T)
    (h : ∀ i, Application S (f (i+1)) (f i)) (a n : ℕ) :
    ∃ i, a ≤ i ∧ S.val n (f i) = 0 := by
  by_contra hh
  push Not at hh
  have x := fragment_bound S f a (2^n) n
    (fun i _ => by simpa [Nat.add_assoc] using h (a+i))
    (fun i _ => hh _ (by omega))
  omega

/-- Enough for well-foundedness of a guarded application relation: any
putative descending chain has one tail on which bounded witnesses suffice.
No uniform bound across the relation is needed. -/
theorem wf_of_tail_bounded {R : S.T → S.T → Prop}
    (sub : ∀ {x y}, R x y → Application S x y)
    (guard : ∀ f : ℕ → S.T, (∀ i, R (f (i+1)) (f i)) →
      ∃ a n, ∀ i, a ≤ i → ∃ k ≤ n, S.val k (f i) ≠ 0) :
    WellFounded R := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  intro ⟨f,h⟩
  obtain ⟨a,n,g⟩ := guard f h
  obtain ⟨i,hai,hz⟩ := zero_on_each_tail S f (fun i => sub (h i)) a n
  obtain ⟨k,hk,h'⟩ := g i hai
  exact h' (S.zero_below hz k hk)

/-- Independent of any bound or of totality of Laver's F, the literal
generator orbit has a sharp finite observation threshold. -/
theorem generator_prefix_observed_iff (len n : ℕ) :
    (∀ i ≤ len, laverLevels.val n (rT i) ≠ 0) ↔ len+1 < 2^n := by
  constructor
  · intro active
    exact (fragment_bound laverLevels rT 0 len n
      (fun i _ => ⟨.gen,fun _ => rfl⟩) (by simpa using active)).2
  · intro h i hi
    change evalL n (rT i) % 2^n ≠ 0
    have lt : i+1 < 2^n := by omega
    rw [evalL_rT _ _ lt.le, Nat.mod_eq_of_lt lt]
    omega

/-- Allow any observer above any preassigned floor. The generator orbit
still passes this guard on every single edge, giving an infinite descent. -/
def ArbitrarilyObserved (x y : LTerm) : Prop :=
  Application laverLevels x y ∧
    ∀ floor : ℕ, ∃ n ≥ floor, laverLevels.val n x ≠ 0 ∧ laverLevels.val n y ≠ 0

theorem no_wf_arbitrarily_observed : ¬ WellFounded ArbitrarilyObserved := by
  intro wf
  apply AppTopLimit.not_acc_of_generator_orbit rT _ (wf.apply (rT 0))
  intro i
  refine ⟨⟨.gen,fun _ => rfl⟩, ?_⟩
  intro floor
  let n := max (i+2) floor
  have hn : i+2 ≤ n := le_max_left _ _
  have hlt : i+2 < (2:ℕ)^n := by
    have hp : n < (2:ℕ)^n := Nat.lt_two_pow_self
    omega
  have active := (generator_prefix_observed_iff (i+1) n).mpr hlt
  exact ⟨n, le_max_right _ _, active _ le_rfl, active _ (by omega)⟩

end LogicUnity.CrossRepo.AppObserver

#print axioms LogicUnity.CrossRepo.AppObserver.fragment_bound
#print axioms LogicUnity.CrossRepo.AppObserver.zero_on_each_tail
#print axioms LogicUnity.CrossRepo.AppObserver.wf_of_tail_bounded
#print axioms LogicUnity.CrossRepo.AppObserver.generator_prefix_observed_iff
#print axioms LogicUnity.CrossRepo.AppObserver.no_wf_arbitrarily_observed
