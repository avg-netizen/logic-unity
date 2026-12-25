import LogicUnity.CrossRepo.RoadCrossRootMainMeasPclRep

/-!
# The first choice of exponents

A letter is ω^(ω^f), and x^m = y for m = ω^(ω^j) says f(y) = f(x) + ω^j with f(m) = j < ω. So the facts about letters are facts about increasing sequences of ordinals f
and the relation P(x, m, y): f(m) = j < ω and f(y) = f(x) + ω^j.

`greedy`: given a sequence f with first value 0, let g be chosen from left to right: if P(x, m, a) for earlier x, m, then g(a) = g(x) + ω^(g(m)); otherwise g(a) = L + 1
for the largest L among g(b) + 1 for earlier b and g(z) + ω^(g(m)) for earlier z, m with P(a, m, y) and not P(z, m, y) for some y. **Then g has the same facts as f, and
g ≤ f everywhere.** So g is the least sequence with these facts.
-/

namespace LogicUnity.CrossRepo.MainMeasFrl
open Ordinal
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)

set_option autoImplicit false

universe u

/-! ### Sums with a last term ω^j -/

section
variable {x y z : Ordinal.{u}} {i j : ℕ}

theorem W_lt (l : i < j) : W.{u} i < W j := by rw [W, W]; exact pow_lt_pow_right₀ one_lt_omega0 l

theorem absorb (l : y < W.{u} j) : y + W j = W j := by
  have : IsPrincipal (· + ·) (W.{u} j) := by
    have := isPrincipal_add_omega0_opow (j : Ordinal.{u})
    rwa [opow_natCast] at this
  exact add_of_omega0_opow_le (a := y) (b := (j : Ordinal.{u})) (by rwa [opow_natCast]) (by rw [opow_natCast]; exact le_rfl)

theorem same_sum (l : x ≤ y) (l' : y < x + W j) : y + W j = x + W j := by
  obtain ⟨d, rfl⟩ := exists_add_of_le l
  rw [add_assoc, absorb (lt_of_add_lt_add_left l')]

theorem lower_sum (l : i < j) (l' : y < x + W.{u} j) : y + W i < x + W j := by
  rcases le_total x y with c | c
  · obtain ⟨d, rfl⟩ := exists_add_of_le c
    rw [add_assoc]
    refine add_lt_add_right ?_ x
    have := isPrincipal_add_omega0_opow (j : Ordinal.{u}) 
    rw [opow_natCast] at this
    exact this (lt_of_add_lt_add_left l') (W_lt l)
  · exact (add_le_add_left c _).trans_lt (add_lt_add_right (W_lt l) x)

theorem last_exp (e : x + W.{u} i = z + W j) : i = j := by
  rcases lt_trichotomy i j with c | c | c
  · exact absurd e (lower_sum c (by rw [← e]; exact lt_add_of_pos_right _ (W_pos i))).ne
  · exact c
  · exact absurd e.symm (lower_sum c (by rw [e]; exact lt_add_of_pos_right _ (W_pos j))).ne

theorem nat_W (n : ℕ) : (n : Ordinal.{u}) < W n := by
  cases n with
  | zero => rw [W, pow_zero]; exact_mod_cast one_pos
  | succ n =>
    refine (natCast_lt_omega0 _).trans_le ?_
    rw [W, pow_succ']
    exact le_mul_of_one_le_right' (Order.one_le_iff_pos.mpr (W_pos n))

theorem W_z : W.{u} 0 = 1 := pow_zero _

theorem succ_sum {L : Ordinal.{u}} (e : L + 1 = x + W j) : j = 0 := last_exp (i := 0) (by rw [W_z]; exact e) |>.symm

end

/-! ### The greedy choice -/

section
variable (Λ : ℕ → Prop) (P : ℕ → ℕ → ℕ → Prop) (o : ℕ)

/-- The sequence f on the places Λ has the facts P. -/
structure Real (f : ℕ → Ordinal.{u}) : Prop where
  zero : f o = 0
  mono : ∀ a b, Λ a → Λ b → a < b → f a < f b
  pw : ∀ x m y, Λ x → Λ m → Λ y → (P x m y ↔ ∃ j : ℕ, f m = j ∧ f y = f x + W j)

/-- g is the choice from left to right. `ln m` is the number g m, if g m is finite. -/
structure Greedy (g : ℕ → Ordinal.{u}) (ln : ℕ → ℕ) : Prop where
  zero : g o = 0
  fin : ∀ m, Λ m → ∀ j : ℕ, g m = j → ln m = j
  step : ∀ a, Λ a → a ≠ o → (∃ x m, Λ x ∧ Λ m ∧ x < a ∧ m < a ∧ P x m a ∧ g a = g x + W (ln m)) ∨
    ((∀ x m, Λ x → Λ m → x < a → m < a → ¬ P x m a) ∧ ∃ L, g a = L + 1 ∧ (∀ b, Λ b → b < a → g b + 1 ≤ L) ∧
      (∀ z m y, Λ z → Λ m → Λ y → z < a → m < a → P a m y → ¬ P z m y → g z + W (ln m) ≤ L) ∧
      ((∃ b, Λ b ∧ b < a ∧ L = g b + 1) ∨ ∃ z m y, Λ z ∧ Λ m ∧ Λ y ∧ z < a ∧ m < a ∧ P a m y ∧ ¬ P z m y ∧ L = g z + W (ln m)))

variable {Λ P o} {f g : ℕ → Ordinal.{u}} {ln : ℕ → ℕ}

theorem Real.lt_iff (F : Real Λ P o f) {a b : ℕ} (ha : Λ a) (hb : Λ b) : f a < f b ↔ a < b := by
  refine ⟨fun l => ?_, F.mono a b ha hb⟩
  by_contra c
  rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | rfl
  · exact lt_asymm l (F.mono b a hb ha c)
  · exact lt_irrefl _ l

/-- The parts of a power stand before it. -/
theorem Real.before (F : Real Λ P o f) {x m y : ℕ} (hx : Λ x) (hm : Λ m) (hy : Λ y) (p : P x m y) : x < y ∧ m < y := by
  obtain ⟨j, e1, e2⟩ := (F.pw x m y hx hm hy).mp p
  rw [← F.lt_iff hx hy, ← F.lt_iff hm hy, e1, e2]
  exact ⟨lt_add_of_pos_right _ (W_pos j), (nat_W j).trans_le le_add_self⟩

/-- If the second base does not work, it is far below. -/
theorem Real.far (F : Real Λ P o f) {z a m y j : ℕ} (hz : Λ z) (ha : Λ a) (hm : Λ m) (hy : Λ y) (l : z < a) (p : P a m y) (np : ¬ P z m y) (e : f m = j) :
    f z + W j ≤ f a ∧ m < a := by
  obtain ⟨i, e1, e2⟩ := (F.pw a m y ha hm hy).mp p
  obtain rfl : i = j := by exact_mod_cast e1.symm.trans e
  have : f z + W i ≤ f a := by
    by_contra c
    exact np ((F.pw z m y hz hm hy).mpr ⟨i, e, e2.trans (same_sum (F.mono z a hz ha l).le (not_le.mp c))⟩)
  refine ⟨this, (F.lt_iff hm ha).mp ?_⟩
  rw [e]; exact ((nat_W i).trans_le le_add_self).trans_le this

/-- If two bases work, they are close. -/
theorem Real.near (F : Real Λ P o f) {z a m y j : ℕ} (hz : Λ z) (ha : Λ a) (hm : Λ m) (hy : Λ y) (p : P z m y) (e : f m = j) (l : a < y) :
    f a < f z + W j := by
  obtain ⟨i, e1, e2⟩ := (F.pw z m y hz hm hy).mp p
  obtain rfl : i = j := by exact_mod_cast e1.symm.trans e
  rw [← e2]; exact F.mono a y ha hy l

/-- **What holds for the places below N.** -/
structure Upto (Λ : ℕ → Prop) (P : ℕ → ℕ → ℕ → Prop) (f g : ℕ → Ordinal.{u}) (ln : ℕ → ℕ) (N : ℕ) : Prop where
  le : ∀ a < N, Λ a → g a ≤ f a
  mono : ∀ a b, Λ a → Λ b → a < b → b < N → g a < g b
  far : ∀ z a m y, Λ z → Λ a → Λ m → Λ y → z < a → a < N → P a m y → ¬ P z m y → g z + W (ln m) ≤ g a
  near : ∀ z a m y, Λ z → Λ a → Λ m → Λ y → z < a → a < N → m < N → P z m y → P a m y → g a < g z + W (ln m)

theorem Upto.succ (F : Real Λ P o f) (ho : Λ o) (G : Greedy Λ P o g ln) {N : ℕ} (U : Upto Λ P f g ln N) : Upto Λ P f g ln (N+1) := by
  by_cases hN : Λ N
  swap
  · have ne {a : ℕ} (ha : Λ a) (l : a < N+1) : a < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp l) fun e => hN (e ▸ ha)
    exact ⟨fun a l ha => U.le a (ne ha l) ha, fun a b ha hb l lb => U.mono a b ha hb l (ne hb lb), fun z a m y hz ha hm hy l la => U.far z a m y hz ha hm hy l (ne ha la),
      fun z a m y hz ha hm hy l la lm => U.near z a m y hz ha hm hy l (ne ha la) (ne hm lm)⟩
  -- the numbers of the marks that occur
  have mk {x m y : ℕ} (hx : Λ x) (hm : Λ m) (hy : Λ y) (p : P x m y) : ∃ j : ℕ, f m = j := by
    obtain ⟨j, e, -⟩ := (F.pw x m y hx hm hy).mp p; exact ⟨j, e⟩
  have fl {m j : ℕ} (hm : Λ m) (l : g m ≤ f m) (e : f m = j) : g m = ln m ∧ ln m ≤ j := by
    obtain ⟨i, hi⟩ := lt_omega0.mp ((l.trans_eq e).trans_lt (natCast_lt_omega0 j))
    have := G.fin m hm i hi
    refine ⟨by rw [this]; exact hi, ?_⟩
    rw [this]; rw [hi, e] at l; exact_mod_cast l
  have ml {m k i j : ℕ} (hm : Λ m) (hk : Λ k) (lm : m < N) (lk : k < N) (em : f m = i) (ek : f k = j) : (ln k < ln m ↔ j < i) ∧ (ln k = ln m ↔ j = i) := by
    have e1 := (fl hm (U.le m lm hm) em).1
    have e2 := (fl hk (U.le k lk hk) ek).1
    have a1 : j < i ↔ k < m := by rw [← F.lt_iff hk hm, em, ek, Nat.cast_lt]
    have a2 : i < j ↔ m < k := by rw [← F.lt_iff hm hk, em, ek, Nat.cast_lt]
    have b1 (l : k < m) : ln k < ln m := by have := U.mono k m hk hm l lm; rw [e1, e2] at this; exact_mod_cast this
    have b2 (l : m < k) : ln m < ln k := by have := U.mono m k hm hk l lk; rw [e1, e2] at this; exact_mod_cast this
    rcases lt_trichotomy k m with c | rfl | c
    · have := b1 c; have := a1.mpr c; omega
    · obtain rfl : i = j := by exact_mod_cast em.symm.trans ek
      omega
    · have := b2 c; have := a2.mpr c; omega
  -- the two cases for N
  have step : g N ≤ f N ∧ (∀ b, Λ b → b < N → g b < g N) ∧ (∀ z m y, Λ z → Λ m → Λ y → z < N → P N m y → ¬ P z m y → g z + W (ln m) ≤ g N) ∧
      ∀ z m y, Λ z → Λ m → Λ y → z < N → m < N → P z m y → P N m y → g N < g z + W (ln m) := by
    by_cases eo : N = o
    · subst eo
      have no {z : ℕ} (hz : Λ z) (l : z < N) : False := by
        have := F.mono z N hz hN l
        rw [F.zero] at this; exact not_lt_zero this
      exact ⟨by rw [G.zero]; exact zero_le, fun b hb l => (no hb l).elim, fun z _ _ hz _ _ l => (no hz l).elim, fun z _ _ hz _ _ l => (no hz l).elim⟩
    rcases G.step N hN eo with ⟨x, k, hx, hk, lx, lk, p, eg⟩ | ⟨no, L, eg, L1, L2, L3⟩
    · -- the value is forced
      obtain ⟨c, ec, ef⟩ := (F.pw x k N hx hk hN).mp p
      obtain ⟨gk, lkc⟩ := fl hk (U.le k lk hk) ec
      have same {z : ℕ} (hz : Λ z) (l1 : x ≤ z) (l2 : z < N) : f z + W c = f N ∧ g z + W (ln k) = g N := by
        rcases Nat.lt_or_eq_of_le l1 with l1 | rfl
        swap
        · exact ⟨ef.symm, eg.symm⟩
        have e1 := same_sum (F.mono x z hx hz l1).le (F.near hx hz hk hN p ec l2)
        have p' : P z k N := (F.pw z k N hz hk hN).mpr ⟨c, ec, ef.trans e1.symm⟩
        exact ⟨e1.trans ef.symm, (same_sum (U.mono x z hx hz l1 l2).le (U.near x z k N hx hz hk hN l1 l2 lk p p')).trans eg.symm⟩
      refine ⟨?_, fun b hb l => ?_, fun z m y hz hm hy l q nq => ?_, fun z m y hz hm hy l lm q q' => ?_⟩
      · rw [eg, ef]
        refine add_le_add (U.le x lx hx) ?_
        rcases Nat.lt_or_eq_of_le lkc with l | l
        exacts [(W_lt l).le, by rw [l]]
      · rcases Nat.lt_or_ge b x with c1 | c1
        · exact (U.mono b x hb hx c1 lx).trans (by rw [eg]; exact lt_add_of_pos_right _ (W_pos _))
        · rw [← (same hb c1 l).2]; exact lt_add_of_pos_right _ (W_pos _)
      · obtain ⟨i, ei⟩ := mk hN hm hy q
        obtain ⟨fr, lm⟩ := F.far hz hN hm hy l q nq ei
        have cmp := ml hm hk lm lk ei ec
        rcases Nat.lt_or_ge z x with c1 | c1
        · rcases Nat.lt_or_ge c i with c2 | c2
          · -- the constraint is one for x
            have e3 : f N + W i = f x + W i := by
              refine same_sum (by rw [ef]; exact le_self_add) ?_
              rw [ef]; exact add_lt_add_right (W_lt c2) _
            obtain ⟨i', e4, e5⟩ := (F.pw N m y hN hm hy).mp q
            obtain rfl : i' = i := by exact_mod_cast e4.symm.trans ei
            have qx : P x m y := (F.pw x m y hx hm hy).mpr ⟨i', ei, e5.trans e3⟩
            exact (U.far z x m y hz hx hm hy c1 lx qx nq).trans (by rw [eg]; exact le_self_add)
          · rw [eg]
            refine add_le_add (U.mono z x hz hx c1 lx).le ?_
            have : ln m ≤ ln k := by
              rcases Nat.lt_or_eq_of_le c2 with c2 | c2
              · by_contra c; have := cmp.1.mp (not_le.mp c); omega
              · exact (cmp.2.mpr c2.symm).ge
            rcases Nat.lt_or_eq_of_le this with l | l
            exacts [(W_lt l).le, by rw [l]]
        · obtain ⟨s1, s2⟩ := same hz c1 l
          have : i ≤ c := by
            by_contra d
            have d := W_lt.{u} (not_le.mp d)
            rw [← s1] at fr
            exact absurd fr (not_le.mpr (add_lt_add_right d _))
          rw [← s2]
          refine add_le_add le_rfl ?_
          have : ln m ≤ ln k := by
            rcases Nat.lt_or_eq_of_le this with c2 | c2
            · by_contra c; have := cmp.1.mp (not_le.mp c); omega
            · exact (cmp.2.mpr c2.symm).ge
          rcases Nat.lt_or_eq_of_le this with l | l
          exacts [(W_lt l).le, by rw [l]]
      · obtain ⟨i, ei⟩ := mk hz hm hy q
        have cmp := ml hm hk lm lk ei ec
        have nr := F.near hz hN hm hy q ei (F.before hN hm hy q').1
        -- a base w ≥ z of N
        obtain ⟨w, hw, w1, w2, w3⟩ : ∃ w, Λ w ∧ z ≤ w ∧ x ≤ w ∧ w < N := by
          rcases le_total z x with c1 | c1
          exacts [⟨x, hx, c1, le_rfl, lx⟩, ⟨z, hz, le_rfl, c1, l⟩]
        obtain ⟨s1, s2⟩ := same hw w2 w3
        have ci : c < i := by
          by_contra d
          have : W.{u} i ≤ W c := by
            rcases Nat.lt_or_eq_of_le (not_lt.mp d) with d | d
            exacts [(W_lt d).le, by rw [d]]
          rw [← s1] at nr
          refine absurd nr (not_lt.mpr (add_le_add ?_ this))
          rcases Nat.lt_or_eq_of_le w1 with w1 | rfl
          exacts [(F.mono z w hz hw w1).le, le_rfl]
        rw [← s2]
        refine lower_sum (cmp.1.mpr ci) ?_
        rcases Nat.lt_or_eq_of_le w1 with w1 | rfl
        swap
        · exact lt_add_of_pos_right _ (W_pos _)
        have near_w := F.near hz hw hm hy q ei (w3.trans (F.before hN hm hy q').1)
        refine U.near z w m y hz hw hm hy w1 w3 lm q ((F.pw w m y hw hm hy).mpr ⟨i, ei, ?_⟩)
        obtain ⟨i', e4, e5⟩ := (F.pw z m y hz hm hy).mp q
        obtain rfl : i' = i := by exact_mod_cast e4.symm.trans ei
        exact e5.trans (same_sum (F.mono z w hz hw w1).le near_w).symm
    · -- the value is free
      have oN : o < N := by
        by_contra c
        have := F.mono N o hN ho (lt_of_le_of_ne (not_lt.mp c) eo)
        rw [F.zero] at this; exact not_lt_zero this
      have far {z m y : ℕ} (hz : Λ z) (hm : Λ m) (hy : Λ y) (l : z < N) (q : P N m y) (nq : ¬ P z m y) : m < N ∧ g z + W (ln m) ≤ L ∧ g z + W (ln m) < f N := by
        obtain ⟨i, ei⟩ := mk hN hm hy q
        obtain ⟨fr, lm⟩ := F.far hz hN hm hy l q nq ei
        obtain ⟨-, le⟩ := fl hm (U.le m lm hm) ei
        refine ⟨lm, L2 z m y hz hm hy l lm q nq, ?_⟩
        have e1 : g z + W (ln m) ≤ f z + W i := by
          refine add_le_add (U.le z l hz) ?_
          rcases Nat.lt_or_eq_of_le le with l | l
          exacts [(W_lt l).le, by rw [l]]
        refine e1.trans_lt (lt_of_le_of_ne fr fun e => no z m hz hm l lm ((F.pw z m N hz hm hN).mpr ⟨i, ei, e.symm⟩))
      have LN : L < f N := by
        rcases L3 with ⟨b, hb, lb, rfl⟩ | ⟨z, m, y, hz, hm, hy, lz, lm, q, nq, rfl⟩
        · have a1 : f b + 1 ≤ f N := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (F.mono b N hb hN lb)
          refine (add_le_add_left (U.le b lb hb) 1).trans_lt (lt_of_le_of_ne a1 fun e => ?_)
          exact no b o hb ho lb oN ((F.pw b o N hb ho hN).mpr ⟨0, by rw [F.zero, Nat.cast_zero], by rw [W_z]; exact e.symm⟩)
        · exact (far hz hm hy lz q nq).2.2
      have gL : L < g N := by rw [eg, ← Order.succ_eq_add_one]; exact Order.lt_succ L
      refine ⟨?_, fun b hb l => ?_, fun z m y hz hm hy l q nq => ((far hz hm hy l q nq).2.1).trans gL.le, fun z m y hz hm hy l lm q q' => ?_⟩
      · rw [eg, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt LN
      · exact ((lt_add_of_pos_right _ one_pos).trans_le (L1 b hb l)).trans gL
      · obtain ⟨i, ei⟩ := mk hz hm hy q
        have nr := F.near hz hN hm hy q ei (F.before hN hm hy q').1
        have i0 : 0 < i := by
          by_contra c
          obtain rfl : i = 0 := by omega
          rw [W_z] at nr
          have := F.mono z N hz hN l
          rw [← Order.succ_eq_add_one, Order.lt_succ_iff] at nr
          exact absurd this (not_lt.mpr nr)
        have om0 : ln o = 0 := G.fin o ho 0 (by rw [G.zero, Nat.cast_zero])
        have m0 : 0 < ln m := by
          have := (ml hm ho lm oN ei (j := 0) (by rw [F.zero, Nat.cast_zero])).1.mpr i0
          rwa [om0] at this
        have up {t : Ordinal.{u}} (h : t < g z + W (ln m)) : t + 1 < g z + W (ln m) := by
          have := lower_sum m0 h
          rwa [W_z] at this
        rw [eg]
        refine up ?_
        have on {b : ℕ} (hb : Λ b) (l1 : z ≤ b) (lb : b < N) : g b < g z + W (ln m) := by
          rcases Nat.lt_or_eq_of_le l1 with l1 | rfl
          swap
          · exact lt_add_of_pos_right _ (W_pos _)
          refine U.near z b m y hz hb hm hy l1 lb lm q ((F.pw b m y hb hm hy).mpr ⟨i, ei, ?_⟩)
          obtain ⟨i', e4, e5⟩ := (F.pw z m y hz hm hy).mp q
          obtain rfl : i' = i := by exact_mod_cast e4.symm.trans ei
          exact e5.trans (same_sum (F.mono z b hz hb l1).le (F.near hz hb hm hy q ei (lb.trans (F.before hN hm hy q').1))).symm
        rcases L3 with ⟨b, hb, lb, rfl⟩ | ⟨z', m', y', hz', hm', hy', lz, lm', q1, nq, rfl⟩
        · refine up ?_
          rcases le_total z b with c1 | c1
          · exact on hb c1 lb
          · rcases Nat.lt_or_eq_of_le c1 with c1 | rfl
            · exact (U.mono b z hb hz c1 l).trans (lt_add_of_pos_right _ (W_pos _))
            · exact lt_add_of_pos_right _ (W_pos _)
        · obtain ⟨i', ei'⟩ := mk hN hm' hy' q1
          obtain ⟨fr, -⟩ := F.far hz' hN hm' hy' lz q1 nq ei'
          have cmp := ml hm hm' lm lm' ei ei'
          have gz {hz'' : Λ z'} : g z' < g z + W (ln m) := by
            rcases le_total z z' with c1 | c1
            · exact on hz' c1 lz
            · rcases Nat.lt_or_eq_of_le c1 with c1 | rfl
              · exact (U.mono z' z hz' hz c1 l).trans (lt_add_of_pos_right _ (W_pos _))
              · exact lt_add_of_pos_right _ (W_pos _)
          rcases Nat.lt_or_ge i' i with c1 | c1
          · exact lower_sum (cmp.1.mpr c1) (gz (hz'' := hz'))
          · -- the constraint is one for z
            have Wi : W.{u} i ≤ W i' := by
              rcases Nat.lt_or_eq_of_le c1 with d | d
              exacts [(W_lt d).le, by rw [d]]
            have zz : z' < z := by
              by_contra d
              refine absurd (fr.trans_lt nr) (not_lt.mpr (add_le_add ?_ Wi))
              rcases Nat.lt_or_eq_of_le (not_lt.mp d) with d | rfl
              exacts [(F.mono z z' hz hz' d).le, le_rfl]
            have qz : P z m' y' := by
              obtain ⟨i2, e4, e5⟩ := (F.pw N m' y' hN hm' hy').mp q1
              obtain rfl : i2 = i' := by exact_mod_cast e4.symm.trans ei'
              exact (F.pw z m' y' hz hm' hy').mpr ⟨i2, ei', e5.trans (same_sum (F.mono z N hz hN l).le (nr.trans_le (add_le_add le_rfl Wi)))⟩
            exact (U.far z' z m' y' hz' hz hm' hy' zz l qz nq).trans_lt (lt_add_of_pos_right _ (W_pos _))
  obtain ⟨s1, s2, s3, s4⟩ := step
  have le' : ∀ a < N+1, Λ a → g a ≤ f a := fun a l ha => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp l) with l | rfl
    exacts [U.le a l ha, s1]
  have mono' : ∀ a b, Λ a → Λ b → a < b → b < N+1 → g a < g b := fun a b ha hb l lb => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lb) with lb | rfl
    exacts [U.mono a b ha hb l lb, s2 a ha l]
  refine ⟨le', mono', fun z a m y hz ha hm hy l la q nq => ?_, fun z a m y hz ha hm hy l la lm q q' => ?_⟩
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp la) with la | rfl
    exacts [U.far z a m y hz ha hm hy l la q nq, s3 z m y hz hm hy l q nq]
  · rcases Nat.lt_or_ge m a with c | c
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp la) with la | rfl
      exacts [U.near z a m y hz ha hm hy l la (c.trans la) q q', s4 z m y hz hm hy l c q q']
    · -- the mark is not below a, so a is finite
      obtain ⟨i, ei⟩ := mk hz hm hy q
      have e1 := (fl hm (le' m lm hm) ei).1
      have : g a ≤ g m := by
        rcases Nat.lt_or_eq_of_le c with c | rfl
        exacts [(mono' a m ha hm c lm).le, le_rfl]
      exact (this.trans_eq e1).trans_lt ((nat_W _).trans_le le_add_self)

/-- **The choice from left to right is the least sequence with the facts of f.** -/
theorem greedy (F : Real Λ P o f) (ho : Λ o) (G : Greedy Λ P o g ln) : Real Λ P o g ∧ ∀ a, Λ a → g a ≤ f a := by
  have U : ∀ N, Upto Λ P f g ln N := by
    intro N
    induction N with
    | zero => exact ⟨fun _ l => absurd l (Nat.not_lt_zero _), fun _ _ _ _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ _ _ _ _ _ _ _ l => absurd l (Nat.not_lt_zero _),
        fun _ _ _ _ _ _ _ _ _ l => absurd l (Nat.not_lt_zero _)⟩
    | succ N ih => exact ih.succ F ho G
  have le (a : ℕ) (ha : Λ a) : g a ≤ f a := (U (a+1)).le a (Nat.lt_succ_self a) ha
  have mono (a b : ℕ) (ha : Λ a) (hb : Λ b) (l : a < b) : g a < g b := (U (b+1)).mono a b ha hb l (Nat.lt_succ_self b)
  have mi {a b : ℕ} (ha : Λ a) (hb : Λ b) : g a < g b ↔ a < b := by
    refine ⟨fun l => ?_, mono a b ha hb⟩
    by_contra c
    rcases Nat.lt_or_eq_of_le (not_lt.mp c) with c | rfl
    · exact lt_asymm l (mono b a hb ha c)
    · exact lt_irrefl _ l
  have inj {a b : ℕ} (ha : Λ a) (hb : Λ b) (e : g a = g b) : a = b := by
    rcases lt_trichotomy a b with c | c | c
    · exact absurd e (mono a b ha hb c).ne
    · exact c
    · exact absurd e.symm (mono b a hb ha c).ne
  have ln_of {x m y : ℕ} (hx : Λ x) (hm : Λ m) (hy : Λ y) (p : P x m y) : g m = ln m := by
    obtain ⟨j, e, -⟩ := (F.pw x m y hx hm hy).mp p
    obtain ⟨i, hi⟩ := lt_omega0.mp (((le m hm).trans_eq e).trans_lt (natCast_lt_omega0 j))
    rw [G.fin m hm i hi]; exact hi
  -- a second base gives the same value
  have two {x x' m y : ℕ} (hx : Λ x) (hx' : Λ x') (hm : Λ m) (hy : Λ y) (p : P x m y) (p' : P x' m y) : g x + W (ln m) = g x' + W (ln m) := by
    have go {x x' : ℕ} (hx : Λ x) (hx' : Λ x') (p : P x m y) (p' : P x' m y) (l : x < x') : g x + W (ln m) = g x' + W (ln m) :=
      (same_sum (mono x x' hx hx' l).le ((U (x' + m + 1)).near x x' m y hx hx' hm hy l (by omega) (by omega) p p')).symm
    rcases lt_trichotomy x x' with c | rfl | c
    exacts [go hx hx' p p' c, rfl, (go hx' hx p' p c).symm]
  refine ⟨⟨G.zero, mono, fun x m y hx hm hy => ⟨fun p => ?_, ?_⟩⟩, le⟩
  · refine ⟨ln m, ln_of hx hm hy p, ?_⟩
    obtain ⟨lx, lm⟩ := F.before hx hm hy p
    have yo : y ≠ o := by
      rintro rfl
      have := F.mono x y hx hy lx
      rw [F.zero] at this; exact not_lt_zero this
    rcases G.step y hy yo with ⟨x', m', hx', hm', -, -, p', e⟩ | ⟨no, -⟩
    · obtain ⟨j, e1, e2⟩ := (F.pw x m y hx hm hy).mp p
      obtain ⟨j', e1', e2'⟩ := (F.pw x' m' y hx' hm' hy).mp p'
      obtain rfl := last_exp (e2.symm.trans e2')
      obtain rfl : m = m' := by
        have e3 := e1.trans e1'.symm
        rcases lt_trichotomy m m' with c | c | c
        · exact absurd e3 (F.mono m m' hm hm' c).ne
        · exact c
        · exact absurd e3.symm (F.mono m' m hm' hm c).ne
      rw [e]; exact two hx' hx hm hy p' p
    · exact absurd p (no x m hx hm lx lm)
  · rintro ⟨j, e1, e2⟩
    have lx : x < y := (mi hx hy).mp (by rw [e2]; exact lt_add_of_pos_right _ (W_pos j))
    have lm : m < y := (mi hm hy).mp (by rw [e1, e2]; exact (nat_W j).trans_le le_add_self)
    have ej := G.fin m hm j e1
    have yo : y ≠ o := by
      rintro rfl
      rw [G.zero] at e2
      exact ((W_pos.{u} j).trans_le le_add_self).ne e2
    rcases G.step y hy yo with ⟨x', m', hx', hm', lx', -, p', e⟩ | ⟨-, L, eg, L1, -⟩
    · have q := last_exp (e.symm.trans e2)
      obtain rfl : m' = m := inj hm' hm (by rw [ln_of hx' hm' hy p', q, e1])
      by_contra np
      rcases Nat.lt_or_ge x x' with c | c
      · have := (U (x'+1)).far x x' m' y hx hx' hm hy c (Nat.lt_succ_self _) p' np
        rw [ej, ← e2] at this
        exact absurd (mono x' y hx' hy lx') (not_lt.mpr this)
      · refine np ((F.pw x m' y hx hm hy).mpr ?_)
        obtain ⟨i, e3, e4⟩ := (F.pw x' m' y hx' hm hy).mp p'
        refine ⟨i, e3, ?_⟩
        rcases Nat.lt_or_eq_of_le c with c | rfl
        · exact e4.trans (same_sum (F.mono x' x hx' hx c).le (F.near hx' hx hm hy p' e3 lx)).symm
        · exact e4
    · exfalso
      have j0 := succ_sum (eg.symm.trans e2)
      subst j0
      rw [W_z] at e2
      have := L1 x hx lx
      rw [← e2, eg, ← Order.succ_eq_add_one] at this
      exact absurd (Order.lt_succ L) (not_lt.mpr this)

end

end LogicUnity.CrossRepo.MainMeasFrl
