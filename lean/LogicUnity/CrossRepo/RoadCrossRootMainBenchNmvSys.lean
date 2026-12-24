import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpProg

/-!
# Systems of exponents

Let h : ℕ → ℕ be strictly increasing. A system `Sys` asks for numbers v 0 < … < v (R-1) with finitely many conditions h (v a) = v b, v a = n and n ≤ h (v a).

* `sol_least`: **a system with a solution has a least one**, since the solutions are closed under the minimum.
* `sol_bound`: if the constants are bounded, a solvable system has a solution below a bound that depends only on R, and that is computable if h is.
* `sys_prog`: **so for computable h a program decides whether a system has a solution, and finds the least one.**
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false

/-- The number R, the pairs, the values, the lower bounds. -/
abbrev Sys := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- v solves the system. -/
def Sol (h : ℕ → ℕ) (s : Sys) (v : ℕ → ℕ) : Prop := (∀ i < s.1, ∀ j < s.1, i < j → v i < v j) ∧ (∀ p ∈ s.2.1, p.1 < s.1 ∧ p.2 < s.1 ∧ h (v p.1) = v p.2) ∧
  (∀ p ∈ s.2.2.1, p.1 < s.1 ∧ v p.1 = p.2) ∧ ∀ p ∈ s.2.2.2, p.1 < s.1 ∧ p.2 ≤ h (v p.1)

/-- The constants are at most K. -/
def Low (K : ℕ) (s : Sys) : Prop := (∀ p ∈ s.2.2.1, p.2 ≤ K) ∧ ∀ p ∈ s.2.2.2, p.2 ≤ K

section
variable {h : ℕ → ℕ} (hh : StrictMono h) {s : Sys}
include hh

theorem sol_min {v w : ℕ → ℕ} (a : Sol h s v) (b : Sol h s w) : Sol h s fun i => min (v i) (w i) := by
  have m (x y : ℕ) : h (min x y) = min (h x) (h y) := hh.monotone.map_min
  refine ⟨fun i hi j hj l => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have := a.1 i hi j hj l; have := b.1 i hi j hj l; dsimp only; omega
  · obtain ⟨h1, h2, h3⟩ := a.2.1 p hp
    exact ⟨h1, h2, by dsimp only; rw [m, h3, (b.2.1 p hp).2.2]⟩
  · obtain ⟨h1, h3⟩ := a.2.2.1 p hp
    exact ⟨h1, by dsimp only; rw [h3, (b.2.2.1 p hp).2, min_self]⟩
  · obtain ⟨h1, h3⟩ := a.2.2.2 p hp
    exact ⟨h1, by dsimp only; rw [m]; exact le_min h3 (b.2.2.2 p hp).2⟩

/-- **The least solution.** -/
theorem sol_least (ex : ∃ v, Sol h s v) : ∃ v, Sol h s v ∧ ∀ w, Sol h s w → ∀ i < s.1, v i ≤ w i := by
  classical
  have : ∀ k, ∃ v, Sol h s v ∧ ∀ w, Sol h s w → ∀ i < k, v i ≤ w i := by
    intro k
    induction k with
    | zero => obtain ⟨v, hv⟩ := ex; exact ⟨v, hv, fun _ _ i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      obtain ⟨v, hv, H⟩ := ih
      have ne : ∃ n, ∃ w, Sol h s w ∧ w k = n := ⟨_, v, hv, rfl⟩
      obtain ⟨u, hu, e⟩ := Nat.find_spec ne
      refine ⟨_, sol_min hh hv hu, fun w hw i hi => ?_⟩
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | l
      · exact (min_le_right _ _).trans (e.trans_le (Nat.find_min' ne ⟨w, hw, rfl⟩))
      · exact (min_le_left _ _).trans (H w hw i l)
  exact this s.1

theorem sol_le {v : ℕ → ℕ} (a : Sol h s v) {p : ℕ × ℕ} (hp : p ∈ s.2.1) : p.1 ≤ p.2 := by
  obtain ⟨h1, h2, h3⟩ := a.2.1 p hp
  by_contra q
  have := a.1 _ h2 _ h1 (not_le.mp q)
  have := hh.id_le (v p.1)
  simp only [id] at this
  omega

/-! ### The bound if h moves points by a constant distance from some point on -/

theorem bound_const {K c : ℕ} (hK : ∀ k ≥ K, h k = k + c) (lo : Low K s) (ex : ∃ v, Sol h s v) : ∃ v, Sol h s v ∧ ∀ i < s.1, v i ≤ K + (c + 1) * (i + 1) := by
  obtain ⟨v, hv, least⟩ := sol_least hh ex
  refine ⟨v, hv, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_contra q
    have q := not_le.mp q
    have big (j : ℕ) (h1 : i ≤ j) (h2 : j < s.1) : v i ≤ v j := by
      rcases h1.eq_or_lt with rfl | l
      exacts [le_rfl, (hv.1 i hi j h2 l).le]
    have small (j : ℕ) (h1 : j < i) : v j ≤ K + (c + 1) * i := (ih j h1 (h1.trans hi)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _)
    have e : (c + 1) * (i + 1) = (c + 1) * i + (c + 1) := Nat.mul_succ _ _
    have w : Sol h s fun j => if j < i then v j else v j - 1 := by
      refine ⟨fun a ha b hb l => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · have := hv.1 a ha b hb l
        dsimp only
        split_ifs with h1 h2 h2
        · exact this
        · have := small a h1; have := big b (not_lt.mp h2) hb; omega
        · omega
        · have := big a (not_lt.mp h1) ha; omega
      · obtain ⟨h1, h2, h3⟩ := hv.2.1 p hp
        have le := sol_le hh hv hp
        refine ⟨h1, h2, ?_⟩
        dsimp only
        split_ifs with k1 k2 k2
        · exact h3
        · have a := small _ k1
          have b := big _ (not_lt.mp k2) h2
          have := hh.monotone a
          rw [hK _ (Nat.le_add_right _ _)] at this
          omega
        · omega
        · have a := big _ (not_lt.mp k1) h1
          have b := big _ (not_lt.mp k2) h2
          rw [hK _ (by omega)] at h3
          rw [hK _ (by omega)]; omega
      · obtain ⟨h1, h3⟩ := hv.2.2.1 p hp
        have := lo.1 p hp
        refine ⟨h1, ?_⟩
        dsimp only
        split_ifs with k
        · exact h3
        · have := big _ (not_lt.mp k) h1; omega
      · obtain ⟨h1, h3⟩ := hv.2.2.2 p hp
        have := lo.2 p hp
        refine ⟨h1, ?_⟩
        dsimp only
        split_ifs with k
        · exact h3
        · have := big _ (not_lt.mp k) h1
          have t := hh.id_le (v p.1 - 1)
          simp only [id] at t
          omega
    have := least _ w i hi
    simp only [lt_irrefl, if_false] at this
    omega

end

/-! ### Placing a finite partial map as a translation -/

/-- **A finite partial map that keeps the order and moves every point up is a piece of a translation.** -/
theorem exists_theta (Q : ℕ → ℕ → Prop) (h1 : ∀ p q, Q p q → p < q) (h2 : ∀ p q p' q', Q p q → Q p' q' → (p < p' ↔ q < q')) (m : ℕ) :
    ∃ θ : ℕ → ℕ, (∀ i j, i < j → j < m → θ i < θ j) ∧ (∀ p q, Q p q → q < m → θ q = θ p + 2 ^ m) ∧ (∀ i < m, θ i < (i + 1) * 2 ^ m) ∧
      ∀ p i, p ≤ i → i < m → (θ p + 2 ^ m ≤ θ i ↔ ∃ p' q', Q p' q' ∧ p ≤ p' ∧ q' ≤ i) := by
  classical
  induction m with
  | zero => exact ⟨id, fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨θ, a, b, c, d⟩ := ih
    have pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have e2 : 2 ^ (m+1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    have inj {p p' q : ℕ} (x : Q p q) (y : Q p' q) : p = p' := by
      have := h2 _ _ _ _ x y; have := h2 _ _ _ _ y x; omega
    have old (i : ℕ) (hi : i < m) : 2 * θ i < (i + 1) * 2 ^ (m+1) := by
      have := c i hi; rw [e2, show (i+1) * (2 * 2 ^ m) = 2 * ((i+1) * 2 ^ m) by ring]; omega
    -- the value at the new place
    obtain ⟨t, t1, t2, t3, t4⟩ : ∃ t, (∀ i < m, 2 * θ i < t) ∧ (∀ p, Q p m → t = 2 * θ p + 2 ^ (m+1)) ∧ t < (m + 1) * 2 ^ (m+1) ∧
        ∀ p < m, (2 * θ p + 2 ^ (m+1) ≤ t ↔ ∃ p' q', Q p' q' ∧ p ≤ p' ∧ q' ≤ m) := by
      by_cases tar : ∃ p, Q p m
      · obtain ⟨p, hp⟩ := tar
        have pm := h1 _ _ hp
        refine ⟨2 * θ p + 2 ^ (m+1), fun i hi => ?_, fun p' hp' => by rw [inj hp hp'], ?_, fun p' hp' => ?_⟩
        · by_contra q
          rcases Nat.lt_or_ge i p with l | l
          · have := a i p l pm; omega
          · obtain ⟨p', q', x, y, z⟩ := (d p i l hi).mp (by omega)
            have := h2 _ _ _ _ hp x; have := h2 _ _ _ _ x hp; omega
        · have := old p pm
          have : (p + 1 + 1) * 2 ^ (m+1) ≤ (m + 1) * 2 ^ (m+1) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul (p+1) 1, one_mul] at this; omega
        · constructor
          · intro l
            refine ⟨p, m, hp, ?_, le_rfl⟩
            by_contra q
            have := a p p' (not_le.mp q) hp'; omega
          · rintro ⟨p₁, q₁, x, y, z⟩
            have : p₁ ≤ p := by have := h2 _ _ _ _ hp x; omega
            rcases (y.trans this).eq_or_lt with rfl | l
            · exact le_rfl
            · have := a p' p l pm; omega
      · have nt (q : ℕ) (hq : q ≤ m) (p : ℕ) (x : Q p q) : q < m := lt_of_le_of_ne hq fun e => tar ⟨p, e ▸ x⟩
        rcases Nat.eq_zero_or_pos m with rfl | mp
        · exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), fun p hp => absurd ⟨p, hp⟩ tar, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        · have top (i : ℕ) (hi : i < m) : θ i ≤ θ (m-1) := by
            rcases (show i ≤ m - 1 by omega).eq_or_lt with rfl | l
            exacts [le_rfl, (a i (m-1) l (by omega)).le]
          refine ⟨2 * θ (m-1) + 1, fun i hi => by have := top i hi; omega, fun p hp => absurd ⟨p, hp⟩ tar, ?_, fun p hp => ?_⟩
          · have := old (m-1) (by omega)
            have k : (m - 1 + 1) * 2 ^ (m+1) + 2 ^ (m+1) = (m + 1) * 2 ^ (m+1) := by rw [Nat.sub_add_cancel mp]; ring
            have : 0 < 2 ^ (m+1) := Nat.two_pow_pos _
            omega
          · have k := d p (m-1) (by omega) (by omega)
            have : (2 * θ p + 2 ^ (m+1) ≤ 2 * θ (m-1) + 1 ↔ θ p + 2 ^ m ≤ θ (m-1)) := by omega
            rw [this, k]
            constructor
            · rintro ⟨p', q', x, y, z⟩; exact ⟨p', q', x, y, by omega⟩
            · rintro ⟨p', q', x, y, z⟩; exact ⟨p', q', x, y, by have := nt q' z p' x; omega⟩
    have val (i : ℕ) (hi : i < m) : (if i < m then 2 * θ i else t) = 2 * θ i := if_pos hi
    refine ⟨fun i => if i < m then 2 * θ i else t, fun i j l hj => ?_, fun p q x hq => ?_, fun i hi => ?_, fun p i l hi => ?_⟩
    · dsimp only
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl | hj
      · rw [if_pos l, if_neg (lt_irrefl _)]; exact t1 i l
      · rw [if_pos (l.trans hj), if_pos hj]; have := a i j l hj; omega
    · dsimp only
      have l := h1 _ _ x
      rcases (Nat.lt_succ_iff.mp hq).eq_or_lt with rfl | hq
      · rw [if_pos l, if_neg (lt_irrefl _)]; exact t2 p x
      · rw [if_pos (l.trans hq), if_pos hq]; have := b p q x hq; omega
    · dsimp only
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi
      · rw [if_neg (lt_irrefl _)]; exact t3
      · rw [if_pos hi]; exact old i hi
    · dsimp only
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi
      · rw [if_neg (lt_irrefl i)]
        rcases l.eq_or_lt with rfl | l
        · rw [if_neg (lt_irrefl p)]
          refine iff_of_false (by have : 0 < 2 ^ (p+1) := Nat.two_pow_pos _; omega) ?_
          rintro ⟨p', q', x, y, z⟩; have := h1 _ _ x; omega
        · rw [if_pos l]; exact t4 p l
      · rw [if_pos (l.trans_lt hi), if_pos hi, ← d p i l hi]; omega

section
variable {h : ℕ → ℕ} (hh : StrictMono h)
include hh

/-- The points h^k (T + r), r < M, in their order. -/
theorem orbit_strict {T M : ℕ} (hM : 0 < M) (hT : T + M ≤ h T) : StrictMono fun t => h^[t / M] (T + t % M) := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  have a := Nat.div_add_mod t M
  have b := Nat.mod_lt t hM
  rcases Nat.lt_or_ge (t % M + 1) M with l | l
  · have e : t + 1 = (t % M + 1) + M * (t / M) := by omega
    have e1 : (t + 1) / M = t / M := by rw [e, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt l, zero_add]
    have e2 : (t + 1) % M = t % M + 1 := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l]
    rw [e1, e2]; exact hh.iterate _ (by omega)
  · have e : t + 1 = 0 + M * (t / M + 1) := by rw [Nat.mul_succ]; omega
    have e1 : (t + 1) / M = t / M + 1 := by rw [e, Nat.add_mul_div_left _ _ hM, Nat.zero_div, zero_add]
    have e2 : (t + 1) % M = 0 := by rw [e, Nat.add_mul_mod_self_left, Nat.zero_mod]
    rw [e1, e2, Function.iterate_succ_apply, add_zero]; exact hh.iterate _ (by omega)

/-- **The bound if the distances h k - k are unbounded.** N: from there on h moves all points; T: far up, with a large distance. -/
theorem bound_free {s : Sys} {K N T : ℕ} (hN : ∀ k ≥ N, k < h k) (KN : K ≤ N) (lo : Low K s) (T1 : h^[s.1 + 1] N ≤ T) (T2 : T + 2 ^ s.1 ≤ h T) (ex : ∃ v, Sol h s v) :
    ∃ v, Sol h s v ∧ ∀ i < s.1, v i ≤ h^[s.1 + 1] T := by
  classical
  obtain ⟨v, hv⟩ := ex
  have up (n : ℕ) : N ≤ h^[n] N := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hh.id_le _)
  have mono : Monotone fun n => h^[n] N := monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact hh.id_le _
  -- a stretch without values
  obtain ⟨j, hj, free⟩ : ∃ j ≤ s.1, ∀ i < s.1, ¬ (h^[j] N < v i ∧ v i ≤ h^[j+1] N) := by
    by_contra q
    push Not at q
    choose f hf using fun j : Fin (s.1 + 1) => q j.1 (Nat.lt_succ_iff.mp j.2)
    obtain ⟨x, y, ne, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (s.1 + 1) => (⟨f j, (hf j).1⟩ : Fin s.1)) (by simp)
    have e : f x = f y := congrArg Fin.val e
    obtain ⟨-, x1, x2⟩ := hf x
    obtain ⟨-, y1, y2⟩ := hf y
    rw [e] at x1 x2
    rcases lt_or_gt_of_ne (fun q => ne (Fin.ext q)) with l | l
    · have := mono (show x.1 + 1 ≤ y.1 from l); dsimp only at this; omega
    · have := mono (show y.1 + 1 ≤ x.1 from l); dsimp only at this; omega
  set t := h^[j] N with ht
  have t' : h^[j+1] N = h t := Function.iterate_succ_apply' _ _ _
  rw [t'] at free
  have tT : h t ≤ T := by rw [← t']; exact (mono (show j + 1 ≤ s.1 + 1 by omega)).trans T1
  have Nt : N ≤ t := up j
  have cases (i : ℕ) (hi : i < s.1) : v i ≤ t ∨ h t < v i := by have := free i hi; omega
  -- the pairs above the stretch
  let Q (p q : ℕ) : Prop := (p, q) ∈ s.2.1 ∧ h t < v p
  have hQ {p q : ℕ} (x : Q p q) := hv.2.1 _ x.1
  have lt_iff {i j : ℕ} (hi : i < s.1) (hj : j < s.1) : i < j ↔ v i < v j := by
    refine ⟨hv.1 i hi j hj, fun l => ?_⟩
    by_contra q
    rcases (not_lt.mp q).eq_or_lt with rfl | q
    · exact lt_irrefl _ l
    · exact absurd (hv.1 j hj i hi q) (by omega)
  have tht : t < h t := hN t Nt
  obtain ⟨θ, a, b, c, -⟩ := exists_theta Q (fun p q x => by
    obtain ⟨h1, h2, h3⟩ := hQ x
    dsimp only at h1 h2 h3
    rw [lt_iff h1 h2, ← h3]; exact hN _ (by have := x.2; omega)) (fun p q p' q' x y => by
    obtain ⟨h1, h2, h3⟩ := hQ x
    obtain ⟨k1, k2, k3⟩ := hQ y
    dsimp only at h1 h2 h3 k1 k2 k3
    rw [lt_iff h1 k1, lt_iff h2 k2, ← h3, ← k3]; exact hh.lt_iff_lt.symm) s.1
  have M0 : 0 < 2 ^ s.1 := Nat.two_pow_pos _
  let g (n : ℕ) : ℕ := h^[n / 2 ^ s.1] (T + n % 2 ^ s.1)
  have hg : StrictMono g := orbit_strict hh M0 T2
  have g0 (n : ℕ) : T ≤ g n := by
    have : g 0 = T := by simp [g]
    rw [← this]; exact hg.monotone (Nat.zero_le n)
  have gs (n : ℕ) : g (n + 2 ^ s.1) = h (g n) := by
    simp only [g]
    rw [Nat.add_div_right _ M0, Nat.add_mod_right, Function.iterate_succ_apply']
  have ge (n : ℕ) (hn : n < (s.1 + 1) * 2 ^ s.1) : g n ≤ h^[s.1 + 1] T := by
    have : g ((s.1 + 1) * 2 ^ s.1) = h^[s.1 + 1] T := by simp only [g]; rw [Nat.mul_div_cancel _ M0, Nat.mul_mod_left, add_zero]
    rw [← this]; exact (hg hn).le
  refine ⟨fun i => if v i ≤ t then v i else g (θ i), ⟨fun i hi j hj l => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, fun i hi => ?_⟩
  · have := hv.1 i hi j hj l
    dsimp only
    split_ifs with h1 h2 h2
    · exact this
    · have := g0 (θ j); omega
    · omega
    · exact hg (a i j l hj)
  · obtain ⟨h1, h2, h3⟩ := hv.2.1 p hp
    refine ⟨h1, h2, ?_⟩
    dsimp only
    split_ifs with k1 k2 k2
    · exact h3
    · have := hh.monotone k1; have := cases _ h2; omega
    · have := hh.id_le (v p.1); simp only [id] at this; omega
    · have := b p.1 p.2 ⟨hp, (cases _ h1).resolve_left k1⟩ h2
      rw [this, gs]
  · obtain ⟨h1, h3⟩ := hv.2.2.1 p hp
    refine ⟨h1, ?_⟩
    dsimp only
    rw [if_pos (by rw [h3]; exact (lo.1 p hp).trans (KN.trans Nt))]; exact h3
  · obtain ⟨h1, h3⟩ := hv.2.2.2 p hp
    refine ⟨h1, ?_⟩
    dsimp only
    split_ifs with k
    · exact h3
    · have k1 := g0 (θ p.1)
      have k2 := hh.id_le (g (θ p.1))
      have k3 := lo.2 p hp
      simp only [id] at k2
      omega
  · dsimp only
    split_ifs with k
    · have := ge 0 (Nat.mul_pos (Nat.succ_pos _) M0)
      have := g0 0; omega
    · exact ge _ ((c i hi).trans_le (Nat.mul_le_mul_right _ (by omega)))

/-- Either the distances are constant from some point on, or they are unbounded. -/
theorem dist_cases : (∃ K c, ∀ k ≥ K, h k = k + c) ∨ ∀ c, ∃ K, ∀ k ≥ K, k + c ≤ h k := by
  classical
  have d {k l : ℕ} (hkl : k ≤ l) : h k + (l - k) ≤ h l := by
    induction l, hkl using Nat.le_induction with
    | base => simp
    | succ l hl ih => have := hh (Nat.lt_succ_self l); simp only [Nat.succ_eq_add_one] at this; omega
  by_cases H : ∀ c, ∃ k, k + c ≤ h k
  · right
    intro c
    obtain ⟨K, hK⟩ := H c
    exact ⟨K, fun k hk => by have := d hk; omega⟩
  · left
    push Not at H
    obtain ⟨c₀, hc⟩ := H
    have ne : ∃ c, ∃ K, h K + c = K + c₀ := ⟨0 + c₀ - h 0, 0, by have := hc 0; omega⟩
    obtain ⟨K, hK⟩ := Nat.find_spec ne
    refine ⟨K, c₀ - Nat.find ne, fun k hk => ?_⟩
    have h1 := d hk
    have h2 := hc k
    have h3 := Nat.find_min' ne ⟨k, show h k + (k + c₀ - h k) = k + c₀ by omega⟩
    have h4 := hh.id_le K
    simp only [id] at h4
    omega

end

/-! ### Programs -/

theorem iterate_comp {A : Type} [Primcodable A] {h : ℕ → ℕ} (c : Computable h) {n x : A → ℕ} (hn : Computable n) (hx : Computable x) : Computable fun a => h^[n a] (x a) := by
  refine (Computable.nat_rec (f := n) (g := x) (h := fun _ p => h p.2) hn hx (c.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih]

/-- A search that always ends, with a computable test. -/
theorem search_comp {A B : Type} [Primcodable A] [Primcodable B] {K : A → B → Bool} (hK : Computable₂ K) (h : ∀ a, ∃ b, K a b = true) : ∃ F : A → B, Computable F ∧ ∀ a, K a (F a) = true := by
  classical
  let p (a : A) (n : ℕ) : Bool := Option.casesOn (Encodable.decode (α := B) n) false fun b => K a b
  have hp : Computable₂ p := by
    refine Computable.option_casesOn (Computable.decode.comp Computable.snd) (Computable.const false) ?_
    exact (hK.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  let g (a : A) : Part B := (Nat.rfind fun n => Part.some (p a n)).bind fun n => (Encodable.decode (α := B) n : Part B)
  have hg : Partrec g := by
    refine Partrec.bind (Partrec.rfind hp.partrec₂) ?_
    exact (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂
  have spec (a : A) : ∃ b, b ∈ g a ∧ K a b = true := by
    obtain ⟨b, hb⟩ := h a
    have ex : ∃ n, true ∈ (Part.some (p a n)) := ⟨Encodable.encode b, by simp [p, hb]⟩
    obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp (Nat.rfind_dom.mpr ⟨ex.choose, ex.choose_spec, fun _ => trivial⟩ : (Nat.rfind fun n => Part.some (p a n)).Dom)
    have q := Part.mem_some_iff.mp (Nat.rfind_spec hn)
    cases hd : Encodable.decode (α := B) n with
    | none => simp [p, hd] at q
    | some b' =>
      refine ⟨b', Part.mem_bind hn (by rw [hd]; exact Part.mem_some _), ?_⟩
      simpa [p, hd] using q.symm
  choose F h1 h2 using spec
  exact ⟨F, hg.of_eq fun a => Part.eq_some_iff.mpr (h1 a), h2⟩

/-- **The bound**, computable if h is. -/
theorem sol_bound {h : ℕ → ℕ} (hh : StrictMono h) (ch : Computable h) (K : ℕ) : ∃ B : ℕ → ℕ, Computable B ∧ ∀ s, Low K s → (∃ v, Sol h s v) → ∃ v, Sol h s v ∧ ∀ i < s.1, v i ≤ B s.1 := by
  rcases dist_cases hh with ⟨K', c, H⟩ | H
  · refine ⟨fun R => max K K' + (c + 1) * R, ?_, fun s lo ex => ?_⟩
    · exact (Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const _) Primrec.id)).to_comp
    · obtain ⟨v, hv, b⟩ := bound_const hh (K := max K K') (fun k hk => H k (by omega)) ⟨fun p hp => (lo.1 p hp).trans (le_max_left _ _), fun p hp => (lo.2 p hp).trans (le_max_left _ _)⟩ ex
      exact ⟨v, hv, fun i hi => (b i hi).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _)⟩
  · obtain ⟨N₀, hN₀⟩ := H 1
    let N := max K N₀
    obtain ⟨T, cT, hT⟩ := search_comp (A := ℕ) (B := ℕ) (K := fun R T => decide (h^[R + 1] N ≤ T ∧ T + 2 ^ R ≤ h T)) (by
      have p : PrimrecPred fun x : ℕ × ℕ × ℕ × ℕ => x.1 ≤ x.2.1 ∧ x.2.1 + x.2.2.1 ≤ x.2.2.2 := by
        have x1 : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Primrec.fst.comp Primrec.snd
        have x2 : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
        have x3 : Primrec fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
        exact (Primrec.nat_le.comp Primrec.fst x1).and (Primrec.nat_le.comp (Primrec.nat_add.comp x1 x2) x3)
      have pw : Computable fun R : ℕ => 2 ^ R := by
        refine (iterate_comp (h := fun x => 2 * x) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp Computable.id (Computable.const 1)).of_eq fun n => ?_
        simp only [id]
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]
      have f : Computable fun x : ℕ × ℕ => (h^[x.1 + 1] N, x.2, 2 ^ x.1, h x.2) :=
        (iterate_comp ch (Primrec.succ.to_comp.comp Computable.fst) (Computable.const N)).pair (Computable.snd.pair ((pw.comp Computable.fst).pair (ch.comp Computable.snd)))
      exact (p.decide.to_comp.comp f).to₂.of_eq fun _ => rfl) fun R => by
        obtain ⟨M, hM⟩ := H (2 ^ R)
        exact ⟨max M (h^[R + 1] N), decide_eq_true ⟨le_max_right _ _, hM _ (le_max_left _ _)⟩⟩
    refine ⟨fun R => h^[R + 1] (T R), iterate_comp ch Primrec.succ.to_comp cT, fun s lo ex => ?_⟩
    obtain ⟨T1, T2⟩ := of_decide_eq_true (hT s.1)
    exact bound_free hh (N := N) (fun k hk => hN₀ k (by omega)) (le_max_left _ _) lo T1 T2 ex

/-- The test for a list, with a table for h. -/
def SolT (t : List ℕ) (s : Sys) (l : List ℕ) : Prop := (∀ i < s.1, ∀ j < s.1, i < j → l.getD i 0 < l.getD j 0) ∧
  (∀ p ∈ s.2.1, p.1 < s.1 ∧ p.2 < s.1 ∧ t.getD (l.getD p.1 0) 0 = l.getD p.2 0) ∧ (∀ p ∈ s.2.2.1, p.1 < s.1 ∧ l.getD p.1 0 = p.2) ∧
  ∀ p ∈ s.2.2.2, p.1 < s.1 ∧ p.2 ≤ t.getD (l.getD p.1 0) 0

theorem solT_primrec : PrimrecPred fun x : (List ℕ × Sys) × List ℕ => SolT x.1.1 x.1.2 x.2 := by
  have t : Primrec fun x : (List ℕ × Sys) × List ℕ => x.1.1 := Primrec.fst.comp Primrec.fst
  have s : Primrec fun x : (List ℕ × Sys) × List ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have l : Primrec fun x : (List ℕ × Sys) × List ℕ => x.2 := Primrec.snd
  have R := Primrec.fst.comp s
  refine PrimrecPred.and ?_ (PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_))
  · refine pr_all_lt (P := fun (x : (List ℕ × Sys) × List ℕ) i => ∀ j < x.1.2.1, i < j → x.2.getD i 0 < x.2.getD j 0) R ?_
    refine pr_all_lt (P := fun (y : ((List ℕ × Sys) × List ℕ) × ℕ) j => y.2 < j → y.1.2.getD y.2 0 < y.1.2.getD j 0) (R.comp Primrec.fst) ?_
    have i : Primrec fun z : (((List ℕ × Sys) × List ℕ) × ℕ) × ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
    have l' := l.comp (Primrec.fst.comp (Primrec.fst (α := ((List ℕ × Sys) × List ℕ) × ℕ) (β := ℕ)))
    exact pr_imp (pr_lt i Primrec.snd) (pr_lt (pr_get l' i) (pr_get l' Primrec.snd))
  all_goals
    have t' := t.comp (Primrec.fst (α := (List ℕ × Sys) × List ℕ) (β := ℕ × ℕ))
    have l' := l.comp (Primrec.fst (α := (List ℕ × Sys) × List ℕ) (β := ℕ × ℕ))
    have R' := R.comp (Primrec.fst (α := (List ℕ × Sys) × List ℕ) (β := ℕ × ℕ))
    have p1 : Primrec fun y : ((List ℕ × Sys) × List ℕ) × (ℕ × ℕ) => y.2.1 := Primrec.fst.comp Primrec.snd
    have p2 : Primrec fun y : ((List ℕ × Sys) × List ℕ) × (ℕ × ℕ) => y.2.2 := Primrec.snd.comp Primrec.snd
  · refine pr_all (P := fun (x : (List ℕ × Sys) × List ℕ) p => p.1 < x.1.2.1 ∧ p.2 < x.1.2.1 ∧ x.1.1.getD (x.2.getD p.1 0) 0 = x.2.getD p.2 0) (Primrec.fst.comp (Primrec.snd.comp s)) ?_
    exact (pr_lt p1 R').and ((pr_lt p2 R').and (pr_eq (pr_get t' (pr_get l' p1)) (pr_get l' p2)))
  · refine pr_all (P := fun (x : (List ℕ × Sys) × List ℕ) p => p.1 < x.1.2.1 ∧ x.2.getD p.1 0 = p.2) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp s))) ?_
    exact (pr_lt p1 R').and (pr_eq (pr_get l' p1) p2)
  · refine pr_all (P := fun (x : (List ℕ × Sys) × List ℕ) p => p.1 < x.1.2.1 ∧ p.2 ≤ x.1.1.getD (x.2.getD p.1 0) 0) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp s))) ?_
    exact (pr_lt p1 R').and (pr_le p2 (pr_get t' (pr_get l' p1)))

open Classical in
/-- The solutions below the bound. -/
noncomputable def sols (x : (List ℕ × Sys) × ℕ) : List (List ℕ) := (box (x.2 + 1) x.1.2.1).filter fun l => decide (SolT x.1.1 x.1.2 l)

/-- l is below all lists in L. -/
def Under (R : ℕ) (L : List (List ℕ)) (l : List ℕ) : Prop := ∀ l' ∈ L, ∀ i < R, l.getD i 0 ≤ l'.getD i 0

open Classical in
/-- The least of them. -/
noncomputable def best (x : (List ℕ × Sys) × ℕ) : Option (List ℕ) := ((sols x).filter fun l => decide (Under x.1.2.1 (sols x) l)).head?

open Classical in
theorem sols_primrec : Primrec sols := by
  have R : PrimrecRel fun (l : List ℕ) (x : (List ℕ × Sys) × ℕ) => SolT x.1.1 x.1.2 l := solT_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.snd) Primrec.fst)
  have b : Primrec fun x : (List ℕ × Sys) × ℕ => box (x.2 + 1) x.1.2.1 := pr_box.comp (Primrec.succ.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  exact (R.listFilter.comp b Primrec.id).of_eq fun x => by unfold sols; congr

open Classical in
theorem best_primrec : Primrec best := by
  have U : PrimrecRel fun (l : List ℕ) (x : (List ℕ × Sys) × ℕ) => Under x.1.2.1 (sols x) l := by
    refine pr_all (P := fun (y : List ℕ × ((List ℕ × Sys) × ℕ)) l' => ∀ i < y.2.1.2.1, y.1.getD i 0 ≤ l'.getD i 0) (sols_primrec.comp Primrec.snd) ?_
    refine pr_all_lt (P := fun (z : (List ℕ × ((List ℕ × Sys) × ℕ)) × List ℕ) i => z.1.1.getD i 0 ≤ z.2.getD i 0)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))) ?_
    exact pr_le (pr_get (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd) (pr_get (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_head?.comp ((U.listFilter.comp sols_primrec Primrec.id).of_eq fun x => by congr)

/-- **The program.** For computable h: it decides whether a system with constants at most K has a solution, and gives the least one. -/
theorem sys_prog {h : ℕ → ℕ} (hh : StrictMono h) (ch : Computable h) (K : ℕ) : ∃ F : Sys → Option (List ℕ), Computable F ∧ ∀ s, Low K s →
    ((∃ v, Sol h s v) → ∃ l, F s = some l) ∧ ∀ l, F s = some l → Sol h s (fun i => l.getD i 0) ∧ ∀ w, Sol h s w → ∀ i < s.1, l.getD i 0 ≤ w i := by
  classical
  obtain ⟨B, cB, hB⟩ := sol_bound hh ch K
  let t (s : Sys) : List ℕ := (List.range (B s.1 + 1)).map h
  have ct : Computable t := by
    have : Computable fun n : ℕ => (List.range n).map h := by
      refine (Computable.nat_rec (f := id) (g := fun _ => ([] : List ℕ)) (h := fun _ p => p.2 ++ [h p.1]) Computable.id (Computable.const _) ?_).of_eq fun n => ?_
      · exact (Computable.list_append.comp (Computable.snd.comp Computable.snd) (Computable.list_cons.comp (ch.comp (Computable.fst.comp Computable.snd)) (Computable.const []))).to₂
      · simp only [id]
        induction n with
        | zero => rfl
        | succ n ih => rw [List.range_succ, List.map_append, ← ih]; rfl
    exact this.comp (Primrec.succ.to_comp.comp (cB.comp Computable.fst))
  refine ⟨fun s => best ((t s, s), B s.1), best_primrec.to_comp.comp ((ct.pair Computable.id).pair (cB.comp Computable.fst)), fun s lo => ?_⟩
  have tab (n : ℕ) (hn : n ≤ B s.1) : (t s).getD n 0 = h n := by
    rw [List.getD_eq_getElem _ _ (by simp [t]; omega)]; simp [t]
  have small {l : List ℕ} (hl : l ∈ box (B s.1 + 1) s.1) (i : ℕ) (hi : i < s.1) : l.getD i 0 ≤ B s.1 := by
    obtain ⟨h1, h2⟩ := mem_box.mp hl
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Nat.lt_succ_iff.mp (h2 _ (List.getElem_mem _))
  have test {l : List ℕ} (hl : l ∈ box (B s.1 + 1) s.1) : SolT (t s) s l ↔ Sol h s fun i => l.getD i 0 := by
    refine and_congr Iff.rfl (and_congr (forall₂_congr fun p _ => ?_) (and_congr Iff.rfl (forall₂_congr fun p _ => ?_)))
    · exact and_congr_right fun h1 => and_congr_right fun _ => by rw [tab _ (small hl _ h1)]
    · exact and_congr_right fun h1 => by rw [tab _ (small hl _ h1)]
  have mem (l : List ℕ) : l ∈ sols ((t s, s), B s.1) ↔ l ∈ box (B s.1 + 1) s.1 ∧ Sol h s fun i => l.getD i 0 := by
    simp only [sols, List.mem_filter, decide_eq_true_eq]
    exact and_congr_right fun hl => test hl
  -- the least solution is in the box
  have key : (∃ v, Sol h s v) → ∃ l ∈ sols ((t s, s), B s.1), ∀ w, Sol h s w → ∀ i < s.1, l.getD i 0 ≤ w i := by
    intro ex
    obtain ⟨u, hu, bu⟩ := hB s lo ex
    obtain ⟨v, hv, least⟩ := sol_least hh ex
    have e (i : ℕ) (hi : i < s.1) : ((List.range s.1).map v).getD i 0 = v i := by rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    refine ⟨(List.range s.1).map v, (mem _).mpr ⟨mem_box.mpr ⟨by simp, fun x hx => ?_⟩, ?_⟩, fun w hw i hi => by rw [e i hi]; exact least w hw i hi⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      have hi := List.mem_range.mp hi
      exact Nat.lt_succ_of_le ((least u hu i hi).trans (bu i hi))
    · refine ⟨fun i hi j hj l => by dsimp only; rw [e i hi, e j hj]; exact hv.1 i hi j hj l, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hv.2.1 p hp; exact ⟨h1, h2, by dsimp only; rw [e _ h1, e _ h2, h3]⟩
      · obtain ⟨h1, h3⟩ := hv.2.2.1 p hp; exact ⟨h1, by dsimp only; rw [e _ h1, h3]⟩
      · obtain ⟨h1, h3⟩ := hv.2.2.2 p hp; exact ⟨h1, by dsimp only; rw [e _ h1]; exact h3⟩
  constructor
  · intro ex
    obtain ⟨l, hl, least⟩ := key ex
    have : l ∈ (sols ((t s, s), B s.1)).filter fun l => decide (Under s.1 (sols ((t s, s), B s.1)) l) :=
      List.mem_filter.mpr ⟨hl, decide_eq_true fun l' hl' i hi => least _ ((mem l').mp hl').2 i hi⟩
    cases e : (sols ((t s, s), B s.1)).filter fun l => decide (Under s.1 (sols ((t s, s), B s.1)) l) with
    | nil => rw [e] at this; exact absurd this List.not_mem_nil
    | cons a L => exact ⟨a, by dsimp only [best]; rw [e]; rfl⟩
  · intro l hl
    have := List.mem_filter.mp (List.mem_of_mem_head? (show l ∈ best ((t s, s), B s.1) from hl))
    have sl := ((mem l).mp this.1).2
    refine ⟨sl, fun w hw i hi => ?_⟩
    obtain ⟨l', hl', least⟩ := key ⟨_, sl⟩
    exact (of_decide_eq_true this.2 l' hl' i hi).trans (least w hw i hi)

end LogicUnity.CrossRepo.MainBenchMrp
