import LogicUnity.CrossRepo.RoadCrossRootFoothillChain
import Proofs.III25.DyadicLD
import Proofs.III25.DyadicProjection

/-!
# The laws alone do not exclude a bounded chain

The model: sequences `s` with `s n` in the `n`-th dyadic Laver table and compatible under the
projections. The order is `0 < 1 < 2 < … < ω < ⊤`, a well-order. All laws of `FoothillChain.Laws`
hold and the action is monotone, but the chain `1, 1 * 1, (1 * 1) * 1, …` keeps its critical
points below `ω` for ever (`exists_bounded_chain`). So `Laws.trivial_or_unbounded` needs its
hypothesis of finiteness; a well-order is not enough. No large cardinal is used.
-/

namespace LogicUnity.FoothillModel

open Proofs.III25 FoothillChain

/-- Compatible sequences in the dyadic Laver tables. -/
def Seq : Type :=
  {s : ℕ → ℕ // ∀ n, 0 < s n ∧ s n ≤ 2 ^ n ∧ PositiveResidue (2 ^ n) (s (n + 1)) = s n}

/-- The naturals, then `ω`, then `⊤`. -/
abbrev K := WithTop (WithTop ℕ)

/-- A natural number as a point of `K`. -/
def pt (n : ℕ) : K := ((n : WithTop ℕ) : WithTop (WithTop ℕ))

/-- The point above all natural numbers and below `⊤`. -/
def om : K := ((⊤ : WithTop ℕ) : WithTop (WithTop ℕ))

theorem pt_lt {m n : ℕ} : pt m < pt n ↔ m < n := by simp [pt]
theorem pt_lt_om (m : ℕ) : pt m < om := WithTop.coe_lt_coe.2 (WithTop.coe_lt_top m)
theorem pt_inj {m n : ℕ} (h : pt m = pt n) : m = n :=
  WithTop.coe_injective (WithTop.coe_injective h)
theorem om_lt_top : om < ⊤ := by simp [om]
theorem pt_lt_top (m : ℕ) : pt m < ⊤ := by simp [pt]

theorem K_cases (γ : K) : (∃ n, γ = pt n) ∨ γ = om ∨ γ = ⊤ := by
  rcases γ with _ | _ | n
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨n, rfl⟩

theorem residue_residue {m n : ℕ} (h : m ≤ n) (x : ℕ) :
    PositiveResidue (2 ^ m) (PositiveResidue (2 ^ n) x) = PositiveResidue (2 ^ m) x := by
  unfold PositiveResidue
  rw [Nat.add_sub_cancel, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 h)]

theorem Seq.residue (s : Seq) {m n : ℕ} (h : m ≤ n) :
    PositiveResidue (2 ^ m) (s.1 n) = s.1 m := by
  induction n, h using Nat.le_induction with
  | base => exact positiveResidue_identity (s.2 m).1 (s.2 m).2.1
  | succ n hmn ih => rw [← ih, ← (s.2 n).2.2, residue_residue hmn]

theorem Seq.dvd_iff (s : Seq) {i m : ℕ} (h : i ≤ m) : 2 ^ i ∣ s.1 m ↔ s.1 i = 2 ^ i := by
  rw [← positiveResidue_top_iff (Nat.two_pow_pos i) (s.2 m).1, s.residue h]

theorem Seq.triv_down (s : Seq) {i m : ℕ} (h : i ≤ m) (hm : s.1 m = 2 ^ m) : s.1 i = 2 ^ i := by
  rw [← s.dvd_iff h, hm]; exact pow_dvd_pow 2 h

/-- Application, level by level. -/
def op (a b : Seq) : Seq :=
  ⟨fun n => value (2 ^ n) (a.1 n) (b.1 n), fun n => by
    have r := value_range (a.2 n).1 (a.2 n).2.1 (b.2 n).1 (b.2 n).2.1
    refine ⟨r.1, r.2.1, ?_⟩
    have h := dyadic_projection (N := 2 ^ (n + 1)) n (pow_dvd_pow 2 (Nat.le_succ n))
      _ _ (a.2 (n + 1)).1 (a.2 (n + 1)).2.1 (b.2 (n + 1)).1 (b.2 (n + 1)).2.1
    rw [h, (a.2 n).2.2, (b.2 n).2.2]⟩

/-- The class of `x` at every level. -/
def nat (x : ℕ) : Seq :=
  ⟨fun n => PositiveResidue (2 ^ n) x, fun n =>
    ⟨positiveResidue_pos _ _, positiveResidue_le (Nat.two_pow_pos n) _,
      residue_residue (Nat.le_succ n) x⟩⟩

theorem nat_step (x : ℕ) (hx : 0 < x) : nat (x + 1) = op (nat x) (nat 1) := by
  apply Subtype.ext
  funext n
  have p := Nat.two_pow_pos n
  have h1 : PositiveResidue (2 ^ n) 1 = 1 := positiveResidue_identity Nat.one_pos p
  change PositiveResidue (2 ^ n) (x + 1) =
    value (2 ^ n) (PositiveResidue (2 ^ n) x) (PositiveResidue (2 ^ n) 1)
  rw [h1, positiveResidue_next p hx]
  unfold CyclicSucc
  split_ifs with h
  · rw [h, (value_source (2 ^ n)).top Nat.one_pos p]
  · exact ((value_source (2 ^ n)).first (positiveResidue_pos _ _)
      (lt_of_le_of_ne (positiveResidue_le p x) h)).symm

open Classical in
/-- The first level where `s` is not the identity `2 ^ n`; `⊤` if there is none. -/
noncomputable def crit (s : Seq) : K :=
  if h : ∃ n, s.1 n ≠ 2 ^ n then pt (Nat.find h) else ⊤

theorem lt_crit (s : Seq) (n : ℕ) : pt n < crit s ↔ s.1 n = 2 ^ n := by
  classical
  unfold crit
  split_ifs with h
  · rw [pt_lt, Nat.lt_find_iff]
    exact ⟨fun H => not_not.mp (H n le_rfl), fun H m hm => not_not.mpr (s.triv_down hm H)⟩
  · push Not at h
    exact ⟨fun _ => h n, fun _ => pt_lt_top n⟩

theorem crit_cases (s : Seq) : (∃ n, crit s = pt n) ∨ crit s = ⊤ := by
  classical
  unfold crit
  split_ifs with h
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr rfl

theorem crit_eq_top (s : Seq) : crit s = ⊤ ↔ ∀ n, s.1 n = 2 ^ n := by
  constructor
  · intro h n; rw [← lt_crit, h]; exact pt_lt_top n
  · intro h
    rcases crit_cases s with ⟨n, hn⟩ | hn
    · exact absurd ((lt_crit s n).mpr (h n)) (by rw [hn]; exact lt_irrefl _)
    · exact hn

theorem crit_le {s t : Seq} (h : ∀ n, s.1 n = 2 ^ n → t.1 n = 2 ^ n) : crit s ≤ crit t := by
  rcases crit_cases t with ⟨n, hn⟩ | hn
  · by_contra hc
    rw [not_le, hn, lt_crit] at hc
    exact absurd ((lt_crit t n).mpr (h n hc)) (by rw [hn]; exact lt_irrefl _)
  · rw [hn]; exact le_top

/-- At level `m` the product `a * b` sees only one level `i ≤ m` of `b`. -/
theorem one_level (a : Seq) (m : ℕ) : ∃ i, i ≤ m ∧ (a.1 m ≠ 2 ^ m → i < m) ∧
    (∀ b, (op a b).1 m = 2 ^ m ↔ b.1 i = 2 ^ i) ∧
    ∀ b c : Seq, b.1 i = c.1 i → (op a b).1 m = (op a c).1 m := by
  have p := Nat.two_pow_pos m
  by_cases h : a.1 m = 2 ^ m
  · have e : ∀ b : Seq, (op a b).1 m = b.1 m := fun b => by
      change value (2 ^ m) (a.1 m) (b.1 m) = _
      rw [h, (value_source (2 ^ m)).top (b.2 m).1 (b.2 m).2.1]
    exact ⟨m, le_rfl, fun h' => absurd h h', fun b => by rw [e], fun b c hbc => by rw [e, e, hbc]⟩
  · have ha := lt_of_le_of_ne (a.2 m).2.1 h
    obtain ⟨q, hq, hit⟩ := exists_first_hit (a.2 m).1 ha
    have hd := (topColumn_iff_periods_dvd (2 ^ m)).1 (dyadic_top m) _ q (a.2 m).1 ha.le hit
    obtain ⟨i, him, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have hlt : i < m := by
      refine lt_of_le_of_ne him fun hh => ?_
      subst hh
      have := (a.2 i).1
      omega
    refine ⟨i, him, fun _ => hlt, fun b => ?_, fun b c hbc => ?_⟩
    · rw [← b.dvd_iff him]
      exact hit_iff_dvd (a.2 m).1 ha.le hit (b.2 m).1 (b.2 m).2.1
    · change value (2 ^ m) (a.1 m) (b.1 m) = value (2 ^ m) (a.1 m) (c.1 m)
      rw [(value_source _).period_mod (a.2 m).1 ha hit.1 hit.2.2.1 (b.2 m).1 (b.2 m).2.1,
        (value_source _).period_mod (a.2 m).1 ha hit.1 hit.2.2.1 (c.2 m).1 (c.2 m).2.1]
      have hb := b.residue him
      have hc := c.residue him
      unfold PositiveResidue at hb hc
      rw [hb, hc, hbc]

/-- An element whose first nontrivial level is `n`, for `n > 0`. -/
def unit (n : ℕ) : Seq := nat (2 ^ (n - 1))

theorem unit_triv {n : ℕ} (hn : 0 < n) (i : ℕ) : (unit n).1 i = 2 ^ i ↔ i < n := by
  change PositiveResidue (2 ^ i) (2 ^ (n - 1)) = 2 ^ i ↔ _
  rw [positiveResidue_top_iff (Nat.two_pow_pos i) (Nat.two_pow_pos _),
    Nat.pow_dvd_pow_iff_le_right (by norm_num)]
  omega

open Classical in
/-- The action on `K`. -/
noncomputable def act (a : Seq) (γ : K) : K :=
  if h : ∃ n, γ = pt n then
    if h.choose = 0 then pt 0 else crit (op a (unit h.choose))
  else if γ = om ∧ crit a = ⊤ then om else ⊤

theorem act_pt (a : Seq) (n : ℕ) :
    act a (pt n) = if n = 0 then pt 0 else crit (op a (unit n)) := by
  have h : ∃ k, pt n = pt k := ⟨n, rfl⟩
  have hc : h.choose = n := (pt_inj h.choose_spec).symm
  unfold act
  rw [dif_pos h, hc]

theorem om_ne (n : ℕ) : om ≠ pt n := (pt_lt_om n).ne'
theorem top_ne (n : ℕ) : (⊤ : K) ≠ pt n := (pt_lt_top n).ne'

theorem act_om (a : Seq) : act a om = if crit a = ⊤ then om else ⊤ := by
  unfold act
  rw [dif_neg (by rintro ⟨n, hn⟩; exact om_ne n hn)]
  simp

theorem act_top (a : Seq) : act a ⊤ = ⊤ := by
  unfold act
  rw [dif_neg (by rintro ⟨n, hn⟩; exact top_ne n hn), if_neg]
  exact fun h => om_lt_top.ne' h.1

theorem crit_op (a b : Seq) : crit (op a b) = act a (crit b) := by
  rcases crit_cases b with ⟨n, hn⟩ | hn
  · have hb : ∀ i, b.1 i = 2 ^ i ↔ i < n := fun i => by rw [← lt_crit, hn, pt_lt]
    have h0 : 0 < n := (hb 0).1 (by have := b.2 0; simp only [pow_zero] at *; omega)
    rw [hn, act_pt, if_neg h0.ne']
    apply le_antisymm <;> refine crit_le fun m hm => ?_ <;>
      obtain ⟨i, -, -, h, -⟩ := one_level a m
    · rw [h, unit_triv h0, ← hb, ← h]; exact hm
    · rw [h, hb, ← unit_triv h0, ← h]; exact hm
  · rw [hn, act_top, crit_eq_top]
    intro m
    obtain ⟨i, -, -, h, -⟩ := one_level a m
    rw [h]
    exact (crit_eq_top b).1 hn i

theorem lt_act (a : Seq) (γ : K) (h : crit a ≤ γ) (ht : γ < ⊤) : γ < act a γ := by
  rcases K_cases γ with ⟨n, rfl⟩ | rfl | rfl
  · have hn : a.1 n ≠ 2 ^ n := fun hh => absurd ((lt_crit a n).2 hh) (not_lt.mpr h)
    have h0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · exact absurd (by have := a.2 0; simp only [pow_zero] at *; omega) hn
      · exact h0
    rw [act_pt, if_neg h0.ne', lt_crit]
    obtain ⟨i, -, hi, hh, -⟩ := one_level a n
    rw [hh, unit_triv h0]
    exact hi hn
  · rw [act_om, if_neg (fun hh => by rw [hh] at h; exact absurd ht (not_lt.mpr h))]
    exact om_lt_top
  · exact absurd ht (lt_irrefl _)

theorem act_mono (a : Seq) : Monotone (act a) := by
  intro γ δ h
  rcases K_cases δ with ⟨n, rfl⟩ | rfl | rfl
  · rcases K_cases γ with ⟨m, rfl⟩ | rfl | rfl
    · have hmn : m ≤ n := by simpa [pt] using h
      rw [act_pt, act_pt]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (((lt_crit _ 0).2 (by
          have := (op a (unit n)).2 0; simp only [pow_zero] at *; omega))).le
      · omega
      · refine crit_le fun l hl => ?_
        obtain ⟨i, -, -, hh, -⟩ := one_level a l
        rw [hh, unit_triv (by omega)] at hl ⊢
        omega
    · exact absurd h (not_le.mpr (pt_lt_om n))
    · exact absurd h (not_le.mpr (pt_lt_top n))
  · rcases K_cases γ with ⟨m, rfl⟩ | rfl | rfl
    · rw [act_om]
      split_ifs with ha
      · rw [act_pt]
        split_ifs with h1
        · exact (pt_lt_om 0).le
        · have hu : crit (op a (unit m)) ≤ pt m := by
            rw [← not_lt, lt_crit]
            have e : (op a (unit m)).1 m = (unit m).1 m := by
              change value (2 ^ m) (a.1 m) _ = _
              rw [(crit_eq_top a).1 ha m,
                (value_source _).top ((unit m).2 m).1 ((unit m).2 m).2.1]
            rw [e, unit_triv (by omega)]
            exact lt_irrefl _
          exact hu.trans (pt_lt_om m).le
      · exact le_top
    · exact le_rfl
    · exact absurd h (not_le.mpr om_lt_top)
  · rw [act_top]; exact le_top

/-- All laws hold in the model. -/
noncomputable def laws : Laws Seq K where
  op := op
  act := act
  crit := crit
  agree γ s t := ∀ m, pt m < γ → s.1 m = t.1 m
  lt_act := lt_act
  act_top := act_top
  crit_op := crit_op
  refl _ _ _ _ := rfl
  symm _ _ _ h m hm := (h m hm).symm
  trans _ _ _ _ h h' m hm := (h m hm).trans (h' m hm)
  mono _ _ _ _ hle h m hm := h m (hm.trans_le hle)
  op_left _ a a' b h m hm := by
    change value _ (a.1 m) _ = value _ (a'.1 m) _
    rw [h m hm]
  op_right γ a b b' h m hm := by
    rcases K_cases γ with ⟨n, rfl⟩ | hγ
    · rw [act_pt] at hm
      split_ifs at hm with h0
      · rw [pt_lt] at hm; omega
      · rw [lt_crit] at hm
        obtain ⟨i, -, -, h1, h2⟩ := one_level a m
        rw [h1, unit_triv (by omega)] at hm
        exact h2 b b' (h i (pt_lt.2 hm))
    · have hb : b = b' := Subtype.ext (funext fun k => h k (by
        rcases hγ with rfl | rfl
        · exact pt_lt_om k
        · exact pt_lt_top k))
      rw [hb]
  coherent γ a b h m hm := by
    change value _ (a.1 m) (b.1 m) = b.1 m
    rw [(lt_crit a m).1 (hm.trans_le h), (value_source _).top (b.2 m).1 (b.2 m).2.1]
  agree_crit γ a b h hlt := by
    rcases crit_cases a with ⟨n, hn⟩ | hn
    · have hna : a.1 n ≠ 2 ^ n := fun hh => absurd ((lt_crit a n).2 hh) (by rw [hn]; exact lt_irrefl _)
      have hab := h n (hn ▸ hlt)
      have key : ∀ m, a.1 m = 2 ^ m ↔ b.1 m = 2 ^ m := by
        intro m
        rcases lt_or_ge m n with hm | hm
        · rw [h m ((pt_lt.2 hm).trans (hn ▸ hlt))]
        · exact ⟨fun hh => absurd (a.triv_down hm hh) hna,
            fun hh => absurd (hab.trans (b.triv_down hm hh)) hna⟩
      exact le_antisymm (crit_le fun m => (key m).2) (crit_le fun m => (key m).1)
    · rw [hn] at hlt; exact absurd hlt (not_lt.mpr le_top)
  ld a b c := Subtype.ext (funext fun m =>
    dyadic_left_distrib m (a.2 m).1 (a.2 m).2.1 (b.2 m).1 (b.2 m).2.1 (c.2 m).1 (c.2 m).2.1)

/-- All laws, a well-order, a monotone action, and still a chain bounded below `⊤`. -/
theorem exists_bounded_chain :
    WellFoundedLT K ∧ (∀ a, Monotone (laws.act a)) ∧ ∃ a b : ℕ → Seq,
      (∀ n, a (n + 1) = laws.op (a n) (b n)) ∧ ∀ n, laws.crit (a n) < om := by
  refine ⟨inferInstance, act_mono, fun n => nat (n + 1), fun _ => nat 1,
    fun n => nat_step _ (Nat.succ_pos n), fun n => ?_⟩
  change crit (nat (n + 1)) < om
  rcases crit_cases (nat (n + 1)) with ⟨k, hk⟩ | hk
  · rw [hk]; exact pt_lt_om k
  · have := (crit_eq_top _).1 hk (n + 1)
    change PositiveResidue (2 ^ (n + 1)) (n + 1) = 2 ^ (n + 1) at this
    rw [positiveResidue_identity (Nat.succ_pos n) Nat.lt_two_pow_self.le] at this
    exact absurd this Nat.lt_two_pow_self.ne

end LogicUnity.FoothillModel
