import LogicUnity.CrossRepo.RoadCrossRootFoothillPieces

/-!
# One stack beside a counter that is not tested for zero

A configuration is a state, a stack of letters and a number `n`. A step reads the state and the
top letter, needs at least `ν` in the counter, takes `ν` away and adds `μ`, and writes a new state
and a word. The rules are arbitrary, also in number, but a step cannot ask whether the counter is
zero: whatever is possible with `n` is possible with more.

The kinds of pieces are now infinitely many, `(state, letter, n)`, but they are ordered by `n`.

* `rank_lt`: if the system terminates, with `q` states and `k` letters, then all ranks are below
  `ω ^ (ω * (q * k + 1))`.
* `le_rank`: with one state and three letters rank `ω ^ ω` is reached; without the counter the
  ranks would stay below `ω ^ 3`.

With a test for zero there is no bound, see `FoothillZeroTest`.
-/

namespace LogicUnity.FoothillCounter

open Ordinal

variable {Q A : Type*} (R : Q → A → ℕ → Q → List A → ℕ → Prop)

/-- One step leads from the second argument to the first. -/
inductive Step : Q × List A × ℕ → Q × List A × ℕ → Prop
  | rule {p a ν r w μ} (u : List A) (n : ℕ) (h : R p a ν r w μ) :
      Step (r, w ++ u, n + μ) (p, a :: u, n + ν)

variable {R}

theorem Step.append {d c : Q × List A × ℕ} (h : Step R d c) (u : List A) :
    Step R (d.1, d.2.1 ++ u, d.2.2) (c.1, c.2.1 ++ u, c.2.2) := by
  cases h with
  | rule v n h =>
    have := Step.rule (v ++ u) n h
    rwa [← List.append_assoc] at this

theorem Step.of_append {d : Q × List A × ℕ} {p : Q} {a : A} {v u : List A} {n : ℕ}
    (h : Step R d (p, (a :: v) ++ u, n)) :
    ∃ d', Step R d' (p, a :: v, n) ∧ d = (d'.1, d'.2.1 ++ u, d'.2.2) := by
  rw [List.cons_append] at h
  generalize hn : n = N at h
  cases h with
  | rule _ n h => exact ⟨_, .rule v n h, by rw [List.append_assoc]⟩

/-- More in the counter does no harm. -/
theorem Step.add {d c : Q × List A × ℕ} (h : Step R d c) (i : ℕ) :
    Step R (d.1, d.2.1, d.2.2 + i) (c.1, c.2.1, c.2.2 + i) := by
  cases h with
  | @rule p a ν r w μ u n h =>
    have := Step.rule u (n + i) h
    rwa [Nat.add_right_comm n i μ, Nat.add_right_comm n i ν] at this

/-- `c` can empty its stack and end in the state `r` with `n` in the counter. -/
def Exits (R : Q → A → ℕ → Q → List A → ℕ → Prop) (c : Q × List A × ℕ) (r : Q) (n : ℕ) : Prop :=
  Relation.ReflTransGen (fun c d => Step R d c) c (r, [], n)

section Rank

variable [hwf : IsWellFounded (Q × List A × ℕ) (Step R)]

local notation "rnk" => IsWellFounded.rank (Step R)

theorem rk_le {c : Q × List A × ℕ} {α : Ordinal} (h : ∀ d, Step R d c → rnk d < α) : rnk c ≤ α := by
  rw [IsWellFounded.rank_eq]
  exact Ordinal.iSup_le fun d => Order.succ_le_of_lt (h d.1 d.2)

theorem rk_nil (p : Q) (n : ℕ) : rnk (p, [], n) = 0 :=
  le_antisymm (rk_le fun _ hd => nomatch hd) zero_le

theorem rk_le_append (c : Q × List A × ℕ) (u : List A) : rnk c ≤ rnk (c.1, c.2.1 ++ u, c.2.2) := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    exact rk_le fun d hd => (ih d hd).trans_lt (IsWellFounded.rank_lt_of_rel (hd.append u))

theorem rk_le_add (c : Q × List A × ℕ) (i : ℕ) : rnk c ≤ rnk (c.1, c.2.1, c.2.2 + i) := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    exact rk_le fun d hd => (ih d hd).trans_lt (IsWellFounded.rank_lt_of_rel (hd.add i))

theorem rk_mono (p : Q) (w : List A) {n n' : ℕ} (h : n ≤ n') : rnk (p, w, n) ≤ rnk (p, w, n') := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  exact rk_le_add (p, w, n) i

theorem rk_exit_le {c : Q × List A × ℕ} {r : Q} {n : ℕ} (h : Exits R c r n) (u : List A) :
    rnk (r, u, n) ≤ rnk (c.1, c.2.1 ++ u, c.2.2) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head h _ ih => exact ih.trans (IsWellFounded.rank_lt_of_rel (h.append u)).le

theorem rk_append_le (c : Q × List A × ℕ) (u : List A) (β : Ordinal)
    (hβ : ∀ r n, Exits R c r n → rnk (r, u, n) ≤ β) :
    rnk (c.1, c.2.1 ++ u, c.2.2) ≤ β + rnk c := by
  induction c using hwf.wf.induction with
  | _ c ih =>
    obtain ⟨p, _ | ⟨a, v⟩, n⟩ := c
    · exact (hβ p n .refl).trans (le_add_right le_rfl)
    · refine rk_le fun d hd => ?_
      obtain ⟨d', hd', rfl⟩ := hd.of_append
      refine (ih d' hd' fun r n hr => hβ r n (.head hd' hr)).trans_lt ?_
      gcongr
      exact IsWellFounded.rank_lt_of_rel hd'

variable (R) in
/-- The rank with at most `N` in the counter; `N = ⊤` is allowed and gives the supremum. -/
noncomputable def erk (p : Q) (w : List A) (N : WithTop ℕ) : Ordinal :=
  ⨆ n : {n : ℕ // (n : WithTop ℕ) ≤ N}, rnk (p, w, n.1)

theorem le_erk (p : Q) (w : List A) {n : ℕ} {N : WithTop ℕ} (h : (n : WithTop ℕ) ≤ N) :
    rnk (p, w, n) ≤ erk R p w N :=
  Ordinal.le_iSup (fun n : {n : ℕ // (n : WithTop ℕ) ≤ N} => rnk (p, w, n.1)) ⟨n, h⟩

theorem erk_le {p : Q} {w : List A} {N : WithTop ℕ} {α : Ordinal}
    (h : ∀ n : ℕ, (n : WithTop ℕ) ≤ N → rnk (p, w, n) ≤ α) : erk R p w N ≤ α :=
  Ordinal.iSup_le fun n => h n.1 n.2

theorem erk_coe (p : Q) (w : List A) (n : ℕ) : erk R p w n = rnk (p, w, n) :=
  le_antisymm (erk_le fun _ h => rk_mono p w (by exact_mod_cast h)) (le_erk p w le_rfl)

theorem erk_mono (p : Q) (w : List A) : Monotone (erk R p w) := fun _ _ h =>
  erk_le fun _ h' => le_erk p w (h'.trans h)

/-- A large configuration leads through a large letter. -/
theorem exists_head [Finite Q] (m : Ordinal) (w : List A) (p : Q) (N : WithTop ℕ)
    (h : ω ^ m ≤ erk R p w N) :
    ∃ r a N', ω ^ m ≤ erk R r [a] N' ∧ erk R r [a] N' ≤ erk R p w N := by
  have h0 : 0 < ω ^ m := opow_pos _ omega0_pos
  induction w generalizing p N with
  | nil =>
    refine absurd h (not_le.2 (lt_of_le_of_lt (erk_le fun n _ => ?_) h0))
    rw [rk_nil]
  | cons a u ih =>
    by_cases ha : ω ^ m ≤ erk R p [a] N
    · exact ⟨p, a, N, ha, erk_le fun n hn => (rk_le_append (p, [a], n) u).trans (le_erk _ _ hn)⟩
    by_cases hu : ∃ r N', ω ^ m ≤ erk R r u N' ∧ erk R r u N' ≤ erk R p (a :: u) N
    · obtain ⟨r, N', h1, h2⟩ := hu
      obtain ⟨r', b, N'', h3, h4⟩ := ih r N' h1
      exact ⟨r', b, N'', h3, h4.trans h2⟩
    exfalso
    push Not at ha hu
    -- the exits in the state `r` have a largest counter, or the counters are unbounded
    have hex : ∀ r, ∃ β < ω ^ m, ∀ n n' : ℕ, (n : WithTop ℕ) ≤ N → Exits R (p, [a], n) r n' →
        rnk (r, u, n') ≤ β := by
      intro r
      set X : Set ℕ := {n' | ∃ n : ℕ, (n : WithTop ℕ) ≤ N ∧ Exits R (p, [a], n) r n'} with hX
      have hle : ∀ n' ∈ X, rnk (r, u, n') ≤ erk R p (a :: u) N := by
        rintro n' ⟨n, hn, h⟩
        exact (rk_exit_le h u).trans (le_erk p (a :: u) hn)
      by_cases hb : BddAbove X
      · rcases X.eq_empty_or_nonempty with he | hne
        · exact ⟨0, h0, fun n n' hn h => by
            have h' : n' ∈ X := ⟨n, hn, h⟩
            rw [he] at h'; exact absurd h' (Set.notMem_empty _)⟩
        · have hmem := Nat.sSup_mem hne hb
          refine ⟨rnk (r, u, sSup X), ?_, fun n n' hn h => rk_mono r u (le_csSup hb ⟨n, hn, h⟩)⟩
          by_contra hc
          rw [not_lt, ← erk_coe] at hc
          exact absurd (hu r _ hc) (not_lt.2 (by rw [erk_coe]; exact hle _ hmem))
      · refine ⟨erk R r u ⊤, ?_, fun n n' _ _ => le_erk r u le_top⟩
        by_contra hc
        rw [not_lt] at hc
        refine absurd (hu r _ hc) (not_lt.2 (erk_le fun n _ => ?_))
        obtain ⟨n', hn', hlt⟩ := not_bddAbove_iff.1 hb n
        exact (rk_mono r u hlt.le).trans (hle n' hn')
    choose β hβ h1 using hex
    have hsup : ∃ γ < ω ^ m, ∀ r, β r ≤ γ := by
      haveI : Nonempty Q := ⟨p⟩
      obtain ⟨r, hr⟩ := Finite.exists_max β
      exact ⟨β r, hβ r, hr⟩
    obtain ⟨γ, hγ, h2⟩ := hsup
    refine absurd h (not_le.2 (lt_of_le_of_lt (erk_le fun n hn => ?_)
      (isPrincipal_add_omega0_opow m hγ ha)))
    refine (rk_append_le (p, [a], n) u γ fun r n' hr => (h1 r n n' hn hr).trans (h2 r)).trans ?_
    exact add_le_add le_rfl (le_erk p [a] hn)

/-- **One stack and a counter without a test for zero, `q` states and `k` letters: all ranks of a
terminating system are below `ω ^ (ω * (q * k + 1))`.** -/
theorem rank_lt [Finite Q] [Finite A] (c : Q × List A × ℕ) :
    rnk c < ω ^ (ω * ((Nat.card Q * Nat.card A : ℕ) + 1)) := by
  have h := FoothillPieces.lt_of_chains (F := Q × A) (C := Q × List A × WithTop ℕ)
    (rk := fun c => erk R c.1 c.2.1 c.2.2) (r := fun x => erk R x.1.1 [x.1.2] x.2)
    (θ := fun m => ω ^ m) (fun f => erk_mono f.1 [f.2]) FoothillPieces.strictMono_opow ?_ ?_
    (c.1, c.2.1, (c.2.2 : WithTop ℕ))
  · simpa only [erk_coe, Nat.card_prod] using h
  · intro c m h
    obtain ⟨r, a, N, h1, h2⟩ := exists_head m c.2.1 c.1 c.2.2 h
    exact ⟨((r, a), N), h1, h2⟩
  · rintro ⟨⟨p, a⟩, N⟩ α hα
    change α < erk R p [a] N at hα
    change ∃ c : Q × List A × WithTop ℕ, α ≤ erk R c.1 c.2.1 c.2.2 ∧
      erk R c.1 c.2.1 c.2.2 < erk R p [a] N
    by_contra hc
    push Not at hc
    have h1 : ∀ n : ℕ, (n : WithTop ℕ) ≤ N → rnk (p, [a], n) ≤ α := by
      intro n hn
      refine rk_le fun d hd => ?_
      by_contra hd'
      rw [not_lt] at hd'
      have h2 := hc (d.1, d.2.1, (d.2.2 : WithTop ℕ)) (by simpa only [erk_coe] using hd')
      simp only [erk_coe] at h2
      exact absurd ((IsWellFounded.rank_lt_of_rel hd).trans_le (le_erk p [a] hn)) (not_lt.2 h2)
    exact absurd hα (not_lt.2 (erk_le h1))

end Rank

/-! ### Rank `ω ^ ω` is reached -/

inductive Lt | b | g | c

open Lt

/-- `b` takes one from the counter and writes any number of `b`, below them `g`, which gives the
one back. `c` puts any number in the counter and writes `b`. -/
inductive Ex : Unit → Lt → ℕ → Unit → List Lt → ℕ → Prop
  | popb : Ex () b 0 () [] 0
  | useb (j : ℕ) : Ex () b 1 () (List.replicate j b ++ [g]) 0
  | popg : Ex () g 0 () [] 1
  | usec (m : ℕ) : Ex () c 0 () [b] m

theorem acc_b (n : ℕ) : ∀ u : List Lt, (∀ n' ≤ n, Acc (Step Ex) ((), u, n')) →
    ∀ n' ≤ n, Acc (Step Ex) ((), b :: u, n') := by
  induction n with
  | zero =>
    intro u hu n' hn'
    refine ⟨_, fun d hd => ?_⟩
    generalize hN : n' = N at hd
    cases hd with
    | rule _ n h =>
      cases h with
      | popb => exact hu _ (by omega)
      | useb => omega
  | succ n ih =>
    intro u hu n' hn'
    refine ⟨_, fun d hd => ?_⟩
    generalize hN : n' = N at hd
    cases hd with
    | rule _ m h =>
      cases h with
      | popb => exact hu _ (by omega)
      | useb j =>
        have h1 : ∀ n' ≤ n, Acc (Step Ex) ((), g :: u, n') := by
          intro n' hn'
          refine ⟨_, fun d hd => ?_⟩
          generalize hN : n' = N at hd
          cases hd with
          | rule _ _ h => cases h with | popg => exact hu _ (by omega)
        have h2 : ∀ n' ≤ n, Acc (Step Ex) ((), List.replicate j b ++ g :: u, n') := by
          induction j with
          | zero => exact h1
          | succ j ihj => exact ih _ ihj
        have := h2 (m + 0) (by omega)
        simpa using this

theorem wf : WellFounded (Step Ex) := by
  refine ⟨fun ⟨p, w, n⟩ => ?_⟩
  cases p
  induction w generalizing n with
  | nil => exact ⟨_, fun _ hd => nomatch hd⟩
  | cons a u ih =>
    cases a with
    | b => exact acc_b n u (fun n' _ => ih n') n le_rfl
    | g =>
      refine ⟨_, fun d hd => ?_⟩
      generalize hN : n = N at hd
      cases hd with
      | rule _ _ h => cases h with | popg => exact ih _
    | c =>
      refine ⟨_, fun d hd => ?_⟩
      generalize hN : n = N at hd
      cases hd with
      | rule _ m h =>
        cases h with
        | usec => exact acc_b _ u (fun n' _ => ih n') _ le_rfl

instance : IsWellFounded _ (Step Ex) := ⟨wf⟩

local notation "ρ" => IsWellFounded.rank (Step Ex)

/-- The letter `b` with `n` in the counter adds at least `ω ^ n`. -/
theorem add_le (n : ℕ) (u : List Lt) : ρ ((), u, n) + ω ^ (n : Ordinal) ≤ ρ ((), b :: u, n) := by
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero, opow_zero]
    exact Order.add_one_le_of_lt (IsWellFounded.rank_lt_of_rel (Step.rule u 0 Ex.popb))
  | succ n ih =>
    have h1 : ρ ((), u, n + 1) ≤ ρ ((), g :: u, n) :=
      (IsWellFounded.rank_lt_of_rel (Step.rule u n Ex.popg)).le
    have h2 : ∀ j : ℕ, ρ ((), u, n + 1) + ω ^ (n : Ordinal) * j ≤
        ρ ((), List.replicate j b ++ g :: u, n) := by
      intro j
      induction j with
      | zero => simpa using h1
      | succ j ihj =>
        rw [Nat.cast_succ, mul_add_one, ← add_assoc]
        rw [List.replicate_succ, List.cons_append]
        exact (by gcongr : _ ≤ _).trans (ih _)
    have h3 : ∀ j : ℕ, ρ ((), List.replicate j b ++ g :: u, n) < ρ ((), b :: u, n + 1) := by
      intro j
      have := IsWellFounded.rank_lt_of_rel (Step.rule u n (Ex.useb j))
      simpa using this
    have h4 : ρ ((), u, n + 1) ≤ ρ ((), b :: u, n + 1) := h1.trans (h3 0).le
    rw [← Ordinal.le_sub_of_le h4, Nat.cast_succ, opow_add_one,
      Ordinal.mul_le_iff_of_isSuccLimit isSuccLimit_omega0]
    intro β hβ
    obtain ⟨j, rfl⟩ := lt_omega0.1 hβ
    exact (Ordinal.le_sub_of_le h4).2 ((h2 j).trans (h3 j).le)

/-- **One state, three letters and a counter without a test for zero: rank `ω ^ ω`.** -/
theorem le_rank : ω ^ (ω : Ordinal) ≤ ρ ((), [c], 0) := by
  by_contra h
  rw [not_le, lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0] at h
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨n, rfl⟩ := lt_omega0.1 hm
  have h1 : ρ ((), [b], n) < ρ ((), [c], 0) := by
    simpa using IsWellFounded.rank_lt_of_rel (r := Step Ex) (Step.rule [] 0 (Ex.usec n))
  have h2 := add_le n []
  rw [rk_nil, zero_add] at h2
  exact absurd (h2.trans_lt h1) (not_lt.2 h.le)

end LogicUnity.FoothillCounter

