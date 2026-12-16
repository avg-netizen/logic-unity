import LogicUnity.CrossRepo.Wilken2021TSBijection
/-!
# W18 — `<lex` is well-founded on every `λ-TS`

Def. 3.35 recurses along `lSeq ∈ [h]^{≤h}` with `h = ht(α₁)+1`. That needs a uniform bound on
the length of tracking sequences (Lemma 3.5 of [17]), and no such bound is in Lean: W15's
`eval_accessible` takes the width `h` as a hypothesis. This module removes the need for it.
Every recursive call of `o` goes `<lex`-down, so it is enough that `<lex` is well-founded on
each `λ-TS`. That is proved here, with no length bound.

* `subLex_step`: lex descent below a fixed prefix is well-founded once it is well-founded
  below every *live* child, i.e. every child that is a proper prefix of an admissible
  sequence. This is the usual tree argument.
* `chainTail_acc`: over a fixed base `τ`, the live nodes are the reference chains of
  Def. 3.18 (`RefEnd`). Along a chain step `x < y ≤ µτ_x` the `ϑ`-argument strictly drops
  (W15 `evalArgDrop`), so no live branch is infinite.
* `lamTS_acc`: on `λ-TS = (υ_{λ+1},…,υ_{λ+m})⌢(chain)⌢(β)`, a lex descent cannot raise
  `m`, because the entry after `υ_{λ+m}` is at most `υ_{λ+m+1}`. It is therefore a lex
  descent in the pair (`m`, chain tail).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

/-! ### Lex descent below a prefix -/

/-- Lex descent among admissible sequences, all extending the fixed prefix `c`. -/
def SubLex (C : List TSOrd → Prop) (c u' u : List TSOrd) : Prop :=
  C (c ++ u') ∧ SeqLexLT u' u

theorem subLex_nil (C : List TSOrd → Prop) (c : List TSOrd) : Acc (SubLex C c) [] :=
  .intro _ fun _ h => by have k := h.2; unfold SeqLexLT at k; cases k

/-- The tree argument: accessibility below `c` from accessibility below its live children. -/
theorem subLex_step (C : List TSOrd → Prop) (c : List TSOrd)
    (H : ∀ a, (∃ w, w ≠ [] ∧ C (c ++ a :: w)) →
      ∀ u, C ((c ++ [a]) ++ u) → Acc (SubLex C (c ++ [a])) u) :
    ∀ u, C (c ++ u) → Acc (SubLex C c) u := by
  have main : ∀ a u', C (c ++ a :: u') → Acc (SubLex C c) (a :: u') := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a iha =>
      intro u' hu
      by_cases live : ∃ w, w ≠ [] ∧ C (c ++ a :: w)
      · have T := H a live u' (by simpa using hu)
        clear hu
        induction T with
        | intro u' _ ihu =>
          refine .intro _ fun v hv => ?_
          obtain ⟨hv, lt⟩ := hv
          cases v with
          | nil => exact subLex_nil C c
          | cons b v =>
            unfold SeqLexLT at lt
            cases lt with
            | rel h => exact iha b h v hv
            | cons h => exact ihu v ⟨by simpa using hv, h⟩
      · have e : u' = [] := by
          by_contra ne
          exact live ⟨u', ne, hu⟩
        subst e
        refine .intro _ fun v hv => ?_
        obtain ⟨hv, lt⟩ := hv
        cases v with
        | nil => exact subLex_nil C c
        | cons b v =>
          unfold SeqLexLT at lt
          cases lt with
          | rel h => exact iha b h v hv
          | cons h => cases h
  intro u hu
  cases u with
  | nil => exact subLex_nil C c
  | cons a u' => exact main a u' hu

/-! ### Reference chains -/

variable {t : TSOrd}

theorem RefEnd.facts {s : List TSOrd} {a : TSOrd} (h : RefEnd t s a) :
    s.getLast? = some a ∧ t < a ∧ IsEps a ∧ a < infOp t ∧ ∀ x ∈ s, t < x ∧ x < infOp t := by
  induction h with
  | first d e u => exact ⟨rfl, d, e, u, by simpa using And.intro d u⟩
  | step _ ab e u _ ih =>
    refine ⟨List.getLast?_concat .., ih.2.1.trans ab, e, u, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h | h
    · exact ih.2.2.2.2 x h
    · rw [List.mem_singleton.mp h]; exact ⟨ih.2.1.trans ab, u⟩

theorem RefEnd.end_unique {s : List TSOrd} {a a' : TSOrd} (h : RefEnd t s a)
    (h' : RefEnd t s a') : a = a' :=
  Option.some.inj (h.facts.1.symm.trans h'.facts.1)

theorem RefEnd.ne_nil {s : List TSOrd} {a : TSOrd} (h : RefEnd t s a) : s ≠ [] := by
  intro e; have k := h.facts.1; rw [e] at k; cases k

/-- Nonempty prefixes of reference chains are reference chains. -/
theorem RefEnd.prefix {s : List TSOrd} {a : TSOrd} (h : RefEnd t s a) :
    ∀ x y, s = x ++ y → x ≠ [] → ∃ e, RefEnd t x e := by
  induction h with
  | @first a d e u =>
    intro x y hs hx
    cases x with
    | nil => exact absurd rfl hx
    | cons x0 x' =>
      obtain ⟨rfl, h2⟩ := List.cons.inj hs
      have hx' : x' = [] := by
        cases x' with
        | nil => rfl
        | cons _ _ => simp at h2
      subst hx'
      exact ⟨_, .first d e u⟩
  | @step s a b R ab e u m ih =>
    intro x y hs hx
    rcases List.eq_nil_or_concat y with rfl | ⟨y', z, rfl⟩
    · rw [List.append_nil] at hs; subst hs; exact ⟨_, .step R ab e u m⟩
    · rw [List.concat_eq_append, ← List.append_assoc] at hs
      exact ih x y' (List.append_singleton_inj.mp hs).1 hx

/-- The last step of a reference chain. -/
theorem RefEnd.snoc_inv {c : List TSOrd} {a a' : TSOrd} (h : RefEnd t (c ++ [a]) a')
    (hc : c ≠ []) :
    ∃ e, RefEnd t c e ∧ e < a ∧ IsEps a ∧ a < infOp t ∧ a ≤ muBase t e := by
  generalize hs : c ++ [a] = s at h
  cases h with
  | first =>
    have k := congrArg List.length hs
    simp only [List.length_append, List.length_singleton] at k
    exact absurd (List.length_eq_zero_iff.mp (by omega)) hc
  | step R ab e u m =>
    obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp hs
    exact ⟨_, R, ab, e, u, m⟩

/-- Admissible tails over a base: a possibly empty reference chain, then one more entry. -/
def ChainTail (t : TSOrd) (u : List TSOrd) : Prop :=
  ∃ c b, u = c ++ [b] ∧ (c = [] ∨ ∃ a, RefEnd t c a)

theorem ChainTail.ne_nil {u : List TSOrd} (h : ChainTail t u) : u ≠ [] := by
  obtain ⟨c, b, rfl, _⟩ := h; simp

/-- A live child of a chain node extends the chain. -/
theorem chainTail_live {c : List TSOrd} {a : TSOrd}
    (live : ∃ w, w ≠ [] ∧ ChainTail t (c ++ a :: w)) : RefEnd t (c ++ [a]) a := by
  obtain ⟨w, hw, c0, b, e, hc0⟩ := live
  obtain ⟨w', z, rfl⟩ : ∃ w' z, w = w' ++ [z] := by
    rcases List.eq_nil_or_concat w with h | ⟨w', z, h⟩
    · exact absurd h hw
    · exact ⟨w', z, by rw [h, List.concat_eq_append]⟩
  have e' : (c ++ a :: w') ++ [z] = c0 ++ [b] := by rw [← e]; simp
  obtain ⟨rfl, _⟩ := List.append_singleton_inj.mp e'
  rcases hc0 with h0 | ⟨a0, R⟩
  · simp at h0
  obtain ⟨e1, R1⟩ := R.prefix (c ++ [a]) w' (by simp) (by simp)
  have last := R1.facts.1
  rw [List.getLast?_concat] at last
  rwa [← Option.some.inj last] at R1

/-- **Lex is well-founded on chain tails over a fixed base.** -/
theorem chainTail_acc (ht : IsE1 t) :
    ∀ u, ChainTail t u → Acc (SubLex (ChainTail t) []) u := by
  have G : ∀ x : TSOrd, ∀ c e, RefEnd t c e → arg0 (baseΩ t) e = x →
      ∀ u, ChainTail t (c ++ u) → Acc (SubLex (ChainTail t) c) u := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro c e hc hx
      apply subLex_step
      intro a live u hu
      have R := chainTail_live live
      obtain ⟨e', hc', ea, epa, _, am⟩ := R.snoc_inv hc.ne_nil
      obtain rfl := hc.end_unique hc'
      obtain ⟨_, te, epe, eu, _⟩ := hc.facts
      have drop := evalArgDrop ht epe te eu epa ea am
      rw [hx] at drop
      exact ih _ drop (c ++ [a]) a R rfl u hu
  have K := subLex_step (ChainTail t) [] (fun a live u hu => by
    have R := chainTail_live live
    exact G _ ([] ++ [a]) a R rfl u hu)
  intro u hu
  exact K u (by simpa using hu)

/-! ### `λ-TS` -/

theorem segPrefix_length (l : TSOrd) (m : ℕ) : (segPrefix l m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [segPrefix, ih]

theorem segPrefix_extend (l : TSOrd) (m k : ℕ) :
    ∃ w, segPrefix l (m + k + 1) = segPrefix l m ++ upsilon (l + ↑m + 1) :: w := by
  induction k with
  | zero => exact ⟨[], by simp [segPrefix]⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w ++ [upsilon (l + ↑(m + k + 1) + 1)], ?_⟩
    rw [show m + (k + 1) + 1 = (m + k + 1) + 1 by omega, segPrefix, hw]
    simp

theorem seqLex_cancel {p u v : List TSOrd} (h : SeqLexLT (p ++ u) (p ++ v)) : SeqLexLT u v := by
  induction p with
  | nil => simpa using h
  | cons x p ih =>
    unfold SeqLexLT at h
    cases h with
    | cons h => exact ih h
    | rel h => exact absurd h (lt_irrefl x)

/-- The canonical split `s = (υ_{λ+1},…,υ_{λ+m})⌢u` of a `λ-TS` sequence. -/
theorem lamTS_decomp {l : TSOrd} {s : List TSOrd} (h : IsLamTS l s) :
    ∃ m : ℕ, ∃ u, s = segPrefix l m ++ u ∧ ChainTail (max (upsilon (l + m)) 1) u := by
  obtain ⟨_, b, _, h⟩ := h
  rcases h with ⟨rfl, _, _⟩ | ⟨r, a, rfl, ⟨_, m, c, e, hc⟩, _, _⟩
  · exact ⟨0, [b], by simp [segPrefix], [], b, rfl, .inl rfl⟩
  · refine ⟨m, c ++ [b], ?_, c, b, rfl, hc⟩
    rw [show r ++ [a, b] = (r ++ [a]) ++ [b] by simp, e, List.append_assoc]

theorem lamTS_ne_nil {l : TSOrd} {s : List TSOrd} (h : IsLamTS l s) : s ≠ [] := by
  obtain ⟨m, u, rfl, hu⟩ := lamTS_decomp h
  simp [hu.ne_nil]

private theorem cast_succ_add (l : TSOrd) (k : ℕ) : l + ((k+1 : ℕ) : TSOrd) = l + ↑k + 1 := by
  rw [Nat.cast_succ, add_assoc]

/-- The entry after `υ_{λ+m}` is at most `υ_{λ+m+1}`, and equality ends the sequence. -/
theorem lamTS_head_bound {l : TSOrd} {m : ℕ} {y : TSOrd} {w : List TSOrd}
    (hs : IsLamTS l (segPrefix l m ++ y :: w))
    (hu : ChainTail (max (upsilon (l + m)) 1) (y :: w)) :
    y ≤ upsilon (l + ↑m + 1) ∧ (upsilon (l + ↑m + 1) ≤ y → w = []) := by
  have top : infOp (max (upsilon (l + ↑m)) 1) = upsilon (l + ↑m + 1) :=
    (upsilon_add_one _).symm
  obtain ⟨c, b, e, hc⟩ := hu
  rcases hc with rfl | ⟨a, R⟩
  · simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨?_, fun _ => rfl⟩
    obtain ⟨_, b0, _, h⟩ := hs
    rcases h with ⟨e0, _, le⟩ | ⟨r, a, e0, _, _, le⟩
    · have k := congrArg List.length e0
      simp only [List.length_append, segPrefix_length, List.length_singleton] at k
      have m0 : m = 0 := by omega
      subst m0
      simp only [segPrefix, List.nil_append, List.cons.injEq, and_true] at e0
      rw [e0]; simpa using le
    · have e1 : segPrefix l m ++ [y] = (r ++ [a]) ++ [b0] := by rw [e0]; simp
      obtain ⟨e2, rfl⟩ := List.append_singleton_inj.mp e1
      cases m with
      | zero => simp [segPrefix] at e2
      | succ k =>
        rw [segPrefix] at e2
        obtain ⟨_, rfl⟩ := List.append_singleton_inj.mp e2
        rw [segmentMu_endpoint] at le
        rw [cast_succ_add]; exact le
  · have mem : y ∈ c := by
      have k : y ∈ c ++ [b] := by rw [← e]; simp
      rcases List.mem_append.mp k with k | k
      · exact k
      · -- `c` is nonempty, so `y` is its head
        obtain ⟨c0, c', rfl⟩ : ∃ c0 c', c = c0 :: c' := by
          cases c with
          | nil => exact absurd rfl R.ne_nil
          | cons c0 c' => exact ⟨c0, c', rfl⟩
        simp only [List.cons_append, List.cons.injEq] at e
        rw [e.1]; simp
    have lt := (R.facts.2.2.2.2 y mem).2
    rw [top] at lt
    exact ⟨lt.le, fun k => absurd k (not_le.mpr lt)⟩

/-- Lex descent inside one `λ-TS`. -/
def LamRel (l : TSOrd) (r s : List TSOrd) : Prop := IsLamTS l r ∧ SeqLexLT r s

/-- **`<lex` is well-founded on `λ-TS`**, with no bound on lengths. -/
theorem lamTS_acc (l : TSOrd) : ∀ s, IsLamTS l s → Acc (LamRel l) s := by
  suffices H : ∀ m : ℕ, ∀ u, ChainTail (max (upsilon (l + m)) 1) u →
      IsLamTS l (segPrefix l m ++ u) → Acc (LamRel l) (segPrefix l m ++ u) by
    intro s hs
    obtain ⟨m, u, rfl, hu⟩ := lamTS_decomp hs
    exact H m u hu hs
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro u hu
    have T := chainTail_acc (isE1_max (upsilon_zero_or_eps _)) u hu
    revert hu
    induction T with
    | intro u _ ihu =>
      intro hu hs
      refine .intro _ fun r ⟨hr, lt⟩ => ?_
      obtain ⟨m', u', rfl, hu'⟩ := lamTS_decomp hr
      rcases lt_trichotomy m' m with h | rfl | h
      · exact ihm m' h u' hu' hr
      · exact ihu u' ⟨by simpa using hu', seqLex_cancel lt⟩ hu' hr
      · exfalso
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
        obtain ⟨w, hw⟩ := segPrefix_extend l m k
        rw [hw, List.append_assoc, List.cons_append] at lt
        have lt' := seqLex_cancel lt
        cases u with
        | nil => unfold SeqLexLT at lt'; cases lt'
        | cons y v =>
          obtain ⟨b1, b2⟩ := lamTS_head_bound hs hu
          unfold SeqLexLT at lt'
          cases lt' with
          | rel h' => exact absurd b1 (not_le.mpr h')
          | cons h' =>
            rw [b2 le_rfl] at h'
            generalize w ++ u' = z at h'
            cases h'

#print axioms subLex_nil
#print axioms subLex_step
#print axioms RefEnd.facts
#print axioms RefEnd.end_unique
#print axioms RefEnd.ne_nil
#print axioms RefEnd.prefix
#print axioms RefEnd.snoc_inv
#print axioms ChainTail.ne_nil
#print axioms chainTail_live
#print axioms chainTail_acc
#print axioms segPrefix_length
#print axioms segPrefix_extend
#print axioms seqLex_cancel
#print axioms lamTS_decomp
#print axioms lamTS_ne_nil
#print axioms lamTS_head_bound
#print axioms lamTS_acc
end LogicUnity.CrossRepo.Wilken2021
