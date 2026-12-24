import LogicUnity.CrossRepo.ImageCoreExchangeAllRoofs
import LogicUnity.CrossRepo.ImageCoreCofinalLiftSingleCoinduction

/-!
# All-roof branch analysis and request transfer for `ReplyMatrix` (CLOSURE on I)

Self-contained against the repository (no unfiled inbox imports).
Establishes:
1. Singleton-request negative induction (`BadOne`), finite depth (`OneDepth`),
   cut-confinement of `Basic` (`basic_cut_wide`), and confined infinite-height
   fans (`OneFan`).
2. Uniform finite lowering obstruction (`TestAt`, `test_lower_last`,
   `basic_jump_support`, `basic_jump_long_triple`).
3. Fixed-endpoint `CutLimit.matrix_iff_fixed_b` (`S < K` with `b` fixed
   before `t` and `q`).
4. All-roof monotonicity (`ReplyMatrix.absent_above`, `ReplyMatrix.triple_absent_above`),
   singleton request transfer from `W ++ [b] ++ [q]` to every `W ++ [B i] ++ [y]`
   (`ReplyMatrix.req_transfer`), reply extraction and crossing-vs-interleaving
   dichotomy (`ReplyMatrix.branch2_replies`, `ReplyMatrix.branch2_dichotomy`),
   and the exact all-roof 3-way trichotomy (`ReplyMatrix.trichotomy_at_q`,
   `ReplyMatrix.trichotomy_at_roof`).
-/

namespace LogicUnity.CrossRepo.GeminiClosureIMatrixBranches

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-! ## Section 1: Basic cut-confinement and singleton-request negative induction -/

section BasicConfinement

variable {xs W : List Ω} {l m : ℕ} {z a q : Ω}

theorem basic_select (sh : ShapedFacts.Shape (xs ++ [z]) l)
    (r : Refl (BelowR Fact z) xs z l) (head : xs.head? = some a) (mem : a ∈ W)
    (sel : ∀ j x y, W[j]? = some x → W[j + m]? = some y → Link xs l x y) :
    Refl (BelowR Fact z) W z m := by
  have hmem : ∀ y ∈ xs, y < z := fun y j =>
    (List.pairwise_append.mp sh.1).2.2 _ j _ (by simp)
  intro F low
  obtain ⟨f, bd, k, fix, pin, keep⟩ := bounded_refl hmem r low
  refine ⟨f, k, ?_, ?_, ?_⟩
  · intro x i u
    apply fix _ i
    intro y j
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp j
    have e : xs[0]'(by omega) = a := by
      have ne : xs ≠ [] := by intro e; simp [e] at head
      have ll : 0 < xs.length := List.length_pos_iff.mpr ne
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem ll] at head
      exact Option.some.inj head
    have pw := (List.pairwise_append.mp sh.1).1
    exact (u _ mem).trans_le (e.ge.trans (low_of_at pw hn (Nat.zero_le _) le_rfl))
  · intro j x y h t i
    obtain ⟨n, e, w⟩ := sel _ _ _ h t
    exact pin _ _ _ e w i
  · intro zs n h sub
    refine ⟨keep _ _ h.1 sub, ?_⟩
    intro y hy
    obtain ⟨x, j, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hy)
    exact bd _ (sub _ j)

theorem basic_cut_wide (cut : Cut q) (w : 3 ≤ l) (len : xs.length = 2 * l)
    (basic : Basic (BelowR Fact z) z (xs ++ [z]) l)
    (head : xs.head? = some a) (aq : a < q) : ∀ x ∈ xs, x < q := by
  have sh := basic.1
  have r : Refl (BelowR Fact z) xs z l := by
    simpa only [List.dropLast_concat] using basic.2.1
  have pw := (List.pairwise_append.mp sh.1).1
  have eq : xs[0]'(by omega) = a := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at head
    exact Option.some.inj head
  let v := xs[1]'(by omega)
  let t := xs[l - 1]'(by omega)
  let b := xs[l]'(by omega)
  let c := xs[l + 1]'(by omega)
  let y := xs[2 * l - 1]'(by omega)
  have av : a < v := eq.ge.trans_lt (List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega))
  have vt : v < t := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have tb : t < b := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have bc : b < c := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have cy : c < y := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have yz : y < z := (List.pairwise_append.mp sh.1).2.2 _ (List.getElem_mem _) _ (by simp)
  have i0 : Link xs l a b := ⟨0, by rw [List.getElem?_eq_getElem (by omega), eq],
    by rw [Nat.zero_add]; exact List.getElem?_eq_getElem (l := xs) (i := l) (by omega)⟩
  have i1 : Link xs l v c := ⟨1, List.getElem?_eq_getElem _,
    by rw [Nat.add_comm 1 l]; exact List.getElem?_eq_getElem _⟩
  have i2 : Link xs l t y := ⟨l - 1, List.getElem?_eq_getElem _, by
    rw [show l - 1 + l = 2 * l - 1 by omega, List.getElem?_eq_getElem (by omega)]⟩
  have yq : y < q := by
    by_cases gap : ∃ k, t < k ∧ k < b
    · obtain ⟨k, tk, kb⟩ := gap
      have ss : ShapedFacts.Shape [a, v, t, k, b, c, y, z] 4 := by
        simp [ShapedFacts.Shape]; grind
      have rr : Refl (BelowR Fact z) [a, v, t, k, b, c, y] z 4 := by
        apply basic_select sh r head (by simp)
        intro j x y h u
        have n := (List.getElem?_eq_some_iff.mp u).1
        simp only [List.length_cons, List.length_nil] at n
        have : j ≤ 2 := by omega
        interval_cases j
        · simp at h u; subst x y; exact i0
        · simp at h u; subst x y; exact i1
        · simp at h u; subst x y; exact i2
      have fact : Fact [a, v, t, k, b, c, y, z] 4 :=
        fact_of_basic (c := z) rfl ⟨ss, rr, by simp⟩ (by simp [Suitable])
      exact cut fact (by simp) ⟨a, by simp, aq⟩ y (by simp)
    have cov : t ⋖ b := ⟨tb, fun x h k => gap ⟨x, h, k⟩⟩
    have ss : ShapedFacts.Shape [a, t, b, y, z] 2 := by
      simp [ShapedFacts.Shape]; grind
    have rr : Refl (BelowR Fact z) [a, t, b, y] z 2 := by
      apply basic_select sh r head (by simp)
      intro j x y h u
      have n := (List.getElem?_eq_some_iff.mp u).1
      simp only [List.length_cons, List.length_nil] at n
      have : j ≤ 1 := by omega
      interval_cases j
      · simp at h u; subst x y; exact i0
      · simp at h u; subst x y; exact i2
    have fact : Fact [a, t, b, y, z] 2 := by
      apply coinduct z {([a, t, b, y, z], 2)} _ ([a, t, b, y, z], 2) rfl
      rintro p rfl
      refine ⟨rfl, ⟨ss, rr, by simp⟩, ?_⟩
      intro _ us req
      obtain ⟨u, um⟩ := List.exists_mem_of_ne_nil _ req.1
      exact (cov.2 ((req.2.2 _ um).1 _ (by simp)) ((req.2.2 _ um).2 _ (by simp))).elim
    exact cut fact (by simp) ⟨a, by simp, aq⟩ y (by simp)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact (low_of_at pw (show 2 * l - 1 < xs.length by omega)
    (show i ≤ 2 * l - 1 by omega) le_rfl).trans_lt yq

end BasicConfinement

section NegativeInduction

variable {c q p : Ω} {xs : List Ω} {l n : ℕ}

inductive BadOne (c : Ω) : List Ω → ℕ → Prop
  | basic {xs : List Ω} {l : ℕ}
      (n : ¬Basic (BelowR Fact c) c (xs ++ [c]) l) : BadOne c xs l
  | ask {xs : List Ω} {l : ℕ} {a : Ω}
      (s : Suitable (xs ++ [c]) l) (r : ReqAt (xs ++ [c]) l [a])
      (n : ∀ b, Answer (BelowR Fact c) (xs ++ [c]) l [a] [b] →
        BadOne c (extendPair xs l a b) (l + 1)) : BadOne c xs l

theorem BadOne.sound (b : BadOne c xs l) : ¬Fact (xs ++ [c]) l := by
  induction b with
  | basic n => exact fun f => n (fact_unfold (by simp) f).1
  | ask s r _ ih =>
    intro h
    obtain ⟨b, a, f⟩ := fact_steps c _ _ h s _ r
    exact ih b a f

theorem BadOne.complete (n : ¬Fact (xs ++ [c]) l) : BadOne c xs l := by
  by_contra h
  apply n
  let P : List Ω → ℕ → Prop := fun ys m => ¬BadOne c ys m
  have step : OneStep c P := by
    intro ys m h s a r
    unfold P at *
    by_contra! e
    exact h (.ask s r e)
  exact single_coinduct step (fun _ _ h => Classical.byContradiction (fun e => h (.basic e))) h

theorem bad_one_iff : BadOne c xs l ↔ ¬Fact (xs ++ [c]) l :=
  ⟨BadOne.sound, BadOne.complete⟩

def OneDepth (c : Ω) : ℕ → List Ω → ℕ → Prop
  | 0, xs, l => ¬Basic (BelowR Fact c) c (xs ++ [c]) l
  | n + 1, xs, l => (¬Basic (BelowR Fact c) c (xs ++ [c]) l) ∨
      ∃ a, Suitable (xs ++ [c]) l ∧ ReqAt (xs ++ [c]) l [a] ∧
        ∀ b, Answer (BelowR Fact c) (xs ++ [c]) l [a] [b] →
          OneDepth c n (extendPair xs l a b) (l + 1)

theorem OneDepth.step : OneDepth c n xs l → OneDepth c (n + 1) xs l := by
  induction n generalizing xs l with
  | zero => intro h; exact Or.inl h
  | succ n ih =>
    intro h
    rcases h with h | ⟨a, s, r, k⟩
    · exact Or.inl h
    exact Or.inr ⟨a, s, r, fun b h => ih (k b h)⟩

theorem OneDepth.mono {m : ℕ} (nm : n ≤ m) :
    OneDepth c n xs l → OneDepth c m xs l := by
  induction nm with
  | refl => exact id
  | step _ ih => exact fun h => OneDepth.step (ih h)

theorem OneDepth.sound (h : OneDepth c n xs l) : BadOne c xs l := by
  induction n generalizing xs l with
  | zero => exact .basic h
  | succ n ih =>
    rcases h with h | ⟨a, s, r, k⟩
    · exact .basic h
    exact .ask s r (fun b h => ih (k b h))

theorem one_confined (cut : Cut q) (w : 3 ≤ l) (len : xs.length = 2 * l)
    (head : xs.head? = some p) (pq : p < q) (no : ¬OneDepth c 0 xs l) :
    ∀ x ∈ xs, x < q :=
  basic_cut_wide cut w len (Classical.byContradiction no) head pq

inductive OneFan (q c p : Ω) : List Ω → ℕ → Prop
  | fork {xs : List Ω} {l : ℕ} {a : Ω}
      (w : 3 ≤ l) (s : Suitable (xs ++ [c]) l) (r : ReqAt (xs ++ [c]) l [a])
      (inside : ∀ x ∈ xs, x < q)
      (fin : ∀ b, Answer (BelowR Fact c) (xs ++ [c]) l [a] [b] →
        ∃ n, OneDepth c n (extendPair xs l a b) (l + 1))
      (unb : ∀ n, ∃ b < q, Answer (BelowR Fact c) (xs ++ [c]) l [a] [b] ∧
        ¬OneDepth c n (extendPair xs l a b) (l + 1)) : OneFan q c p xs l
  | later {xs : List Ω} {l : ℕ} {a b : Ω}
      (s : Suitable (xs ++ [c]) l) (r : ReqAt (xs ++ [c]) l [a])
      (inside : ∀ x ∈ xs, x < q)
      (ans : Answer (BelowR Fact c) (xs ++ [c]) l [a] [b]) (bq : b < q)
      (next : OneFan q c p (extendPair xs l a b) (l + 1)) :
      OneFan q c p xs l

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem one_params (w : 3 ≤ l) (len : xs.length = 2 * l) (head : xs.head? = some p)
    (a b : Ω) : 3 ≤ l + 1 ∧ (extendPair xs l a b).length = 2 * (l + 1) ∧
      (extendPair xs l a b).head? = some p ∧ b ∈ extendPair xs l a b := by
  refine ⟨by omega, extendPair_len len, ?_, ?_⟩
  · exact (expand_head (by omega) head : (expand xs [a] [b] l).head? = some p)
  · change b ∈ expand xs [a] [b] l
    exact List.mem_append_right _ (by simp)

theorem BadOne.fan (cut : Cut q) (pq : p < q) (b : BadOne c xs l)
    (no : ¬∃ n, OneDepth c n xs l) (w : 3 ≤ l) (len : xs.length = 2 * l)
    (head : xs.head? = some p) : OneFan q c p xs l := by
  classical
  induction b with
  | basic n => exact (no ⟨0, n⟩).elim
  | @ask xs l a s r k ih =>
    have inside := one_confined cut w len head pq (fun b => no ⟨0, b⟩)
    by_cases t : ∃ b, Answer (BelowR Fact c) (xs ++ [c]) l [a] [b] ∧
        ¬∃ n, OneDepth c n (extendPair xs l a b) (l + 1)
    · obtain ⟨b, ans, j⟩ := t
      obtain ⟨w', len', head', m⟩ := one_params w len head a b
      have bq := one_confined cut w' len' head' pq (fun e => j ⟨0, e⟩) b m
      exact .later s r inside ans bq (ih b ans j w' len' head')
    push Not at t
    refine .fork w s r inside t ?_
    intro n
    have e : ∃ b, Answer (BelowR Fact c) (xs ++ [c]) l [a] [b] ∧
        ¬OneDepth c n (extendPair xs l a b) (l + 1) := by
      by_contra! e
      exact no ⟨n + 1, Or.inr ⟨a, s, r, e⟩⟩
    obtain ⟨b, ans, j⟩ := e
    obtain ⟨w', len', head', m⟩ := one_params w len head a b
    have bq := one_confined cut w' len' head' pq
      (fun e => j (OneDepth.mono (Nat.zero_le n) e)) b m
    exact ⟨b, bq, ans, j⟩

end NegativeInduction

/-! ## Section 2: Uniform finite lowering obstruction for depth-0 failures -/

section BasicJump

variable {W : List Ω} {l : ℕ} {c t b : Ω} {F : Finset Ω} {g : Ω → Ω}

def TestAt (c : Ω) (V : List Ω) (l : ℕ) (F : Finset Ω) : Prop :=
  ∃ f, (∀ x ∈ F, ∀ y ∈ F, x < y → f x < f y) ∧
    (∀ x ∈ F, (∀ y ∈ V, x < y) → f x = x) ∧
    (∀ i x y, V[i]? = some x → V[i + l]? = some y → y ∈ F → f y = x) ∧
    (∀ zs m, BelowR Fact c zs m → (∀ y ∈ zs, y ∈ F) → BelowR Fact c (zs.map f) m)

theorem test_lower_last (w : 0 < l) (ne : W ≠ []) (bt : b < t) (tc : t < c)
    (wb : ∀ x ∈ W, x < b) (_low : ∀ x ∈ F, x < c)
    (r : Refl (BelowR Fact c) (W ++ [b]) c l)
    (pos : PosCopy b (F ∪ W.toFinset ∪ {t}) g)
    (val : g t = b) (bd : ∀ x ∈ F, g x < c) :
    TestAt c (W ++ [t]) l F := by
  classical
  have sub (x) (i : x ∈ F) : x ∈ F ∪ W.toFinset ∪ {t} :=
    Finset.mem_union_left _ (Finset.mem_union_left _ i)
  have fix (x) (i : x ∈ W) : g x = x :=
    pos.2.1 _ (by simp [i]) (wb _ i)
  have mapEq : (W ++ [t]).map g = W ++ [b] := by
    rw [List.map_append, List.map_singleton, val]
    congr 1
    exact (List.map_congr_left (g := id) fix).trans (List.map_id _)
  have img (x) (i : x ∈ F.image g) : x < c := by
    obtain ⟨y, j, rfl⟩ := Finset.mem_image.mp i
    exact bd _ j
  have before : ∀ y ∈ W ++ [b], y < c := by
    intro y m
    rcases List.mem_append.mp m with h | h
    · exact (wb _ h).trans (bt.trans tc)
    exact (List.mem_singleton.mp h).trans_lt (bt.trans tc)
  obtain ⟨f, bnd, k, hfix, pin, keep⟩ := bounded_refl before r img
  have im (x) (i : x ∈ F) : g x ∈ F.image g := Finset.mem_image_of_mem _ i
  refine ⟨f ∘ g, fun x i y j xy => k _ (im _ i) _ (im _ j) (pos.1 _ (sub _ i) _ (sub _ j) xy), ?_, ?_, ?_⟩
  · intro x i h
    obtain ⟨y, ym⟩ := List.exists_mem_of_ne_nil _ ne
    have xb : x < b := (h y (List.mem_append_left _ ym)).trans (wb y ym)
    have eq := pos.2.1 _ (sub _ i) xb
    refine (hfix _ (im _ i) ?_).trans eq
    intro y j
    rw [eq]
    rcases List.mem_append.mp j with k | k
    · exact h _ (List.mem_append_left _ k)
    exact (List.mem_singleton.mp k) ▸ xb
  · intro j x y hx hy i
    have gx : g x = x := by
      have jfit := (List.getElem?_eq_some_iff.mp hy).1
      have jlt : j < W.length := by simp at jfit; omega
      have mem : x ∈ W := by
        rw [List.getElem?_append_left jlt] at hx
        exact List.mem_of_getElem? hx
      exact fix _ mem
    have leq (i : ℕ) (s : Ω) (e : (W ++ [t])[i]? = some s) :
        (W ++ [b])[i]? = some (g s) := by
      rw [← mapEq, List.getElem?_map, e, Option.map_some]
    exact (pin j (g x) (g y) (leq _ _ hx) (leq _ _ hy) (im _ i)).trans gx
  · intro zs m h onF
    have good := pos.2.2 _ _ (fun x i => sub _ (onF _ i)) h.1
    refine ⟨?_, ?_⟩
    · rw [← List.map_map]
      exact keep _ _ good (fun x i => by
        obtain ⟨y, j, rfl⟩ := List.mem_map.mp i
        exact im _ (onF _ j))
    intro x j
    obtain ⟨y, i, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? j)
    exact bnd _ (im _ (onF _ i))

theorem basic_jump_support (w : 3 ≤ l) (len : W.length + 1 = 2 * l) (ne : W ≠ [])
    (tc : t < c) (_wt : ∀ x ∈ W, x < t)
    (sh : ShapedFacts.Shape (W ++ [t] ++ [c]) l)
    (bad : ¬Basic (BelowR Fact c) c (W ++ [t] ++ [c]) l) :
    ∃ F : Finset Ω, (∀ x ∈ F, x < c) ∧
      ∀ b < t, (∀ x ∈ W, x < b) → Basic (BelowR Fact c) c (W ++ [b] ++ [c]) l →
        ∀ g, PosCopy b (F ∪ W.toFinset ∪ {t}) g → g t = b →
          ∃ x ∈ F, c ≤ g x := by
  classical
  have h : ¬Refl (BelowR Fact c) (W ++ [t]) c l := by
    intro r
    exact bad ⟨sh, by rwa [List.dropLast_concat], by simp; omega⟩
  change ¬(∀ F : Finset Ω, (∀ x ∈ F, x < c) → TestAt c (W ++ [t]) l F) at h
  push Not at h
  obtain ⟨F, low, fail⟩ := h
  refine ⟨F, low, ?_⟩
  intro b bt wb good g pos val
  by_contra! bd
  have r := good.2.1
  rw [List.dropLast_concat] at r
  exact fail (test_lower_last (by omega) ne bt tc wb low r pos val bd)

end BasicJump

/-! ## Section 3: Fixed-endpoint matrix characterization, request transfer, and all-roof trichotomy -/

section MatrixBranches

variable {reg : Reg Ω} {d p q b x a y r : Ω} {xs : List Ω} {l : ℕ} {Y B : ℕ → Ω}

/-- Strengthening of `CutLimit.matrix_iff`: the limiting endpoint `b`
is fixed uniformly before `t` and `q`. -/
theorem CutLimit.matrix_iff_fixed_b (c : CutLimit (stageOneI reg)) :
    stageOneI reg < leastCoreI reg ↔
      ∃ p xs l x b, ∀ t < stageOneI reg, ∃ q, t < q ∧
        ∃ Y B, ReplyMatrix reg (stageOneI reg) p xs l x q b Y B := by
  constructor
  · intro h
    have k : ¬∀ p < stageOneI reg, ¬EscapeAt (stageOneI reg) p :=
      fun i => h.ne ((c.signed_stage reg).mpr i)
    push Not at k
    obtain ⟨p, j, i⟩ := k
    obtain ⟨xs, l, x, r⟩ := escape_iff_single.mp i
    obtain ⟨q, s, e, v⟩ := c {p} (by simpa)
    obtain ⟨f, u⟩ := r.least_replies reg v (e p (by simp)) s
    obtain ⟨b, w⟩ := u.endpoint
    refine ⟨p, xs, l, x, b, fun t low => ?_⟩
    exact w.matrix reg (next_spec reg (Iio_botI_countable reg)).2.2.1 low
  rintro ⟨p, xs, l, x, b, r⟩
  obtain ⟨_, _, _, _, m⟩ := r _ (botI_lt_stageOneI reg)
  exact m.gap reg

/-- Helper: all entries of `extendPair xs l x b` lie strictly below `q`,
and `extendPair xs l x b` has length `2 * (l + 1)` and head `some p`. -/
theorem ReplyMatrix.endpoint_meta (m : ReplyMatrix reg d p xs l x q b Y B) :
    (extendPair xs l x b).length = 2 * (l + 1) ∧
    (extendPair xs l x b).head? = some p ∧
    (∀ z ∈ extendPair xs l x b, z < q) ∧
    (∀ z ∈ xs.take l ++ [x] ++ xs.drop l, z < b) := by
  have len := m.test.size
  have wide := m.test.wide
  have ep := ((answer_one_iff len).mp m.endpoint).2.2
  have wlt : ∀ z ∈ xs.take l ++ [x] ++ xs.drop l, z < b := before_last ep
  have hlen : (extendPair xs l x b).length = 2 * (l + 1) := extendPair_len len
  have hhead : (extendPair xs l x b).head? = some p := by
    exact (expand_head (by omega) m.test.head : (expand xs [x] [b] l).head? = some p)
  have hlt : ∀ z ∈ extendPair xs l x b, z < q := by
    intro z hz
    change z ∈ (xs.take l ++ [x] ++ xs.drop l) ++ [b] at hz
    rcases List.mem_append.mp hz with h | h
    · exact (wlt _ h).trans m.inside
    · exact (List.mem_singleton.mp h).trans_lt m.inside
  exact ⟨hlen, hhead, hlt, wlt⟩

/-- The missing endpoint row fails not only at `q`, but at every roof `y ≥ q`. -/
theorem ReplyMatrix.absent_above (m : ReplyMatrix reg d p xs l x q b Y B)
    (qy : q ≤ y) : ¬Fact (extendPair xs l x b ++ [y]) (l + 1) := by
  intro h
  exact m.absent (Cut.descend reg m.test.cut le_rfl qy (ReplyMatrix.endpoint_meta m).2.2.1 h)

/-- A failed long triple `[B i, b, q]` stays failed at every roof `y ≥ q`. -/
theorem ReplyMatrix.triple_absent_above (m : ReplyMatrix reg d p xs l x q b Y B)
    {i : ℕ} (no : ¬Fact [B i, b, q] 1) (qy : q ≤ y) : ¬Fact [B i, b, y] 1 := by
  intro h
  have lo : ∀ z ∈ ([B i, b] : List Ω), z < q := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact (m.bounded i).trans m.inside
    · exact m.inside
  exact no (Cut.descend reg m.test.cut le_rfl qy lo h)

/-- Any singleton request valid on `extendPair xs l x b ++ [q]` is simultaneously
a valid singleton request on `extendPair xs l x (B i) ++ [y]` for every `i` and
every `y ≥ q`. -/
theorem ReplyMatrix.req_transfer (m : ReplyMatrix reg d p xs l x q b Y B)
    (req : ReqAt (extendPair xs l x b ++ [q]) (l + 1) [a])
    (i : ℕ) (qy : q ≤ y) :
    ReqAt (extendPair xs l x (B i) ++ [y]) (l + 1) [a] := by
  have len := m.test.size
  have wide := m.test.wide
  have htake (z w : Ω) :
      (extendPair xs l x z ++ [w]).take (l + 1) = xs.take l ++ [x] := by
    change (xs.take l ++ [x] ++ xs.drop l ++ [z] ++ [w]).take (l + 1) = xs.take l ++ [x]
    rw [List.append_assoc (xs.take l ++ [x]), List.append_assoc (xs.take l ++ [x]),
      List.take_left' (by simp [len]; omega)]
  have hdrop (z w : Ω) :
      (extendPair xs l x z ++ [w]).drop (l + 1) = xs.drop l ++ [z] ++ [w] := by
    change (xs.take l ++ [x] ++ xs.drop l ++ [z] ++ [w]).drop (l + 1) = xs.drop l ++ [z] ++ [w]
    rw [List.append_assoc (xs.take l ++ [x]), List.append_assoc (xs.take l ++ [x]),
      List.drop_left' (by simp [len]; omega), List.append_assoc]
  refine ⟨req.1, req.2.1, ?_⟩
  intro u hu
  have h1 := (req.2.2 u hu).1
  have h2 := (req.2.2 u hu).2
  rw [htake b q] at h1
  rw [hdrop b q] at h2
  rw [htake (B i) y, hdrop (B i) y]
  refine ⟨h1, ?_⟩
  have hdrop_ne : xs.drop l ≠ [] :=
    List.ne_nil_of_length_pos (by simp [len]; omega)
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hdrop_ne
  have uv : u < v := h2 v (by simp [hv])
  have r := m.test.lower_reply reg (m.levels i).1.le (m.correct i)
  have ep := ((answer_one_iff len).mp r.1).2.2
  have vBi : v < B i := before_last ep v (by simp [hv])
  have Biy : B i < y := ((m.bounded i).trans m.inside).trans_le qy
  intro z hz
  simp only [List.mem_append, List.mem_singleton] at hz
  rcases hz with (hz | rfl) | rfl
  · exact h2 z (by simp [hz])
  · exact uv.trans vBi
  · exact (uv.trans vBi).trans Biy

/-- Under any singleton request `a` valid on `extendPair xs l x b ++ [q]`,
every candidate `B i` produces an answer `y_i ∈ (B i, q)` whose completed
row holds across the entire interval `[q, Y i]`. -/
theorem ReplyMatrix.branch2_replies (m : ReplyMatrix reg d p xs l x q b Y B)
    (req : ReqAt (extendPair xs l x b ++ [q]) (l + 1) [a]) (i : ℕ) :
    ∃ y, B i < y ∧ y < q ∧
      Answer (BelowR Fact (Y i)) (extendPair xs l x (B i) ++ [Y i]) (l + 1) [a] [y] ∧
      Answer (BelowR Fact q) (extendPair xs l x (B i) ++ [q]) (l + 1) [a] [y] ∧
      ∀ z, q ≤ z → z ≤ Y i →
        Fact (extendPair (extendPair xs l x (B i)) (l + 1) a y ++ [z]) (l + 2) := by
  have len := m.test.size
  have wide := m.test.wide
  have lenB : (extendPair xs l x (B i)).length = 2 * (l + 1) := extendPair_len len
  have suit : Suitable (extendPair xs l x (B i) ++ [Y i]) (l + 1) :=
    ⟨by simp [lenB], by omega⟩
  have reqBi := ReplyMatrix.req_transfer m req i (m.levels i).1.le
  obtain ⟨y, ansY, factY⟩ := fact_steps (Y i) _ _ (m.correct i).2 suit a reqBi
  have ans_iff := (answer_one_iff lenB).mp ansY
  have B_lt_y : B i < y := ans_iff.1 (B i) (by change B i ∈ (xs.take l ++ [x] ++ xs.drop l) ++ [B i]; simp)
  have hhead : (extendPair (extendPair xs l x (B i)) (l + 1) a y).head? = some p := by
    have h1 : (extendPair xs l x (B i)).head? = some p :=
      (expand_head (by omega) m.test.head : (expand xs [x] [B i] l).head? = some p)
    exact (expand_head (by omega) h1 : (expand (extendPair xs l x (B i)) [a] [y] (l + 1)).head? = some p)
  have low : ∀ z ∈ extendPair (extendPair xs l x (B i)) (l + 1) a y, z < q := by
    have cut_bound := m.test.cut factY (by simp [extendPair_len lenB]; omega)
      ⟨p, List.mem_append_left _ (List.mem_of_head? hhead), m.test.above⟩
    rwa [List.dropLast_concat] at cut_bound
  have y_lt_q : y < q := low y (List.mem_append_right _ (by simp))
  have ansQ : Answer (BelowR Fact q) (extendPair xs l x (B i) ++ [q]) (l + 1) [a] [y] :=
    (answer_one_iff lenB).mpr ⟨ans_iff.1, y_lt_q, ans_iff.2.2⟩
  refine ⟨y, B_lt_y, y_lt_q, ansY, ansQ, fun z qz zY => ?_⟩
  exact Cut.descend reg m.test.cut qz zY low factY

/-- Dichotomy for the transferred replies `y_i` in Branch 2:
either some reply reaches or crosses `b` (staying `< q`),
or we obtain a strictly interleaved cofinal sequence `B (g k) < y k < B (g (k+1)) < b`
whose `(l+2)`-rows hold across `[q, Y (g k)]`. -/
theorem ReplyMatrix.branch2_dichotomy (m : ReplyMatrix reg d p xs l x q b Y B)
    (req : ReqAt (extendPair xs l x b ++ [q]) (l + 1) [a]) :
    (∃ i y, b ≤ y ∧ y < q ∧
      ∀ z, q ≤ z → z ≤ Y i →
        Fact (extendPair (extendPair xs l x (B i)) (l + 1) a y ++ [z]) (l + 2)) ∨
    (∃ (g : ℕ → ℕ) (y : ℕ → Ω), StrictMono g ∧
      (∀ k, B (g k) < y k ∧ y k < B (g (k + 1)) ∧ y k < b) ∧
      (∀ t < b, ∃ k, t < y k) ∧
      (∀ k z, q ≤ z → z ≤ Y (g k) →
        Fact (extendPair (extendPair xs l x (B (g k))) (l + 1) a (y k) ++ [z]) (l + 2))) := by
  classical
  choose Yans hB hq _ _ hFact using fun i => ReplyMatrix.branch2_replies m req i
  by_cases hcross : ∃ i, b ≤ Yans i
  · obtain ⟨i, hi⟩ := hcross
    exact Or.inl ⟨i, Yans i, hi, hq i, hFact i⟩
  push Not at hcross
  have step : ∀ i, ∃ j, i < j ∧ Yans i < B j := by
    intro i
    obtain ⟨j, hj⟩ := m.full (Yans i) (hcross i)
    refine ⟨max (i + 1) j, by omega, ?_⟩
    exact hj.trans_le (m.replies.monotone (le_max_right _ _))
  choose next hnext using step
  let g : ℕ → ℕ := Nat.rec 0 (fun _ prev => next prev)
  have hg : StrictMono g := strictMono_nat_of_lt_succ (fun k => (hnext (g k)).1)
  refine Or.inr ⟨g, fun k => Yans (g k), hg, ?_, ?_, fun k z qz zY => hFact (g k) z qz zY⟩
  · intro k
    exact ⟨hB (g k), (hnext (g k)).2, hcross (g k)⟩
  · intro t ht
    obtain ⟨n, hn⟩ := m.full t ht
    have hle : n ≤ g n := hg.id_le n
    exact ⟨n, (hn.trans_le (m.replies.monotone hle)).trans (hB (g n))⟩

/-- Exact 3-way trichotomy at any cut roof `r ≥ q` where the tail `i ≥ j`
satisfies `Fact (extendPair xs l x (B i) ++ [r]) (l+1)`:
1. Depth-0 (`¬Basic` at `r`): one finite `F ⊂ [0, r)` defeats every `i ≥ j`
   for both `[B i, b, y]` (all `y ≥ r`) and `PosCopy (B i)` lowering `b ↦ B i`.
2. Finite positive depth (`OneDepth r (n+1)`): `Basic` holds at `r`, with a
   failing singleton request `a` of depth `n` (whose transferred replies `y_i`
   exist for every `i`).
3. Infinite depth (`OneFan q r p`): `Basic` holds at `r`, and the failure yields
   an unbounded singleton-answer fan confined strictly below `q` (not merely `r`). -/
theorem ReplyMatrix.trichotomy_at_roof (m : ReplyMatrix reg d p xs l x q b Y B)
    (qr : q ≤ r) (j : ℕ)
    (tail : ∀ i, j ≤ i → Fact (extendPair xs l x (B i) ++ [r]) (l + 1)) :
    (∃ F : Finset Ω, (∀ z ∈ F, z < r) ∧
      ∀ i, j ≤ i →
        (∀ y, r ≤ y → ¬Fact [B i, b, y] 1) ∧
        ∀ f, PosCopy (B i) (F ∪ (xs.take l ++ [x] ++ xs.drop l).toFinset ∪ {b}) f →
          f b = B i → ∃ z ∈ F, r ≤ f z) ∨
    (Basic (BelowR Fact r) r (extendPair xs l x b ++ [r]) (l + 1) ∧
      ∃ n a, ReqAt (extendPair xs l x b ++ [r]) (l + 1) [a] ∧
        ∀ y, Answer (BelowR Fact r) (extendPair xs l x b ++ [r]) (l + 1) [a] [y] →
          OneDepth r n (extendPair (extendPair xs l x b) (l + 1) a y) (l + 2)) ∨
    (Basic (BelowR Fact r) r (extendPair xs l x b ++ [r]) (l + 1) ∧
      OneFan q r p (extendPair xs l x b) (l + 1)) := by
  classical
  let W := xs.take l ++ [x] ++ xs.drop l
  have eq (z : Ω) : extendPair xs l x z = W ++ [z] := rfl
  have len := m.test.size
  have wide := m.test.wide
  have hmeta := ReplyMatrix.endpoint_meta m
  have lenW : W.length + 1 = 2 * (l + 1) := by
    have e := hmeta.1
    rw [eq] at e
    simpa using e
  have ne : W ≠ [] := by intro h; simp [h] at lenW; omega
  have wlt : ∀ z ∈ W, z < b := hmeta.2.2.2
  have br : b < r := m.inside.trans_le qr
  have endpoint := ((answer_one_iff len).mp m.endpoint).2.2
  rw [eq] at endpoint
  have sh : ShapedFacts.Shape (W ++ [b] ++ [r]) (l + 1) := by
    have hh := fact_shape endpoint
    refine ⟨List.pairwise_append.mpr ⟨hh.1, by simp, ?_⟩, hh.2.1, ?_⟩
    · intro z i y j'
      rw [List.mem_singleton.mp j']
      rcases List.mem_append.mp i with t | t
      · exact (wlt _ t).trans br
      · exact (List.mem_singleton.mp t).trans_lt br
    simp; omega
  by_cases hbasic : Basic (BelowR Fact r) r (extendPair xs l x b ++ [r]) (l + 1)
  · have bad : BadOne r (extendPair xs l x b) (l + 1) :=
      BadOne.complete (ReplyMatrix.absent_above m qr)
    by_cases hfin : ∃ n, OneDepth r n (extendPair xs l x b) (l + 1)
    · right; left
      obtain ⟨n, hn⟩ := hfin
      cases n with
      | zero => exact (hn hbasic).elim
      | succ n =>
        rcases hn with hno | ⟨a, _, req, hdep⟩
        · exact (hno hbasic).elim
        · exact ⟨hbasic, n, a, req, hdep⟩
    · right; right
      exact ⟨hbasic, bad.fan m.test.cut m.test.above hfin (by omega) hmeta.1 hmeta.2.1⟩
  · left
    have k : ¬Basic (BelowR Fact r) r (W ++ [b] ++ [r]) (l + 1) := by rwa [← eq]
    obtain ⟨F, low, fail⟩ := basic_jump_support (by omega : 3 ≤ l + 1) lenW ne br wlt sh k
    refine ⟨F, low, fun i ji => ?_⟩
    have good := (fact_unfold (c := r) (by simp) (tail i ji)).1
    change Basic (BelowR Fact r) r (extendPair xs l x (B i) ++ [r]) (l + 1) at good
    rw [eq] at good
    have r_low := m.test.lower_reply reg (m.levels i).1.le (m.correct i)
    have below : ∀ z ∈ W, z < B i := by
      have t := ((answer_one_iff len).mp r_low.1).2.2
      rw [eq] at t
      exact before_last t
    have no := fail _ (m.bounded i) below good
    refine ⟨fun y ry htr => ?_, no⟩
    have htr_r : Fact [B i, b, r] 1 := by
      have lo : ∀ z ∈ ([B i, b] : List Ω), z < q := by
        intro z hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact (m.bounded i).trans m.inside
        · exact m.inside
      exact Cut.descend reg m.test.cut qr ry lo htr
    let H := F ∪ W.toFinset ∪ {b}
    have lowH : ∀ z ∈ H, z < r := by
      intro z j'
      rcases Finset.mem_union.mp j' with u | u
      · rcases Finset.mem_union.mp u with v | v
        · exact low _ v
        · exact (wlt _ (List.mem_toFinset.mp v)).trans br
      · exact (Finset.mem_singleton.mp u).trans_lt br
    obtain ⟨f, pos, val, bd⟩ := (triple_iff (m.bounded i) br).mp htr_r H (by simp [H]) lowH
    obtain ⟨z, j', hz⟩ := no f pos val
    exact hz.not_gt (bd _ (by simp [H, j']))

/-- Specialization of `trichotomy_at_roof` to the base cut `r = q` (all `i : ℕ`). -/
theorem ReplyMatrix.trichotomy_at_q (m : ReplyMatrix reg d p xs l x q b Y B) :
    (∃ F : Finset Ω, (∀ z ∈ F, z < q) ∧
      ∀ i, (∀ y, q ≤ y → ¬Fact [B i, b, y] 1) ∧
        ∀ f, PosCopy (B i) (F ∪ (xs.take l ++ [x] ++ xs.drop l).toFinset ∪ {b}) f →
          f b = B i → ∃ z ∈ F, q ≤ f z) ∨
    (Basic (BelowR Fact q) q (extendPair xs l x b ++ [q]) (l + 1) ∧
      ∃ n a, ReqAt (extendPair xs l x b ++ [q]) (l + 1) [a] ∧
        ∀ y, Answer (BelowR Fact q) (extendPair xs l x b ++ [q]) (l + 1) [a] [y] →
          OneDepth q n (extendPair (extendPair xs l x b) (l + 1) a y) (l + 2)) ∨
    (Basic (BelowR Fact q) q (extendPair xs l x b ++ [q]) (l + 1) ∧
      OneFan q q p (extendPair xs l x b) (l + 1)) := by
  have tail : ∀ i, 0 ≤ i → Fact (extendPair xs l x (B i) ++ [q]) (l + 1) :=
    fun i _ => (m.test.lower_reply reg (m.levels i).1.le (m.correct i)).2
  simpa using ReplyMatrix.trichotomy_at_roof m le_rfl 0 tail

/-- Specialization of `trichotomy_at_roof` to every higher cut roof `r = Y j`
(tail `i ≥ j`), with Branch 2b still confined strictly below `q`. -/
theorem ReplyMatrix.trichotomy_at_Y (m : ReplyMatrix reg d p xs l x q b Y B) (j : ℕ) :
    (∃ F : Finset Ω, (∀ z ∈ F, z < Y j) ∧
      ∀ i, j ≤ i →
        (∀ y, Y j ≤ y → ¬Fact [B i, b, y] 1) ∧
        ∀ f, PosCopy (B i) (F ∪ (xs.take l ++ [x] ++ xs.drop l).toFinset ∪ {b}) f →
          f b = B i → ∃ z ∈ F, Y j ≤ f z) ∨
    (Basic (BelowR Fact (Y j)) (Y j) (extendPair xs l x b ++ [Y j]) (l + 1) ∧
      ∃ n a, ReqAt (extendPair xs l x b ++ [Y j]) (l + 1) [a] ∧
        ∀ y, Answer (BelowR Fact (Y j)) (extendPair xs l x b ++ [Y j]) (l + 1) [a] [y] →
          OneDepth (Y j) n (extendPair (extendPair xs l x b) (l + 1) a y) (l + 2)) ∨
    (Basic (BelowR Fact (Y j)) (Y j) (extendPair xs l x b ++ [Y j]) (l + 1) ∧
      OneFan q (Y j) p (extendPair xs l x b) (l + 1)) :=
  ReplyMatrix.trichotomy_at_roof m (m.levels j).1.le j (fun i ji => (m.signs i j).mpr ji)

end MatrixBranches

end LogicUnity.CrossRepo.GeminiClosureIMatrixBranches

#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.basic_cut_wide
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.BadOne.fan
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.basic_jump_support
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.CutLimit.matrix_iff_fixed_b
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.absent_above
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.triple_absent_above
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.req_transfer
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.branch2_replies
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.branch2_dichotomy
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.trichotomy_at_roof
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.trichotomy_at_q
#print axioms LogicUnity.CrossRepo.GeminiClosureIMatrixBranches.ReplyMatrix.trichotomy_at_Y
