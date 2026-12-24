import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.Data.List.Lex
import Mathlib.SetTheory.Cardinal.ToNat
import LogicUnity.CrossRepo.RoadCrossRootMainBenchUipRam

/-!
# A partition property of ordinals with sums and products, proved from Cantor normal forms

W = ω^(ω^ω). `Emb g`: g is an increasing map of W^ω into itself with g 1 = 1 that respects sums and the products x·ω^(ω^j), and takes powers of W to powers of W.
`ramsey_ord`: for each finite tuple p below W^ω and each colouring of tuples with finitely many colours there is such a map h, so that all tuples h ∘ g ∘ p have one colour.
The module imports mathlib and Ramsey's theorem only, nothing about patterns.
-/

namespace LogicUnity.CrossRepo.MainBenchUip
open Ordinal

set_option autoImplicit false

universe u

/-! ### Sums of powers -/

/-- ω^f(a) + ω^f(b) + … -/
noncomputable def S (f : Ordinal.{u} → Ordinal.{u}) (L : List Ordinal.{u}) : Ordinal.{u} := (L.map fun e => ω ^ f e).sum

theorem S_cons (f : Ordinal.{u} → Ordinal.{u}) (a : Ordinal.{u}) (L : List Ordinal.{u}) : S f (a :: L) = ω ^ f a + S f L := by simp [S]

theorem S_append (f : Ordinal.{u} → Ordinal.{u}) (L M : List Ordinal.{u}) : S f (L ++ M) = S f L + S f M := by simp [S]

theorem S_small {f : Ordinal.{u} → Ordinal.{u}} {γ : Ordinal.{u}} : ∀ L : List Ordinal.{u}, (∀ e ∈ L, f e < γ) → S f L < ω ^ γ
  | [], _ => by simpa [S] using opow_pos γ omega0_pos
  | a :: L, h => by
    rw [S_cons]
    exact isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr (h a (by simp))) (S_small L fun e he => h e (by simp [he]))

/-- Every ordinal is such a sum. -/
theorem exps (x : Ordinal.{u}) : ∃ L : List Ordinal.{u}, S id L = x ∧ ∀ e ∈ L, ω ^ e ≤ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl | h0
    · exact ⟨[], rfl, by simp⟩
    let e := log ω x
    have p : (0 : Ordinal.{u}) < ω ^ e := opow_pos _ omega0_pos
    have le : ω ^ e ≤ x := opow_log_le_self _ h0
    obtain ⟨L, h1, h2⟩ := ih (x % ω ^ e) ((mod_lt _ p.ne').trans_le le)
    obtain ⟨n, hn⟩ := lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    refine ⟨List.replicate n e ++ L, ?_, fun d hd => ?_⟩
    · rw [S_append, h1]
      have : S id (List.replicate n e) = ω ^ e * n := by
        have (n : ℕ) : S id (List.replicate n e) = ω ^ e * n := by
          induction n with
          | zero => simp [S]
          | succ n ih => rw [List.replicate_succ, S_cons, ih, Nat.add_comm n 1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]; rfl
        exact this n
      rw [this, ← hn]; exact div_add_mod _ _
    · rcases List.mem_append.mp hd with h | h
      · rw [List.eq_of_mem_replicate h]; exact le
      · exact (h2 d h).trans (mod_le _ _)

section Strict
variable {β : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}}

/-- f is increasing below β. -/
def Inc (β : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) : Prop := ∀ a b, a < b → b < β → f a < f b

/-- The normal form does not depend on f. -/
theorem nz : ∀ L : List Ordinal.{u}, (∀ e ∈ L, e < β) → ∃ M : List Ordinal.{u}, (∀ e ∈ M, e < β) ∧ M.Pairwise (· ≥ ·) ∧ ∀ f, Inc β f → S f M = S f L
  | [], _ => ⟨[], by simp, List.Pairwise.nil, fun _ _ => rfl⟩
  | a :: L, h => by
    obtain ⟨M, h1, h2, h3⟩ := nz L fun e he => h e (by simp [he])
    have ha := h a (by simp)
    match M, h1, h2, h3 with
    | [], _, _, h3 => exact ⟨[a], by simpa using ha, List.pairwise_singleton _ _, fun f hf => by rw [S_cons, S_cons, h3 f hf]⟩
    | b :: M, h1, h2, h3 =>
      by_cases l : a < b
      · refine ⟨b :: M, h1, h2, fun f hf => ?_⟩
        rw [S_cons f a, ← h3 f hf, S_cons, ← add_assoc, Ordinal.add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr (hf a b l (h1 b (by simp)))) le_rfl]
      · refine ⟨a :: b :: M, fun e he => ?_, List.pairwise_cons.mpr ⟨fun e he => ?_, h2⟩, fun f hf => by rw [S_cons f a, S_cons f a, h3 f hf]⟩
        · rcases List.mem_cons.mp he with rfl | he
          exacts [ha, h1 e he]
        · rcases List.mem_cons.mp he with rfl | he
          exacts [not_lt.mp l, ((List.pairwise_cons.mp h2).1 e he).trans (not_lt.mp l)]

theorem S_lex (hf : Inc β f) : ∀ {L M : List Ordinal.{u}}, (∀ e ∈ M, e < β) → L.Pairwise (· ≥ ·) → L < M → S f L < S f M
  | _, [], _, _, h => absurd h (List.not_lt_nil _)
  | [], b :: M, _, _, _ => by rw [S_cons]; exact lt_of_lt_of_le (by simpa [S] using opow_pos _ omega0_pos) le_self_add
  | a :: L, b :: M, hM, d, h => by
    have hb := hM b (by simp)
    rcases List.cons_lt_cons_iff.mp h with l | ⟨rfl, l⟩
    · refine (S_small (γ := f b) (a :: L) fun e he => ?_).trans_le (by rw [S_cons]; exact le_self_add)
      rcases List.mem_cons.mp he with rfl | he
      · exact hf _ _ l hb
      · exact hf _ _ (((List.pairwise_cons.mp d).1 e he).trans_lt l) hb
    · rw [S_cons, S_cons]
      exact (add_lt_add_iff_left _).mpr (S_lex hf (fun e he => hM e (by simp [he])) (List.pairwise_cons.mp d).2 l)

/-- **Sums are compared in the same way after an increasing change of the exponents.** -/
theorem S_lt (hf : Inc β f) {L M : List Ordinal.{u}} (hL : ∀ e ∈ L, e < β) (hM : ∀ e ∈ M, e < β) (h : S id L < S id M) : S f L < S f M := by
  have hi : Inc β id := fun _ _ l _ => l
  obtain ⟨L', a1, a2, a3⟩ := nz L hL
  obtain ⟨M', b1, b2, b3⟩ := nz M hM
  rw [← a3 f hf, ← b3 f hf]
  rw [← a3 id hi, ← b3 id hi] at h
  rcases lt_trichotomy L' M' with l | rfl | l
  · exact S_lex hf b1 a2 l
  · exact absurd h (lt_irrefl _)
  · exact absurd h (S_lex hi a1 b2 l).not_gt

theorem S_eq (hf : Inc β f) {L M : List Ordinal.{u}} (hL : ∀ e ∈ L, e < β) (hM : ∀ e ∈ M, e < β) (h : S id L = S id M) : S f L = S f M := by
  have hi : Inc β id := fun _ _ l _ => l
  obtain ⟨L', a1, a2, a3⟩ := nz L hL
  obtain ⟨M', b1, b2, b3⟩ := nz M hM
  rw [← a3 f hf, ← b3 f hf]
  rw [← a3 id hi, ← b3 id hi] at h
  rcases lt_trichotomy L' M' with l | rfl | l
  · exact absurd h (S_lex hi b1 a2 l).ne
  · rfl
  · exact absurd h (S_lex hi a1 b2 l).ne'

/-- The map x = ω^a + ω^b + … ↦ ω^f(a) + ω^f(b) + … -/
noncomputable def act (f : Ordinal.{u} → Ordinal.{u}) (x : Ordinal.{u}) : Ordinal.{u} := S f (exps x).choose

theorem ch_small {x : Ordinal.{u}} (h : x < ω ^ β) : ∀ e ∈ (exps x).choose, e < β := fun e he =>
  (opow_lt_opow_iff_right one_lt_omega0).mp (((exps x).choose_spec.2 e he).trans_lt h)

theorem act_S (hf : Inc β f) {L : List Ordinal.{u}} (hL : ∀ e ∈ L, e < β) : act f (S id L) = S f L :=
  S_eq hf (ch_small (S_small L hL)) hL (exps _).choose_spec.1

theorem act_lt (hf : Inc β f) {x y : Ordinal.{u}} (h : x < y) (hy : y < ω ^ β) : act f x < act f y :=
  S_lt hf (ch_small (h.trans hy)) (ch_small hy) (by rw [(exps x).choose_spec.1, (exps y).choose_spec.1]; exact h)

theorem act_add (hf : Inc β f) {x y : Ordinal.{u}} (hx : x < ω ^ β) (hy : y < ω ^ β) : act f (x + y) = act f x + act f y := by
  have e : S id ((exps x).choose ++ (exps y).choose) = x + y := by rw [S_append, (exps x).choose_spec.1, (exps y).choose_spec.1]
  rw [← e, act_S hf fun d hd => (List.mem_append.mp hd).elim (ch_small hx d) (ch_small hy d), S_append]; rfl

theorem act_pow (hf : Inc β f) {e : Ordinal.{u}} (he : e < β) : act f (ω ^ e) = ω ^ f e := by
  have := act_S hf (L := [e]) (by simpa using he)
  simpa [S] using this

theorem act_small {f : Ordinal.{u} → Ordinal.{u}} {γ : Ordinal.{u}} (h : ∀ e < β, f e < γ) {x : Ordinal.{u}} (hx : x < ω ^ β) : act f x < ω ^ γ :=
  S_small _ fun e he => h e (ch_small hx e he)
end Strict

/-- Only the leading exponent matters for a product with ω^δ. -/
theorem lead {a x δ : Ordinal.{u}} (h1 : ω ^ a ≤ x) (h2 : x < ω ^ (a + 1)) (hδ : 0 < δ) : x * ω ^ δ = ω ^ (a + δ) := by
  refine le_antisymm ?_ ((opow_add _ _ _).le.trans (mul_le_mul_left h1 _))
  rw [opow_add, opow_one] at h2
  obtain ⟨c, hc, l⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp h2
  obtain ⟨n, rfl⟩ := lt_omega0.mp hc
  refine (mul_le_mul_left l.le _).trans ?_
  rw [mul_assoc, opow_add]
  refine mul_le_mul_right ?_ _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (ω : Ordinal.{u}) ^ δ = ω * ω ^ (δ - 1) := by
      rw [← opow_one_add, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr hδ)]
    rw [this, ← mul_assoc, natCast_mul_omega0 hn]

theorem act_mul {β : Ordinal.{u}} {f : Ordinal.{u} → Ordinal.{u}} (hf : Inc β f) {δ x : Ordinal.{u}} (hδ : 0 < δ) (hd : ∀ e < β, e + δ < β) (h : ∀ e < β, f (e + δ) = f e + δ)
    (hx : x < ω ^ β) : act f (x * ω ^ δ) = act f x * ω ^ δ := by
  rcases eq_or_ne x 0 with rfl | h0
  · have : act f 0 = 0 := by simpa [S] using act_S hf (L := []) (by simp)
    rw [zero_mul, this, zero_mul]
  let a := log ω x
  have l1 : ω ^ a ≤ x := opow_log_le_self _ h0
  have l2 : x < ω ^ (a + 1) := lt_opow_succ_log_self one_lt_omega0 _
  have ha : a < β := (opow_lt_opow_iff_right one_lt_omega0).mp (l1.trans_lt hx)
  have m1 : ω ^ f a ≤ act f x := by
    rw [← act_pow hf ha]
    rcases l1.eq_or_lt with e | l
    exacts [e ▸ le_rfl, (act_lt hf l hx).le]
  have m2 : act f x < ω ^ (f a + 1) := by
    refine S_small _ fun e he => ?_
    have : e < a + 1 := (opow_lt_opow_iff_right one_lt_omega0).mp (((exps x).choose_spec.2 e he).trans_lt l2)
    rcases (Order.lt_add_one_iff.mp this).eq_or_lt with rfl | l
    · exact Order.lt_add_one_iff.mpr le_rfl
    · exact (hf _ _ l ha).trans (Order.lt_add_one_iff.mpr le_rfl)
  rw [lead l1 l2 hδ, act_pow hf (hd a ha), h a ha, lead m1 m2 hδ]

/-! ### The maps -/

/-- W = ω^(ω^ω). -/
noncomputable def W : Ordinal.{u} := ω ^ (ω ^ (ω : Ordinal.{u}))

/-- **The maps**: increasing on W^ω, with sums, the products with ω, ω^ω, ω^(ω^2), …, 1, and the powers of W. -/
structure Emb (g : Ordinal.{u} → Ordinal.{u}) : Prop where
  low : ∀ x < W ^ (ω : Ordinal.{u}), g x < W ^ (ω : Ordinal.{u})
  lt : ∀ x y, x < y → y < W ^ (ω : Ordinal.{u}) → g x < g y
  one : g 1 = 1
  add : ∀ x < W ^ (ω : Ordinal.{u}), ∀ y < W ^ (ω : Ordinal.{u}), g (x + y) = g x + g y
  mul : ∀ (j : ℕ), ∀ x < W ^ (ω : Ordinal.{u}), g (x * ω ^ (ω ^ j : Ordinal.{u})) = g x * ω ^ (ω ^ j : Ordinal.{u})
  pow : ∀ i : ℕ, ∃ k : ℕ, g (W ^ i) = W ^ k

/-- The exponents. -/
noncomputable def K : Ordinal.{u} := ω ^ (ω : Ordinal.{u})

theorem K_pos : (0 : Ordinal.{u}) < K := opow_pos _ omega0_pos

theorem W_nat (i : ℕ) : (W : Ordinal.{u}) ^ i = ω ^ (K * i) := by rw [W, ← opow_natCast, ← opow_mul]; rfl

theorem W_om : (W : Ordinal.{u}) ^ (ω : Ordinal.{u}) = ω ^ (K * ω) := by rw [W, ← opow_mul]; rfl

theorem j_lt (j : ℕ) : (ω : Ordinal.{u}) ^ j < K := by rw [K, ← opow_natCast]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 j)

theorem K_add {a b : Ordinal.{u}} (ha : a < K) (hb : b < K) : a + b < K := isPrincipal_add_omega0_opow _ ha hb

theorem Kw_add {a b : Ordinal.{u}} (ha : a < K * ω) (hb : b < K * ω) : a + b < K * ω := by
  have e : (K : Ordinal.{u}) * ω = ω ^ (ω + 1 : Ordinal.{u}) := by rw [opow_add, opow_one]; rfl
  rw [e] at ha hb ⊢
  exact isPrincipal_add_omega0_opow _ ha hb

theorem K_le : (K : Ordinal.{u}) < K * ω := by
  conv_lhs => rw [← mul_one K]
  exact (mul_lt_mul_iff_right₀ K_pos).mpr one_lt_omega0

/-- The exponents below K·ω are the K·i + l. -/
theorem split {e : Ordinal.{u}} (h : e < K * ω) : ∃ i : ℕ, ∃ l < K, e = K * i + l := by
  obtain ⟨i, hi⟩ := lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt K_pos.ne').mp h)
  exact ⟨i, e % K, mod_lt _ K_pos.ne', by rw [← hi]; exact (div_add_mod _ _).symm⟩

theorem at_lt (i : ℕ) {l : Ordinal.{u}} (hl : l < K) : K * (i : Ordinal.{u}) + l < K * ω :=
  Kw_add ((mul_lt_mul_iff_right₀ K_pos).mpr (natCast_lt_omega0 i)) (hl.trans K_le)

/-- The change of exponents K·i + l ↦ K·σ(i) + l. -/
noncomputable def ex (σ : ℕ → ℕ) (e : Ordinal.{u}) : Ordinal.{u} := K * (σ (Cardinal.toNat (e / K).card) : Ordinal.{u}) + e % K

theorem ex_at (σ : ℕ → ℕ) (i : ℕ) {l : Ordinal.{u}} (hl : l < K) : ex σ (K * i + l) = K * σ i + l := by
  have h1 : (K * (i : Ordinal.{u}) + l) / K = i := by rw [mul_add_div _ K_pos.ne', div_eq_zero_of_lt hl, add_zero]
  have h2 : (K * (i : Ordinal.{u}) + l) % K = l := by rw [mul_add_mod_self, mod_eq_of_lt hl]
  rw [ex, h1, h2, card_nat, Cardinal.toNat_natCast]

theorem ex_inc {σ : ℕ → ℕ} (hσ : StrictMono σ) : Inc.{u} (K * ω) (ex σ) := by
  intro a b l hb
  obtain ⟨i, x, hx, rfl⟩ := split (l.trans hb)
  obtain ⟨j, y, hy, rfl⟩ := split hb
  rw [ex_at σ i hx, ex_at σ j hy]
  have up {i j : ℕ} (h : i < j) {x y : Ordinal.{u}} (hx : x < K) : K * (i : Ordinal.{u}) + x < K * j + y := by
    refine ((add_lt_add_iff_left _).mpr hx).trans_le (le_trans ?_ le_self_add)
    rw [← mul_add_one]; exact mul_le_mul_right (by exact_mod_cast h) _
  rcases lt_trichotomy i j with h | rfl | h
  · exact up (hσ h) hx
  · exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mp l)
  · exact absurd l (up h hy).not_gt

/-- **Every increasing σ with σ 0 = 0 gives a map.** -/
theorem emb_act {σ : ℕ → ℕ} (hσ : StrictMono σ) (h0 : σ 0 = 0) : Emb.{u} (act (ex σ)) := by
  have I := ex_inc.{u} hσ
  have P (i : ℕ) : act (ex σ) (W.{u} ^ i) = W ^ σ i := by
    have := at_lt.{u} i K_pos
    rw [W_nat, W_nat, ← add_zero (K * (i : Ordinal.{u})), act_pow I this, ex_at σ i K_pos, add_zero]
  refine ⟨fun x hx => ?_, fun x y l hy => act_lt I l (W_om ▸ hy), ?_, fun x hx y hy => act_add I (W_om ▸ hx) (W_om ▸ hy), fun j x hx => ?_, fun i => ⟨_, P i⟩⟩
  · rw [W_om] at *
    refine act_small (fun e he => ?_) hx
    obtain ⟨i, l, hl, rfl⟩ := split he
    rw [ex_at σ i hl]; exact at_lt _ hl
  · simpa [h0] using P 0
  · refine act_mul I (pow_pos omega0_pos j) (fun e he => Kw_add he ((j_lt j).trans K_le)) (fun e he => ?_) (W_om ▸ hx)
    obtain ⟨i, l, hl, rfl⟩ := split he
    rw [add_assoc, ex_at σ i (K_add hl (j_lt j)), ex_at σ i hl, add_assoc]

/-- **There are no others.** -/
theorem emb_eq {g : Ordinal.{u} → Ordinal.{u}} (G : Emb g) : ∃ σ : ℕ → ℕ, StrictMono σ ∧ σ 0 = 0 ∧ ∀ x < W ^ (ω : Ordinal.{u}), g x = act (ex σ) x := by
  choose σ hσ using G.pow
  have inj {i k : ℕ} : (W : Ordinal.{u}) ^ i < W ^ k ↔ i < k := by
    rw [W_nat, W_nat, opow_lt_opow_iff_right one_lt_omega0, mul_lt_mul_iff_right₀ K_pos, Nat.cast_lt]
  have low (i : ℕ) : (W : Ordinal.{u}) ^ i < W ^ (ω : Ordinal.{u}) := by
    rw [W_nat, W_om, opow_lt_opow_iff_right one_lt_omega0]; exact (mul_lt_mul_iff_right₀ K_pos).mpr (natCast_lt_omega0 i)
  have mono : StrictMono σ := fun i k l => inj.mp (by rw [← hσ, ← hσ]; exact G.lt _ _ (inj.mpr l) (low k))
  have zero : σ 0 = 0 := by
    have := hσ 0
    rw [pow_zero, G.one] at this
    by_contra h
    exact absurd (inj.mpr (Nat.pos_of_ne_zero h)) (by rw [pow_zero, this]; exact lt_irrefl _)
  -- one term
  have term : ∀ (L : List Ordinal.{u}), (∀ e ∈ L, e < ω) → ∀ a b : Ordinal.{u}, a < K * ω → g (ω ^ a) = ω ^ b → g (ω ^ (a + S id L)) = ω ^ (b + S id L) := by
    intro L
    induction L with
    | nil => intro _ a b _ h; simpa [S] using h
    | cons e L ih =>
      intro hL a b ha h
      obtain ⟨j, hj⟩ := lt_omega0.mp (hL e (by simp))
      have q := G.mul j (ω ^ a) (by rw [W_om]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr ha)
      rw [h, ← opow_add, ← opow_add] at q
      have := ih (fun d hd => hL d (by simp [hd])) _ _ (Kw_add ha ((j_lt j).trans K_le)) q
      rw [S_cons, ← add_assoc, ← add_assoc, id, hj, opow_natCast]
      exact this
  have term' (e : Ordinal.{u}) (he : e < K * ω) : g (ω ^ e) = ω ^ ex σ e := by
    obtain ⟨i, l, hl, rfl⟩ := split he
    obtain ⟨L, h1, h2⟩ := exps l
    rw [ex_at σ i hl, ← h1]
    refine term L (fun e he => (opow_lt_opow_iff_right one_lt_omega0).mp ((h2 e he).trans_lt hl)) _ _ ?_ (by rw [← W_nat, ← W_nat, hσ])
    simpa using at_lt.{u} i K_pos
  refine ⟨σ, mono, zero, fun x hx => ?_⟩
  obtain ⟨L, h1, h2⟩ := exps x
  have hL : ∀ e ∈ L, e < K * ω := fun e he => (opow_lt_opow_iff_right one_lt_omega0).mp (W_om ▸ (h2 e he).trans_lt hx)
  rw [← h1, act_S (ex_inc mono) hL]
  clear h1 h2
  induction L with
  | nil =>
    have := G.add 0 (by rw [W_om]; exact opow_pos _ omega0_pos) 0 (by rw [W_om]; exact opow_pos _ omega0_pos)
    rw [add_zero] at this
    simpa [S] using (left_eq_add.mp this)
  | cons e L ih =>
    have hL' : ∀ d ∈ L, d < K * ω := fun d hd => hL d (by simp [hd])
    rw [S_cons, S_cons, G.add _ (by rw [W_om]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr (hL e (by simp))) _ (by rw [W_om]; exact S_small L hL'), ih hL']
    exact congrArg (· + _) (term' e (hL e (by simp)))

theorem Emb.comp {g h : Ordinal.{u} → Ordinal.{u}} (H : Emb h) (G : Emb g) : Emb (h ∘ g) where
  low x hx := H.low _ (G.low x hx)
  lt x y l hy := H.lt _ _ (G.lt x y l hy) (G.low y hy)
  one := by rw [Function.comp, G.one, H.one]
  add x hx y hy := by simp only [Function.comp]; rw [G.add x hx y hy, H.add _ (G.low x hx) _ (G.low y hy)]
  mul j x hx := by simp only [Function.comp]; rw [G.mul j x hx, H.mul j _ (G.low x hx)]
  pow i := by
    obtain ⟨k, hk⟩ := G.pow i
    obtain ⟨m, hm⟩ := H.pow k
    exact ⟨m, by rw [Function.comp, hk, hm]⟩

/-- Only finitely many powers of W matter for x. -/
theorem act_fin {x : Ordinal.{u}} (hx : x < W ^ (ω : Ordinal.{u})) : ∃ N : ℕ, ∀ σ τ : ℕ → ℕ, (∀ i ≤ N, σ i = τ i) → act (ex σ) x = act (ex τ) x := by
  have h := ch_small (β := K * ω) (W_om ▸ hx)
  suffices H : ∀ L : List Ordinal.{u}, (∀ e ∈ L, e < K * ω) → ∃ N : ℕ, ∀ σ τ : ℕ → ℕ, (∀ i ≤ N, σ i = τ i) → S (ex σ) L = S (ex τ) L from H _ h
  intro L
  induction L with
  | nil => exact fun _ => ⟨0, fun _ _ _ => rfl⟩
  | cons e L ih =>
    intro hL
    obtain ⟨N, hN⟩ := ih fun d hd => hL d (by simp [hd])
    obtain ⟨i, l, hl, rfl⟩ := split (hL e (by simp))
    refine ⟨max N i, fun σ τ H => ?_⟩
    rw [S_cons, S_cons, hN σ τ fun k hk => H k (hk.trans (le_max_left _ _)), ex_at σ i hl, ex_at τ i hl, H i (le_max_right _ _)]

/-- **The partition property.** For each finite tuple p below W^ω and each colouring of tuples with finitely many colours there is a map h such that h ∘ g ∘ p has the same colour for all
maps g. -/
theorem ramsey_ord {n r : ℕ} (p : Fin n → Ordinal.{u}) (hp : ∀ a, p a < W ^ (ω : Ordinal.{u})) (c : (Fin n → Ordinal.{u}) → Fin r) :
    ∃ h, Emb h ∧ ∃ d, ∀ g, Emb g → c (h ∘ g ∘ p) = d := by
  choose N hN using fun a => act_fin (hp a)
  let M := Finset.univ.sup N
  -- a tuple s gives a map with the values s on 1, …, M
  let ext (s : Fin M → ℕ) (i : ℕ) : ℕ := if h : i - 1 < M ∧ 0 < i then s ⟨i - 1, h.1⟩ + 1 else 0
  obtain ⟨φ, hφ, d, H⟩ := ramsey M fun s => c fun a => act (ex (ext s)) (p a)
  let τ : ℕ → ℕ := fun i => if i = 0 then 0 else φ (i - 1) + 1
  have hτ : StrictMono τ := by
    intro i k l
    have k0 : k ≠ 0 := by omega
    by_cases i0 : i = 0
    · simp [τ, i0, k0]
    · simp only [τ, i0, k0, if_false]
      exact Nat.succ_lt_succ (hφ (by omega))
  refine ⟨act (ex τ), emb_act hτ rfl, d, fun g G => ?_⟩
  obtain ⟨σ, hσ, σ0, e⟩ := emb_eq G
  obtain ⟨ρ, hρ, ρ0, e'⟩ := emb_eq ((emb_act.{u} hτ rfl).comp G)
  have rel (i : ℕ) : ρ i = τ (σ i) := by
    have low : (W : Ordinal.{u}) ^ i < W ^ (ω : Ordinal.{u}) := by
      rw [W_nat, W_om, opow_lt_opow_iff_right one_lt_omega0]; exact (mul_lt_mul_iff_right₀ K_pos).mpr (natCast_lt_omega0 i)
    have P {σ : ℕ → ℕ} (hσ : StrictMono σ) (i : ℕ) : act (ex σ) (W.{u} ^ i) = W ^ σ i := by
      rw [W_nat, W_nat, ← add_zero (K * (i : Ordinal.{u})), act_pow (ex_inc hσ) (at_lt i K_pos), ex_at σ i K_pos, add_zero]
    have q := e' _ low
    rw [Function.comp, e _ low, P hσ, P hτ, P hρ, W_nat, W_nat] at q
    have := mul_left_cancel₀ K_pos.ne' ((opow_right_inj one_lt_omega0).mp q)
    exact (Nat.cast_injective this).symm
  let s : Fin M → ℕ := fun i => σ (i + 1) - 1
  have pos (i : ℕ) (h : 0 < i) : 0 < σ i := σ0 ▸ hσ h
  have hs : StrictMono s := fun i k l => by
    have := hσ (show (i : ℕ) + 1 < k + 1 from Nat.succ_lt_succ l)
    have := pos (i + 1) (Nat.succ_pos _)
    simp only [s]; omega
  rw [← H s hs]
  refine congrArg c (funext fun a => ?_)
  refine (e' _ (hp a)).trans (hN a _ _ fun i hi => ?_)
  rw [rel]
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · simp [ext, σ0, τ]
  · have hM : i - 1 < M := by have := hi.trans (Finset.le_sup (Finset.mem_univ a) : N a ≤ M); omega
    have := pos i i0
    simp only [ext, hM, i0, and_self, dif_pos, τ, this.ne', if_false, s, Function.comp, Nat.sub_add_cancel i0]

end LogicUnity.CrossRepo.MainBenchUip
