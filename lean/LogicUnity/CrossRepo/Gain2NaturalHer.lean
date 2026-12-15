import LogicUnity.CrossRepo.Gain2BodyChurch
import Mathlib.SetTheory.Ordinal.Exponential

/-! The hereditary order above a threshold, transfinite iteration, and bottom-reading
numerals (draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-NATURAL-draft.md`).

`Gain2BodyUniform` works with the hereditary order whose type-0 predicate is `True`. The
move laws of a frame-reading semantics hold only at points that dominate the actual
frame value, so here the type-0 predicate is `s ≤ ·` for a threshold `s` (`s = 0` gives
back the unrestricted order). Everything of `Gain2BodyUniform` is re-proved for every
threshold, and three constructions are added:

* `diag d φ`: the element of `Fn O (d+1)` that, when fully applied, reads its last
  (type-0) argument `β` and behaves as `φ β`. This is a *bottom read*: a frame atom that
  reads the evaluation point at its own application.
* `nmr c e`: the numeral whose count is `c β`, read at the bottom (`G ↦ G^(c β)`).
* `atom f e = nmr (fun β => ω^(f β)) e`: the frame atom of a frame whose value is the
  function `f` of the bottom (a constant for a frozen frame, `id` for the innermost).

Proved: `diag` preserves hereditary monotonicity for monotone families (`HM_diag`), is
monotone in the family (`diag_le`), equals the constant on constant families
(`diag_const`), and dominates a common lower bound (`le_diag`); bottom-reading numerals
are hereditarily monotone and inflationary for monotone counts (`nmr_HM`, `nmr_infl`),
monotone in the count and in the iterated map (`nmr_le`), and bounded by iteration with
any count that dominates (`nmr_le_itT`). -/
namespace LogicUnity.CrossRepo.Gain2Natural
open Ordinal Order LogicUnity.CrossRepo.Gain2Body

abbrev O := Ordinal.{0}

/-! ### The hereditary order above a threshold -/

mutual
/-- Pointwise order on hereditarily monotone arguments above the threshold `s`. -/
def LeH (s : O) : (d : ℕ) → Fn O d → Fn O d → Prop
  | 0 => fun a b => (show O from a) ≤ (show O from b)
  | d+1 => fun f g => ∀ x, HM s d x → LeH s d (f x) (g x)
/-- Hereditary monotonicity above the threshold `s`; at type 0, being `≥ s`. -/
def HM (s : O) : (d : ℕ) → Fn O d → Prop
  | 0 => fun a => s ≤ (show O from a)
  | d+1 => fun f =>
      (∀ x y, HM s d x → HM s d y → LeH s d x y → LeH s d (f x) (f y)) ∧
        ∀ x, HM s d x → HM s d (f x)
end

variable {s : O}

theorem LeH.refl : ∀ (d : ℕ) (x : Fn O d), LeH s d x x
  | 0, x => le_refl (show O from x)
  | d+1, f => fun x _ => LeH.refl d (f x)

theorem LeH.trans : ∀ (d : ℕ) {x y z : Fn O d}, LeH s d x y → LeH s d y z → LeH s d x z
  | 0, _, _, _, h1, h2 => le_trans (α := O) h1 h2
  | d+1, _, _, _, h1, h2 => fun x hx => LeH.trans d (h1 x hx) (h2 x hx)

/-- `HM` is upward closed along `LeH` at type 0. -/
theorem HM_zero_of_le {a b : O} (ha : HM s 0 a) (h : LeH s 0 a b) : HM s 0 b :=
  le_trans (α := O) ha h

theorem le_leH : ∀ (d : ℕ) {x y : Fn O d}, Le ordBase d x y → LeH s d x y
  | 0, _, _, h => h
  | d+1, _, _, h => fun x _ => le_leH d (h x)

theorem le_sup' (d : ℕ) (a : ℕ → Fn O d) (n : ℕ) : LeH s d (a n) (sup ordBase d a) :=
  le_leH d (le_sup ordBase d a n)

theorem sup_le' : ∀ (d : ℕ) (a : ℕ → Fn O d) (b : Fn O d), (∀ n, LeH s d (a n) b) →
    LeH s d (sup ordBase d a) b
  | 0, a, _, h => Ordinal.iSup_le (f := fun n => (show O from a n)) h
  | d+1, a, b, h => fun x hx => sup_le' d (fun n => a n x) (b x) (fun n => h n x hx)

theorem HM_sup : ∀ (d : ℕ) (a : ℕ → Fn O d), (∀ n, HM s d (a n)) → HM s d (sup ordBase d a)
  | 0, a, h => le_trans (α := O) (h 0) (le_sup' (s := s) 0 a 0)
  | d+1, a, h => by
    refine ⟨fun x y hx hy hxy => ?_, fun x hx => HM_sup d (fun n => a n x) (fun n => (h n).2 x hx)⟩
    exact sup_le' d _ _ fun n =>
      LeH.trans d ((h n).1 x y hx hy hxy) (le_sup' d (fun m => a m y) n)

/-! ### Suprema over `Iio l` and transfinite iteration -/

/-- Suprema over `Iio l` at every type. -/
noncomputable def supI : (d : ℕ) → (l : O) → (Set.Iio l → Fn O d) → Fn O d
  | 0, _, a => show O from ⨆ j, (show O from a j)
  | d+1, l, a => fun x => supI d l (fun j => a j x)

theorem le_supI : ∀ (d : ℕ) (l : O) (a : Set.Iio l → Fn O d) (j : Set.Iio l),
    LeH s d (a j) (supI d l a)
  | 0, _, a, j => Ordinal.le_iSup (fun j => (show O from a j)) j
  | d+1, l, a, j => fun x _ => le_supI d l (fun i => a i x) j

theorem supI_le : ∀ (d : ℕ) (l : O) (a : Set.Iio l → Fn O d) (b : Fn O d),
    (∀ j, LeH s d (a j) b) → LeH s d (supI d l a) b
  | 0, _, a, _, h => Ordinal.iSup_le (f := fun j => (show O from a j)) h
  | d+1, l, a, b, h => fun x hx => supI_le d l (fun i => a i x) (b x) (fun j => h j x hx)

theorem HM_supI : ∀ (d : ℕ) (l : O) (hl : 0 < l) (a : Set.Iio l → Fn O d), (∀ j, HM s d (a j)) →
    HM s d (supI d l a)
  | 0, l, hl, a, h => le_trans (α := O) (h ⟨0, hl⟩) (le_supI (s := s) 0 l a ⟨0, hl⟩)
  | d+1, l, hl, a, h => by
    refine ⟨fun x y hx hy hxy => ?_, fun x hx =>
      HM_supI d l hl (fun j => a j x) fun j => (h j).2 x hx⟩
    exact supI_le d l _ _ fun j =>
      LeH.trans d ((h j).1 x y hx hy hxy) (le_supI d l (fun i => a i y) j)

/-- Transfinite iteration at type `d+1`. -/
noncomputable def itT (d : ℕ) (F : Fn O (d+1)) (α : O) (x : Fn O d) : Fn O d :=
  Ordinal.limitRecOn (motive := fun _ => Fn O d) α x (fun _ y => F y)
    (fun l _ ih => supI d l (fun j => ih j.1 j.2))

section
variable {d : ℕ} (F : Fn O (d+1))

theorem itT_zero (x : Fn O d) : itT d F 0 x = x := by
  unfold itT; rw [limitRecOn_zero]

theorem itT_succ (α : O) (x : Fn O d) : itT d F (α+1) x = F (itT d F α x) := by
  unfold itT; rw [limitRecOn_add_one]

theorem itT_limit {l : O} (hl : IsSuccLimit l) (x : Fn O d) :
    itT d F l x = supI d l (fun j => itT d F j.1 x) := by
  unfold itT; rw [limitRecOn_limit _ _ _ _ hl]

theorem itT_one (x : Fn O d) : itT d F 1 x = F x := by
  simpa only [zero_add, itT_zero] using itT_succ F 0 x

end

/-- `F` raises every hereditarily monotone argument. -/
def Infl (s : O) (d : ℕ) (F : Fn O (d+1)) : Prop := ∀ x, HM s d x → LeH s d x (F x)

section
variable {d : ℕ} {F : Fn O (d+1)} (hF : HM s (d+1) F)
include hF

theorem HM_itT (α : O) {x : Fn O d} (hx : HM s d x) : HM s d (itT d F α x) := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [itT_zero]
  | add_one a ih => rw [itT_succ]; exact hF.2 _ ih
  | limit l hl ih =>
    rw [itT_limit F hl]; exact HM_supI d l hl.bot_lt _ fun j => ih j.1 j.2

theorem itT_mono_arg (α : O) {x y : Fn O d} (hx : HM s d x) (hy : HM s d y) (h : LeH s d x y) :
    LeH s d (itT d F α x) (itT d F α y) := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [itT_zero, itT_zero]
  | add_one a ih =>
    rw [itT_succ, itT_succ]; exact hF.1 _ _ (HM_itT hF a hx) (HM_itT hF a hy) ih
  | limit l hl ih =>
    rw [itT_limit F hl, itT_limit F hl]
    exact supI_le d l _ _ fun j =>
      LeH.trans d (ih j.1 j.2) (le_supI d l (fun i => itT d F i.1 y) j)

theorem HM_itT_fn (γ : O) : HM s (d+1) (itT d F γ) :=
  ⟨fun _ _ hx hy h => itT_mono_arg hF γ hx hy h, fun _ hx => HM_itT hF γ hx⟩

/-- Iteration is monotone in the iterated map. -/
theorem itT_mono_fn {G : Fn O (d+1)} (hG : HM s (d+1) G) (hFG : LeH s (d+1) F G) (α : O)
    {x : Fn O d} (hx : HM s d x) : LeH s d (itT d F α x) (itT d G α x) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [itT_zero, itT_zero]; exact LeH.refl d _
  | add_one a ih =>
    rw [itT_succ, itT_succ]
    exact LeH.trans d (hF.1 _ _ (HM_itT hF a hx) (HM_itT hG a hx) ih) (hFG _ (HM_itT hG a hx))
  | limit l hl ih =>
    rw [itT_limit F hl, itT_limit G hl]
    exact supI_le d l _ _ fun j =>
      LeH.trans d (ih j.1 j.2) (le_supI d l (fun i => itT d G i.1 x) j)

variable (hI : Infl s d F)
include hI

theorem itT_count_mono {x : Fn O d} (hx : HM s d x) {α β : O} (h : α ≤ β) :
    LeH s d (itT d F α x) (itT d F β x) := by
  induction β using Ordinal.limitRecOn generalizing α with
  | zero => rw [nonpos_iff_eq_zero.1 h]; exact LeH.refl d _
  | add_one b ih =>
    rcases h.lt_or_eq with h' | h'
    · exact LeH.trans d (ih (Order.lt_add_one_iff.1 h'))
        (by rw [itT_succ]; exact hI _ (HM_itT hF b hx))
    · rw [h']; exact LeH.refl d _
  | limit l hl ih =>
    rcases h.lt_or_eq with h' | rfl
    · rw [itT_limit F hl]
      exact le_supI d l (fun j => itT d F j.1 x) ⟨α, h'⟩
    · exact LeH.refl d _

theorem itT_infl (γ : O) : Infl s d (itT d F γ) := fun x hx => by
  have := itT_count_mono hF hI hx (show (0 : O) ≤ γ by simp)
  rwa [itT_zero] at this

theorem itT_comp {x : Fn O d} (hx : HM s d x) (α β : O) :
    LeH s d (itT d F β (itT d F α x)) (itT d F (α+β) x) := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [itT_zero, add_zero]; exact LeH.refl d _
  | add_one b ih =>
    rw [itT_succ, ← add_assoc, itT_succ]
    exact hF.1 _ _ (HM_itT hF b (HM_itT hF α hx)) (HM_itT hF (α+b) hx) ih
  | limit l hl ih =>
    rw [itT_limit F hl]
    exact supI_le d l _ _ fun j => LeH.trans d (ih j.1 j.2)
      (itT_count_mono hF hI hx (add_le_add le_rfl j.2.le))

theorem HM_iterate' {x : Fn O d} (hx : HM s d x) (G : Fn O (d+1)) (hG : HM s (d+1) G) :
    ∀ n, HM s d (G^[n] x)
  | 0 => hx
  | n+1 => by rw [Function.iterate_succ_apply']; exact hG.2 _ (HM_iterate' hx G hG n)

theorem itT_iterate {x : Fn O d} (hx : HM s d x) (γ : O) (n : ℕ) :
    LeH s d ((itT d F γ)^[n] x) (itT d F (γ * n) x) := by
  induction n with
  | zero => simp only [Function.iterate_zero, id, Nat.cast_zero, mul_zero, itT_zero]
            exact LeH.refl d _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one]
    have hn : HM s d ((itT d F γ)^[n] x) :=
      HM_iterate' hF hI hx _ (HM_itT_fn hF γ) n
    exact LeH.trans d (itT_mono_arg hF γ hn (HM_itT hF _ hx) ih) (itT_comp hF hI hx _ _)

theorem P_itT (γ : O) : LeH s (d+1) (P ordBase d (itT d F γ)) (itT d F (γ * ω)) := fun _ hx =>
  sup_le' d _ _ fun n => LeH.trans d (itT_iterate hF hI hx γ n)
    (itT_count_mono hF hI hx (mul_le_mul_left' (nat_lt_omega0 n).le γ))

/-- Iterating an iterate. -/
theorem itT_itT (γ : O) {x : Fn O d} (hx : HM s d x) (β : O) :
    LeH s d (itT d (itT d F γ) β x) (itT d F (γ * β) x) := by
  have hG := HM_itT_fn hF γ
  induction β using Ordinal.limitRecOn with
  | zero => rw [itT_zero, mul_zero, itT_zero]; exact LeH.refl d _
  | add_one b ih =>
    rw [itT_succ, mul_add_one]
    exact LeH.trans d (itT_mono_arg hF γ (HM_itT hG b hx) (HM_itT hF _ hx) ih)
      (itT_comp hF hI hx _ _)
  | limit l hl ih =>
    rw [itT_limit _ hl]
    exact supI_le d l _ _ fun j => LeH.trans d (ih j.1 j.2)
      (itT_count_mono hF hI hx (mul_le_mul_left' j.2.le γ))

end

/-! ### ω-iteration -/

theorem HM_iterate {d : ℕ} {G : Fn O (d+1)} (hG : HM s (d+1) G) {x : Fn O d} (hx : HM s d x) :
    ∀ n, HM s d (G^[n] x)
  | 0 => hx
  | n+1 => by rw [Function.iterate_succ_apply']; exact hG.2 _ (HM_iterate hG hx n)

theorem HM_P (d : ℕ) : HM s (d+2) (P ordBase d) := by
  refine ⟨fun G G' hG hG' h x hx => ?_, fun G hG =>
    ⟨fun x y hx hy hxy => ?_, fun x hx => ?_⟩⟩
  · refine sup_le' d _ _ fun n => LeH.trans d ?_ (le_sup' d (fun m => G'^[m] x) n)
    induction n with
    | zero => exact LeH.refl d _
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact LeH.trans d (hG.1 _ _ (HM_iterate hG hx n) (HM_iterate hG' hx n) ih)
        (h _ (HM_iterate hG' hx n))
  · refine sup_le' d _ _ fun n => LeH.trans d ?_ (le_sup' d (fun m => G^[m] y) n)
    induction n with
    | zero => exact hxy
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hG.1 _ _ (HM_iterate hG hx n) (HM_iterate hG hy n) ih
  · exact HM_sup d _ fun n => HM_iterate hG hx n

theorem P_infl (d : ℕ) : Infl s (d+1) (P ordBase d) := fun G _ x _ =>
  le_sup' d (fun n => G^[n] x) 1

/-- `P d G` dominates `G`. -/
theorem le_P (d : ℕ) (G : Fn O (d+1)) : LeH s (d+1) G (P ordBase d G) := fun x _ =>
  le_sup' d (fun n => G^[n] x) 1

/-- `P d G` dominates the starting point. -/
theorem P_ge (d : ℕ) (G : Fn O (d+1)) : Infl s d (P ordBase d G) := fun x _ =>
  le_sup' d (fun n => G^[n] x) 0

/-- **The iteration law of `P`**: `(P d)^β (F^α) ≤ F^(α·ω^β)`. -/
theorem itT_P {d : ℕ} {F : Fn O (d+1)} (hF : HM s (d+1) F) (hI : Infl s d F) (α β : O) :
    LeH s (d+1) (itT (d+1) (P ordBase d) β (itT d F α)) (itT d F (α * ω^β)) := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [itT_zero, opow_zero, mul_one]; exact LeH.refl (d+1) _
  | add_one b ih =>
    rw [itT_succ, opow_add_one, ← mul_assoc]
    exact LeH.trans (d+1)
      ((HM_P d).1 _ _ (HM_itT (HM_P d) b (HM_itT_fn hF α)) (HM_itT_fn hF _) ih)
      (P_itT hF hI _)
  | limit l hl ih =>
    rw [itT_limit _ hl]
    exact supI_le (d+1) l _ _ fun j => LeH.trans (d+1) (ih j.1 j.2) fun x hx =>
      itT_count_mono hF hI hx
        (mul_le_mul_left' (opow_le_opow_right omega0_pos j.2.le) α)

/-- The case `α = 1`: `(P d)^β F ≤ F^(ω^β)`. -/
theorem itT_P_one {d : ℕ} {F : Fn O (d+1)} (hF : HM s (d+1) F) (hI : Infl s d F) (β : O) :
    LeH s (d+1) (itT (d+1) (P ordBase d) β F) (itT d F (ω^β)) := by
  have h := itT_P hF hI 1 β
  have e : itT d F 1 = F := funext fun x => itT_one F x
  rw [e, one_mul] at h
  exact h

/-! ### Bottom reads -/

/-- Read the last (type-0) argument `β` and behave as `φ β`. -/
def diag : (d : ℕ) → (O → Fn O (d+1)) → Fn O (d+1)
  | 0, φ => fun β => φ β β
  | d+1, φ => fun x => diag d (fun β => φ β x)

theorem diag_const : ∀ (d : ℕ) (f : Fn O (d+1)), diag d (fun _ => f) = f
  | 0, _ => rfl
  | d+1, f => funext fun x => diag_const d (f x)

/-- A family monotone in the bottom, in the hereditary order. -/
def MonoFam (s : O) (d : ℕ) (φ : O → Fn O (d+1)) : Prop :=
  ∀ β β', s ≤ β → β ≤ β' → LeH s (d+1) (φ β) (φ β')

theorem diag_le : ∀ (d : ℕ) {φ ψ : O → Fn O (d+1)}, (∀ β, s ≤ β → LeH s (d+1) (φ β) (ψ β)) →
    LeH s (d+1) (diag d φ) (diag d ψ)
  | 0, _, _, h => fun β hβ => h β hβ β hβ
  | d+1, _, _, h => fun x hx => diag_le d fun β hβ => h β hβ x hx

theorem HM_diag : ∀ (d : ℕ) {φ : O → Fn O (d+1)}, (∀ β, s ≤ β → HM s (d+1) (φ β)) →
    MonoFam s d φ → HM s (d+1) (diag d φ)
  | 0, φ, h, hm => by
    refine ⟨fun x y hx hy hxy => ?_, fun x hx => (h x hx).2 x hx⟩
    exact LeH.trans 0 ((h x hx).1 x y hx hy hxy) (hm x y hx hxy y hy)
  | d+1, φ, h, hm => by
    refine ⟨fun x y hx hy hxy => ?_, fun x hx => ?_⟩
    · exact diag_le d fun β hβ => (h β hβ).1 x y hx hy hxy
    · exact HM_diag d (fun β hβ => (h β hβ).2 x hx) fun β β' hβ hbb => hm β β' hβ hbb x hx

/-- A bottom read dominates every common lower bound of the family. -/
theorem le_diag : ∀ (d : ℕ) {φ : O → Fn O (d+1)} {c : Fn O (d+1)},
    (∀ β, s ≤ β → LeH s (d+1) c (φ β)) → LeH s (d+1) c (diag d φ)
  | 0, _, _, h => fun β hβ => h β hβ β hβ
  | d+1, _, _, h => fun x hx => le_diag d fun β hβ => h β hβ x hx

/-- A bottom read is dominated by every common upper bound of the family. -/
theorem diag_le_of : ∀ (d : ℕ) {φ : O → Fn O (d+1)} {c : Fn O (d+1)},
    (∀ β, s ≤ β → LeH s (d+1) (φ β) c) → LeH s (d+1) (diag d φ) c
  | 0, _, _, h => fun β hβ => h β hβ β hβ
  | d+1, _, _, h => fun x hx => diag_le_of d fun β hβ => h β hβ x hx

/-! ### Bottom-reading numerals and frame atoms -/

/-- The numeral with count `c β`, read at the bottom. -/
noncomputable def nmr (c : O → O) (e : ℕ) : Fn O (e+2) := fun G => diag e (fun β => itT e G (c β))

/-- The atom of a frame whose value is `f β`: `G ↦ G^(ω^(f β))`. -/
noncomputable def atom (f : O → O) (e : ℕ) : Fn O (e+2) := nmr (fun β => ω^(f β)) e

theorem nmr_const (γ : O) (e : ℕ) (G : Fn O (e+1)) : nmr (fun _ => γ) e G = itT e G γ :=
  diag_const e _

section
variable {e : ℕ} {G : Fn O (e+1)} (hG : HM s (e+1) G) (hI : Infl s e G)
include hG hI

theorem nmr_HM {c : O → O} (hc : Monotone c) : HM s (e+1) (nmr c e G) :=
  HM_diag e (fun β _ => HM_itT_fn hG (c β)) fun _ _ _ hbb x hx =>
    itT_count_mono hG hI hx (hc hbb)

theorem nmr_infl (c : O → O) : Infl s e (nmr c e G) := by
  intro x hx
  cases e with
  | zero => exact itT_infl hG hI (c x) x hx
  | succ e => exact le_diag e fun β _ => itT_infl hG hI (c β) x hx

/-- A bottom-reading numeral is below iteration with any dominating count. -/
theorem nmr_le_itT {c : O → O} {γ : O} (h : ∀ β, s ≤ β → c β ≤ γ) :
    LeH s (e+1) (nmr c e G) (itT e G γ) :=
  diag_le_of e fun β hβ x hx => itT_count_mono hG hI hx (h β hβ)

/-- A bottom-reading numeral is above iteration with any count it dominates. -/
theorem itT_le_nmr {c : O → O} {γ : O} (h : ∀ β, s ≤ β → γ ≤ c β) :
    LeH s (e+1) (itT e G γ) (nmr c e G) :=
  le_diag e fun β hβ x hx => itT_count_mono hG hI hx (h β hβ)

/-- Monotone in the count. -/
theorem nmr_le_count {c c' : O → O} (h : ∀ β, s ≤ β → c β ≤ c' β) :
    LeH s (e+1) (nmr c e G) (nmr c' e G) :=
  diag_le e fun β hβ x hx => itT_count_mono hG hI hx (h β hβ)

theorem atom_HM {f : O → O} (hf : Monotone f) : HM s (e+1) (atom f e G) :=
  nmr_HM hG hI fun _ _ h => opow_le_opow_right omega0_pos (hf h)

theorem atom_infl (f : O → O) : Infl s e (atom f e G) := nmr_infl hG hI _

end

/-- Monotone in the iterated map. -/
theorem nmr_le_fn {e : ℕ} {G G' : Fn O (e+1)} (hG : HM s (e+1) G) (hG' : HM s (e+1) G')
    (h : LeH s (e+1) G G') (c : O → O) : LeH s (e+1) (nmr c e G) (nmr c e G') :=
  diag_le e fun β _ x hx => itT_mono_fn hG hG' h (c β) hx

end LogicUnity.CrossRepo.Gain2Natural

#print axioms LogicUnity.CrossRepo.Gain2Natural.itT_P_one
#print axioms LogicUnity.CrossRepo.Gain2Natural.HM_diag
#print axioms LogicUnity.CrossRepo.Gain2Natural.nmr_HM
#print axioms LogicUnity.CrossRepo.Gain2Natural.nmr_le_itT
