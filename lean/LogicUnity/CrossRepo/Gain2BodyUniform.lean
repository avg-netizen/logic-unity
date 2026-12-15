import LogicUnity.CrossRepo.Gain2BodyChurch
import Mathlib.SetTheory.Ordinal.Exponential

/-! The first case of the naturality lemma (N): Church numerals with constant frame atoms
are bounded by transfinite iteration with their ordinal value, at every type
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-BODY-draft.md`, §4).

Over the ordinals, with the hereditary order `LeH` (pointwise on hereditarily monotone
arguments) and hereditary monotonicity `HM`:

* `itT d F α`: transfinite iteration of `F : Fn O (d+1)` (suprema over `Iio l` at limits).
* For hereditarily monotone inflationary `F`: count monotonicity (`itT_count_mono`),
  composition (`itT_comp`), `P d (F^γ) ≤ F^(γ·ω)` (`P_itT`), and the iteration law of `P`:
  `(P d)^β (F^α) ≤ F^(α·ω^β)` (`itT_P`).
* **`Ch_uniform`**: with constant atoms `A c e G = G^(ω^(a_c))` (`cAtoms`),
  `Ch d t F ≤ F^(ω^|t|)` hereditarily, where `|t|` is the ordinal value (`ov`).
* **`val_reqLeaf_move_const`**: hence the request move law of `Gain2BodyChurch.val` holds
  as soon as the material's ordinal value is at most the frame's (`ov a L ≤ a c`),
  ordinal super-consistency. On the `nil`/`node`/`req` fragment with constant frames, `val`
  therefore satisfies all four `SupLawful` laws. -/
namespace LogicUnity.CrossRepo.Gain2BodyUniform
open Ordinal Order LogicUnity.CrossRepo.Gain2Body

private abbrev O := Ordinal.{0}

/-! ### The hereditary order -/

mutual
/-- Pointwise order on hereditarily monotone arguments. -/
def LeH : (d : ℕ) → Fn O d → Fn O d → Prop
  | 0 => fun a b => ordBase.le a b
  | d+1 => fun f g => ∀ x, HM d x → LeH d (f x) (g x)
/-- Hereditary monotonicity. -/
def HM : (d : ℕ) → Fn O d → Prop
  | 0 => fun _ => True
  | d+1 => fun f =>
      (∀ x y, HM d x → HM d y → LeH d x y → LeH d (f x) (f y)) ∧ ∀ x, HM d x → HM d (f x)
end

theorem LeH.refl : ∀ (d : ℕ) (x : Fn O d), LeH d x x
  | 0, x => le_refl (show O from x)
  | d+1, f => fun x _ => LeH.refl d (f x)

theorem LeH.trans : ∀ (d : ℕ) {x y z : Fn O d}, LeH d x y → LeH d y z → LeH d x z
  | 0, _, _, _, h1, h2 => le_trans (α := O) h1 h2
  | d+1, _, _, _, h1, h2 => fun x hx => LeH.trans d (h1 x hx) (h2 x hx)

theorem le_leH : ∀ (d : ℕ) {x y : Fn O d}, Le ordBase d x y → LeH d x y
  | 0, _, _, h => h
  | d+1, _, _, h => fun x _ => le_leH d (h x)

theorem le_sup' (d : ℕ) (a : ℕ → Fn O d) (n : ℕ) : LeH d (a n) (sup ordBase d a) :=
  le_leH d (le_sup ordBase d a n)

theorem sup_le' : ∀ (d : ℕ) (a : ℕ → Fn O d) (b : Fn O d), (∀ n, LeH d (a n) b) →
    LeH d (sup ordBase d a) b
  | 0, a, _, h => Ordinal.iSup_le (f := fun n => (show O from a n)) h
  | d+1, a, b, h => fun x hx => sup_le' d (fun n => a n x) (b x) (fun n => h n x hx)

theorem HM_sup : ∀ (d : ℕ) (a : ℕ → Fn O d), (∀ n, HM d (a n)) → HM d (sup ordBase d a)
  | 0, _, _ => trivial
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
    LeH d (a j) (supI d l a)
  | 0, _, a, j => Ordinal.le_iSup (fun j => (show O from a j)) j
  | d+1, l, a, j => fun x _ => le_supI d l (fun i => a i x) j

theorem supI_le : ∀ (d : ℕ) (l : O) (a : Set.Iio l → Fn O d) (b : Fn O d),
    (∀ j, LeH d (a j) b) → LeH d (supI d l a) b
  | 0, _, a, _, h => Ordinal.iSup_le (f := fun j => (show O from a j)) h
  | d+1, l, a, b, h => fun x hx => supI_le d l (fun i => a i x) (b x) (fun j => h j x hx)

theorem HM_supI : ∀ (d : ℕ) (l : O) (a : Set.Iio l → Fn O d), (∀ j, HM d (a j)) →
    HM d (supI d l a)
  | 0, _, _, _ => trivial
  | d+1, l, a, h => by
    refine ⟨fun x y hx hy hxy => ?_, fun x hx => HM_supI d l (fun j => a j x) fun j => (h j).2 x hx⟩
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
def Infl (d : ℕ) (F : Fn O (d+1)) : Prop := ∀ x, HM d x → LeH d x (F x)

section
variable {d : ℕ} {F : Fn O (d+1)} (hF : HM (d+1) F) (hI : Infl d F)
include hF

theorem HM_itT (α : O) {x : Fn O d} (hx : HM d x) : HM d (itT d F α x) := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [itT_zero]
  | add_one a ih => rw [itT_succ]; exact hF.2 _ ih
  | limit l hl ih => rw [itT_limit F hl]; exact HM_supI d l _ fun j => ih j.1 j.2

theorem itT_mono_arg (α : O) {x y : Fn O d} (hx : HM d x) (hy : HM d y) (h : LeH d x y) :
    LeH d (itT d F α x) (itT d F α y) := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [itT_zero, itT_zero]
  | add_one a ih =>
    rw [itT_succ, itT_succ]; exact hF.1 _ _ (HM_itT hF a hx) (HM_itT hF a hy) ih
  | limit l hl ih =>
    rw [itT_limit F hl, itT_limit F hl]
    exact supI_le d l _ _ fun j =>
      LeH.trans d (ih j.1 j.2) (le_supI d l (fun i => itT d F i.1 y) j)

include hI

theorem itT_count_mono {x : Fn O d} (hx : HM d x) {α β : O} (h : α ≤ β) :
    LeH d (itT d F α x) (itT d F β x) := by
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

theorem itT_infl (γ : O) : Infl d (itT d F γ) := fun x hx => by
  have := itT_count_mono hF hI hx (show (0 : O) ≤ γ by simp)
  rwa [itT_zero] at this

omit hI in
theorem HM_itT_fn (γ : O) : HM (d+1) (itT d F γ) :=
  ⟨fun _ _ hx hy h => itT_mono_arg hF γ hx hy h, fun _ hx => HM_itT hF γ hx⟩

theorem itT_comp {x : Fn O d} (hx : HM d x) (α β : O) :
    LeH d (itT d F β (itT d F α x)) (itT d F (α+β) x) := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [itT_zero, add_zero]; exact LeH.refl d _
  | add_one b ih =>
    rw [itT_succ, ← add_assoc, itT_succ]
    exact hF.1 _ _ (HM_itT hF b (HM_itT hF α hx)) (HM_itT hF (α+b) hx) ih
  | limit l hl ih =>
    rw [itT_limit F hl]
    exact supI_le d l _ _ fun j => LeH.trans d (ih j.1 j.2)
      (itT_count_mono hF hI hx (add_le_add le_rfl j.2.le))

theorem itT_iterate {x : Fn O d} (hx : HM d x) (γ : O) (n : ℕ) :
    LeH d ((itT d F γ)^[n] x) (itT d F (γ * n) x) := by
  induction n with
  | zero => simp only [Function.iterate_zero, id, Nat.cast_zero, mul_zero, itT_zero]
            exact LeH.refl d _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one]
    have hn : HM d ((itT d F γ)^[n] x) := by
      clear ih
      induction n with
      | zero => exact hx
      | succ n ihn => rw [Function.iterate_succ_apply']; exact HM_itT hF γ ihn
    exact LeH.trans d (itT_mono_arg hF γ hn (HM_itT hF _ hx) ih) (itT_comp hF hI hx _ _)

theorem P_itT (γ : O) : LeH (d+1) (P ordBase d (itT d F γ)) (itT d F (γ * ω)) := fun _ hx =>
  sup_le' d _ _ fun n => LeH.trans d (itT_iterate hF hI hx γ n)
    (itT_count_mono hF hI hx (mul_le_mul_left' (nat_lt_omega0 n).le γ))

/-- Iterating an iterate. -/
theorem itT_itT (γ : O) {x : Fn O d} (hx : HM d x) (β : O) :
    LeH d (itT d (itT d F γ) β x) (itT d F (γ * β) x) := by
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

/-! ### ω-iteration is hereditarily monotone and inflationary -/

theorem HM_iterate {d : ℕ} {G : Fn O (d+1)} (hG : HM (d+1) G) {x : Fn O d} (hx : HM d x) :
    ∀ n, HM d (G^[n] x)
  | 0 => hx
  | n+1 => by rw [Function.iterate_succ_apply']; exact hG.2 _ (HM_iterate hG hx n)

theorem HM_P (d : ℕ) : HM (d+2) (P ordBase d) := by
  refine ⟨fun G G' hG hG' h x hx => ?_, fun G hG => ⟨fun x y hx hy hxy => ?_, fun x hx => ?_⟩⟩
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

theorem P_infl (d : ℕ) : Infl (d+1) (P ordBase d) := fun G _ x _ =>
  le_sup' d (fun n => G^[n] x) 1

/-- **The iteration law of `P`**: `(P d)^β (F^α) ≤ F^(α·ω^β)`. -/
theorem itT_P {d : ℕ} {F : Fn O (d+1)} (hF : HM (d+1) F) (hI : Infl d F) (α β : O) :
    LeH (d+1) (itT (d+1) (P ordBase d) β (itT d F α)) (itT d F (α * ω^β)) := by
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

/-! ### Uniformity of Church numerals with constant atoms -/

/-- Constant frame atoms: `A c e G = G^(ω^(a_c))`. -/
noncomputable def cAtoms (a : ℕ → O) : Atoms O := fun c e G => itT e G (ω ^ a c)

/-- The ordinal value of a list with frame values `a`. -/
noncomputable def ov (a : ℕ → O) : Cn → O
  | .nil => 0
  | .node i k => ov a i + ω ^ ov a k
  | .req c i k => ov a i + ω ^ (a c + ov a k)

/-- **Church numerals with constant atoms are bounded by transfinite iteration with their
ordinal value, at every type, and are hereditarily monotone.** -/
theorem Ch_uniform (a : ℕ → O) : ∀ (t : Cn) (d : ℕ) (F : Fn O (d+1)), HM (d+1) F → Infl d F →
    LeH (d+1) (Ch ordBase (cAtoms a) t d F) (itT d F (ω ^ ov a t)) ∧
      HM (d+1) (Ch ordBase (cAtoms a) t d F)
  | .nil, d, F, hF, _ => by
    refine ⟨fun x hx => ?_, hF⟩
    show LeH d (F x) _
    rw [show ov a .nil = 0 from rfl, opow_zero, itT_one]; exact LeH.refl d _
  | .node i k, d, F, hF, hI => by
    obtain ⟨hi, hiM⟩ := Ch_uniform a i d F hF hI
    obtain ⟨hk, hkM⟩ := Ch_uniform a k (d+1) (P ordBase d) (HM_P d) (P_infl d)
    refine ⟨fun x hx => ?_, hkM.2 _ hiM⟩
    have hit := HM_itT_fn hF (ω ^ ov a i)
    have step1 := hk (Ch ordBase (cAtoms a) i d F) hiM x hx
    have step2 := itT_mono_arg (HM_P d) (ω ^ ov a k) hiM hit hi x hx
    have step3 := itT_P hF hI (ω ^ ov a i) (ω ^ ov a k) x hx
    rw [← opow_add] at step3
    exact LeH.trans d step1 (LeH.trans d step2 step3)
  | .req c i k, d, F, hF, hI => by
    obtain ⟨hi, hiM⟩ := Ch_uniform a i d F hF hI
    have hA : HM (d+2) (cAtoms a c (d+1) (P ordBase d)) := HM_itT_fn (HM_P d) _
    have hAI : Infl (d+1) (cAtoms a c (d+1) (P ordBase d)) := itT_infl (HM_P d) (P_infl d) _
    obtain ⟨hk, hkM⟩ := Ch_uniform a k (d+1) _ hA hAI
    refine ⟨fun x hx => ?_, hkM.2 _ hiM⟩
    have hit := HM_itT_fn hF (ω ^ ov a i)
    have step1 := hk (Ch ordBase (cAtoms a) i d F) hiM x hx
    have step2 := itT_mono_arg hA (ω ^ ov a k) hiM hit hi x hx
    have step3 := itT_itT (HM_P d) (P_infl d) (ω ^ a c) hit (ω ^ ov a k) x hx
    rw [← opow_add] at step3
    have step4 := itT_P hF hI (ω ^ ov a i) (ω ^ (a c + ov a k)) x hx
    rw [← opow_add] at step4
    exact LeH.trans d step1 (LeH.trans d step2 (LeH.trans d step3 step4))

theorem HM_succF : HM 1 succF :=
  ⟨fun _ _ _ _ h => Order.succ_le_succ (α := O) h, fun _ _ => trivial⟩

theorem infl_succF : Infl 0 succF := fun x _ => Order.le_succ (show O from x)

/-- **The request move law under ordinal super-consistency.** With constant frame atoms,
`req c i nil ⟶ node i L` does not increase `val` when `|L| ≤ a_c`. Together with
`Gain2Body.val_nil`, `val_leaf`, `val_lim`, all four `SupLawful` laws hold for `val` on
the `nil`/`node`/`req` fragment whenever every material obeys super-consistency. -/
theorem val_reqLeaf_move_const (a : ℕ → O) (c : ℕ) (i L : Cn) (h : ov a L ≤ a c) :
    val (cAtoms a) (.node i L) ≤ val (cAtoms a) (.req c i .nil) := by
  have u := (Ch_uniform a L 0 succF HM_succF infl_succF).1 (val (cAtoms a) i) trivial
  have m := itT_count_mono HM_succF infl_succF (x := (show Fn O 0 from val (cAtoms a) i))
    trivial (opow_le_opow_right omega0_pos h)
  exact le_trans (α := O) u m

end LogicUnity.CrossRepo.Gain2BodyUniform

#print axioms LogicUnity.CrossRepo.Gain2BodyUniform.itT_P
#print axioms LogicUnity.CrossRepo.Gain2BodyUniform.Ch_uniform
#print axioms LogicUnity.CrossRepo.Gain2BodyUniform.val_reqLeaf_move_const
