import LogicUnity.CrossRepo.Gain2BodyForest
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Constant-frame uniformity at changed bases

The original ordinal-base Church bound is extended to every base carrying
least countable and ordinal-indexed suprema. Numeral-family bases PN and
arbitrary finite PN towers are concrete instances. The bound retains the
hereditary-monotone and inflationary hypotheses; it does not turn them into
the unrestricted pointwise domination required by the full gain-2 grammar.
-/

namespace LogicUnity.CrossRepo.Gain2PNUniform
open Ordinal Order LogicUnity.CrossRepo.Gain2Body
open LogicUnity.CrossRepo.Gain2BodyForest

abbrev O := Ordinal.{0}

/-- Supremum data needed for the same ordinal iteration count at another base. -/
structure SupBase (X : Type 1) where
  base : Base X
  sup_le : ∀ (a : ℕ → X) (b : X), (∀ n, base.le (a n) b) → base.le (base.sup a) b
  ordSup : (l : O) → (Set.Iio l → X) → X
  le_ordSup : ∀ l (a : Set.Iio l → X) j, base.le (a j) (ordSup l a)
  ordSup_le : ∀ l (a : Set.Iio l → X) b,
    (∀ j, base.le (a j) b) → base.le (ordSup l a) b

variable {X : Type 1} {S : SupBase X}

/-- The existing ordinal base with its least suprema. -/
noncomputable def ordinalBase : SupBase O where
  base := ordBase
  sup_le _ _ h := Ordinal.iSup_le h
  ordSup _ a := ⨆ j, a j
  le_ordSup _ a j := Ordinal.le_iSup a j
  ordSup_le _ _ _ h := Ordinal.iSup_le h

theorem sup_le_full : ∀ (d : ℕ) (a : ℕ → Fn X d) (b : Fn X d),
    (∀ n, Le S.base d (a n) b) → Le S.base d (sup S.base d a) b
  | 0, a, b, h => S.sup_le a b h
  | d+1, a, b, h => fun x => sup_le_full d (fun n => a n x) (b x) (fun n => h n x)

/-- Pointwise ordinal-indexed suprema before restricting to hereditary arguments. -/
noncomputable def ordSupFn (S : SupBase X) :
    (d : ℕ) → (l : O) → (Set.Iio l → Fn X d) → Fn X d
  | 0, l, a => S.ordSup l a
  | d+1, l, a => fun x => ordSupFn S d l (fun j => a j x)

theorem le_ordSupFn : ∀ (d : ℕ) l (a : Set.Iio l → Fn X d) j,
    Le S.base d (a j) (ordSupFn S d l a)
  | 0, l, a, j => S.le_ordSup l a j
  | d+1, l, a, j => fun x => le_ordSupFn d l (fun i => a i x) j

theorem ordSupFn_le : ∀ (d : ℕ) l (a : Set.Iio l → Fn X d) b,
    (∀ j, Le S.base d (a j) b) → Le S.base d (ordSupFn S d l a) b
  | 0, l, a, b, h => S.ordSup_le l a b h
  | d+1, l, a, b, h => fun x => ordSupFn_le d l (fun j => a j x) (b x) (fun j => h j x)

/-- The actual changed base used by Gain2BodyForest inherits the supremum data. -/
noncomputable def pnSupBase (S : SupBase X) : SupBase (PN X) where
  base := pnBase S.base
  sup_le a b h e := sup_le_full (e+2) (fun n => a n e) (b e) (fun n => h n e)
  ordSup l a := fun e => ordSupFn S (e+2) l (fun j => a j e)
  le_ordSup l a j e := le_ordSupFn (e+2) l (fun i => a i e) j
  ordSup_le l a b h e := ordSupFn_le (e+2) l (fun j => a j e) (b e) (fun j => h j e)

@[simp] theorem pnSupBase_base : (pnSupBase S).base = pnBase S.base := rfl

/-- Iterated zone-change bases, starting at an arbitrary supremum base. -/
def Tower (X : Type 1) : ℕ → Type 1
  | 0 => X
  | n+1 => PN (Tower X n)

noncomputable def towerBase (S : SupBase X) : (n : ℕ) → SupBase (Tower X n)
  | 0 => S
  | n+1 => pnSupBase (towerBase S n)

@[simp] theorem towerBase_zero : towerBase S 0 = S := rfl

@[simp] theorem towerBase_succ (n : ℕ) :
    towerBase S (n+1) = pnSupBase (towerBase S n) := rfl

/-! ### The hereditary order -/

mutual
/-- Pointwise order on hereditarily monotone arguments. -/
def LeH (S : SupBase X) : (d : ℕ) → Fn X d → Fn X d → Prop
  | 0 => fun a b => S.base.le a b
  | d+1 => fun f g => ∀ x, HM S d x → LeH S d (f x) (g x)
/-- Hereditary monotonicity. -/
def HM (S : SupBase X) : (d : ℕ) → Fn X d → Prop
  | 0 => fun _ => True
  | d+1 => fun f =>
      (∀ x y, HM S d x → HM S d y → LeH S d x y → LeH S d (f x) (f y)) ∧ ∀ x, HM S d x → HM S d (f x)
end

theorem LeH.refl : ∀ (d : ℕ) (x : Fn X d), LeH S d x x
  | 0, x => S.base.refl x
  | d+1, f => fun x _ => LeH.refl d (f x)

theorem LeH.trans : ∀ (d : ℕ) {x y z : Fn X d}, LeH S d x y → LeH S d y z → LeH S d x z
  | 0, _, _, _, h1, h2 => S.base.trans h1 h2
  | d+1, _, _, _, h1, h2 => fun x hx => LeH.trans d (h1 x hx) (h2 x hx)

theorem le_leH : ∀ (d : ℕ) {x y : Fn X d}, Le S.base d x y → LeH S d x y
  | 0, _, _, h => h
  | d+1, _, _, h => fun x _ => le_leH d (h x)

theorem le_sup' (d : ℕ) (a : ℕ → Fn X d) (n : ℕ) : LeH S d (a n) (sup S.base d a) :=
  le_leH d (le_sup S.base d a n)

theorem sup_le' : ∀ (d : ℕ) (a : ℕ → Fn X d) (b : Fn X d), (∀ n, LeH S d (a n) b) →
    LeH S d (sup S.base d a) b
  | 0, a, _, h => S.sup_le a _ h
  | d+1, a, b, h => fun x hx => sup_le' d (fun n => a n x) (b x) (fun n => h n x hx)

theorem HM_sup : ∀ (d : ℕ) (a : ℕ → Fn X d), (∀ n, HM S d (a n)) → HM S d (sup S.base d a)
  | 0, _, _ => trivial
  | d+1, a, h => by
    refine ⟨fun x y hx hy hxy => ?_, fun x hx => HM_sup d (fun n => a n x) (fun n => (h n).2 x hx)⟩
    exact sup_le' d _ _ fun n =>
      LeH.trans d ((h n).1 x y hx hy hxy) (le_sup' d (fun m => a m y) n)

/-! ### Suprema over `Iio l` and transfinite iteration -/

/-- Suprema over `Iio l` at every type. -/
noncomputable def supI (S : SupBase X) : (d : ℕ) → (l : O) → (Set.Iio l → Fn X d) → Fn X d
  | 0, l, a => S.ordSup l a
  | d+1, l, a => fun x => supI S d l (fun j => a j x)

theorem le_supI : ∀ (d : ℕ) (l : O) (a : Set.Iio l → Fn X d) (j : Set.Iio l),
    LeH S d (a j) (supI S d l a)
  | 0, l, a, j => S.le_ordSup l a j
  | d+1, l, a, j => fun x _ => le_supI d l (fun i => a i x) j

theorem supI_le : ∀ (d : ℕ) (l : O) (a : Set.Iio l → Fn X d) (b : Fn X d),
    (∀ j, LeH S d (a j) b) → LeH S d (supI S d l a) b
  | 0, l, a, b, h => S.ordSup_le l a b h
  | d+1, l, a, b, h => fun x hx => supI_le d l (fun i => a i x) (b x) (fun j => h j x hx)

theorem HM_supI : ∀ (d : ℕ) (l : O) (a : Set.Iio l → Fn X d), (∀ j, HM S d (a j)) →
    HM S d (supI S d l a)
  | 0, _, _, _ => trivial
  | d+1, l, a, h => by
    refine ⟨fun x y hx hy hxy => ?_, fun x hx => HM_supI d l (fun j => a j x) fun j => (h j).2 x hx⟩
    exact supI_le d l _ _ fun j =>
      LeH.trans d ((h j).1 x y hx hy hxy) (le_supI d l (fun i => a i y) j)

/-- Transfinite iteration at type `d+1`. -/
noncomputable def itT (S : SupBase X) (d : ℕ) (F : Fn X (d+1)) (α : O) (x : Fn X d) : Fn X d :=
  Ordinal.limitRecOn (motive := fun _ => Fn X d) α x (fun _ y => F y)
    (fun l _ ih => supI S d l (fun j => ih j.1 j.2))

section
variable {d : ℕ} (F : Fn X (d+1))

theorem itT_zero (x : Fn X d) : itT S d F 0 x = x := by
  unfold itT; rw [limitRecOn_zero]

theorem itT_succ (α : O) (x : Fn X d) : itT S d F (α+1) x = F (itT S d F α x) := by
  unfold itT; rw [limitRecOn_add_one]

theorem itT_limit {l : O} (hl : IsSuccLimit l) (x : Fn X d) :
    itT S d F l x = supI S d l (fun j => itT S d F j.1 x) := by
  unfold itT; rw [limitRecOn_limit _ _ _ _ hl]

theorem itT_one (x : Fn X d) : itT S d F 1 x = F x := by
  simpa only [zero_add, itT_zero] using itT_succ F 0 x

end

/-- `F` raises every hereditarily monotone argument. -/
def Infl (S : SupBase X) (d : ℕ) (F : Fn X (d+1)) : Prop := ∀ x, HM S d x → LeH S d x (F x)

section
variable {d : ℕ} {F : Fn X (d+1)} (hF : HM S (d+1) F) (hI : Infl S d F)
include hF

theorem HM_itT (α : O) {x : Fn X d} (hx : HM S d x) : HM S d (itT S d F α x) := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [itT_zero]
  | add_one a ih => rw [itT_succ]; exact hF.2 _ ih
  | limit l hl ih => rw [itT_limit F hl]; exact HM_supI d l _ fun j => ih j.1 j.2

theorem itT_mono_arg (α : O) {x y : Fn X d} (hx : HM S d x) (hy : HM S d y) (h : LeH S d x y) :
    LeH S d (itT S d F α x) (itT S d F α y) := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [itT_zero, itT_zero]
  | add_one a ih =>
    rw [itT_succ, itT_succ]; exact hF.1 _ _ (HM_itT hF a hx) (HM_itT hF a hy) ih
  | limit l hl ih =>
    rw [itT_limit F hl, itT_limit F hl]
    exact supI_le d l _ _ fun j =>
      LeH.trans d (ih j.1 j.2) (le_supI d l (fun i => itT S d F i.1 y) j)

include hI

theorem itT_count_mono {x : Fn X d} (hx : HM S d x) {α β : O} (h : α ≤ β) :
    LeH S d (itT S d F α x) (itT S d F β x) := by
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
      exact le_supI d l (fun j => itT S d F j.1 x) ⟨α, h'⟩
    · exact LeH.refl d _

theorem itT_infl (γ : O) : Infl S d (itT S d F γ) := fun x hx => by
  have := itT_count_mono hF hI hx (show (0 : O) ≤ γ by simp)
  rwa [itT_zero] at this

omit hI in
theorem HM_itT_fn (γ : O) : HM S (d+1) (itT S d F γ) :=
  ⟨fun _ _ hx hy h => itT_mono_arg hF γ hx hy h, fun _ hx => HM_itT hF γ hx⟩

theorem itT_comp {x : Fn X d} (hx : HM S d x) (α β : O) :
    LeH S d (itT S d F β (itT S d F α x)) (itT S d F (α+β) x) := by
  induction β using Ordinal.limitRecOn with
  | zero => rw [itT_zero, add_zero]; exact LeH.refl d _
  | add_one b ih =>
    rw [itT_succ, ← add_assoc, itT_succ]
    exact hF.1 _ _ (HM_itT hF b (HM_itT hF α hx)) (HM_itT hF (α+b) hx) ih
  | limit l hl ih =>
    rw [itT_limit F hl]
    exact supI_le d l _ _ fun j => LeH.trans d (ih j.1 j.2)
      (itT_count_mono hF hI hx (add_le_add le_rfl j.2.le))

theorem itT_iterate {x : Fn X d} (hx : HM S d x) (γ : O) (n : ℕ) :
    LeH S d ((itT S d F γ)^[n] x) (itT S d F (γ * n) x) := by
  induction n with
  | zero => simp only [Function.iterate_zero, id, Nat.cast_zero, mul_zero, itT_zero]
            exact LeH.refl d _
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one]
    have hn : HM S d ((itT S d F γ)^[n] x) := by
      clear ih
      induction n with
      | zero => exact hx
      | succ n ihn => rw [Function.iterate_succ_apply']; exact HM_itT hF γ ihn
    exact LeH.trans d (itT_mono_arg hF γ hn (HM_itT hF _ hx) ih) (itT_comp hF hI hx _ _)

theorem P_itT (γ : O) : LeH S (d+1) (P S.base d (itT S d F γ)) (itT S d F (γ * ω)) := fun _ hx =>
  sup_le' d _ _ fun n => LeH.trans d (itT_iterate hF hI hx γ n)
    (itT_count_mono hF hI hx (mul_le_mul_right (natCast_lt_omega0 n).le γ))

/-- Iterating an iterate. -/
theorem itT_itT (γ : O) {x : Fn X d} (hx : HM S d x) (β : O) :
    LeH S d (itT S d (itT S d F γ) β x) (itT S d F (γ * β) x) := by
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
      (itT_count_mono hF hI hx (mul_le_mul_right j.2.le γ))

end

/-! ### ω-iteration is hereditarily monotone and inflationary -/

theorem HM_iterate {d : ℕ} {G : Fn X (d+1)} (hG : HM S (d+1) G) {x : Fn X d} (hx : HM S d x) :
    ∀ n, HM S d (G^[n] x)
  | 0 => hx
  | n+1 => by rw [Function.iterate_succ_apply']; exact hG.2 _ (HM_iterate hG hx n)

theorem HM_P (d : ℕ) : HM S (d+2) (P S.base d) := by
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

theorem P_infl (d : ℕ) : Infl S (d+1) (P S.base d) := fun G _ x _ =>
  le_sup' d (fun n => G^[n] x) 1

/-- **The iteration law of `P`**: `(P d)^β (F^α) ≤ F^(α·ω^β)`. -/
theorem itT_P {d : ℕ} {F : Fn X (d+1)} (hF : HM S (d+1) F) (hI : Infl S d F) (α β : O) :
    LeH S (d+1) (itT S (d+1) (P S.base d) β (itT S d F α)) (itT S d F (α * ω^β)) := by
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
        (mul_le_mul_right (opow_le_opow_right omega0_pos j.2.le) α)

/-! ### Uniformity of Church numerals with constant atoms -/

/-- Constant frame atoms: `A c e G = G^(ω^(a_c))`. -/
noncomputable def cAtoms (S : SupBase X) (a : ℕ → O) : Atoms X := fun c e G => itT S e G (ω ^ a c)

/-- The ordinal value of a list with frame values `a`. -/
noncomputable def ov (a : ℕ → O) : Cn → O
  | .nil => 0
  | .node i k => ov a i + ω ^ ov a k
  | .req c i k => ov a i + ω ^ (a c + ov a k)

/-- **Church numerals with constant atoms are bounded by transfinite iteration with their
ordinal value, at every type, and are hereditarily monotone.** -/
theorem Ch_uniform (a : ℕ → O) : ∀ (t : Cn) (d : ℕ) (F : Fn X (d+1)), HM S (d+1) F → Infl S d F →
    LeH S (d+1) (Ch S.base (cAtoms S a) t d F) (itT S d F (ω ^ ov a t)) ∧
      HM S (d+1) (Ch S.base (cAtoms S a) t d F)
  | .nil, d, F, hF, _ => by
    refine ⟨fun x hx => ?_, hF⟩
    show LeH S d (F x) _
    rw [show ov a .nil = 0 from rfl, opow_zero, itT_one]; exact LeH.refl d _
  | .node i k, d, F, hF, hI => by
    obtain ⟨hi, hiM⟩ := Ch_uniform a i d F hF hI
    obtain ⟨hk, hkM⟩ := Ch_uniform a k (d+1) (P S.base d) (HM_P d) (P_infl d)
    refine ⟨fun x hx => ?_, hkM.2 _ hiM⟩
    have hit := HM_itT_fn hF (ω ^ ov a i)
    have step1 := hk (Ch S.base (cAtoms S a) i d F) hiM x hx
    have step2 := itT_mono_arg (HM_P d) (ω ^ ov a k) hiM hit hi x hx
    have step3 := itT_P hF hI (ω ^ ov a i) (ω ^ ov a k) x hx
    rw [← opow_add] at step3
    exact LeH.trans d step1 (LeH.trans d step2 step3)
  | .req c i k, d, F, hF, hI => by
    obtain ⟨hi, hiM⟩ := Ch_uniform a i d F hF hI
    have hA : HM S (d+2) (cAtoms S a c (d+1) (P S.base d)) := HM_itT_fn (HM_P d) _
    have hAI : Infl S (d+1) (cAtoms S a c (d+1) (P S.base d)) := itT_infl (HM_P d) (P_infl d) _
    obtain ⟨hk, hkM⟩ := Ch_uniform a k (d+1) _ hA hAI
    refine ⟨fun x hx => ?_, hkM.2 _ hiM⟩
    have hit := HM_itT_fn hF (ω ^ ov a i)
    have step1 := hk (Ch S.base (cAtoms S a) i d F) hiM x hx
    have step2 := itT_mono_arg hA (ω ^ ov a k) hiM hit hi x hx
    have step3 := itT_itT (HM_P d) (P_infl d) (ω ^ a c) hit (ω ^ ov a k) x hx
    rw [← opow_add] at step3
    have step4 := itT_P hF hI (ω ^ ov a i) (ω ^ (a c + ov a k)) x hx
    rw [← opow_add] at step4
    exact LeH.trans d step1 (LeH.trans d step2 (LeH.trans d step3 step4))



/-- Transfinite iteration is monotone in its function on hereditary arguments;
no inflationarity assumption is needed for this comparison. -/
theorem itT_mono_fn {d : ℕ} {F G : Fn X (d+1)}
    (hF : HM S (d+1) F) (hG : HM S (d+1) G) (hFG : LeH S (d+1) F G)
    (α : O) {x : Fn X d} (hx : HM S d x) :
    LeH S d (itT S d F α x) (itT S d G α x) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [itT_zero, itT_zero]; exact LeH.refl d _
  | add_one a ih =>
    rw [itT_succ, itT_succ]
    exact LeH.trans d
      (hF.1 _ _ (HM_itT hF a hx) (HM_itT hG a hx) ih)
      (hFG _ (HM_itT hG a hx))
  | limit l hl ih =>
    rw [itT_limit _ hl, itT_limit _ hl]
    exact supI_le d l _ _ fun j =>
      LeH.trans d (ih j.1 j.2) (le_supI d l (fun i => itT S d G i.1 x) j)

/-- Constant ordinal iteration is itself hereditary at every finite type. -/
theorem HM_itT_operator (d : ℕ) (α : O) :
    HM S (d+2) (fun F => itT S d F α) :=
  ⟨fun _ _ hF hG hFG _ hx => itT_mono_fn hF hG hFG α hx,
   fun _ hF => HM_itT_fn hF α⟩

theorem HM_cAtoms (a : ℕ → O) (c e : ℕ) :
    HM S (e+2) (cAtoms S a c e) :=
  HM_itT_operator e (ω ^ a c)

/-- Composition preserves hereditary monotonicity. -/
theorem HM_comp {d : ℕ} {F G : Fn X (d+1)}
    (hF : HM S (d+1) F) (hG : HM S (d+1) G) :
    HM S (d+1) (fun x => F (G x)) :=
  ⟨fun _ _ hx hy hxy =>
      hF.1 _ _ (hG.2 _ hx) (hG.2 _ hy) (hG.1 _ _ hx hy hxy),
    fun _ hx => hF.2 _ (hG.2 _ hx)⟩

theorem HM_id (d : ℕ) : HM S (d+1) (fun x => x) :=
  ⟨fun _ _ _ _ h => h, fun _ h => h⟩

/-- Pointwise composition of two hereditary endomap families is hereditary. -/
theorem HM_comp_family {d : ℕ} {A B : Fn X (d+2)}
    (hA : HM S (d+2) A) (hB : HM S (d+2) B) :
    HM S (d+2) (fun F x => A F (B F x)) := by
  refine ⟨?_, fun F hF => HM_comp (hA.2 F hF) (hB.2 F hF)⟩
  intro F G hF hG hFG x hx
  exact LeH.trans d
    ((hA.2 F hF).1 _ _ ((hB.2 F hF).2 x hx) ((hB.2 G hG).2 x hx)
      (hB.1 F G hF hG hFG x hx))
    (hA.1 F G hF hG hFG (B G x) ((hB.2 G hG).2 x hx))

end LogicUnity.CrossRepo.Gain2PNUniform
