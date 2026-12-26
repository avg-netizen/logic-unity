-- Origin: logic-unity, module LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence; 247 of 3760 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.RnKappaIndex
import LogicUnity.CrossRepo.RnSerialCalibrationShift

/-! # RnGeneralCarlsonRecurrence

19 of the 165 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence:
`renameMat`, `renameMat_inScope`, `liftRen`, `liftRen_inScope`, `sigma_cons`, `sigma_rename_lift`,
`sigma_and_or`, `rowsN_le`, `rowsN_refl`, `rowsN_mono`, `rowsN_trans`, `rowsN_laws1`.
-/

namespace LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence

open Classical OriginalProblems.Patterns Ordinal

open Order (IsSuccLimit)

open LogicUnity.CrossRepo.RnSerialCalibration (Mx push_lt push_ge)

open LogicUnity.CrossRepo.RnFirstPairWitness (push)

open LogicUnity.CrossRepo.RnKappaIndex (Laws Wall)

open scoped Ordinal

private abbrev O := Ordinal.{0}

section GeneralLanguage

variable (n : ℕ) (rows : Rows)

variable {n rows}

theorem inScope_mono : ∀ (p : Mx) {m r : ℕ}, p.inScope m → m ≤ r → p.inScope r
  | .eqn _ _, _, _, ⟨h1, h2⟩, hmr => ⟨h1.trans_le hmr, h2.trans_le hmr⟩
  | .le _ _, _, _, ⟨h1, h2⟩, hmr => ⟨h1.trans_le hmr, h2.trans_le hmr⟩
  | .row _ _ _, _, _, ⟨h1, h2⟩, hmr => ⟨h1.trans_le hmr, h2.trans_le hmr⟩
  | .add _ _ _, _, _, ⟨h1, h2, h3⟩, hmr => ⟨h1.trans_le hmr, h2.trans_le hmr, h3.trans_le hmr⟩
  | .neg p, _, _, h, hmr => inScope_mono p h hmr
  | .conj p q, _, _, ⟨h1, h2⟩, hmr => ⟨inScope_mono p h1 hmr, inScope_mono q h2 hmr⟩

end GeneralLanguage

section SigmaBooleanClosure

def renameMat (f : ℕ → ℕ) : Mx → Mx
  | .eqn i j => .eqn (f i) (f j)
  | .le i j => .le (f i) (f j)
  | .add i j k => .add (f i) (f j) (f k)
  | .row r i j => .row r (f i) (f j)
  | .neg p => .neg (renameMat f p)
  | .conj p q => .conj (renameMat f p) (renameMat f q)

theorem renameMat_inScope (f : ℕ → ℕ) :
    ∀ (p : Mx) {N M : ℕ}, p.inScope N → (∀ i < N, f i < M) → (renameMat f p).inScope M
  | .eqn _ _, _, _, ⟨h1, h2⟩, hf => ⟨hf _ h1, hf _ h2⟩
  | .le _ _, _, _, ⟨h1, h2⟩, hf => ⟨hf _ h1, hf _ h2⟩
  | .add _ _ _, _, _, ⟨h1, h2, h3⟩, hf => ⟨hf _ h1, hf _ h2, hf _ h3⟩
  | .row _ _ _, _, _, ⟨h1, h2⟩, hf => ⟨hf _ h1, hf _ h2⟩
  | .neg p, _, _, h, hf => renameMat_inScope f p h hf
  | .conj p q, _, _, ⟨h1, h2⟩, hf =>
      ⟨renameMat_inScope f p h1 hf, renameMat_inScope f q h2 hf⟩

theorem eval_renameMat {R : Rows} {A : ℕ → Prop} {b : Bool} (f : ℕ → ℕ) :
    ∀ (p : Mx) (v : ℕ → O), (renameMat f p).eval R A b v ↔ p.eval R A b (v ∘ f)
  | .eqn _ _, _ => Iff.rfl
  | .le _ _, _ => Iff.rfl
  | .add _ _ _, _ => Iff.rfl
  | .row _ _ _, _ => Iff.rfl
  | .neg p, v => not_congr (eval_renameMat f p v)
  | .conj p q, v => and_congr (eval_renameMat f p v) (eval_renameMat f q v)

def liftRen (d : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < d then i else d + f (i - d)

theorem liftRen_inScope (d : ℕ) (f : ℕ → ℕ) {N M : ℕ} (hf : ∀ i < N, f i < M) :
    ∀ i < d + N, liftRen d f i < d + M := by
  intro i hi
  unfold liftRen
  split_ifs with h
  · omega
  · have := hf (i - d) (by omega); omega

theorem push_comp_liftRen (k : ℕ) (a : Fin k → O) (v : ℕ → O) (f : ℕ → ℕ) :
    push k a (v ∘ f) = (push k a v) ∘ (liftRen k f) := by
  funext i
  simp only [Function.comp_apply, liftRen]
  by_cases hi : i < k
  · simp [hi, push_lt a _ hi]
  · have hge : k ≤ i := by omega
    simp only [hi, ite_false]
    rw [push_ge a _ hge, push_ge a _ (by omega)]
    simp

theorem sigma_cons {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (p : Mx) (m : ℕ) (bs : List ℕ)
    (v : ℕ → O) :
    sigma R A b L p (m :: bs) v ↔
      ∃ a : Fin m → O, (∀ i, a i < L) ∧ ¬ sigma R A b L p bs (push m a v) := Iff.rfl

theorem sigma_rename_lift {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} :
    ∀ (bs : List ℕ) (p : Mx) (f : ℕ → ℕ) (v : ℕ → O),
      sigma R A b L (renameMat (liftRen bs.sum f) p) bs v ↔ sigma R A b L p bs (v ∘ f)
  | [], p, f, v => by
      simp only [List.sum_nil, sigma]
      have hlift : liftRen 0 f = f := by funext i; simp [liftRen]
      rw [hlift, eval_renameMat]
  | k :: ks, p, f, v => by
      rw [sigma_cons, sigma_cons]
      refine exists_congr fun a => and_congr_right fun _ => not_congr ?_
      have hcomp : liftRen (k :: ks).sum f = liftRen ks.sum (liftRen k f) := by
        funext i
        simp only [List.sum_cons, liftRen]
        by_cases h1 : i < ks.sum
        · have h2 : i < k + ks.sum := by omega
          simp [h1, h2]
        · by_cases h2 : i < k + ks.sum
          · have h3 : i - ks.sum < k := by omega
            simp only [h1, h2, h3, ite_false, ite_true]
            omega
          · have h3 : ¬ i - ks.sum < k := by omega
            have h4 : i - ks.sum - k = i - (k + ks.sum) := by omega
            simp only [h1, h2, h3, ite_false, h4]
            omega
      rw [hcomp, sigma_rename_lift ks p (liftRen k f) (push k a v), push_comp_liftRen]

/-- Disjunction of two matrices. -/
def matOr (p q : Mx) : Mx := .neg (.conj (.neg p) (.neg q))

theorem matOr_inScope {p q : Mx} {N : ℕ} (hp : p.inScope N) (hq : q.inScope N) :
    (matOr p q).inScope N := ⟨hp, hq⟩

theorem eval_matOr {R : Rows} {A : ℕ → Prop} {b : Bool} (p q : Mx) (v : ℕ → O) :
    (matOr p q).eval R A b v ↔ p.eval R A b v ∨ q.eval R A b v := by
  simp only [matOr, OriginalProblems.Patterns.Matrix.eval]; tauto

/-- **Binary `Σ_k` closure under `∧` and `∨` (preserving `blocks.length`):**
For any two `sigma` formulas with `bs₁.length = bs₂.length`, there exist matrices `p_and` and
`p_or` over `bs = List.zipWith (· + ·) bs₁ bs₂` expressing their conjunction and disjunction
uniformly for all `L > 0` and all `v : ℕ → O`. -/
theorem sigma_and_or {R : Rows} {A : ℕ → Prop} {b : Bool} :
    ∀ (bs₁ bs₂ : List ℕ), bs₁.length = bs₂.length →
      ∀ (r : ℕ) (p₁ p₂ : Mx), p₁.inScope (bs₁.sum + r) → p₂.inScope (bs₂.sum + r) →
        ∃ p_and p_or : Mx,
          p_and.inScope ((List.zipWith (· + ·) bs₁ bs₂).sum + r) ∧
          p_or.inScope ((List.zipWith (· + ·) bs₁ bs₂).sum + r) ∧
          ∀ {L : O}, 0 < L → ∀ v : ℕ → O,
            (sigma R A b L p_and (List.zipWith (· + ·) bs₁ bs₂) v ↔
              sigma R A b L p₁ bs₁ v ∧ sigma R A b L p₂ bs₂ v) ∧
            (sigma R A b L p_or (List.zipWith (· + ·) bs₁ bs₂) v ↔
              sigma R A b L p₁ bs₁ v ∨ sigma R A b L p₂ bs₂ v)
  | [], [], _, r, p₁, p₂, h1, h2 => by
      simp only [List.zipWith_nil_left, List.sum_nil, zero_add] at h1 h2 ⊢
      refine ⟨.conj p₁ p₂, matOr p₁ p₂, ⟨h1, h2⟩, matOr_inScope h1 h2, fun _ v => ?_⟩
      simp [sigma, eval_matOr, OriginalProblems.Patterns.Matrix.eval]
  | _ :: _, [], h, _, _, _, _, _ => by simp at h
  | [], _ :: _, h, _, _, _, _, _ => by simp at h
  | m₁ :: ts₁, m₂ :: ts₂, hlen, r, p₁, p₂, h1, h2 => by
      have hts : ts₁.length = ts₂.length := by simpa using hlen
      let f₁ : ℕ → ℕ := fun i => if i < m₁ then i else m₂ + i
      let f₂ : ℕ → ℕ := fun i => m₁ + i
      let q₁ : Mx := renameMat (liftRen ts₁.sum f₁) p₁
      let q₂ : Mx := renameMat (liftRen ts₂.sum f₂) p₂
      have hq₁ : q₁.inScope (ts₁.sum + (m₁ + m₂ + r)) := by
        have h1' : p₁.inScope (ts₁.sum + (m₁ + r)) := by
          simp only [List.sum_cons] at h1; exact inScope_mono p₁ h1 (by omega)
        exact renameMat_inScope _ p₁ h1'
          (liftRen_inScope ts₁.sum f₁ (N := m₁ + r) (M := m₁ + m₂ + r)
            (fun i hi => by dsimp [f₁]; split_ifs <;> omega))
      have hq₂ : q₂.inScope (ts₂.sum + (m₁ + m₂ + r)) := by
        have h2' : p₂.inScope (ts₂.sum + (m₂ + r)) := by
          simp only [List.sum_cons] at h2; exact inScope_mono p₂ h2 (by omega)
        exact renameMat_inScope _ p₂ h2'
          (liftRen_inScope ts₂.sum f₂ (N := m₂ + r) (M := m₁ + m₂ + r)
            (fun i hi => by dsimp [f₂]; omega))
      obtain ⟨q_and, q_or, hqa, hqo, hsem⟩ :=
        sigma_and_or (R := R) (A := A) (b := b) ts₁ ts₂ hts (m₁ + m₂ + r) q₁ q₂ hq₁ hq₂
      have hsum : (List.zipWith (· + ·) ts₁ ts₂).sum + (m₁ + m₂ + r) =
          (List.zipWith (· + ·) (m₁ :: ts₁) (m₂ :: ts₂)).sum + r := by
        simp [List.zipWith_cons_cons, List.sum_cons]; omega
      refine ⟨q_or, q_and, hsum ▸ hqo, hsum ▸ hqa, fun {L} hL v => ?_⟩
      have hsplit : ∀ (a : Fin (m₁ + m₂) → O),
          (push (m₁ + m₂) a v) ∘ f₁ = push m₁ (fun i => a ⟨i.val, by omega⟩) v ∧
          (push (m₁ + m₂) a v) ∘ f₂ = push m₂ (fun i => a ⟨m₁ + i.val, by omega⟩) v := by
        intro a
        constructor
        · funext i
          simp only [Function.comp_apply, f₁]
          by_cases hi : i < m₁
          · simp only [hi, ite_true]
            rw [push_lt a v (by omega), push_lt _ v hi]
          · simp only [hi, ite_false]
            rw [push_ge a v (by omega), push_ge _ v (by omega)]
            congr 1; omega
        · funext i
          simp only [Function.comp_apply, f₂]
          by_cases hi : i < m₂
          · rw [push_lt a v (by omega), push_lt _ v hi]
          · rw [push_ge a v (by omega), push_ge _ v (by omega)]
            congr 1; omega
      have hcomb : ∀ (a₁ : Fin m₁ → O) (a₂ : Fin m₂ → O),
          ∃ a : Fin (m₁ + m₂) → O,
            (∀ t, a t < L ↔ (if h : t.val < m₁ then a₁ ⟨t.val, h⟩ < L else a₂ ⟨t.val - m₁, by omega⟩ < L)) ∧
            (push (m₁ + m₂) a v) ∘ f₁ = push m₁ a₁ v ∧
            (push (m₁ + m₂) a v) ∘ f₂ = push m₂ a₂ v := by
        intro a₁ a₂
        let a : Fin (m₁ + m₂) → O := fun t =>
          if h : t.val < m₁ then a₁ ⟨t.val, h⟩ else a₂ ⟨t.val - m₁, by omega⟩
        refine ⟨a, fun t => by dsimp [a]; split_ifs <;> exact Iff.rfl, ?_, ?_⟩
        · have hs := (hsplit a).1
          rw [hs]; congr 1; funext i; simp [a, i.isLt]
        · have hs := (hsplit a).2
          rw [hs]; congr 1; funext i
          have hnot : ¬ m₁ + i.val < m₁ := by omega
          simp [a, hnot]
      constructor
      · -- `q_or` gives conjunction
        simp only [List.zipWith_cons_cons]
        rw [sigma_cons, sigma_cons, sigma_cons]
        constructor
        · rintro ⟨a, ha, h⟩
          rw [(hsem hL (push (m₁ + m₂) a v)).2,
            sigma_rename_lift ts₁ p₁ f₁, sigma_rename_lift ts₂ p₂ f₂,
            (hsplit a).1, (hsplit a).2, not_or] at h
          exact ⟨⟨fun i => a ⟨i.val, by omega⟩, fun i => ha _, h.1⟩,
            ⟨fun i => a ⟨m₁ + i.val, by omega⟩, fun i => ha _, h.2⟩⟩
        · rintro ⟨⟨a₁, ha₁, h1'⟩, ⟨a₂, ha₂, h2'⟩⟩
          obtain ⟨a, ha_iff, hf1, hf2⟩ := hcomb a₁ a₂
          refine ⟨a, fun t => (ha_iff t).2 (by split_ifs <;> [exact ha₁ _; exact ha₂ _]), ?_⟩
          rw [(hsem hL (push (m₁ + m₂) a v)).2,
            sigma_rename_lift ts₁ p₁ f₁, sigma_rename_lift ts₂ p₂ f₂, hf1, hf2, not_or]
          exact ⟨h1', h2'⟩
      · -- `q_and` gives disjunction
        simp only [List.zipWith_cons_cons]
        rw [sigma_cons, sigma_cons, sigma_cons]
        constructor
        · rintro ⟨a, ha, h⟩
          rw [(hsem hL (push (m₁ + m₂) a v)).1,
            sigma_rename_lift ts₁ p₁ f₁, sigma_rename_lift ts₂ p₂ f₂,
            (hsplit a).1, (hsplit a).2, not_and_or] at h
          rcases h with h1' | h2'
          · exact Or.inl ⟨fun i => a ⟨i.val, by omega⟩, fun i => ha _, h1'⟩
          · exact Or.inr ⟨fun i => a ⟨m₁ + i.val, by omega⟩, fun i => ha _, h2'⟩
        · rintro (⟨a₁, ha₁, h1'⟩ | ⟨a₂, ha₂, h2'⟩)
          · obtain ⟨a, ha_iff, hf1, _⟩ := hcomb a₁ (fun _ => 0)
            refine ⟨a, fun t => (ha_iff t).2 (by split_ifs <;> [exact ha₁ _; exact hL]), ?_⟩
            rw [(hsem hL (push (m₁ + m₂) a v)).1,
              sigma_rename_lift ts₁ p₁ f₁, hf1, not_and_or]
            exact Or.inl h1'
          · obtain ⟨a, ha_iff, _, hf2⟩ := hcomb (fun _ => 0) a₂
            refine ⟨a, fun t => (ha_iff t).2 (by split_ifs <;> [exact hL; exact ha₂ _]), ?_⟩
            rw [(hsem hL (push (m₁ + m₂) a v)).1,
              sigma_rename_lift ts₂ p₂ f₂, hf2, not_and_or]
            exact Or.inr h2'

end SigmaBooleanClosure

section BasicRowLawsN

variable {n : ℕ} {rows : Rows}

theorem rowsN_le (hR : presents (· ≤ n) false rows) {k : ℕ} (hk : k ≤ n) {a b : O}
    (h : rows k a b) : a ≤ b := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact (hR.1 a b).1 h
  · exact ((hR.2 k hpos hk a b).1 h).1

theorem rowsN_refl (hR : presents (· ≤ n) false rows) {k : ℕ} (hk : k ≤ n) (a : O) :
    rows k a a := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact (hR.1 a a).2 le_rfl
  · exact (hR.2 k hpos hk a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem rowsN_mono (hR : presents (· ≤ n) false rows) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hkn : k ≤ n) {a b : O} (h : rows k a b) : rows j a b := by
  rw [hR.2 j hj (hjk.trans hkn)]
  have hk := (hR.2 k (hj.trans hjk) hkn a b).1 h
  exact ⟨hk.1, fun blocks hlen r p hs v hv => hk.2 blocks (hlen.trans hjk) r p hs v hv⟩

theorem rowsN_trans (hR : presents (· ≤ n) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {a b c : O} (hab : rows k a b) (hbc : rows k b c) : rows k a c := by
  rw [hR.2 k hk1 hkn] at hab hbc ⊢
  refine ⟨hab.1.trans hbc.1, fun blocks hlen r p hs v hv => ?_⟩
  exact (hab.2 blocks hlen r p hs v hv).trans
    (hbc.2 blocks hlen r p hs v (fun i hi => (hv i hi).trans_le hab.1))

theorem rowsN_laws1 (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) : Laws (rows 1) where
  refl := rowsN_refl hR hn
  le := rowsN_le hR hn
  trans := rowsN_trans hR le_rfl hn
  between := fun {a b c} hac hab hbc => by
    rw [hR.2 1 one_pos hn] at hac ⊢
    refine ⟨hab, fun blocks hlen r p hs v hv => ?_⟩
    rcases blocks with _ | ⟨m, bs⟩
    · exact Iff.rfl
    · have hbs : bs = [] := by cases bs with | nil => rfl | cons _ _ => simp at hlen
      subst hbs
      constructor
      · rw [sigma_cons, sigma_cons]
        rintro ⟨x, hx, hev⟩
        exact ⟨x, fun t => (hx t).trans_le hab, hev⟩
      · intro hsb
        have hsc : sigma rows (· ≤ n) false c p [m] v := by
          rw [sigma_cons] at hsb ⊢
          rcases hsb with ⟨x, hx, hev⟩
          exact ⟨x, fun t => (hx t).trans_le hbc, hev⟩
        exact (hac.2 [m] le_rfl r p hs v hv).2 hsc

end BasicRowLawsN

end LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence
