import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic

/-!
# Row 35 (`pattern-order`, sections 7–8): Exactness of `R, T⁺` for All Sizes and Refutation of `C₃` on All Four Open 5-Point Pairs

Formalizes and extends `lanes/main/agents-2026-12-23/pattern-order/NOTE.md` sections 6–8:

1. **Exactness of `R` and `T⁺` for all orders `N` and all sizes `n` (`step_preserves_laws`)**:
   Every `R` or `T⁺` step (with the exact relation formulas of `NOTE.md` section 6.1 and
   `scratch/stage.cpp`) preserves transitivity and respect on patterns of any order `N` and any
   finite size `n`. This replaces the finite-size `K ≤ 6` exhaustive check (`exact3.cpp`,
   27,549,868 steps) with a general proof for all `N` and all `n`.
2. **All four open 5-point pairs `(P₁, A₁), (P₂, A₂), (P₃, A₃), (P₄, A₄)` of sections 7–8**:
   - `P₁ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,3,0)` vs `A₁ = (0,0,0)(1,1,1)(2,2,0)` (hand proof in section 8)
   - `P₂ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,2,0)` vs `A₂ = (0,0,0)(1,1,1)(2,1,0)` (previously unproved)
   - `P₃ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,2,1)` vs `A₃ = (0,0,0)(1,1,1)(2,1,1)` (previously unproved)
   - `P₄ = (0,0,0)(1,1,0)(2,1,1)(2,2,1)(3,0,0)` vs `A₄ = (0,0,0)(1,1,1)(2,0,0)` (previously unproved)
   For every `e ∈ {1, 2, 3, 4}`:
   - `P_e` covers `A_e` (`P1_covers_A1`, …, `P4_covers_A4`),
   - No finite sequence of `R, T⁺` steps from `P_e` covers `A_e` strictly below the top
     (`P1_not_strict_A1`, …, `P4_not_strict_A4`),
   - No finite sequence of `R, T⁺` steps from `A_e` covers `P_e`
     (`A1_not_covers_P1`, …, `A4_not_covers_P4`).
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdFourPairs

/-! ### 1. Finite patterns of order `N` and exact `R`/`T⁺` steps -/

/-- A finite pattern of order `N` on `size` points (`size > 0`), represented by the greatest
`m ≤ N` such that `i ≤_m j` (`rel i i = N`, `rel i j = 0` for `j < i`). -/
structure Pat (N : ℕ) where
  size : ℕ
  pos : 0 < size
  rel : Fin size → Fin size → ℕ
  le_N : ∀ i j, rel i j ≤ N
  refl : ∀ i, rel i i = N
  trans : ∀ {i j k : Fin size}, i ≤ j → j ≤ k → min (rel i j) (rel j k) ≤ rel i k
  respect : ∀ {i j k : Fin size}, i ≤ j → j ≤ k → min (rel i k) (rel j k + 1) ≤ rel i j

namespace Pat

variable {N : ℕ}

def top (S : Pat N) : Fin S.size := ⟨S.size - 1, Nat.sub_lt S.pos Nat.one_pos⟩

lemma le_top (S : Pat N) (x : Fin S.size) : x ≤ S.top := by
  change x.val ≤ S.size - 1
  omega

/-- Valid parameters for a single `R` (`d = a`) or `T⁺` (`a < d`) step on `S`. -/
structure StepData (S : Pat N) where
  a : Fin S.size
  c : Fin S.size
  d : Fin S.size
  q : ℕ
  Y : Fin q → Fin S.size
  hac : a < c
  had : a ≤ d
  hq : 0 < q
  hY_mono : ∀ {i j : Fin q}, i < j → Y i < Y j
  hY_lo : ∀ i, a ≤ Y i
  hY_hi : ∀ i, Y i < c
  hk : 1 ≤ S.rel a c
  hh : a < d → 2 ≤ S.rel a d

namespace StepData

variable {S : Pat N} (sd : StepData S)

def topVal : ℕ :=
  if sd.d = sd.a then S.rel sd.a sd.c - 1
  else min (S.rel sd.a sd.c - 1) (S.rel sd.a sd.d - 2)

lemma topVal_le_k_sub : sd.topVal ≤ S.rel sd.a sd.c - 1 := by
  unfold topVal; split <;> omega

lemma topVal_le_h_sub (h : sd.a < sd.d) : sd.topVal ≤ S.rel sd.a sd.d - 2 := by
  unfold topVal
  have hne : sd.d ≠ sd.a := ne_of_gt h
  simp [hne]

lemma topVal_le_N : sd.topVal ≤ N := by
  have := S.le_N sd.a sd.c
  have := sd.topVal_le_k_sub
  omega

/-- Embedding of old points `Fin S.size` into `Fin (S.size + sd.q)`. -/
def emb (x : Fin S.size) : Fin (S.size + sd.q) :=
  if h : x.val < sd.d.val then ⟨x.val, by omega⟩ else ⟨x.val + sd.q, by omega⟩

/-- Insertion of new copy points `Fin sd.q` directly before `sd.d`. -/
def ins (i : Fin sd.q) : Fin (S.size + sd.q) :=
  ⟨sd.d.val + i.val, by omega⟩

lemma emb_strictMono {x y : Fin S.size} (h : x < y) : sd.emb x < sd.emb y := by
  change (sd.emb x).val < (sd.emb y).val
  unfold emb
  split_ifs <;> simp <;> omega

lemma emb_mono {x y : Fin S.size} (h : x ≤ y) : sd.emb x ≤ sd.emb y := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (sd.emb_strictMono hlt).le

lemma emb_lt_emb_iff {x y : Fin S.size} : sd.emb x < sd.emb y ↔ x < y := by
  constructor
  · intro h; by_contra hle; exact h.not_ge (sd.emb_mono (le_of_not_gt hle))
  · exact sd.emb_strictMono

lemma emb_le_emb_iff {x y : Fin S.size} : sd.emb x ≤ sd.emb y ↔ x ≤ y := by
  constructor
  · intro h; by_contra hlt; exact h.not_gt (sd.emb_strictMono (lt_of_not_ge hlt))
  · exact sd.emb_mono

lemma ins_strictMono {i j : Fin sd.q} (h : i < j) : sd.ins i < sd.ins j := by
  change sd.d.val + i.val < sd.d.val + j.val; omega

lemma ins_le_ins_iff {i j : Fin sd.q} : sd.ins i ≤ sd.ins j ↔ i ≤ j := by
  change sd.d.val + i.val ≤ sd.d.val + j.val ↔ i.val ≤ j.val; omega

lemma emb_lt_ins_iff {x : Fin S.size} {i : Fin sd.q} : sd.emb x < sd.ins i ↔ x < sd.d := by
  change (sd.emb x).val < sd.d.val + i.val ↔ x.val < sd.d.val
  unfold emb; split_ifs <;> simp <;> omega

lemma ins_lt_emb_iff {i : Fin sd.q} {x : Fin S.size} : sd.ins i < sd.emb x ↔ sd.d ≤ x := by
  change sd.d.val + i.val < (sd.emb x).val ↔ sd.d.val ≤ x.val
  unfold emb; split_ifs <;> simp <;> omega

lemma emb_ne_ins (x : Fin S.size) (i : Fin sd.q) : sd.emb x ≠ sd.ins i := by
  intro h
  have hv := congrArg Fin.val h
  unfold emb ins at hv
  split_ifs at hv <;> simp at hv <;> omega

/-- Every index in `Fin (S.size + sd.q)` is uniquely either `emb x` or `ins i`. -/
def classify (p : Fin (S.size + sd.q)) : Fin S.size ⊕ Fin sd.q :=
  if h1 : p.val < sd.d.val then
    Sum.inl ⟨p.val, by omega⟩
  else if h2 : p.val < sd.d.val + sd.q then
    Sum.inr ⟨p.val - sd.d.val, by omega⟩
  else
    Sum.inl ⟨p.val - sd.q, by omega⟩

lemma classify_emb (x : Fin S.size) : sd.classify (sd.emb x) = Sum.inl x := by
  by_cases h : x.val < sd.d.val
  · simp [classify, emb, h]
  · have h1 : ¬ (x.val + sd.q < sd.d.val) := by omega
    have h2 : ¬ (x.val + sd.q < sd.d.val + sd.q) := by omega
    simp [classify, emb, h, h1, h2]

lemma classify_ins (i : Fin sd.q) : sd.classify (sd.ins i) = Sum.inr i := by
  have h1 : ¬ (sd.d.val + i.val < sd.d.val) := by omega
  have h2 : sd.d.val + i.val < sd.d.val + sd.q := by omega
  simp [classify, ins, h1, h2]

lemma classify_spec (p : Fin (S.size + sd.q)) :
    (∃ x, p = sd.emb x) ∨ (∃ i, p = sd.ins i) := by
  by_cases h1 : p.val < sd.d.val
  · left; refine ⟨⟨p.val, by omega⟩, ?_⟩; ext; simp [emb, h1]
  · by_cases h2 : p.val < sd.d.val + sd.q
    · right; refine ⟨⟨p.val - sd.d.val, by omega⟩, ?_⟩; ext; simp [ins]; omega
    · left; refine ⟨⟨p.val - sd.q, by omega⟩, ?_⟩
      have hnot : ¬ (p.val - sd.q < sd.d.val) := by omega
      ext; simp [emb, hnot]; omega

lemma emb_top : sd.emb S.top = ⟨S.size + sd.q - 1, by have := S.pos; omega⟩ := by
  have hd : ¬ (S.top.val < sd.d.val) := by
    change ¬ (S.size - 1 < sd.d.val); omega
  ext; unfold emb; rw [dif_neg hd]; change S.size - 1 + sd.q = S.size + sd.q - 1; have := S.pos; omega

/-- The exact relation matrix after applying `sd` to `S`. -/
def stepRel (p r : Fin (S.size + sd.q)) : ℕ :=
  match sd.classify p, sd.classify r with
  | Sum.inl x, Sum.inl y => S.rel x y
  | Sum.inr i, Sum.inr j => S.rel (sd.Y i) (sd.Y j)
  | Sum.inl z, Sum.inr i =>
      if z < sd.d then
        if z < sd.a then S.rel z (sd.Y i)
        else min (S.rel sd.a sd.d - 1) (min (S.rel sd.a (sd.Y i)) (S.rel z sd.d))
      else 0
  | Sum.inr i, Sum.inl w =>
      if sd.d ≤ w then
        min sd.topVal (min (S.rel (sd.Y i) sd.c) (S.rel sd.d w))
      else 0

lemma stepRel_emb_emb (x y : Fin S.size) : sd.stepRel (sd.emb x) (sd.emb y) = S.rel x y := by
  simp [stepRel, classify_emb]

lemma stepRel_ins_ins (i j : Fin sd.q) :
    sd.stepRel (sd.ins i) (sd.ins j) = S.rel (sd.Y i) (sd.Y j) := by
  simp [stepRel, classify_ins]

lemma stepRel_emb_ins_lt {z : Fin S.size} {i : Fin sd.q} (hz : z < sd.a) :
    sd.stepRel (sd.emb z) (sd.ins i) = S.rel z (sd.Y i) := by
  have hzd : z < sd.d := lt_of_lt_of_le hz sd.had
  simp [stepRel, classify_emb, classify_ins, hzd, hz]

lemma stepRel_emb_ins_ge {z : Fin S.size} {i : Fin sd.q} (hza : sd.a ≤ z) (hzd : z < sd.d) :
    sd.stepRel (sd.emb z) (sd.ins i) =
      min (S.rel sd.a sd.d - 1) (min (S.rel sd.a (sd.Y i)) (S.rel z sd.d)) := by
  have hnot : ¬ (z < sd.a) := not_lt.mpr hza
  simp [stepRel, classify_emb, classify_ins, hzd, hnot]

lemma stepRel_ins_emb {i : Fin sd.q} {w : Fin S.size} (hdw : sd.d ≤ w) :
    sd.stepRel (sd.ins i) (sd.emb w) =
      min sd.topVal (min (S.rel (sd.Y i) sd.c) (S.rel sd.d w)) := by
  simp [stepRel, classify_emb, classify_ins, hdw]

lemma stepRel_le_N (p r : Fin (S.size + sd.q)) : sd.stepRel p r ≤ N := by
  unfold stepRel
  rcases sd.classify p with x | i <;> rcases sd.classify r with y | j
  · exact S.le_N x y
  · dsimp only
    split_ifs
    · exact S.le_N x (sd.Y j)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (S.le_N sd.a (sd.Y j)))
    · exact Nat.zero_le N
  · dsimp only
    split_ifs
    · exact le_trans (min_le_left _ _) sd.topVal_le_N
    · exact Nat.zero_le N
  · exact S.le_N (sd.Y i) (sd.Y j)

lemma stepRel_refl (p : Fin (S.size + sd.q)) : sd.stepRel p p = N := by
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [sd.stepRel_emb_emb]; exact S.refl x
  · rw [sd.stepRel_ins_ins]; exact S.refl (sd.Y i)

lemma Y_mono_le {i j : Fin sd.q} (h : i ≤ j) : sd.Y i ≤ sd.Y j := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (sd.hY_mono hlt).le

/-- **Theorem 1a (Exactness: Transitivity for all `N`, all `n`, all `q`).** -/
theorem stepRel_trans {p r s : Fin (S.size + sd.q)} (hpr : p ≤ r) (hrs : r ≤ s) :
    min (sd.stepRel p r) (sd.stepRel r s) ≤ sd.stepRel p s := by
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩ <;>
  rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
  · -- emb, emb, emb
    rw [sd.stepRel_emb_emb, sd.stepRel_emb_emb, sd.stepRel_emb_emb]
    exact S.trans (sd.emb_le_emb_iff.mp hpr) (sd.emb_le_emb_iff.mp hrs)
  · -- emb x, emb y, ins l
    have hxy : x ≤ y := sd.emb_le_emb_iff.mp hpr
    have hyd : y < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins y l))
    have hxd : x < sd.d := lt_of_le_of_lt hxy hyd
    rw [sd.stepRel_emb_emb]
    by_cases hya : y < sd.a
    · have hxa : x < sd.a := lt_of_le_of_lt hxy hya
      rw [sd.stepRel_emb_ins_lt hya, sd.stepRel_emb_ins_lt hxa]
      exact S.trans hxy (le_trans hya.le (sd.hY_lo l))
    · have hay : sd.a ≤ y := le_of_not_gt hya
      rw [sd.stepRel_emb_ins_ge hay hyd]
      by_cases hxa : x < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa]
        have had_lt : sd.a < sd.d := lt_of_le_of_lt hay hyd
        have h1 := S.trans hxy hyd.le
        have h2 := S.respect hxa.le had_lt.le
        have h3 := S.trans hxa.le (sd.hY_lo l)
        omega
      · have hax : sd.a ≤ x := le_of_not_gt hxa
        rw [sd.stepRel_emb_ins_ge hax hxd]
        have h1 := S.trans hxy hyd.le
        omega
  · -- emb x, ins j, emb z
    have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins x j))
    have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins z j).symm)
    rw [sd.stepRel_ins_emb hdz, sd.stepRel_emb_emb]
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa]
      have h1 := S.trans (le_trans hxa.le (sd.hY_lo j)) (sd.hY_hi j).le
      have h2 := S.respect hxa.le sd.hac.le
      have htop_k := sd.topVal_le_k_sub
      have h3 := S.trans hxd.le hdz
      by_cases hda : sd.d = sd.a
      · rw [hda] at h3 ⊢; omega
      · have had_lt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hda)
        have htop_h := sd.topVal_le_h_sub had_lt
        have h4 := S.trans hxa.le had_lt.le
        omega
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd]
      have h1 := S.trans hxd.le hdz
      omega
  · -- emb x, ins j, ins l
    have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins x j))
    have hjl : j ≤ l := sd.ins_le_ins_iff.mp hrs
    rw [sd.stepRel_ins_ins]
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa, sd.stepRel_emb_ins_lt hxa]
      exact S.trans (le_trans hxa.le (sd.hY_lo j)) (sd.Y_mono_le hjl)
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd, sd.stepRel_emb_ins_ge hax hxd]
      have h1 := S.trans (sd.hY_lo j) (sd.Y_mono_le hjl)
      omega
  · -- ins i, emb y, emb z
    have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins y i).symm)
    have hyz : y ≤ z := sd.emb_le_emb_iff.mp hrs
    have hdz : sd.d ≤ z := le_trans hdy hyz
    rw [sd.stepRel_ins_emb hdy, sd.stepRel_emb_emb, sd.stepRel_ins_emb hdz]
    have h1 := S.trans hdy hyz
    omega
  · -- ins i, emb y, ins l (impossible)
    have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins y i).symm)
    have hyd : y < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins y l))
    exact absurd (lt_of_le_of_lt hdy hyd) (lt_irrefl _)
  · -- ins i, ins j, emb z
    have hij : i ≤ j := sd.ins_le_ins_iff.mp hpr
    have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins z j).symm)
    rw [sd.stepRel_ins_ins, sd.stepRel_ins_emb hdz, sd.stepRel_ins_emb hdz]
    have h1 := S.trans (sd.Y_mono_le hij) (sd.hY_hi j).le
    omega
  · -- ins i, ins j, ins l
    rw [sd.stepRel_ins_ins, sd.stepRel_ins_ins, sd.stepRel_ins_ins]
    exact S.trans (sd.Y_mono_le (sd.ins_le_ins_iff.mp hpr)) (sd.Y_mono_le (sd.ins_le_ins_iff.mp hrs))

/-- **Theorem 1b (Exactness: Respect for all `N`, all `n`, all `q`).** -/
theorem stepRel_respect {p r s : Fin (S.size + sd.q)} (hpr : p ≤ r) (hrs : r ≤ s) :
    min (sd.stepRel p s) (sd.stepRel r s + 1) ≤ sd.stepRel p r := by
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩ <;>
  rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
  · -- emb, emb, emb
    rw [sd.stepRel_emb_emb, sd.stepRel_emb_emb, sd.stepRel_emb_emb]
    exact S.respect (sd.emb_le_emb_iff.mp hpr) (sd.emb_le_emb_iff.mp hrs)
  · -- emb x, emb y, ins l
    have hxy : x ≤ y := sd.emb_le_emb_iff.mp hpr
    have hyd : y < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins y l))
    have hxd : x < sd.d := lt_of_le_of_lt hxy hyd
    rw [sd.stepRel_emb_emb]
    by_cases hya : y < sd.a
    · have hxa : x < sd.a := lt_of_le_of_lt hxy hya
      rw [sd.stepRel_emb_ins_lt hxa, sd.stepRel_emb_ins_lt hya]
      exact S.respect hxy (le_trans hya.le (sd.hY_lo l))
    · have hay : sd.a ≤ y := le_of_not_gt hya
      rw [sd.stepRel_emb_ins_ge hay hyd]
      by_cases hxa : x < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa]
        have had_lt : sd.a < sd.d := lt_of_le_of_lt hay hyd
        have h1 := S.respect hxa.le (sd.hY_lo l)
        have h2 := S.trans hxa.le had_lt.le
        have h3 := S.respect hxy hyd.le
        have hh := sd.hh had_lt
        omega
      · have hax : sd.a ≤ x := le_of_not_gt hxa
        rw [sd.stepRel_emb_ins_ge hax hxd]
        have h1 := S.respect hxy hyd.le
        omega
  · -- emb x, ins j, emb z
    have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins x j))
    have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins z j).symm)
    rw [sd.stepRel_emb_emb, sd.stepRel_ins_emb hdz]
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa]
      have h1 := S.respect hxd.le hdz
      have h2 := S.respect (le_trans hxa.le (sd.hY_lo j)) (sd.hY_hi j).le
      have htop_k := sd.topVal_le_k_sub
      have hk := sd.hk
      by_cases hda : sd.d = sd.a
      · rw [hda] at h1 ⊢
        have h3 := S.trans hxa.le sd.hac.le
        omega
      · have had_lt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hda)
        have htop_h := sd.topVal_le_h_sub had_lt
        have hh := sd.hh had_lt
        have h3 := S.respect hxa.le had_lt.le
        have h4 := S.trans hxa.le sd.hac.le
        omega
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd]
      have had_lt : sd.a < sd.d := lt_of_le_of_lt hax hxd
      have htop_k := sd.topVal_le_k_sub
      have htop_h := sd.topVal_le_h_sub had_lt
      have hk := sd.hk
      have hh := sd.hh had_lt
      have h1 := S.respect hxd.le hdz
      have h2 := S.respect (sd.hY_lo j) (sd.hY_hi j).le
      omega
  · -- emb x, ins j, ins l
    have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins x j))
    have hjl : j ≤ l := sd.ins_le_ins_iff.mp hrs
    rw [sd.stepRel_ins_ins]
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa, sd.stepRel_emb_ins_lt hxa]
      exact S.respect (le_trans hxa.le (sd.hY_lo j)) (sd.Y_mono_le hjl)
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd, sd.stepRel_emb_ins_ge hax hxd]
      have h1 := S.respect (sd.hY_lo j) (sd.Y_mono_le hjl)
      omega
  · -- ins i, emb y, emb z
    have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins y i).symm)
    have hyz : y ≤ z := sd.emb_le_emb_iff.mp hrs
    have hdz : sd.d ≤ z := le_trans hdy hyz
    rw [sd.stepRel_ins_emb hdz, sd.stepRel_emb_emb, sd.stepRel_ins_emb hdy]
    have h1 := S.respect hdy hyz
    omega
  · -- ins i, emb y, ins l (impossible)
    have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins y i).symm)
    have hyd : y < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins y l))
    exact absurd (lt_of_le_of_lt hdy hyd) (lt_irrefl _)
  · -- ins i, ins j, emb z
    have hij : i ≤ j := sd.ins_le_ins_iff.mp hpr
    have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins z j).symm)
    rw [sd.stepRel_ins_emb hdz, sd.stepRel_ins_emb hdz, sd.stepRel_ins_ins]
    have h1 := S.respect (sd.Y_mono_le hij) (sd.hY_hi j).le
    have htop_k := sd.topVal_le_k_sub
    omega
  · -- ins i, ins j, ins l
    rw [sd.stepRel_ins_ins, sd.stepRel_ins_ins, sd.stepRel_ins_ins]
    exact S.respect (sd.Y_mono_le (sd.ins_le_ins_iff.mp hpr)) (sd.Y_mono_le (sd.ins_le_ins_iff.mp hrs))

/-- The resulting valid pattern of order `N` after applying `sd` to `S`. -/
def apply (sd : StepData S) : Pat N where
  size := S.size + sd.q
  pos := by have := S.pos; omega
  rel := sd.stepRel
  le_N := sd.stepRel_le_N
  refl := sd.stepRel_refl
  trans := sd.stepRel_trans
  respect := sd.stepRel_respect

lemma apply_top : (sd.apply).top = sd.emb S.top := by
  exact sd.emb_top.symm

end StepData

/-- Reachability by finitely many `R`/`T⁺` steps (`M(P)` stages). -/
inductive Stage : Pat N → Pat N → Prop
  | refl (S : Pat N) : Stage S S
  | step {S₀ S : Pat N} (h : Stage S₀ S) (sd : StepData S) : Stage S₀ sd.apply

/-- A covering of `Q` in `S` (strictly increasing map preserving all relations `≤_m`). -/
def Covered (Q S : Pat N) : Prop :=
  ∃ f : Fin Q.size → Fin S.size,
    (∀ {i j}, i < j → f i < f j) ∧
    (∀ {i j}, i < j → Q.rel i j ≤ S.rel (f i) (f j))

/-- A covering of `Q` strictly below the top of `S` (`Q ⊕ •` covered in `S`). -/
def CoveredBelowTop (Q S : Pat N) : Prop :=
  ∃ f : Fin Q.size → Fin S.size,
    (∀ i, f i < S.top) ∧
    (∀ {i j}, i < j → f i < f j) ∧
    (∀ {i j}, i < j → Q.rel i j ≤ S.rel (f i) (f j))

end Pat


/-! ### 2. The four open 5-point pairs `(P₁, A₁), …, (P₄, A₄)` of `NOTE.md` sections 7–8 -/

abbrev mkPat3 (n : ℕ) (hpos : 0 < n) (r : Fin n → Fin n → ℕ)
    (hle : ∀ i j, r i j ≤ 3)
    (hrefl : ∀ i, r i i = 3)
    (htrans : ∀ i j k, i ≤ j → j ≤ k → min (r i j) (r j k) ≤ r i k)
    (hresp : ∀ i j k, i ≤ j → j ≤ k → min (r i k) (r j k + 1) ≤ r i j) : Pat 3 where
  size := n
  pos := hpos
  rel := r
  le_N := hle
  refl := hrefl
  trans := fun h1 h2 => htrans _ _ _ h1 h2
  respect := fun h1 h2 => hresp _ _ _ h1 h2

/-- `P₁ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,3,0)` (`NOTE.md` §7–8). -/
def relP1 (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 2
  | 1, 1 => 3 | 1, 2 => 3 | 1, 3 => 1 | 1, 4 => 2
  | 2, 2 => 3 | 2, 3 => 1 | 2, 4 => 2
  | 3, 3 => 3 | 3, 4 => 0
  | 4, 4 => 3
  | _, _ => 0

abbrev P1 : Pat 3 := mkPat3 5 (by decide) relP1 (by decide) (by decide) (by decide) (by decide)

/-- `A₁ = (0,0,0)(1,1,1)(2,2,0)` (`NOTE.md` §7–8). -/
def relA1 (i j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 3 | 0, 2 => 2
  | 1, 1 => 3 | 1, 2 => 2
  | 2, 2 => 3
  | _, _ => 0

abbrev A1 : Pat 3 := mkPat3 3 (by decide) relA1 (by decide) (by decide) (by decide) (by decide)

/-- `P₂ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,2,0)` (`NOTE.md` §7–8). -/
def relP2 (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 2
  | 1, 1 => 3 | 1, 2 => 3 | 1, 3 => 1 | 1, 4 => 2
  | 2, 2 => 3 | 2, 3 => 1 | 2, 4 => 1
  | 3, 3 => 3 | 3, 4 => 0
  | 4, 4 => 3
  | _, _ => 0

abbrev P2 : Pat 3 := mkPat3 5 (by decide) relP2 (by decide) (by decide) (by decide) (by decide)

/-- `A₂ = (0,0,0)(1,1,1)(2,1,0)` (`NOTE.md` §7–8). -/
def relA2 (i j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 3 | 0, 2 => 2
  | 1, 1 => 3 | 1, 2 => 1
  | 2, 2 => 3
  | _, _ => 0

abbrev A2 : Pat 3 := mkPat3 3 (by decide) relA2 (by decide) (by decide) (by decide) (by decide)

/-- `P₃ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,2,1)` (`NOTE.md` §7–8). -/
def relP3 (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 3 | 0, 4 => 2
  | 1, 1 => 3 | 1, 2 => 3 | 1, 3 => 1 | 1, 4 => 3
  | 2, 2 => 3 | 2, 3 => 1 | 2, 4 => 1
  | 3, 3 => 3 | 3, 4 => 0
  | 4, 4 => 3
  | _, _ => 0

abbrev P3 : Pat 3 := mkPat3 5 (by decide) relP3 (by decide) (by decide) (by decide) (by decide)

/-- `A₃ = (0,0,0)(1,1,1)(2,1,1)` (`NOTE.md` §7–8). -/
def relA3 (i j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 3 | 0, 2 => 3
  | 1, 1 => 3 | 1, 2 => 1
  | 2, 2 => 3
  | _, _ => 0

abbrev A3 : Pat 3 := mkPat3 3 (by decide) relA3 (by decide) (by decide) (by decide) (by decide)

/-- `P₄ = (0,0,0)(1,1,0)(2,1,1)(2,2,1)(3,0,0)` (`NOTE.md` §7–8). -/
def relP4 (i j : Fin 5) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 2 | 0, 4 => 1
  | 1, 1 => 3 | 1, 2 => 1 | 1, 3 => 3 | 1, 4 => 1
  | 2, 2 => 3 | 2, 3 => 0 | 2, 4 => 0
  | 3, 3 => 3 | 3, 4 => 1
  | 4, 4 => 3
  | _, _ => 0

abbrev P4 : Pat 3 := mkPat3 5 (by decide) relP4 (by decide) (by decide) (by decide) (by decide)

/-- `A₄ = (0,0,0)(1,1,1)(2,0,0)` (`NOTE.md` §7–8). -/
def relA4 (i j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 3 | 0, 1 => 3 | 0, 2 => 1
  | 1, 1 => 3 | 1, 2 => 1
  | 2, 2 => 3
  | _, _ => 0

abbrev A4 : Pat 3 := mkPat3 3 (by decide) relA4 (by decide) (by decide) (by decide) (by decide)

theorem P1_covers_A1 : Pat.Covered A1 P1 :=
  ⟨fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 4, by decide, by decide⟩

theorem P2_covers_A2 : Pat.Covered A2 P2 :=
  ⟨fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 4, by decide, by decide⟩

theorem P3_covers_A3 : Pat.Covered A3 P3 :=
  ⟨fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 4, by decide, by decide⟩

theorem P4_covers_A4 : Pat.Covered A4 P4 :=
  ⟨fun i => match i.val with | 0 => 1 | 1 => 3 | _ => 4, by decide, by decide⟩


/-! ### 3. Order-3 step lemmas and `P_e ⊬ A_e ⊕ •` (`e = 1, 2, 3, 4`) -/

namespace Pat.StepData

variable {S : Pat 3} (sd : Pat.StepData S)

lemma ins_lt_ins_iff {i j : Fin sd.q} : sd.ins i < sd.ins j ↔ i < j := by
  change sd.d.val + i.val < sd.d.val + j.val ↔ i.val < j.val; omega

lemma ins_lt_apply_top (i : Fin sd.q) : sd.ins i < sd.apply.top := by
  rw [sd.apply_top, sd.ins_lt_emb_iff]
  exact S.le_top sd.d

lemma emb_lt_apply_top_iff {x : Fin S.size} : sd.emb x < sd.apply.top ↔ x < S.top := by
  rw [sd.apply_top, sd.emb_lt_emb_iff]

lemma topVal_le_two : sd.topVal ≤ 2 := by
  have h1 := sd.topVal_le_k_sub
  have h2 := S.le_N sd.a sd.c
  omega

lemma topVal_le_one_of_lt (h : sd.a < sd.d) : sd.topVal ≤ 1 := by
  have h1 := sd.topVal_le_h_sub h
  have h2 := S.le_N sd.a sd.d
  omega

lemma stepRel_ins_emb_le_two (i : Fin sd.q) {w : Fin S.size} (hdw : sd.d ≤ w) :
    sd.stepRel (sd.ins i) (sd.emb w) ≤ 2 := by
  rw [sd.stepRel_ins_emb hdw]
  have := sd.topVal_le_two
  omega

lemma stepRel_emb_ins_ge_le_two {z : Fin S.size} (i : Fin sd.q) (hza : sd.a ≤ z) (hzd : z < sd.d) :
    sd.stepRel (sd.emb z) (sd.ins i) ≤ 2 := by
  rw [sd.stepRel_emb_ins_ge hza hzd]
  have := S.le_N sd.a sd.d
  omega

lemma rel_a_Y_ge_one (i : Fin sd.q) : 1 ≤ S.rel sd.a (sd.Y i) := by
  have h := S.respect (sd.hY_lo i) (sd.hY_hi i).le
  have hk := sd.hk
  omega

/-- Every `stepRel p r = 3` with `p < r` falls into one of three old-relation cases. -/
lemma eq_three_cases {p r : Fin (S.size + sd.q)} (hpr : p < r) (h3 : sd.stepRel p r = 3) :
    (∃ x y, p = sd.emb x ∧ r = sd.emb y ∧ x < y ∧ S.rel x y = 3) ∨
    (∃ x j, p = sd.emb x ∧ r = sd.ins j ∧ x < sd.a ∧ S.rel x (sd.Y j) = 3) ∨
    (∃ i j, p = sd.ins i ∧ r = sd.ins j ∧ i < j ∧ S.rel (sd.Y i) (sd.Y j) = 3) := by
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · left
    refine ⟨x, y, rfl, rfl, sd.emb_lt_emb_iff.mp hpr, ?_⟩
    rwa [sd.stepRel_emb_emb] at h3
  · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp hpr
    by_cases hxa : x < sd.a
    · right; left
      refine ⟨x, j, rfl, rfl, hxa, ?_⟩
      rwa [sd.stepRel_emb_ins_lt hxa] at h3
    · have := sd.stepRel_emb_ins_ge_le_two j (le_of_not_gt hxa) hxd
      omega
  · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp hpr
    have := sd.stepRel_ins_emb_le_two i hdy
    omega
  · right; right
    refine ⟨i, j, rfl, rfl, sd.ins_lt_ins_iff.mp hpr, ?_⟩
    rwa [sd.stepRel_ins_ins] at h3

end Pat.StepData

/-! #### Invariant `No3Then2` (holds on `P₂, P₃, A₂, A₃, A₄`, preserved by every step) -/

abbrev No3Then2 (S : Pat 3) : Prop :=
  ∀ u v w : Fin S.size, u < v → v < w → ¬ (S.rel u v = 3 ∧ 2 ≤ S.rel v w)

lemma No3Then2_step {S : Pat 3} (h : No3Then2 S) (sd : Pat.StepData S) :
    No3Then2 sd.apply := by
  intro p r s hpr hrs ⟨h3, h2⟩
  dsimp only [Pat.StepData.apply] at h3 h2
  rcases sd.eq_three_cases hpr h3 with
    ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
    ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
    ⟨i, j, rfl, rfl, hij, hSij⟩
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · rw [sd.stepRel_emb_emb] at h2
      exact h x y z hxy (sd.emb_lt_emb_iff.mp hrs) ⟨hSxy, h2⟩
    · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hrs
      by_cases hya : y < sd.a
      · rw [sd.stepRel_emb_ins_lt hya] at h2
        exact h x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l)) ⟨hSxy, h2⟩
      · rw [sd.stepRel_emb_ins_ge (le_of_not_gt hya) hyd] at h2
        exact h x y sd.d hxy hyd ⟨hSxy, by omega⟩
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
      rw [sd.stepRel_ins_emb hdz] at h2
      exact h x (sd.Y j) sd.c (lt_of_lt_of_le hxa (sd.hY_lo j)) (sd.hY_hi j) ⟨hSxj, by omega⟩
    · rw [sd.stepRel_ins_ins] at h2
      exact h x (sd.Y j) (sd.Y l) (lt_of_lt_of_le hxa (sd.hY_lo j))
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) ⟨hSxj, h2⟩
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
      rw [sd.stepRel_ins_emb hdz] at h2
      exact h (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) ⟨hSij, by omega⟩
    · rw [sd.stepRel_ins_ins] at h2
      exact h (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij)
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) ⟨hSij, h2⟩

/-! #### `InvP1` and `P₁ ⊬ A₁ ⊕ •` -/

structure InvP1 (S : Pat 3) : Prop where
  hTop : ∀ x : Fin S.size, x < S.top → S.rel x S.top < 3
  hTrip : ∀ u v w : Fin S.size, u < v → v < w → w < S.top → ¬ (S.rel u v = 3 ∧ 2 ≤ S.rel v w)

lemma InvP1_step {S : Pat 3} (h : InvP1 S) (sd : Pat.StepData S) : InvP1 sd.apply := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [sd.apply_top] at hp ⊢
    dsimp only [Pat.StepData.apply]
    rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · rw [sd.stepRel_emb_emb]
      exact h.hTop x (sd.emb_lt_emb_iff.mp hp)
    · have := sd.stepRel_ins_emb_le_two i (S.le_top sd.d)
      omega
  · intro p r s hpr hrs hsTop ⟨h3, h2⟩
    dsimp only [Pat.StepData.apply] at h3 h2
    rcases sd.eq_three_cases hpr h3 with
      ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
      ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
      ⟨i, j, rfl, rfl, hij, hSij⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · rw [sd.stepRel_emb_emb] at h2
        exact h.hTrip x y z hxy (sd.emb_lt_emb_iff.mp hrs) (sd.emb_lt_apply_top_iff.mp hsTop) ⟨hSxy, h2⟩
      · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hrs
        by_cases hya : y < sd.a
        · rw [sd.stepRel_emb_ins_lt hya] at h2
          exact h.hTrip x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l))
            (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨hSxy, h2⟩
        · rw [sd.stepRel_emb_ins_ge (le_of_not_gt hya) hyd] at h2
          rcases (S.le_top sd.d).eq_or_lt with hdTop | hdLt
          · have h1 := h.hTop sd.a (hdTop ▸ lt_of_le_of_lt (le_of_not_gt hya) hyd)
            rw [← hdTop] at h1
            omega
          · exact h.hTrip x y sd.d hxy hyd hdLt ⟨hSxy, by omega⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
        rw [sd.stepRel_ins_emb hdz] at h2
        have htop := sd.topVal_le_k_sub
        rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
        · have h1 := h.hTop sd.a (hcTop ▸ sd.hac)
          rw [← hcTop] at h1
          omega
        · exact h.hTrip x (sd.Y j) sd.c (lt_of_lt_of_le hxa (sd.hY_lo j)) (sd.hY_hi j) hcLt ⟨hSxj, by omega⟩
      · rw [sd.stepRel_ins_ins] at h2
        exact h.hTrip x (sd.Y j) (sd.Y l) (lt_of_lt_of_le hxa (sd.hY_lo j))
          (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨hSxj, h2⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
        rw [sd.stepRel_ins_emb hdz] at h2
        have htop := sd.topVal_le_k_sub
        rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
        · have h1 := h.hTop sd.a (hcTop ▸ sd.hac)
          rw [← hcTop] at h1
          omega
        · exact h.hTrip (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) hcLt ⟨hSij, by omega⟩
      · rw [sd.stepRel_ins_ins] at h2
        exact h.hTrip (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij)
          (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨hSij, h2⟩

lemma InvP1_P1 : InvP1 P1 := ⟨by decide, by decide⟩

lemma InvP1_stage {S₀ S : Pat 3} (h₀ : InvP1 S₀) (hs : Pat.Stage S₀ S) : InvP1 S := by
  induction hs with
  | refl => exact h₀
  | step _ sd ih => exact InvP1_step ih sd

theorem P1_not_strict_A1 {S : Pat 3} (hs : Pat.Stage P1 S) : ¬ Pat.CoveredBelowTop A1 S := by
  rintro ⟨f, htop, hmono, hrel⟩
  have hinv := InvP1_stage InvP1_P1 hs
  have h01 : S.rel (f 0) (f 1) = 3 := by
    have hle := S.le_N (f 0) (f 1)
    have hge : 3 ≤ S.rel (f 0) (f 1) := hrel (by decide : (0 : Fin 3) < 1)
    omega
  have h12 : 2 ≤ S.rel (f 1) (f 2) := hrel (by decide : (1 : Fin 3) < 2)
  exact hinv.hTrip (f 0) (f 1) (f 2) (hmono (by decide)) (hmono (by decide)) (htop 2) ⟨h01, h12⟩

/-! #### `InvP2` and `P₂ ⊬ A₂ ⊕ •` -/

structure InvP2 (S : Pat 3) : Prop where
  hTop : ∀ x : Fin S.size, x < S.top → S.rel x S.top < 3
  hNo32 : No3Then2 S
  hTrip : ∀ u v w : Fin S.size, u < v → v < w → w < S.top →
    ¬ (S.rel u v = 3 ∧ 2 ≤ S.rel u w ∧ 1 ≤ S.rel v w)

lemma InvP2_step {S : Pat 3} (h : InvP2 S) (sd : Pat.StepData S) : InvP2 sd.apply := by
  refine ⟨?_, No3Then2_step h.hNo32 sd, ?_⟩
  · intro p hp
    rw [sd.apply_top] at hp ⊢
    dsimp only [Pat.StepData.apply]
    rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · rw [sd.stepRel_emb_emb]
      exact h.hTop x (sd.emb_lt_emb_iff.mp hp)
    · have := sd.stepRel_ins_emb_le_two i (S.le_top sd.d)
      omega
  · intro p r s hpr hrs hsTop ⟨h3, hps, hrs1⟩
    dsimp only [Pat.StepData.apply] at h3 hps hrs1
    rcases sd.eq_three_cases hpr h3 with
      ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
      ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
      ⟨i, j, rfl, rfl, hij, hSij⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · rw [sd.stepRel_emb_emb] at hps hrs1
        exact h.hTrip x y z hxy (sd.emb_lt_emb_iff.mp hrs) (sd.emb_lt_apply_top_iff.mp hsTop)
          ⟨hSxy, hps, hrs1⟩
      · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hrs
        by_cases hya : y < sd.a
        · have hxa : x < sd.a := lt_trans hxy hya
          rw [sd.stepRel_emb_ins_lt hxa] at hps
          rw [sd.stepRel_emb_ins_lt hya] at hrs1
          exact h.hTrip x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l))
            (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨hSxy, hps, hrs1⟩
        · have hay : sd.a ≤ y := le_of_not_gt hya
          rw [sd.stepRel_emb_ins_ge hay hyd] at hrs1
          by_cases hxa : x < sd.a
          · have hresp_ay := S.respect hay hyd.le
            rcases hay.eq_or_lt with haeq | halt
            · rw [← haeq] at hSxy
              exact h.hNo32 x sd.a sd.d hxa (lt_of_le_of_lt hay hyd) ⟨hSxy, by omega⟩
            · have hresp_xa := S.respect hxa.le halt.le
              have hle_xa := S.le_N x sd.a
              exact h.hNo32 x sd.a y hxa halt ⟨by omega, by omega⟩
          · have hax : sd.a ≤ x := le_of_not_gt hxa
            have hxd : x < sd.d := lt_trans hxy hyd
            rw [sd.stepRel_emb_ins_ge hax hxd] at hps
            rcases (S.le_top sd.d).eq_or_lt with hdTop | hdLt
            · have h1 := h.hTop sd.a (hdTop ▸ lt_of_le_of_lt hax hxd)
              rw [← hdTop] at h1
              omega
            · exact h.hTrip x y sd.d hxy hyd hdLt ⟨hSxy, by omega, by omega⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
        rw [sd.stepRel_ins_emb hdz] at hrs1
        have htop := sd.topVal_le_k_sub
        have hresp_aY := S.respect (sd.hY_lo j) (sd.hY_hi j).le
        rcases (sd.hY_lo j).eq_or_lt with haeq | halt
        · rw [← haeq] at hSxj
          exact h.hNo32 x sd.a sd.c hxa sd.hac ⟨hSxj, by omega⟩
        · have hresp_xa := S.respect hxa.le halt.le
          have hle_xa := S.le_N x sd.a
          exact h.hNo32 x sd.a (sd.Y j) hxa halt ⟨by omega, by omega⟩
      · rw [sd.stepRel_emb_ins_lt hxa] at hps
        rw [sd.stepRel_ins_ins] at hrs1
        exact h.hTrip x (sd.Y j) (sd.Y l) (lt_of_lt_of_le hxa (sd.hY_lo j))
          (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c))
          ⟨hSxj, hps, hrs1⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
        rw [sd.stepRel_ins_emb hdz] at hps hrs1
        have htop := sd.topVal_le_k_sub
        rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
        · have h1 := h.hTop sd.a (hcTop ▸ sd.hac)
          rw [← hcTop] at h1
          omega
        · exact h.hTrip (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) hcLt
            ⟨hSij, by omega, by omega⟩
      · rw [sd.stepRel_ins_ins] at hps hrs1
        exact h.hTrip (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij)
          (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c))
          ⟨hSij, hps, hrs1⟩

lemma InvP2_P2 : InvP2 P2 := ⟨by decide, by decide, by decide⟩

lemma InvP2_stage {S₀ S : Pat 3} (h₀ : InvP2 S₀) (hs : Pat.Stage S₀ S) : InvP2 S := by
  induction hs with
  | refl => exact h₀
  | step _ sd ih => exact InvP2_step ih sd

theorem P2_not_strict_A2 {S : Pat 3} (hs : Pat.Stage P2 S) : ¬ Pat.CoveredBelowTop A2 S := by
  rintro ⟨f, htop, hmono, hrel⟩
  have hinv := InvP2_stage InvP2_P2 hs
  have h01 : S.rel (f 0) (f 1) = 3 := by
    have hle := S.le_N (f 0) (f 1)
    have hge : 3 ≤ S.rel (f 0) (f 1) := hrel (by decide : (0 : Fin 3) < 1)
    omega
  have h02 : 2 ≤ S.rel (f 0) (f 2) := hrel (by decide : (0 : Fin 3) < 2)
  have h12 : 1 ≤ S.rel (f 1) (f 2) := hrel (by decide : (1 : Fin 3) < 2)
  exact hinv.hTrip (f 0) (f 1) (f 2) (hmono (by decide)) (hmono (by decide)) (htop 2) ⟨h01, h02, h12⟩

/-! #### `InvP3` and `P₃ ⊬ A₃ ⊕ •` -/

structure InvP3 (S : Pat 3) : Prop where
  hNo32 : No3Then2 S
  hTrip : ∀ u v w : Fin S.size, u < v → v < w → w < S.top →
    ¬ (S.rel u v = 3 ∧ S.rel u w = 3 ∧ 1 ≤ S.rel v w)

lemma InvP3_step {S : Pat 3} (h : InvP3 S) (sd : Pat.StepData S) : InvP3 sd.apply := by
  refine ⟨No3Then2_step h.hNo32 sd, ?_⟩
  intro p r s hpr hrs hsTop ⟨h3, hps, hrs1⟩
  dsimp only [Pat.StepData.apply] at h3 hps hrs1
  rcases sd.eq_three_cases hpr h3 with
    ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
    ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
    ⟨i, j, rfl, rfl, hij, hSij⟩
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · rw [sd.stepRel_emb_emb] at hps hrs1
      exact h.hTrip x y z hxy (sd.emb_lt_emb_iff.mp hrs) (sd.emb_lt_apply_top_iff.mp hsTop)
        ⟨hSxy, hps, hrs1⟩
    · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hrs
      by_cases hya : y < sd.a
      · have hxa : x < sd.a := lt_trans hxy hya
        rw [sd.stepRel_emb_ins_lt hxa] at hps
        rw [sd.stepRel_emb_ins_lt hya] at hrs1
        exact h.hTrip x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l))
          (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨hSxy, hps, hrs1⟩
      · have hay : sd.a ≤ y := le_of_not_gt hya
        rw [sd.stepRel_emb_ins_ge hay hyd] at hrs1
        by_cases hxa : x < sd.a
        · have hresp_ay := S.respect hay hyd.le
          rcases hay.eq_or_lt with haeq | halt
          · rw [← haeq] at hSxy
            exact h.hNo32 x sd.a sd.d hxa (lt_of_le_of_lt hay hyd) ⟨hSxy, by omega⟩
          · have hresp_xa := S.respect hxa.le halt.le
            have hle_xa := S.le_N x sd.a
            exact h.hNo32 x sd.a y hxa halt ⟨by omega, by omega⟩
        · have := sd.stepRel_emb_ins_ge_le_two l (le_of_not_gt hxa) (lt_trans hxy hyd)
          omega
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
      rw [sd.stepRel_ins_emb hdz] at hrs1
      have htop := sd.topVal_le_k_sub
      have hresp_aY := S.respect (sd.hY_lo j) (sd.hY_hi j).le
      rcases (sd.hY_lo j).eq_or_lt with haeq | halt
      · rw [← haeq] at hSxj
        exact h.hNo32 x sd.a sd.c hxa sd.hac ⟨hSxj, by omega⟩
      · have hresp_xa := S.respect hxa.le halt.le
        have hle_xa := S.le_N x sd.a
        exact h.hNo32 x sd.a (sd.Y j) hxa halt ⟨by omega, by omega⟩
    · rw [sd.stepRel_emb_ins_lt hxa] at hps
      rw [sd.stepRel_ins_ins] at hrs1
      exact h.hTrip x (sd.Y j) (sd.Y l) (lt_of_lt_of_le hxa (sd.hY_lo j))
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c))
        ⟨hSxj, hps, hrs1⟩
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
      have := sd.stepRel_ins_emb_le_two i hdz
      omega
    · rw [sd.stepRel_ins_ins] at hps hrs1
      exact h.hTrip (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij)
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c))
        ⟨hSij, hps, hrs1⟩

lemma InvP3_P3 : InvP3 P3 := ⟨by decide, by decide⟩

lemma InvP3_stage {S₀ S : Pat 3} (h₀ : InvP3 S₀) (hs : Pat.Stage S₀ S) : InvP3 S := by
  induction hs with
  | refl => exact h₀
  | step _ sd ih => exact InvP3_step ih sd

theorem P3_not_strict_A3 {S : Pat 3} (hs : Pat.Stage P3 S) : ¬ Pat.CoveredBelowTop A3 S := by
  rintro ⟨f, htop, hmono, hrel⟩
  have hinv := InvP3_stage InvP3_P3 hs
  have h01 : S.rel (f 0) (f 1) = 3 := by
    have hle := S.le_N (f 0) (f 1)
    have hge : 3 ≤ S.rel (f 0) (f 1) := hrel (by decide : (0 : Fin 3) < 1)
    omega
  have h02 : S.rel (f 0) (f 2) = 3 := by
    have hle := S.le_N (f 0) (f 2)
    have hge : 3 ≤ S.rel (f 0) (f 2) := hrel (by decide : (0 : Fin 3) < 2)
    omega
  have h12 : 1 ≤ S.rel (f 1) (f 2) := hrel (by decide : (1 : Fin 3) < 2)
  exact hinv.hTrip (f 0) (f 1) (f 2) (hmono (by decide)) (hmono (by decide)) (htop 2) ⟨h01, h02, h12⟩

/-! #### `InvP4` and `P₄ ⊬ A₄ ⊕ •` -/

structure InvP4 (S : Pat 3) : Prop where
  hTop : ∀ x : Fin S.size, x < S.top → S.rel x S.top ≤ 1
  hTrip : ∀ u v w : Fin S.size, u < v → v < w → w < S.top → ¬ (S.rel u v = 3 ∧ 1 ≤ S.rel v w)

lemma InvP4_step {S : Pat 3} (h : InvP4 S) (sd : Pat.StepData S) : InvP4 sd.apply := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [sd.apply_top] at hp ⊢
    dsimp only [Pat.StepData.apply]
    rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · rw [sd.stepRel_emb_emb]
      exact h.hTop x (sd.emb_lt_emb_iff.mp hp)
    · rw [sd.stepRel_ins_emb (S.le_top sd.d)]
      rcases (S.le_top sd.d).eq_or_lt with hdTop | hdLt
      · have had_lt : sd.a < sd.d := hdTop ▸ lt_of_lt_of_le sd.hac (S.le_top sd.c)
        have htop1 := sd.topVal_le_one_of_lt had_lt
        omega
      · have h1 := h.hTop sd.d hdLt
        omega
  · intro p r s hpr hrs hsTop ⟨h3, h1⟩
    dsimp only [Pat.StepData.apply] at h3 h1
    rcases sd.eq_three_cases hpr h3 with
      ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
      ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
      ⟨i, j, rfl, rfl, hij, hSij⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · rw [sd.stepRel_emb_emb] at h1
        exact h.hTrip x y z hxy (sd.emb_lt_emb_iff.mp hrs) (sd.emb_lt_apply_top_iff.mp hsTop) ⟨hSxy, h1⟩
      · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hrs
        by_cases hya : y < sd.a
        · rw [sd.stepRel_emb_ins_lt hya] at h1
          exact h.hTrip x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l))
            (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨hSxy, h1⟩
        · rw [sd.stepRel_emb_ins_ge (le_of_not_gt hya) hyd] at h1
          rcases (S.le_top sd.d).eq_or_lt with hdTop | hdLt
          · have ht := h.hTop sd.a (hdTop ▸ lt_of_le_of_lt (le_of_not_gt hya) hyd)
            rw [← hdTop] at ht
            omega
          · exact h.hTrip x y sd.d hxy hyd hdLt ⟨hSxy, by omega⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
        rw [sd.stepRel_ins_emb hdz] at h1
        have htop := sd.topVal_le_k_sub
        rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
        · have ht := h.hTop sd.a (hcTop ▸ sd.hac)
          rw [← hcTop] at ht
          omega
        · exact h.hTrip x (sd.Y j) sd.c (lt_of_lt_of_le hxa (sd.hY_lo j)) (sd.hY_hi j) hcLt ⟨hSxj, by omega⟩
      · rw [sd.stepRel_ins_ins] at h1
        exact h.hTrip x (sd.Y j) (sd.Y l) (lt_of_lt_of_le hxa (sd.hY_lo j))
          (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨hSxj, h1⟩
    · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
        rw [sd.stepRel_ins_emb hdz] at h1
        have htop := sd.topVal_le_k_sub
        rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
        · have ht := h.hTop sd.a (hcTop ▸ sd.hac)
          rw [← hcTop] at ht
          omega
        · exact h.hTrip (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) hcLt ⟨hSij, by omega⟩
      · rw [sd.stepRel_ins_ins] at h1
        exact h.hTrip (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij)
          (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨hSij, h1⟩

lemma InvP4_P4 : InvP4 P4 := ⟨by decide, by decide⟩

lemma InvP4_stage {S₀ S : Pat 3} (h₀ : InvP4 S₀) (hs : Pat.Stage S₀ S) : InvP4 S := by
  induction hs with
  | refl => exact h₀
  | step _ sd ih => exact InvP4_step ih sd

theorem P4_not_strict_A4 {S : Pat 3} (hs : Pat.Stage P4 S) : ¬ Pat.CoveredBelowTop A4 S := by
  rintro ⟨f, htop, hmono, hrel⟩
  have hinv := InvP4_stage InvP4_P4 hs
  have h01 : S.rel (f 0) (f 1) = 3 := by
    have hle := S.le_N (f 0) (f 1)
    have hge : 3 ≤ S.rel (f 0) (f 1) := hrel (by decide : (0 : Fin 3) < 1)
    omega
  have h12 : 1 ≤ S.rel (f 1) (f 2) := hrel (by decide : (1 : Fin 3) < 2)
  exact hinv.hTrip (f 0) (f 1) (f 2) (hmono (by decide)) (hmono (by decide)) (htop 2) ⟨h01, h12⟩


/-! ### 4. Unified `A`-stage invariants and `A_e ⊬ P_e` (`e = 1, 2, 3, 4`) -/

abbrev NoChain3 (S : Pat 3) : Prop :=
  ∀ u v w : Fin S.size, u < v → v < w → ¬ (S.rel u v = 3 ∧ S.rel v w = 3)

abbrev Prop2 (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ x : Fin S.size, a₀ < x → 1 ≤ S.rel a₀ x

abbrev PropG (S : Pat 3) : Prop :=
  ∀ a q c : Fin S.size, a < q → q < c → ¬ (S.rel a c = 3 ∧ 2 ≤ S.rel q c)

abbrev PropJ (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ q : Fin S.size, (q = a₀ ∨ (q < a₀ ∧ 2 ≤ S.rel q a₀)) →
    ∀ z y : Fin S.size, z < q → q ≤ y → S.rel z y < 3

structure BaseA (S : Pat 3) (a₀ : Fin S.size) : Prop where
  hChain : NoChain3 S
  hP2 : Prop2 S a₀
  hG : PropG S
  hJ : PropJ S a₀

lemma NoChain3_step {S : Pat 3} (h : NoChain3 S) (sd : Pat.StepData S) :
    NoChain3 sd.apply := by
  intro p r s hpr hrs ⟨h1, h2⟩
  dsimp only [Pat.StepData.apply] at h1 h2
  rcases sd.eq_three_cases hpr h1 with
    ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
    ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
    ⟨i, j, rfl, rfl, hij, hSij⟩
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · rw [sd.stepRel_emb_emb] at h2
      exact h x y z hxy (sd.emb_lt_emb_iff.mp hrs) ⟨hSxy, h2⟩
    · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hrs
      by_cases hya : y < sd.a
      · rw [sd.stepRel_emb_ins_lt hya] at h2
        exact h x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l)) ⟨hSxy, h2⟩
      · have := sd.stepRel_emb_ins_ge_le_two l (le_of_not_gt hya) hyd
        omega
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have := sd.stepRel_ins_emb_le_two j (sd.ins_lt_emb_iff.mp hrs)
      omega
    · rw [sd.stepRel_ins_ins] at h2
      exact h x (sd.Y j) (sd.Y l) (lt_of_lt_of_le hxa (sd.hY_lo j))
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) ⟨hSxj, h2⟩
  · rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have := sd.stepRel_ins_emb_le_two j (sd.ins_lt_emb_iff.mp hrs)
      omega
    · rw [sd.stepRel_ins_ins] at h2
      exact h (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij)
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) ⟨hSij, h2⟩

lemma Prop2_step {S : Pat 3} {a₀ : Fin S.size} (h : Prop2 S a₀) (sd : Pat.StepData S) :
    Prop2 sd.apply (sd.emb a₀) := by
  intro p hp
  dsimp only [Pat.StepData.apply]
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [sd.stepRel_emb_emb]
    exact h x (sd.emb_lt_emb_iff.mp hp)
  · have ha₀d : a₀ < sd.d := sd.emb_lt_ins_iff.mp hp
    by_cases ha₀a : a₀ < sd.a
    · rw [sd.stepRel_emb_ins_lt ha₀a]
      exact h (sd.Y i) (lt_of_lt_of_le ha₀a (sd.hY_lo i))
    · have haa₀ : sd.a ≤ a₀ := le_of_not_gt ha₀a
      rw [sd.stepRel_emb_ins_ge haa₀ ha₀d]
      have h1 := sd.hh (lt_of_le_of_lt haa₀ ha₀d)
      have h2 := sd.rel_a_Y_ge_one i
      have h3 := h sd.d ha₀d
      omega

lemma PropG_step {S : Pat 3} (hC : NoChain3 S) (hG : PropG S) (sd : Pat.StepData S) :
    PropG sd.apply := by
  intro p r s hpr hrs ⟨h3, h2⟩
  dsimp only [Pat.StepData.apply] at h3 h2
  rcases sd.eq_three_cases (lt_trans hpr hrs) h3 with
    ⟨x, z, rfl, rfl, hxz, hSxz⟩ |
    ⟨x, l, rfl, rfl, hxa, hSxl⟩ |
    ⟨i, l, rfl, rfl, hil, hSil⟩
  · rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · rw [sd.stepRel_emb_emb] at h2
      exact hG x y z (sd.emb_lt_emb_iff.mp hpr) (sd.emb_lt_emb_iff.mp hrs) ⟨hSxz, h2⟩
    · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp hpr
      have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hrs
      rw [sd.stepRel_ins_emb hdz] at h2
      have hda : sd.d = sd.a := by
        by_contra hne
        have had_lt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hne)
        have := sd.topVal_le_one_of_lt had_lt
        omega
      have hac3 : S.rel sd.a sd.c = 3 := by
        have htop := sd.topVal_le_k_sub
        have hle := S.le_N sd.a sd.c
        omega
      rcases hdz.eq_or_lt with rfl | hlt
      · rw [hda] at hxd hSxz
        exact hC x sd.a sd.c hxd sd.hac ⟨hSxz, hac3⟩
      · exact hG x sd.d z hxd hlt ⟨hSxz, by omega⟩
  · rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · have hxy : x < y := sd.emb_lt_emb_iff.mp hpr
      have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hrs
      by_cases hya : y < sd.a
      · rw [sd.stepRel_emb_ins_lt hya] at h2
        exact hG x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l)) ⟨hSxl, h2⟩
      · have hay : sd.a ≤ y := le_of_not_gt hya
        rw [sd.stepRel_emb_ins_ge hay hyd] at h2
        have had3 : S.rel sd.a sd.d = 3 := by
          have hle := S.le_N sd.a sd.d; omega
        rcases (sd.hY_lo l).eq_or_lt with haeq | halt
        · rw [← haeq] at hSxl
          exact hC x sd.a sd.d hxa (lt_of_le_of_lt hay hyd) ⟨hSxl, had3⟩
        · exact hG x sd.a (sd.Y l) hxa halt ⟨hSxl, by omega⟩
    · rw [sd.stepRel_ins_ins] at h2
      exact hG x (sd.Y j) (sd.Y l) (lt_of_lt_of_le hxa (sd.hY_lo j))
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) ⟨hSxl, h2⟩
  · rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · have h1 := sd.ins_lt_emb_iff.mp hpr
      have h2' := sd.emb_lt_ins_iff.mp hrs
      exact absurd (lt_of_le_of_lt h1 h2') (lt_irrefl _)
    · rw [sd.stepRel_ins_ins] at h2
      exact hG (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono (sd.ins_lt_ins_iff.mp hpr))
        (sd.hY_mono (sd.ins_lt_ins_iff.mp hrs)) ⟨hSil, h2⟩

lemma PropJ_step {S : Pat 3} {a₀ : Fin S.size} (h : BaseA S a₀) (sd : Pat.StepData S) :
    PropJ sd.apply (sd.emb a₀) := by
  intro q' hq' p s hpq hqs
  dsimp only [Pat.StepData.apply] at hq' ⊢
  by_contra hge
  have h3 : sd.stepRel p s = 3 := by
    have hle := sd.stepRel_le_N p s; omega
  have hps : p < s := lt_of_lt_of_le hpq hqs
  rcases sd.classify_spec q' with ⟨q, rfl⟩ | ⟨j, rfl⟩
  · have hq : q = a₀ ∨ (q < a₀ ∧ 2 ≤ S.rel q a₀) := by
      rcases hq' with heq | ⟨hlt, h2⟩
      · left; exact (sd.emb_le_emb_iff.mp heq.le).antisymm (sd.emb_le_emb_iff.mp heq.ge)
      · right; rw [sd.stepRel_emb_emb] at h2; exact ⟨sd.emb_lt_emb_iff.mp hlt, h2⟩
    rcases sd.eq_three_cases hps h3 with
      ⟨z, y, rfl, rfl, hzy, hSzy⟩ |
      ⟨z, l, rfl, rfl, hza, hSzl⟩ |
      ⟨i, l, rfl, rfl, hil, hSil⟩
    · have := h.hJ q hq z y (sd.emb_lt_emb_iff.mp hpq) (sd.emb_le_emb_iff.mp hqs)
      omega
    · have hzq : z < q := sd.emb_lt_emb_iff.mp hpq
      have hqd : q < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hqs (sd.emb_ne_ins q l))
      by_cases hqY : q ≤ sd.Y l
      · have := h.hJ q hq z (sd.Y l) hzq hqY
        omega
      · have hYq : sd.Y l < q := lt_of_not_ge hqY
        have haq : sd.a < q := lt_of_le_of_lt (sd.hY_lo l) hYq
        have had_lt : sd.a < sd.d := lt_trans haq hqd
        have hhad : 2 ≤ S.rel sd.a sd.d := sd.hh had_lt
        have ha_ok : sd.a < a₀ ∧ 2 ≤ S.rel sd.a a₀ := by
          rcases hq with rfl | ⟨hqa₀, hqa₀2⟩
          · have h1 := h.hP2 sd.d hqd
            have h2 := S.respect haq.le hqd.le
            exact ⟨haq, by omega⟩
          · have haa₀ : sd.a < a₀ := lt_trans haq hqa₀
            by_cases hda₀ : sd.d < a₀
            · have h1 := S.respect hqd.le hda₀.le
              have h2 := S.respect haq.le hqd.le
              have h3 := S.trans haq.le hqa₀.le
              exact ⟨haa₀, by omega⟩
            · rcases (le_of_not_gt hda₀).eq_or_lt with ha₀d | ha₀d
              · rw [← ha₀d] at hhad; exact ⟨haa₀, hhad⟩
              · have h1 := h.hP2 sd.d ha₀d
                have h2 := S.respect haa₀.le ha₀d.le
                exact ⟨haa₀, by omega⟩
        have := h.hJ sd.a (Or.inr ha_ok) z (sd.Y l) hza (sd.hY_lo l)
        omega
    · have h1 := sd.ins_lt_emb_iff.mp hpq
      have h2 := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hqs (sd.emb_ne_ins q l))
      exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  · rcases hq' with heq | ⟨hlt, h2⟩
    · exact absurd heq (sd.emb_ne_ins a₀ j).symm
    · have hda₀ : sd.d ≤ a₀ := sd.ins_lt_emb_iff.mp hlt
      rw [sd.stepRel_ins_emb hda₀] at h2
      have hda : sd.d = sd.a := by
        by_contra hne
        have had_lt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hne)
        have := sd.topVal_le_one_of_lt had_lt
        omega
      have ha_ok : sd.a = a₀ ∨ (sd.a < a₀ ∧ 2 ≤ S.rel sd.a a₀) := by
        rw [hda] at hda₀ h2
        rcases hda₀.eq_or_lt with rfl | hlt'
        · left; rfl
        · right; exact ⟨hlt', by omega⟩
      rcases sd.eq_three_cases hps h3 with
        ⟨z, y, rfl, rfl, hzy, hSzy⟩ |
        ⟨z, l, rfl, rfl, hza, hSzl⟩ |
        ⟨i, l, rfl, rfl, hil, hSil⟩
      · have hzd : z < sd.d := sd.emb_lt_ins_iff.mp hpq
        have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hqs (sd.emb_ne_ins y j).symm)
        rw [hda] at hzd hdy
        have := h.hJ sd.a ha_ok z y hzd hdy
        omega
      · have := h.hJ sd.a ha_ok z (sd.Y l) hza (sd.hY_lo l)
        omega
      · have hij : i < j := sd.ins_lt_ins_iff.mp hpq
        have haYj : sd.a < sd.Y j := lt_of_le_of_lt (sd.hY_lo i) (sd.hY_mono hij)
        have hac3 : S.rel sd.a sd.c = 3 := by
          have htop := sd.topVal_le_k_sub
          have hle := S.le_N sd.a sd.c
          omega
        exact h.hG sd.a (sd.Y j) sd.c haYj (sd.hY_hi j) ⟨hac3, by omega⟩

lemma BaseA_step {S : Pat 3} {a₀ : Fin S.size} (h : BaseA S a₀) (sd : Pat.StepData S) :
    BaseA sd.apply (sd.emb a₀) :=
  ⟨NoChain3_step h.hChain sd, Prop2_step h.hP2 sd, PropG_step h.hChain h.hG sd, PropJ_step h sd⟩

/-! #### Pair 1: `A₁ ⊬ P₁` -/

abbrev UniqA1 (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ u v : Fin S.size, u < v → v < S.top → S.rel u v = 3 → 2 ≤ S.rel v S.top → u = a₀

lemma UniqA1_step {S : Pat 3} {a₀ : Fin S.size} (hI : InvP1 S) (hU : UniqA1 S a₀)
    (sd : Pat.StepData S) : UniqA1 sd.apply (sd.emb a₀) := by
  intro p r hpr hrTop h3 h2
  rw [sd.apply_top] at hrTop h2
  dsimp only [Pat.StepData.apply] at h3 h2
  rcases sd.eq_three_cases hpr h3 with
    ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
    ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
    ⟨i, j, rfl, rfl, hij, hSij⟩
  · rw [sd.stepRel_emb_emb] at h2
    exact congrArg sd.emb (hU x y hxy (sd.emb_lt_emb_iff.mp hrTop) hSxy h2)
  · rw [sd.stepRel_ins_emb (S.le_top sd.d)] at h2
    have htop := sd.topVal_le_k_sub
    rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
    · have ht := hI.hTop sd.a (hcTop ▸ sd.hac); rw [← hcTop] at ht; omega
    · exact absurd ⟨hSxj, by omega⟩ (hI.hTrip x (sd.Y j) sd.c (lt_of_lt_of_le hxa (sd.hY_lo j)) (sd.hY_hi j) hcLt)
  · rw [sd.stepRel_ins_emb (S.le_top sd.d)] at h2
    have htop := sd.topVal_le_k_sub
    rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
    · have ht := hI.hTop sd.a (hcTop ▸ sd.hac); rw [← hcTop] at ht; omega
    · exact absurd ⟨hSij, by omega⟩ (hI.hTrip (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) hcLt)

theorem A1_not_covers_P1 {S : Pat 3} (hs : Pat.Stage A1 S) : ¬ Pat.Covered P1 S := by
  have hinv : ∃ a₀ : Fin S.size, BaseA S a₀ ∧ InvP1 S ∧ UniqA1 S a₀ := by
    induction hs with
    | refl => exact ⟨0, ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
    | step _ sd ih =>
      rcases ih with ⟨a₀, hB, hI, hU⟩
      exact ⟨sd.emb a₀, BaseA_step hB sd, InvP1_step hI sd, UniqA1_step hI hU sd⟩
  rcases hinv with ⟨a₀, hB, hI, hU⟩
  rintro ⟨f, hmono, hrel⟩
  have h12 : S.rel (f 1) (f 2) = 3 := by
    have := S.le_N (f 1) (f 2); have : 3 ≤ S.rel (f 1) (f 2) := hrel (by decide : (1 : Fin 5) < 2); omega
  have h24 : 2 ≤ S.rel (f 2) (f 4) := hrel (by decide : (2 : Fin 5) < 4)
  have hf4 : f 4 = S.top := by
    rcases (S.le_top (f 4)).eq_or_lt with h | hlt
    · exact h
    · exact absurd ⟨h12, h24⟩ (hI.hTrip (f 1) (f 2) (f 4) (hmono (by decide)) (hmono (by decide)) hlt)
  rw [hf4] at h24
  have hf1 : f 1 = a₀ := hU (f 1) (f 2) (hmono (by decide)) (hf4 ▸ hmono (by decide)) h12 h24
  have h03 : S.rel (f 0) (f 3) = 3 := by
    have := S.le_N (f 0) (f 3); have : 3 ≤ S.rel (f 0) (f 3) := hrel (by decide : (0 : Fin 5) < 3); omega
  have hlt := hB.hJ a₀ (Or.inl rfl) (f 0) (f 3) (hf1 ▸ hmono (by decide)) (hf1 ▸ (hmono (by decide)).le)
  omega

/-! #### Pair 2: `A₂ ⊬ P₂` -/

abbrev UniqA2 (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ u v : Fin S.size, u < v → v < S.top →
    S.rel u v = 3 → 2 ≤ S.rel u S.top → 1 ≤ S.rel v S.top → u = a₀

lemma UniqA2_step {S : Pat 3} {a₀ : Fin S.size} (hI : InvP2 S) (hU : UniqA2 S a₀)
    (sd : Pat.StepData S) : UniqA2 sd.apply (sd.emb a₀) := by
  intro p r hpr hrTop h3 hp2 hr1
  rw [sd.apply_top] at hrTop hp2 hr1
  dsimp only [Pat.StepData.apply] at h3 hp2 hr1
  rcases sd.eq_three_cases hpr h3 with
    ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
    ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
    ⟨i, j, rfl, rfl, hij, hSij⟩
  · rw [sd.stepRel_emb_emb] at hp2 hr1
    exact congrArg sd.emb (hU x y hxy (sd.emb_lt_emb_iff.mp hrTop) hSxy hp2 hr1)
  · rw [sd.stepRel_ins_emb (S.le_top sd.d)] at hr1
    have htop := sd.topVal_le_k_sub
    have hresp_aY := S.respect (sd.hY_lo j) (sd.hY_hi j).le
    rcases (sd.hY_lo j).eq_or_lt with haeq | halt
    · rw [← haeq] at hSxj
      exact absurd ⟨hSxj, by omega⟩ (hI.hNo32 x sd.a sd.c hxa sd.hac)
    · have hresp_xa := S.respect hxa.le halt.le
      have hle_xa := S.le_N x sd.a
      exact absurd ⟨by omega, by omega⟩ (hI.hNo32 x sd.a (sd.Y j) hxa halt)
  · rw [sd.stepRel_ins_emb (S.le_top sd.d)] at hp2 hr1
    have htop := sd.topVal_le_k_sub
    rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
    · have ht := hI.hTop sd.a (hcTop ▸ sd.hac); rw [← hcTop] at ht; omega
    · exact absurd ⟨hSij, by omega, by omega⟩
        (hI.hTrip (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) hcLt)

theorem A2_not_covers_P2 {S : Pat 3} (hs : Pat.Stage A2 S) : ¬ Pat.Covered P2 S := by
  have hinv : ∃ a₀ : Fin S.size, BaseA S a₀ ∧ InvP2 S ∧ UniqA2 S a₀ := by
    induction hs with
    | refl => exact ⟨0, ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide⟩
    | step _ sd ih =>
      rcases ih with ⟨a₀, hB, hI, hU⟩
      exact ⟨sd.emb a₀, BaseA_step hB sd, InvP2_step hI sd, UniqA2_step hI hU sd⟩
  rcases hinv with ⟨a₀, hB, hI, hU⟩
  rintro ⟨f, hmono, hrel⟩
  have h12 : S.rel (f 1) (f 2) = 3 := by
    have := S.le_N (f 1) (f 2); have : 3 ≤ S.rel (f 1) (f 2) := hrel (by decide : (1 : Fin 5) < 2); omega
  have h14 : 2 ≤ S.rel (f 1) (f 4) := hrel (by decide : (1 : Fin 5) < 4)
  have h24 : 1 ≤ S.rel (f 2) (f 4) := hrel (by decide : (2 : Fin 5) < 4)
  have hf4 : f 4 = S.top := by
    rcases (S.le_top (f 4)).eq_or_lt with h | hlt
    · exact h
    · exact absurd ⟨h12, h14, h24⟩ (hI.hTrip (f 1) (f 2) (f 4) (hmono (by decide)) (hmono (by decide)) hlt)
  rw [hf4] at h14 h24
  have hf1 : f 1 = a₀ := hU (f 1) (f 2) (hmono (by decide)) (hf4 ▸ hmono (by decide)) h12 h14 h24
  have h03 : S.rel (f 0) (f 3) = 3 := by
    have := S.le_N (f 0) (f 3); have : 3 ≤ S.rel (f 0) (f 3) := hrel (by decide : (0 : Fin 5) < 3); omega
  have hlt := hB.hJ a₀ (Or.inl rfl) (f 0) (f 3) (hf1 ▸ hmono (by decide)) (hf1 ▸ (hmono (by decide)).le)
  omega

/-! #### Pair 3: `A₃ ⊬ P₃` -/

abbrev UniqA3 (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ u : Fin S.size, u < S.top → S.rel u S.top = 3 → u = a₀

lemma UniqA3_step {S : Pat 3} {a₀ : Fin S.size} (hU : UniqA3 S a₀)
    (sd : Pat.StepData S) : UniqA3 sd.apply (sd.emb a₀) := by
  intro p hp h3
  rw [sd.apply_top] at hp h3
  dsimp only [Pat.StepData.apply] at h3
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [sd.stepRel_emb_emb] at h3
    exact congrArg sd.emb (hU x (sd.emb_lt_emb_iff.mp hp) h3)
  · have := sd.stepRel_ins_emb_le_two i (S.le_top sd.d)
    omega

theorem A3_not_covers_P3 {S : Pat 3} (hs : Pat.Stage A3 S) : ¬ Pat.Covered P3 S := by
  have hinv : ∃ a₀ : Fin S.size, BaseA S a₀ ∧ InvP3 S ∧ UniqA3 S a₀ := by
    induction hs with
    | refl => exact ⟨0, ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
    | step _ sd ih =>
      rcases ih with ⟨a₀, hB, hI, hU⟩
      exact ⟨sd.emb a₀, BaseA_step hB sd, InvP3_step hI sd, UniqA3_step hU sd⟩
  rcases hinv with ⟨a₀, hB, hI, hU⟩
  rintro ⟨f, hmono, hrel⟩
  have h12 : S.rel (f 1) (f 2) = 3 := by
    have := S.le_N (f 1) (f 2); have : 3 ≤ S.rel (f 1) (f 2) := hrel (by decide : (1 : Fin 5) < 2); omega
  have h14 : S.rel (f 1) (f 4) = 3 := by
    have := S.le_N (f 1) (f 4); have : 3 ≤ S.rel (f 1) (f 4) := hrel (by decide : (1 : Fin 5) < 4); omega
  have h24 : 1 ≤ S.rel (f 2) (f 4) := hrel (by decide : (2 : Fin 5) < 4)
  have hf4 : f 4 = S.top := by
    rcases (S.le_top (f 4)).eq_or_lt with h | hlt
    · exact h
    · exact absurd ⟨h12, h14, h24⟩ (hI.hTrip (f 1) (f 2) (f 4) (hmono (by decide)) (hmono (by decide)) hlt)
  rw [hf4] at h14
  have hf1 : f 1 = a₀ := hU (f 1) (hf4 ▸ hmono (by decide)) h14
  have h03 : S.rel (f 0) (f 3) = 3 := by
    have := S.le_N (f 0) (f 3); have : 3 ≤ S.rel (f 0) (f 3) := hrel (by decide : (0 : Fin 5) < 3); omega
  have hlt := hB.hJ a₀ (Or.inl rfl) (f 0) (f 3) (hf1 ▸ hmono (by decide)) (hf1 ▸ (hmono (by decide)).le)
  omega

/-! #### Pair 4: `A₄ ⊬ P₄` -/

abbrev UniqA4 (S : Pat 3) (a₀ : Fin S.size) : Prop :=
  ∀ u v : Fin S.size, u < v → v < S.top → S.rel u v = 3 → 1 ≤ S.rel v S.top → u = a₀

lemma UniqA4_step {S : Pat 3} {a₀ : Fin S.size} (hI : InvP4 S) (hU : UniqA4 S a₀)
    (sd : Pat.StepData S) : UniqA4 sd.apply (sd.emb a₀) := by
  intro p r hpr hrTop h3 h1
  rw [sd.apply_top] at hrTop h1
  dsimp only [Pat.StepData.apply] at h3 h1
  rcases sd.eq_three_cases hpr h3 with
    ⟨x, y, rfl, rfl, hxy, hSxy⟩ |
    ⟨x, j, rfl, rfl, hxa, hSxj⟩ |
    ⟨i, j, rfl, rfl, hij, hSij⟩
  · rw [sd.stepRel_emb_emb] at h1
    exact congrArg sd.emb (hU x y hxy (sd.emb_lt_emb_iff.mp hrTop) hSxy h1)
  · rw [sd.stepRel_ins_emb (S.le_top sd.d)] at h1
    have htop := sd.topVal_le_k_sub
    rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
    · have ht := hI.hTop sd.a (hcTop ▸ sd.hac); rw [← hcTop] at ht; omega
    · exact absurd ⟨hSxj, by omega⟩ (hI.hTrip x (sd.Y j) sd.c (lt_of_lt_of_le hxa (sd.hY_lo j)) (sd.hY_hi j) hcLt)
  · rw [sd.stepRel_ins_emb (S.le_top sd.d)] at h1
    have htop := sd.topVal_le_k_sub
    rcases (S.le_top sd.c).eq_or_lt with hcTop | hcLt
    · have ht := hI.hTop sd.a (hcTop ▸ sd.hac); rw [← hcTop] at ht; omega
    · exact absurd ⟨hSij, by omega⟩ (hI.hTrip (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) hcLt)

theorem A4_not_covers_P4 {S : Pat 3} (hs : Pat.Stage A4 S) : ¬ Pat.Covered P4 S := by
  have hinv : ∃ a₀ : Fin S.size, BaseA S a₀ ∧ InvP4 S ∧ UniqA4 S a₀ := by
    induction hs with
    | refl => exact ⟨0, ⟨by decide, by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩
    | step _ sd ih =>
      rcases ih with ⟨a₀, hB, hI, hU⟩
      exact ⟨sd.emb a₀, BaseA_step hB sd, InvP4_step hI sd, UniqA4_step hI hU sd⟩
  rcases hinv with ⟨a₀, hB, hI, hU⟩
  rintro ⟨f, hmono, hrel⟩
  have h13 : S.rel (f 1) (f 3) = 3 := by
    have := S.le_N (f 1) (f 3); have : 3 ≤ S.rel (f 1) (f 3) := hrel (by decide : (1 : Fin 5) < 3); omega
  have h34 : 1 ≤ S.rel (f 3) (f 4) := hrel (by decide : (3 : Fin 5) < 4)
  have hf4 : f 4 = S.top := by
    rcases (S.le_top (f 4)).eq_or_lt with h | hlt
    · exact h
    · exact absurd ⟨h13, h34⟩ (hI.hTrip (f 1) (f 3) (f 4) (hmono (by decide)) (hmono (by decide)) hlt)
  rw [hf4] at h34
  have hf1 : f 1 = a₀ := hU (f 1) (f 3) (hmono (by decide)) (hf4 ▸ hmono (by decide)) h13 h34
  have h02 : S.rel (f 0) (f 2) = 3 := by
    have := S.le_N (f 0) (f 2); have : 3 ≤ S.rel (f 0) (f 2) := hrel (by decide : (0 : Fin 5) < 2); omega
  have hlt := hB.hJ a₀ (Or.inl rfl) (f 0) (f 2) (hf1 ▸ hmono (by decide)) (hf1 ▸ (hmono (by decide)).le)
  omega

/-! ### 5. Combined summary theorem and axiom audit -/

/-- Combined summary of the exactness of `R, T⁺` and the refutation of `C₃` on all four open
5-point pairs `(P₁, A₁), (P₂, A₂), (P₃, A₃), (P₄, A₄)` of `pattern-order/NOTE.md` §7–8. -/
theorem all_four_pairs_undecided_by_DWRT :
    (Pat.Covered A1 P1 ∧ (∀ S, Pat.Stage P1 S → ¬ Pat.CoveredBelowTop A1 S) ∧ (∀ S, Pat.Stage A1 S → ¬ Pat.Covered P1 S)) ∧
    (Pat.Covered A2 P2 ∧ (∀ S, Pat.Stage P2 S → ¬ Pat.CoveredBelowTop A2 S) ∧ (∀ S, Pat.Stage A2 S → ¬ Pat.Covered P2 S)) ∧
    (Pat.Covered A3 P3 ∧ (∀ S, Pat.Stage P3 S → ¬ Pat.CoveredBelowTop A3 S) ∧ (∀ S, Pat.Stage A3 S → ¬ Pat.Covered P3 S)) ∧
    (Pat.Covered A4 P4 ∧ (∀ S, Pat.Stage P4 S → ¬ Pat.CoveredBelowTop A4 S) ∧ (∀ S, Pat.Stage A4 S → ¬ Pat.Covered P4 S)) :=
  ⟨⟨P1_covers_A1, fun _ hs => P1_not_strict_A1 hs, fun _ hs => A1_not_covers_P1 hs⟩,
   ⟨P2_covers_A2, fun _ hs => P2_not_strict_A2 hs, fun _ hs => A2_not_covers_P2 hs⟩,
   ⟨P3_covers_A3, fun _ hs => P3_not_strict_A3 hs, fun _ hs => A3_not_covers_P3 hs⟩,
   ⟨P4_covers_A4, fun _ hs => P4_not_strict_A4 hs, fun _ hs => A4_not_covers_P4 hs⟩⟩

#print axioms Pat.StepData.stepRel_trans
#print axioms Pat.StepData.stepRel_respect
#print axioms all_four_pairs_undecided_by_DWRT

end LogicUnity.CrossRepo.GeminiPatOrdFourPairs
