import LogicUnity.CrossRepo.ConeDownQIndexedStrength
import LogicUnity.CrossRepo.ConeDownTransfer2

/-!
# CONE Down (Active #3): Family Union Closure, Floor-Indexed `MultiStrongKF` Algebra, and Hull Floor-Join `J`

Implements Step 1 of the `e0c361e` hand-off (`lanes/main/agents/cone-down-transfer2-report.md` §4)
for `ROADMAP.md` Active #3 (`CONE` Down, `O ≤ Bheight`, level 2), uniformly for all `k < N`
(and in particular `N = 2, k = 0`), unconditionally in ZFC (standard axioms only, no `sorry`):

1. **Section 1 (Empty-Family & Binary/Finite Union Closure):**
   - `cofK_union_iff`: pigeonhole splitting `CofK k (G₁ ∪ G₂) a ↔ CofK k G₁ a ∨ CofK k G₂ a`.
   - `baseK_empty`, `baseK_union`: empty and binary union closure for `BaseK N k`.
   - `liftK_empty`, `liftK_union`: empty and binary union closure for `LiftK N k A op`.
   - `extBodiesK_empty`, `extBodiesK_union`, `stage0_empty`, `stage0_union`, `stageT_empty`, `stageT_union`:
     lifting through `extBodiesK`, `stage0`, and all `promoteK` stages `stageT N k hkN m`.
   - `multiStrongKF_empty`, `multiStrongKF_union`, `multiStrongKF_biUnion_finset`:
     empty, binary, and arbitrary finite (`Finset`) union closure for `MultiStrongKF N k hkN`.
   - `strAtF_antitone`, `strAtF_union_eq_min`, `strAtF_biUnion_finset_eq_inf`:
     exact `min` / finite infimum laws for the family-strength functional `strAtF` (`νF`).

2. **Section 2 (Floor-Indexed Family Algebra for `MultiStrongKF` and `strAtF`):**
   - `multiStrongKF_project`, `multiStrongKF_subset`: monotonicity under `stageRelAt k p` and inclusion.
   - `multiStrongKF_succ`, `strAtF_succ_ge`: floor-indexed family successor rule at arbitrary floor `p`.
   - `multiStrongKF_lim_branch`, `strAtF_lim_branch_ge`: floor-indexed family `.lim` branch rule.
   - `multiStrongKF_algsK_i`, `strAtF_algsK_i_ge`: floor-indexed family `(algsK (k + 1)).i` billing rule.

3. **Section 3 (Hull Floor-Join `floorJoin` (`J`) and Family `.ask (newSlot)` Rules):**
   - `FloorJoinPred`, `floorJoin`: hull-join operator `J` on floor profiles `f : O → O`.
   - `floorJoin_spec`, `floorJoin_le_omegaN`, `self_le_floorJoin`, `floorJoin_mono_f`, `floorJoin_mono_p`.
   - `floorJoin_min_eq_of_monotone`: exact binary `min` commutation for monotone floor profiles.
   - `bill_floorJoin_le_floorJoin_bill`: `bill`-commutation through `interpolate_gen`.
   - `add_omegaN_le_floorJoin`: `D + q ≤ f q → D + ΩN (k + 1) ≤ floorJoin N k p f`.
   - `askFam`, `branchFam`, `branchFam_strAtF_monotone`: monotone floor profile of a family of `.ask (newSlot)` trees.
   - `multiStrongKF_askFam_floorJoin`, `floorJoin_le_strAtF_askFam`, `multiStrongKF_askFam_diag`:
     family-level `.ask (newSlot (sig k))` soundness and diagonalization at arbitrary floor `p`.
-/

namespace LogicUnity.CrossRepo.ConeDownFamilyUnionJoin

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownQIndexedStrength

private abbrev O := Ordinal.{0}

/-! ### Section 1: Empty-Family and Binary/Finite Union Closure -/

section UnionClosure

/-- Empty family on `α`. -/
def emptyFam {α : Type} : Fam α := fun _ => False

/-- Binary union of two families on `α`. -/
def unionFam {α : Type} (P₁ P₂ : Fam α) : Fam α := fun x => P₁ x ∨ P₂ x

/-- Finite indexed union of families over a `Finset`. -/
def biUnionFam {ι : Type*} {α : Type} (s : Finset ι) (P : ι → Fam α) : Fam α :=
  fun x => ∃ i ∈ s, P i x

/-- Pigeonhole splitting for `CofK`: a binary union is cofinal below `a` iff at least one
summand is cofinal below `a`. -/
theorem cofK_union_iff {k : ℕ} {G₁ G₂ : Fam (U (sig k))} {a : O} :
    CofK k (unionFam G₁ G₂) a ↔ CofK k G₁ a ∨ CofK k G₂ a := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h1, h2⟩
    unfold CofK at h1 h2
    push Not at h1 h2
    obtain ⟨y₁, hy₁a, h1'⟩ := h1
    obtain ⟨y₂, hy₂a, h2'⟩ := h2
    obtain ⟨g, hg, x, hx, hlt⟩ := h (max y₁ y₂) (max_lt hy₁a hy₂a)
    rcases hg with hg₁ | hg₂
    · exact (h1' g hg₁ x ((le_max_left y₁ y₂).trans hx)).not_gt hlt
    · exact (h2' g hg₂ x ((le_max_right y₁ y₂).trans hx)).not_gt hlt
  · rintro (h₁ | h₂) y hy
    · obtain ⟨g, hg, x, hx, hlt⟩ := h₁ y hy
      exact ⟨g, Or.inl hg, x, hx, hlt⟩
    · obtain ⟨g, hg, x, hx, hlt⟩ := h₂ y hy
      exact ⟨g, Or.inr hg, x, hx, hlt⟩

theorem not_cofK_empty {k : ℕ} {a : O} (ha : 0 < a) : ¬ CofK k emptyFam a := by
  intro h
  obtain ⟨_, hg, _⟩ := h 0 ha
  exact hg

theorem baseK_empty (N k : ℕ) (p t : O) : BaseK N k p t emptyFam := by
  refine ⟨fun _ hg => False.elim hg, fun a pa _ hcof => ?_⟩
  exact False.elim (not_cofK_empty ((zero_le (a := p)).trans_lt pa) hcof)

theorem baseK_union {N k : ℕ} {p t : O} {G₁ G₂ : Fam (U (sig k))}
    (h₁ : BaseK N k p t G₁) (h₂ : BaseK N k p t G₂) :
    BaseK N k p t (unionFam G₁ G₂) := by
  constructor
  · rintro g (hg₁ | hg₂) x hx
    · exact h₁.1 hg₁ hx
    · exact h₂.1 hg₂ hx
  · intro a pa ha_lt hcof
    rcases cofK_union_iff.mp hcof with hc₁ | hc₂
    · exact h₁.2 pa ha_lt hc₁
    · exact h₂.2 pa ha_lt hc₂

theorem liftK_empty {N k : ℕ} {α β : Type} {A : TestK N k α} {op : α → β → α}
    (hEmpty : ∀ q v, A.R q v emptyFam) (p t : O) :
    LiftK N k A op p t emptyFam := by
  intro q v G _ _
  apply A.project (hEmpty q (bill v t))
  rintro _ _ _ ⟨_, _, _, hb, _⟩
  exact False.elim hb

theorem liftK_union {N k : ℕ} {α β : Type} {A : TestK N k α} {op : α → β → α}
    (hUnion : ∀ ⦃q v P₁ P₂⦄, A.R q v P₁ → A.R q v P₂ → A.R q v (unionFam P₁ P₂))
    {p t : O} {L₁ L₂ : Fam β}
    (h₁ : LiftK N k A op p t L₁) (h₂ : LiftK N k A op p t L₂) :
    LiftK N k A op p t (unionFam L₁ L₂) := by
  intro q v G pq hG
  apply A.project (hUnion (h₁ pq hG) (h₂ pq hG))
  rintro x _ _ ⟨g, hg, b, (hb₁ | hb₂), rfl⟩
  · exact ⟨op g b, Or.inl ⟨g, hg, b, hb₁, rfl⟩, A.refl x _⟩
  · exact ⟨op g b, Or.inr ⟨g, hg, b, hb₂, rfl⟩, A.refl x _⟩

theorem extBodiesK_empty (N k : ℕ) (hkN : k < N) (p t : O) :
    (extBodiesK N k hkN).R p t emptyFam :=
  ⟨fun _ hc => False.elim hc, liftK_empty (baseK_empty N k) p t⟩

theorem extBodiesK_union {N k : ℕ} {hkN : k < N} {p t : O} {P₁ P₂ : Fam (C (sig k))}
    (h₁ : (extBodiesK N k hkN).R p t P₁) (h₂ : (extBodiesK N k hkN).R p t P₂) :
    (extBodiesK N k hkN).R p t (unionFam P₁ P₂) :=
  ⟨fun c hc => hc.elim (h₁.1 c) (h₂.1 c), liftK_union (fun _ _ _ _ => baseK_union) h₁.2 h₂.2⟩

theorem stage0_empty (N k : ℕ) (hkN : k < N) (p t : O) :
    (stage0 N k hkN).R p t emptyFam :=
  liftK_empty (extBodiesK_empty N k hkN) p t

theorem stage0_union {N k : ℕ} {hkN : k < N} {p t : O} {P₁ P₂ : Fam (Tree (sig (k + 1)))}
    (h₁ : (stage0 N k hkN).R p t P₁) (h₂ : (stage0 N k hkN).R p t P₂) :
    (stage0 N k hkN).R p t (unionFam P₁ P₂) :=
  liftK_union (fun _ _ _ _ => extBodiesK_union) h₁ h₂

theorem stageT_empty (N k : ℕ) (hkN : k < N) :
    ∀ (m : ℕ) (p t : O), (stageT N k hkN m).R p t emptyFam
  | 0, p, t => stage0_empty N k hkN p t
  | m + 1, p, t => liftK_empty (stageT_empty N k hkN m) p t

theorem stageT_union {N k : ℕ} {hkN : k < N} :
    ∀ (m : ℕ) {p t : O} {P₁ P₂ : Fam (Tree (sig (k + 1)))},
      (stageT N k hkN m).R p t P₁ → (stageT N k hkN m).R p t P₂ →
      (stageT N k hkN m).R p t (unionFam P₁ P₂)
  | 0, _, _, _, _, h₁, h₂ => stage0_union h₁ h₂
  | m + 1, _, _, _, _, h₁, h₂ => liftK_union (fun _ _ _ _ => stageT_union m) h₁ h₂

/-- Empty-family strength: `MultiStrongKF` holds vacuously for `emptyFam` at every floor and ordinal. -/
theorem multiStrongKF_empty (N k : ℕ) (hkN : k < N) (p t : O) :
    MultiStrongKF N k hkN p t emptyFam :=
  fun m => stageT_empty N k hkN m p t

/-- Binary union closure for `MultiStrongKF` at every level `k < N` and every floor `p`. -/
theorem multiStrongKF_union {N k : ℕ} {hkN : k < N} {p t : O} {P₁ P₂ : Fam (Tree (sig (k + 1)))}
    (h₁ : MultiStrongKF N k hkN p t P₁) (h₂ : MultiStrongKF N k hkN p t P₂) :
    MultiStrongKF N k hkN p t (unionFam P₁ P₂) :=
  fun m => stageT_union m (h₁ m) (h₂ m)

/-- Inclusion monotonicity (contravariance) for `MultiStrongKF`: smaller families are stronger. -/
theorem multiStrongKF_subset {N k : ℕ} {hkN : k < N} {p t : O} {P Q : Fam (Tree (sig (k + 1)))}
    (hsub : ∀ u, Q u → P u) (hP : MultiStrongKF N k hkN p t P) :
    MultiStrongKF N k hkN p t Q :=
  (MTest N k hkN).project hP fun x _ v hv => ⟨v, hsub v hv, (MTest N k hkN).refl x v⟩

/-- Arbitrary finite (`Finset`) union closure for `MultiStrongKF`. -/
theorem multiStrongKF_biUnion_finset {N k : ℕ} {hkN : k < N} {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {P : ι → Fam (Tree (sig (k + 1)))} {p t : O}
    (h : ∀ i ∈ s, MultiStrongKF N k hkN p t (P i)) :
    MultiStrongKF N k hkN p t (biUnionFam s P) := by
  induction s using Finset.induction_on with
  | empty =>
    refine multiStrongKF_subset ?_ (multiStrongKF_empty N k hkN p t)
    rintro u ⟨i, hi, _⟩
    exact False.elim (Finset.notMem_empty i hi)
  | @insert a s ha ih =>
    have ha' : MultiStrongKF N k hkN p t (P a) := h a (Finset.mem_insert_self a s)
    have hs' : MultiStrongKF N k hkN p t (biUnionFam s P) :=
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine multiStrongKF_subset ?_ (multiStrongKF_union ha' hs')
    rintro u ⟨i, hi, hiu⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hiu
    · exact Or.inr ⟨i, his, hiu⟩

/-- `strAtF` is antitone in the family argument. -/
theorem strAtF_antitone {N k : ℕ} (hkN : k < N) (p : O) {P Q : Fam (Tree (sig (k + 1)))}
    (hsub : ∀ u, Q u → P u) :
    strAtF N k hkN p P ≤ strAtF N k hkN p Q :=
  csSup_le' fun _ ⟨hγ, hP⟩ =>
    le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩ ⟨hγ, multiStrongKF_subset hsub hP⟩

/-- Exact binary `min` law for `strAtF` (`νF`) on a binary union of families. -/
theorem strAtF_union_eq_min {N k : ℕ} (hkN : k < N) (p : O) (P₁ P₂ : Fam (Tree (sig (k + 1)))) :
    strAtF N k hkN p (unionFam P₁ P₂) = min (strAtF N k hkN p P₁) (strAtF N k hkN p P₂) := by
  apply le_antisymm
  · exact le_min
      (strAtF_antitone hkN p fun _ h => Or.inl h)
      (strAtF_antitone hkN p fun _ h => Or.inr h)
  · by_contra hlt
    push Not at hlt
    set γ : O := strAtF N k hkN p (unionFam P₁ P₂) + 1
    have hγle : γ ≤ min (strAtF N k hkN p P₁) (strAtF N k hkN p P₂) :=
      Order.add_one_le_of_lt hlt
    have hγlt : γ < ΩN (k + 2) :=
      plus (omegaN_succ_E (k + 1))
        (hlt.trans_le ((min_le_left _ _).trans (strAtF_le_omegaN hkN p P₁)))
        (big (omegaN_succ_E (k + 1)))
    have h1 : MultiStrongKF N k hkN p γ P₁ :=
      multiStrongKF_weaken (multiStrongKF_strAtF hkN p P₁) le_rfl (hγle.trans (min_le_left _ _))
    have h2 : MultiStrongKF N k hkN p γ P₂ :=
      multiStrongKF_weaken (multiStrongKF_strAtF hkN p P₂) le_rfl (hγle.trans (min_le_right _ _))
    have hle := (multiStrongKF_iff_le_strAtF hkN hγlt (unionFam P₁ P₂)).mp (multiStrongKF_union h1 h2)
    exact (lt_add_one (strAtF N k hkN p (unionFam P₁ P₂))).not_ge hle

/-- Empty family has maximal `strAtF` value `ΩN (k + 2)`. -/
theorem strAtF_empty_eq {N k : ℕ} (hkN : k < N) (p : O) :
    strAtF N k hkN p emptyFam = ΩN (k + 2) := by
  apply le_antisymm (strAtF_le_omegaN hkN p emptyFam)
  by_contra hlt
  push Not at hlt
  have h1 : strAtF N k hkN p emptyFam + 1 < ΩN (k + 2) :=
    plus (omegaN_succ_E (k + 1)) hlt (big (omegaN_succ_E (k + 1)))
  have hle := (multiStrongKF_iff_le_strAtF hkN h1 emptyFam).mp
    (multiStrongKF_empty N k hkN p (strAtF N k hkN p emptyFam + 1))
  exact (lt_add_one (strAtF N k hkN p emptyFam)).not_ge hle

/-- Finite infimum lower bound for `strAtF` on a `Finset` union of families. -/
theorem le_strAtF_biUnion_finset {N k : ℕ} (hkN : k < N) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Fam (Tree (sig (k + 1)))) {p b : O}
    (hb_le : b ≤ ΩN (k + 2))
    (hb : ∀ i ∈ s, b ≤ strAtF N k hkN p (P i)) :
    b ≤ strAtF N k hkN p (biUnionFam s P) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [show biUnionFam ∅ P = emptyFam by
      funext x; exact propext ⟨fun ⟨i, hi, _⟩ => False.elim (Finset.notMem_empty i hi), False.elim⟩]
    rw [strAtF_empty_eq]
    exact hb_le
  | @insert a s ha ih =>
    have hsub : ∀ u, biUnionFam (insert a s) P u → unionFam (P a) (biUnionFam s P) u := by
      rintro u ⟨i, hi, hiu⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hiu
      · exact Or.inr ⟨i, his, hiu⟩
    calc b ≤ min (strAtF N k hkN p (P a)) (strAtF N k hkN p (biUnionFam s P)) :=
          le_min (hb a (Finset.mem_insert_self a s))
            (ih fun i hi => hb i (Finset.mem_insert_of_mem hi))
      _ = strAtF N k hkN p (unionFam (P a) (biUnionFam s P)) :=
          (strAtF_union_eq_min hkN p (P a) (biUnionFam s P)).symm
      _ ≤ strAtF N k hkN p (biUnionFam (insert a s) P) :=
          strAtF_antitone hkN p hsub

end UnionClosure

/-! ### Section 2: Floor-Indexed Family Algebra for `MultiStrongKF` and `strAtF` -/

section FloorIndexedFamilyAlgebra

/-- Family-level projection along `stageRelAt k p`. -/
theorem multiStrongKF_project {N k : ℕ} {hkN : k < N} {p α : O}
    {P Q : Fam (Tree (sig (k + 1)))}
    (hP : MultiStrongKF N k hkN p α P)
    (hdom : ∀ x : Tree (sig k), p ≤ evalM k x → ∀ v, Q v → ∃ u, P u ∧ stageRel k x u v) :
    MultiStrongKF N k hkN p α Q :=
  (MTest N k hkN).project hP fun x hx v hv => hdom x hx v hv

/-- Floor-indexed family successor rule at every level `k < N` and arbitrary floor `p`:
`MultiStrongKF N k hkN p α P → MultiStrongKF N k hkN p (α + 1) (fun w => ∃ u, P u ∧ w = .s u)`. -/
theorem multiStrongKF_succ {N k : ℕ} {hkN : k < N} {p α : O}
    {P : Fam (Tree (sig (k + 1)))}
    (hP : MultiStrongKF N k hkN p α P) :
    MultiStrongKF N k hkN p (α + 1) (fun w => ∃ u, P u ∧ w = .s u) := by
  intro m
  cases m with
  | zero =>
    exact riseK (extBodiesK N k hkN) (readScoped (zeroK k)) Tree.s
      (fun x c b n q' hq' u hu => by
        rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
        rw [evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM k (dy (fun e => readScoped (zeroK k) e b) c (j + 1) u x)) n)
      (hP 0)
  | succ m =>
    exact riseK (stageT N k hkN m) (algsK (k + 1)).i Tree.s
      (fun x a b n => by
        rw [stageT_r]
        intro ds c q' hq' hc u hu
        have hsuc : (algsK (k + 1)).i a (.s b) =
            .lim fun j => dy (fun e => (algsK (k + 1)).i e b) a j := by
          unfold algsK boundedAlgs
          split
          · rfl
          · rename_i j hj
            rw [Ready.alg]; rfl
        rw [hsuc, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM k (evalStage k ds c u (dy (fun e => (algsK (k + 1)).i e b) a (j + 1)) x)) n)
      (hP (m + 1))

/-- Floor-indexed `strAtF` successor lower bound. -/
theorem strAtF_succ_ge {N k : ℕ} (hkN : k < N) {p : O} {P : Fam (Tree (sig (k + 1)))}
    (hP : strAtF N k hkN p P < ΩN (k + 2)) :
    strAtF N k hkN p P + 1 ≤ strAtF N k hkN p (fun w => ∃ u, P u ∧ w = .s u) := by
  have h1 : strAtF N k hkN p P + 1 < ΩN (k + 2) :=
    plus (omegaN_succ_E (k + 1)) hP (big (omegaN_succ_E (k + 1)))
  exact (multiStrongKF_iff_le_strAtF hkN h1 _).mp
    (multiStrongKF_succ (multiStrongKF_strAtF hkN p P))

/-- Floor-indexed family `.lim` branch domination at arbitrary floor `p`. -/
theorem multiStrongKF_lim_branch {N k : ℕ} {hkN : k < N} {p α : O}
    {F : Fam (ℕ → Tree (sig (k + 1)))} (n : ℕ)
    (h : MultiStrongKF N k hkN p α (fun w => ∃ f, F f ∧ w = f (n + 1))) :
    MultiStrongKF N k hkN p α (fun w => ∃ f, F f ∧ w = .lim f) := by
  refine multiStrongKF_project h ?_
  rintro x _ _ ⟨f, hf, rfl⟩
  refine ⟨f (n + 1), ⟨f, hf, rfl⟩, ?_⟩
  intro ds c _ _ _ u _
  rw [evalStage_lim, evalM_lim_tree]
  exact Ordinal.le_iSup (fun j => evalM k (evalStage k ds c u (f (j + 1)) x)) n

/-- Floor-indexed family `(algsK (k + 1)).i` billing rule at arbitrary floor `p`. -/
theorem multiStrongKF_algsK_i {N k : ℕ} {hkN : k < N} {p α β : O}
    {P Q : Fam (Tree (sig (k + 1)))}
    (hP : MultiStrongKF N k hkN p α P) (hQ : MultiStrongKF N k hkN p β Q) :
    MultiStrongKF N k hkN p (bill α β) (pair (algsK (k + 1)).i P Q) :=
  fun m => hQ (m + 1) le_rfl (hP m)

/-- Floor-indexed `strAtF` billing lower bound for `(algsK (k + 1)).i`. -/
theorem strAtF_algsK_i_ge {N k : ℕ} (hkN : k < N) {p : O}
    {P Q : Fam (Tree (sig (k + 1)))}
    (hb : bill (strAtF N k hkN p P) (strAtF N k hkN p Q) < ΩN (k + 2)) :
    bill (strAtF N k hkN p P) (strAtF N k hkN p Q) ≤
      strAtF N k hkN p (pair (algsK (k + 1)).i P Q) :=
  (multiStrongKF_iff_le_strAtF hkN hb _).mp
    (multiStrongKF_algsK_i (multiStrongKF_strAtF hkN p P) (multiStrongKF_strAtF hkN p Q))

end FloorIndexedFamilyAlgebra

/-! ### Section 3: Hull Floor-Join `floorJoin` (`J`) and Family `.ask (newSlot)` Rules -/

section HullFloorJoin

/-- Hull floor-join predicate: `t` is reachable at floor `p` from a floor profile `f : O → O`
if `t < ΩN (k + 2)` and for every epsilon point `a` with `p < a < ΩN (k + 1)` and every `z < t`
in `GenHull [baseN N] (fsN N k) a`, some floor `q < a` satisfies `z < f q`. -/
def FloorJoinPred (N k : ℕ) (p : O) (f : O → O) (t : O) : Prop :=
  t < ΩN (k + 2) ∧
  ∀ a, E a → p < a → a < ΩN (k + 1) → ∀ z < t, GenHull [baseN N] (fsN N k) a z →
    ∃ q < a, z < f q

/-- Hull floor-join operator `J`: supremum of all ordinals `< ΩN (k + 2)` satisfying
`FloorJoinPred N k p f`. -/
noncomputable def floorJoin (N k : ℕ) (p : O) (f : O → O) : O :=
  sSup {t : O | FloorJoinPred N k p f t}

theorem floorJoinPred_zero (N k : ℕ) (p : O) (f : O → O) :
    FloorJoinPred N k p f 0 :=
  ⟨omegaN_pos (k + 2), fun _ _ _ _ z hz _ => False.elim ((not_lt_of_ge (zero_le (a := z))) hz)⟩

theorem floorJoin_le_omegaN (N k : ℕ) (p : O) (f : O → O) :
    floorJoin N k p f ≤ ΩN (k + 2) :=
  csSup_le' fun _ ht => ht.1.le

theorem le_floorJoin {N k : ℕ} {p t : O} {f : O → O} (ht : FloorJoinPred N k p f t) :
    t ≤ floorJoin N k p f :=
  le_csSup ⟨ΩN (k + 2), fun _ h => h.1.le⟩ ht

/-- The supremum `floorJoin N k p f` itself satisfies the hull-join witness property. -/
theorem floorJoin_spec {N k : ℕ} {p : O} {f : O → O}
    {a : O} (ea : E a) (pa : p < a) (ha_lt : a < ΩN (k + 1))
    {z : O} (hz : z < floorJoin N k p f) (hc : GenHull [baseN N] (fsN N k) a z) :
    ∃ q < a, z < f q := by
  have hne : {t : O | FloorJoinPred N k p f t}.Nonempty := ⟨0, floorJoinPred_zero N k p f⟩
  obtain ⟨t, ht, hzt⟩ := (lt_csSup_iff ⟨ΩN (k + 2), fun _ h => h.1.le⟩ hne).mp hz
  exact ht.2 a ea pa ha_lt z hzt hc

theorem floorJoin_le_iff {N k : ℕ} {p t : O} {f : O → O} (ht : t < ΩN (k + 2)) :
    t ≤ floorJoin N k p f ↔ FloorJoinPred N k p f t := by
  constructor
  · intro hle
    exact ⟨ht, fun a ea pa ha_lt z hz hc => floorJoin_spec ea pa ha_lt (hz.trans_le hle) hc⟩
  · exact le_floorJoin

/-- Value at floor `p` itself is always a lower bound on `floorJoin N k p f` (when `< ΩN (k + 2)`). -/
theorem self_le_floorJoin {N k : ℕ} {p : O} {f : O → O} (hfp : f p < ΩN (k + 2)) :
    f p ≤ floorJoin N k p f :=
  le_floorJoin ⟨hfp, fun _ _ pa _ _ hz _ => ⟨p, pa, hz⟩⟩

/-- Pointwise monotonicity of `floorJoin` in the profile `f` (on floors `< ΩN (k + 1)`). -/
theorem floorJoin_mono_f {N k : ℕ} {p : O} {f g : O → O}
    (hfg : ∀ q < ΩN (k + 1), f q ≤ g q) :
    floorJoin N k p f ≤ floorJoin N k p g := by
  refine csSup_le' fun t ht => le_floorJoin ⟨ht.1, fun a ea pa ha_lt z hz hc => ?_⟩
  obtain ⟨q, qa, hzq⟩ := ht.2 a ea pa ha_lt z hz hc
  exact ⟨q, qa, hzq.trans_le (hfg q (qa.trans ha_lt))⟩

/-- Monotonicity of `floorJoin` in the floor `p`. -/
theorem floorJoin_mono_p {N k : ℕ} {p₁ p₂ : O} (hp : p₁ ≤ p₂) (f : O → O) :
    floorJoin N k p₁ f ≤ floorJoin N k p₂ f :=
  csSup_le' fun _ ht => le_floorJoin ⟨ht.1, fun a ea pa ha_lt z hz hc =>
    ht.2 a ea (hp.trans_lt pa) ha_lt z hz hc⟩

/-- Exact binary `min` commutation for `floorJoin` on monotone floor profiles. -/
theorem floorJoin_min_eq_of_monotone {N k : ℕ} (p : O) {f g : O → O}
    (hf : Monotone f) (hg : Monotone g) :
    floorJoin N k p (fun q => min (f q) (g q)) =
      min (floorJoin N k p f) (floorJoin N k p g) := by
  apply le_antisymm
  · exact le_min
      (floorJoin_mono_f fun _ _ => min_le_left _ _)
      (floorJoin_mono_f fun _ _ => min_le_right _ _)
  · by_contra hlt
    push Not at hlt
    set t : O := floorJoin N k p (fun q => min (f q) (g q)) + 1
    have htle : t ≤ min (floorJoin N k p f) (floorJoin N k p g) :=
      Order.add_one_le_of_lt hlt
    have htlt : t < ΩN (k + 2) :=
      plus (omegaN_succ_E (k + 1))
        (hlt.trans_le ((min_le_left _ _).trans (floorJoin_le_omegaN N k p f)))
        (big (omegaN_succ_E (k + 1)))
    have hle : t ≤ floorJoin N k p (fun q => min (f q) (g q)) := by
      refine le_floorJoin ⟨htlt, fun a ea pa ha_lt z hz hc => ?_⟩
      obtain ⟨q₁, hq₁, hz₁⟩ := floorJoin_spec ea pa ha_lt
        (hz.trans_le (htle.trans (min_le_left _ _))) hc
      obtain ⟨q₂, hq₂, hz₂⟩ := floorJoin_spec ea pa ha_lt
        (hz.trans_le (htle.trans (min_le_right _ _))) hc
      refine ⟨max q₁ q₂, max_lt hq₁ hq₂, lt_min ?_ ?_⟩
      · exact hz₁.trans_le (hf (le_max_left q₁ q₂))
      · exact hz₂.trans_le (hg (le_max_right q₁ q₂))
    exact (lt_add_one (floorJoin N k p (fun q => min (f q) (g q)))).not_ge hle

/-- `bill`-commutation for `floorJoin` through `interpolate_gen`:
`bill v (floorJoin N k p f) ≤ floorJoin N k p (fun q => bill v (f q))`. -/
theorem bill_floorJoin_le_floorJoin_bill {N k : ℕ} (hkN : k < N) {p v : O} {f : O → O}
    (hb : bill v (floorJoin N k p f) < ΩN (k + 2)) :
    bill v (floorJoin N k p f) ≤ floorJoin N k p (fun q => bill v (f q)) := by
  refine le_floorJoin ⟨hb, fun a ea pa ha_lt z hz hc => ?_⟩
  rcases eq_zero_or_pos (floorJoin N k p f) with h0 | hpos
  · rw [h0] at hz
    refine ⟨p, pa, hz.trans_le ?_⟩
    exact add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := f p)))
  · obtain ⟨y, hy, fy, hz'⟩ := interpolate_gen hkN ea hc hpos v hz
    obtain ⟨q, qa, hyq⟩ := floorJoin_spec ea pa ha_lt hy fy
    refine ⟨q, qa, hz'.trans_le ?_⟩
    exact add_le_add le_rfl (opow_le_opow_right omega0_pos (Order.add_one_le_of_lt hyq))

/-- Diagonalization bound for `floorJoin`: if `D + q ≤ f q` for all `q < ΩN (k + 1)` and
`D + ΩN (k + 1) < ΩN (k + 2)`, then `D + ΩN (k + 1) ≤ floorJoin N k p f`. -/
theorem add_omegaN_le_floorJoin {N k : ℕ} (hkN : k < N) {p D : O} {f : O → O}
    (hD : D + ΩN (k + 1) < ΩN (k + 2))
    (hf : ∀ q < ΩN (k + 1), D + q ≤ f q) :
    D + ΩN (k + 1) ≤ floorJoin N k p f := by
  refine le_floorJoin ⟨hD, fun a ea pa ha_lt z hz hc => ?_⟩
  rcases lt_or_ge z D with hzD | hDz
  · refine ⟨0, (zero_le (a := p)).trans_lt pa, ?_⟩
    calc z < D := hzD
      _ = D + 0 := (add_zero D).symm
      _ ≤ f 0 := hf 0 (omegaN_pos (k + 1))
  · have hrem : z % ΩN (k + 1) < a := mod_omegaN_lt hkN ea ha_lt hc
    have hrem1 : z % ΩN (k + 1) + 1 < a := plus ea hrem (big ea)
    let q : O := z % ΩN (k + 1) + 1
    have hq_lt : q < ΩN (k + 1) := hrem1.trans ha_lt
    refine ⟨q, hrem1, ?_⟩
    have hle : z ≤ D + z % ΩN (k + 1) := le_add_mod_omegaN hDz hz
    calc z < z + 1 := lt_add_one z
      _ ≤ (D + z % ΩN (k + 1)) + 1 := add_le_add hle le_rfl
      _ = D + q := by rw [add_assoc]
      _ ≤ f q := hf q hq_lt

/-- Family of `.ask (newSlot (sig k))` trees built from a family `F` of branch functions. -/
def askFam {k : ℕ}
    (F : Fam ((sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1)))) :
    Fam (Tree (sig (k + 1))) :=
  fun w => ∃ g, F g ∧ w = .ask (newSlot (sig k)) g

/-- Branch family of `F` above floor `q`: all `g (cast _ x)` with `g ∈ F` and `q ≤ evalM k x`. -/
def branchFam {k : ℕ}
    (F : Fam ((sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1)))) (q : O) :
    Fam (Tree (sig (k + 1))) :=
  fun w => ∃ g, F g ∧ ∃ x : Tree (sig k), q ≤ evalM k x ∧
    w = g (cast (newSlot_get (sig k)).symm x)

/-- The floor profile `q ↦ strAtF N k hkN q (branchFam F q)` is monotone in `q`. -/
theorem branchFam_strAtF_monotone {N k : ℕ} (hkN : k < N)
    (F : Fam ((sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1)))) :
    Monotone (fun q => strAtF N k hkN q (branchFam F q)) := by
  intro q₁ q₂ hq
  calc strAtF N k hkN q₁ (branchFam F q₁)
      ≤ strAtF N k hkN q₁ (branchFam F q₂) :=
        strAtF_antitone hkN q₁ fun w ⟨g, hg, x, hx, hw⟩ => ⟨g, hg, x, hq.trans hx, hw⟩
    _ ≤ strAtF N k hkN q₂ (branchFam F q₂) :=
        strAtF_mono_q hkN hq (branchFam F q₂)

/-- Every branch family at floor `q` witnesses a `PartK` for `askFam F` at floor `q`. -/
theorem partK_askFam_branchFam {N k : ℕ} (hkN : k < N)
    (F : Fam ((sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1)))) (q : O) :
    PartK k (MTest N k hkN).r (MTest N k hkN).R (askFam F) q
      (strAtF N k hkN q (branchFam F q)) := by
  refine ⟨branchFam F q, multiStrongKF_strAtF hkN q (branchFam F q), ?_⟩
  rintro x hx _ ⟨g, hg, rfl⟩
  refine ⟨g (cast (newSlot_get (sig k)).symm x), ⟨g, hg, x, hx, rfl⟩, ?_⟩
  intro ds c q' hq' hc u hu
  rw [evalStage_ask_new]

/-- General family-level `.ask (newSlot (sig k))` floor-join soundness at arbitrary floor `p`:
`MultiStrongKF N k hkN p (floorJoin N k p (fun q => strAtF N k hkN q (branchFam F q))) (askFam F)`. -/
theorem multiStrongKF_askFam_floorJoin {N k : ℕ} (hkN : k < N) (p : O)
    (F : Fam ((sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1)))) :
    MultiStrongKF N k hkN p
      (floorJoin N k p (fun q => strAtF N k hkN q (branchFam F q)))
      (askFam F) := by
  have hbase : PartK k (MTest N k hkN).r (MTest N k hkN).R (askFam F) p (ΩN (k + 1)) :=
    ⟨askFam F, multiStrongKF_omegaN_all hkN p (askFam F),
      fun x _ v hv => ⟨v, hv, (MTest N k hkN).refl x v⟩⟩
  refine (MTest N k hkN).join ⟨p, le_rfl, ΩN (k + 1), hbase⟩ ?_
  intro a ea pa ha_lt z hz hc
  obtain ⟨q, qa, hzq⟩ := floorJoin_spec ea pa ha_lt hz hc
  exact ⟨q, qa, strAtF N k hkN q (branchFam F q), hzq, partK_askFam_branchFam hkN F q⟩

/-- `strAtF` lower bound for `askFam F` via `floorJoin` (`J`). -/
theorem floorJoin_le_strAtF_askFam {N k : ℕ} (hkN : k < N) (p : O)
    (F : Fam ((sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1)))) :
    floorJoin N k p (fun q => strAtF N k hkN q (branchFam F q)) ≤
      strAtF N k hkN p (askFam F) := by
  by_contra hlt
  push Not at hlt
  set γ : O := strAtF N k hkN p (askFam F) + 1
  have hγle : γ ≤ floorJoin N k p (fun q => strAtF N k hkN q (branchFam F q)) :=
    Order.add_one_le_of_lt hlt
  have hγlt : γ < ΩN (k + 2) :=
    plus (omegaN_succ_E (k + 1))
      (hlt.trans_le (floorJoin_le_omegaN N k p _))
      (big (omegaN_succ_E (k + 1)))
  have hle := (multiStrongKF_iff_le_strAtF hkN hγlt (askFam F)).mp
    (multiStrongKF_weaken (multiStrongKF_askFam_floorJoin hkN p F) le_rfl hγle)
  exact (lt_add_one (strAtF N k hkN p (askFam F))).not_ge hle

/-- Family-level `.ask (newSlot (sig k))` diagonalization at arbitrary floor `p`:
if every `q < ΩN (k + 1)` has `MultiStrongKF N k hkN q (D + q) (branchFam F q)` and
`D + ΩN (k + 1) < ΩN (k + 2)`, then `MultiStrongKF N k hkN p (D + ΩN (k + 1)) (askFam F)`. -/
theorem multiStrongKF_askFam_diag {N k : ℕ} (hkN : k < N) {p D : O}
    (hD : D + ΩN (k + 1) < ΩN (k + 2))
    (F : Fam ((sig (k + 1)).get (newSlot (sig k)) → Tree (sig (k + 1))))
    (hbr : ∀ q < ΩN (k + 1), MultiStrongKF N k hkN q (D + q) (branchFam F q)) :
    MultiStrongKF N k hkN p (D + ΩN (k + 1)) (askFam F) := by
  have hle : D + ΩN (k + 1) ≤
      floorJoin N k p (fun q => strAtF N k hkN q (branchFam F q)) := by
    refine add_omegaN_le_floorJoin hkN hD fun q hq => ?_
    have hDq : D + q < ΩN (k + 2) := ((add_lt_add_iff_left D).mpr hq).trans hD
    exact (multiStrongKF_iff_le_strAtF hkN hDq (branchFam F q)).mp (hbr q hq)
  exact multiStrongKF_weaken (multiStrongKF_askFam_floorJoin hkN p F) le_rfl hle

end HullFloorJoin

end LogicUnity.CrossRepo.ConeDownFamilyUnionJoin

#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.cofK_union_iff
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.baseK_empty
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.baseK_union
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.liftK_empty
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.liftK_union
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.extBodiesK_union
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.stage0_union
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.stageT_union
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.multiStrongKF_empty
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.multiStrongKF_union
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.multiStrongKF_biUnion_finset
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.strAtF_empty_eq
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.strAtF_union_eq_min
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.le_strAtF_biUnion_finset
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.multiStrongKF_succ
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.strAtF_succ_ge
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.multiStrongKF_lim_branch
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.multiStrongKF_algsK_i
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.floorJoin_min_eq_of_monotone
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.bill_floorJoin_le_floorJoin_bill
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.add_omegaN_le_floorJoin
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.branchFam_strAtF_monotone
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.multiStrongKF_askFam_floorJoin
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.floorJoin_le_strAtF_askFam
#print axioms LogicUnity.CrossRepo.ConeDownFamilyUnionJoin.multiStrongKF_askFam_diag
