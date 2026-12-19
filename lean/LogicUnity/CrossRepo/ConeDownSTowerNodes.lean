import LogicUnity.CrossRepo.ConeDownLaneSTower

/-!
# CONE Down (Level 2): `ConeDownLaneSTower` Union Closure, `SNodesB 0` / `SNodesT m 0`,
# Ask-Free Level-1 `nodesK`, and Exact Successor-Step Reduction

Advances `ROADMAP.md` Active Target 3 (`CONE`, Down direction, Level 2 — Step 2 of the `e0c361e`
hand-off) under the fresh module `LogicUnity.CrossRepo.ConeDownSTowerNodes`:

* **Section 1 (Empty, Monotonicity & Finite Union Closure for the `STest` Tower):**
  Proves `sCof_union_iff` and empty/subset/binary/finite-union closure for `sGround`, `gBodies`,
  `stage0S`, and `stT m` (all `m : ℕ`).
* **Section 2 (Unconditional Base Cases `SNodesB 0` and `SNodesT m 0`):**
  Proves the `gBodies` and `stT m` rise lemmas, `gBodiesRel_nodeB_zero_le_algsK_b`,
  `extStage0_algsK_b_one`, `sStageRel_succ_le_innerAlgK_i`, and the first unconditional cases
  of `ConeDownLaneSTower`'s measured iteration laws: `sNodesB_zero : SNodesB 0` and
  `sNodesT_zero (m : ℕ) : SNodesT m 0`.
* **Section 3 (Full Transfinite `nodesK` for Ask-Free Level-1 Trees):**
  Defines `AskFree1 : Tree (sig 1) → Prop` and `aboveAskFree1 (i : O)` and proves transfinite
  iteration for all ordinals `i : O` in both `gBodies` (`gBodies_nodes_askFree1`) and every stage
  `stT m` (`stT_nodes_askFree1`).
* **Section 4 (Unconditional Limit Closure & Exact Successor-Step Reduction):**
  Proves `sNodesB_limit` and `sNodesT_limit` unconditionally for `aboveS`, reducing
  `TopBridge 2 2 le_rfl ∧ L 2 < H 5` purely to the successor steps `SNodesB i → SNodesB (i + 1)`
  and `SNodesT m i → SNodesT m (i + 1)` for `i < ΩN 2` (`level_two_of_succ_steps`).
-/

namespace LogicUnity.CrossRepo.ConeDownSTowerNodes

open Ordinal
open Cardinal
open O6Gain2 (E ep plus pow big)
open O10Gain2 (dy)
open O13Gain2 (bill)
open LogicUnity.CrossRepo.DotConeOwnerComposition
open LogicUnity.CrossRepo.ConeBuchholzNCardinal
open LogicUnity.CrossRepo.ConeDownCrossLevelBridge
open LogicUnity.CrossRepo.ConeDownStrMVeblen
open LogicUnity.CrossRepo.ConeDownOpusObstruction
open LogicUnity.CrossRepo.ConeDownStrMTest
open LogicUnity.CrossRepo.ConeDownLaneSTower

private abbrev O := Ordinal.{0}

/-! ### Section 1: Empty, Monotonicity & Finite Union Closure for the `STest` Tower -/

section UnionClosure

/-- Empty family. -/
def famEmpty {α : Type} : Fam α := fun _ => False

/-- Binary union of families. -/
def famUnion {α : Type} (P Q : Fam α) : Fam α := fun x => P x ∨ Q x

/-- Finite indexed union of families. -/
def famBiUnion {α ι : Type} (s : Finset ι) (F : ι → Fam α) : Fam α :=
  fun x => ∃ i ∈ s, F i x

/-- Subset monotonicity for any `STest`. -/
theorem sTest_mono_fam {α : Type} (A : STest α) {p t : O} {P Q : Fam α}
    (hsub : ∀ x, Q x → P x) (h : A.R p t P) : A.R p t Q :=
  A.project h (fun x _ v hv => ⟨v, hsub v hv, A.refl x v⟩)

/-- `SCof` distributes over binary unions of operator families. -/
theorem sCof_union_iff {G₁ G₂ : Fam (U (sig 1))} {a : O} :
    SCof (famUnion G₁ G₂) a ↔ SCof G₁ a ∨ SCof G₂ a := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨h₁, h₂⟩
    unfold SCof at h₁ h₂
    push Not at h₁ h₂
    obtain ⟨y₁, hy₁, h₁⟩ := h₁
    obtain ⟨y₂, hy₂, h₂⟩ := h₂
    obtain ⟨g, hg, x, hx, hlt⟩ := h (max y₁ y₂) (max_lt hy₁ hy₂)
    rcases hg with hg₁ | hg₂
    · exact (h₁ g hg₁ x ((le_max_left y₁ y₂).trans hx)).not_gt hlt
    · exact (h₂ g hg₂ x ((le_max_right y₁ y₂).trans hx)).not_gt hlt
  · rintro (h₁ | h₂) y hy
    · obtain ⟨g, hg, x, hx, hlt⟩ := h₁ y hy
      exact ⟨g, Or.inl hg, x, hx, hlt⟩
    · obtain ⟨g, hg, x, hx, hlt⟩ := h₂ y hy
      exact ⟨g, Or.inr hg, x, hx, hlt⟩

theorem sGround_empty (p t : O) : sGround.R p t famEmpty :=
  ⟨fun _ h => False.elim h,
   fun _ h => False.elim h,
   fun a pa _ hc => by
     obtain ⟨_, hg, _⟩ := hc p pa
     exact False.elim hg⟩

theorem sGround_union {p t : O} {G₁ G₂ : Fam (U (sig 1))}
    (h₁ : sGround.R p t G₁) (h₂ : sGround.R p t G₂) :
    sGround.R p t (famUnion G₁ G₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro g (hg | hg)
    · exact h₁.1 hg
    · exact h₂.1 hg
  · rintro g (hg | hg) x hx hx_lt
    · exact h₁.2.1 hg hx hx_lt
    · exact h₂.2.1 hg hx hx_lt
  · intro a pa ha hc
    rcases sCof_union_iff.mp hc with hc₁ | hc₂
    · exact h₁.2.2 pa ha hc₁
    · exact h₂.2.2 pa ha hc₂

theorem sGround_biUnion_finset {ι : Type} [DecidableEq ι] (s : Finset ι) {p t : O}
    {F : ι → Fam (U (sig 1))} (h : ∀ i ∈ s, sGround.R p t (F i)) :
    sGround.R p t (famBiUnion s F) := by
  induction s using Finset.induction_on with
  | empty =>
    exact sTest_mono_fam sGround (fun _ ⟨_, hi, _⟩ => by simp at hi) (sGround_empty p t)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine sTest_mono_fam sGround ?_ (sGround_union h1 h2)
    rintro x ⟨i, hi, hix⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hix
    · exact Or.inr ⟨i, his, hix⟩

theorem gBodies_empty (p t : O) : gBodies.R p t famEmpty := by
  intro q v G _ _ _
  refine sTest_mono_fam sGround ?_ (sGround_empty q (bill v t))
  rintro _ ⟨_, _, _, hc, _⟩
  exact False.elim hc

theorem gBodies_union {p t : O} {K₁ K₂ : Fam (C (sig 1))}
    (h₁ : gBodies.R p t K₁) (h₂ : gBodies.R p t K₂) :
    gBodies.R p t (famUnion K₁ K₂) := by
  intro q v G pq hG dG
  refine sTest_mono_fam sGround ?_ (sGround_union (h₁ pq hG dG) (h₂ pq hG dG))
  rintro _ ⟨g, hg, c, hc₁ | hc₂, rfl⟩
  · exact Or.inl ⟨g, hg, c, hc₁, rfl⟩
  · exact Or.inr ⟨g, hg, c, hc₂, rfl⟩

theorem gBodies_biUnion_finset {ι : Type} [DecidableEq ι] (s : Finset ι) {p t : O}
    {F : ι → Fam (C (sig 1))} (h : ∀ i ∈ s, gBodies.R p t (F i)) :
    gBodies.R p t (famBiUnion s F) := by
  induction s using Finset.induction_on with
  | empty =>
    exact sTest_mono_fam gBodies (fun _ ⟨_, hi, _⟩ => by simp at hi) (gBodies_empty p t)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine sTest_mono_fam gBodies ?_ (gBodies_union h1 h2)
    rintro x ⟨i, hi, hix⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hix
    · exact Or.inr ⟨i, his, hix⟩

theorem stT_empty : ∀ (m : ℕ) (p t : O), (stT m).R p t famEmpty
  | 0, p, t => by
    intro q v K _ _ _
    refine sTest_mono_fam gBodies ?_ (gBodies_empty q (bill v t))
    rintro _ ⟨_, _, _, hT, _⟩
    exact False.elim hT
  | m + 1, p, t => by
    intro q v G _ _
    refine sTest_mono_fam (stT m) ?_ (stT_empty m q (bill v t))
    rintro _ ⟨_, _, _, hT, _⟩
    exact False.elim hT

theorem stT_union : ∀ (m : ℕ) {p t : O} {P₁ P₂ : Fam (Tree (sig 2))},
    (stT m).R p t P₁ → (stT m).R p t P₂ → (stT m).R p t (famUnion P₁ P₂)
  | 0, _, _, _, _, h₁, h₂ => by
    intro q v K pq hK dK
    refine sTest_mono_fam gBodies ?_ (gBodies_union (h₁ pq hK dK) (h₂ pq hK dK))
    rintro _ ⟨c, hc, T, hT₁ | hT₂, rfl⟩
    · exact Or.inl ⟨c, hc, T, hT₁, rfl⟩
    · exact Or.inr ⟨c, hc, T, hT₂, rfl⟩
  | m + 1, _, _, _, _, h₁, h₂ => by
    intro q v G pq dG
    refine sTest_mono_fam (stT m) ?_ (stT_union m (h₁ pq dG) (h₂ pq dG))
    rintro _ ⟨a, ha, T, hT₁ | hT₂, rfl⟩
    · exact Or.inl ⟨a, ha, T, hT₁, rfl⟩
    · exact Or.inr ⟨a, ha, T, hT₂, rfl⟩

theorem stT_biUnion_finset (m : ℕ) {ι : Type} [DecidableEq ι] (s : Finset ι) {p t : O}
    {F : ι → Fam (Tree (sig 2))} (h : ∀ i ∈ s, (stT m).R p t (F i)) :
    (stT m).R p t (famBiUnion s F) := by
  induction s using Finset.induction_on with
  | empty =>
    exact sTest_mono_fam (stT m) (fun _ ⟨_, hi, _⟩ => by simp at hi) (stT_empty m p t)
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine sTest_mono_fam (stT m) ?_ (stT_union m h1 h2)
    rintro x ⟨i, hi, hix⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Or.inl hix
    · exact Or.inr ⟨i, his, hix⟩

end UnionClosure

/-! ### Section 2: Unconditional Base Cases `SNodesB 0` and `SNodesT m 0` -/

section BaseCases

private theorem algsK_one_eq' :
    algsK 1 = reqAlgs ⟨0, by simp [sig, extend]⟩
      ((canonEnv 1).R.liftReply ⟨0, by simp [sig, extend]⟩) (nodeAlgs (sig 1)) := by
  have halg : algsK 1 = (canonEnv 1).R.alg ⟨0, by simp [sig, extend]⟩ := rfl
  rw [halg, Ready.alg]
  have hform : (canonEnv 1).G.form ⟨0, by simp [sig, extend]⟩ = none := rfl
  split
  · rfl
  · rename_i j hj
    rw [hform] at hj
    exact absurd hj (by simp)

private theorem algsK_one_b_suc (c : C (sig 1)) (y : Tree (sig 1)) :
    (algsK 1).b c (.s y) = fun g x => .lim fun n => dy (fun e => (algsK 1).b e y) c n g x := by
  rw [algsK_one_eq']; rfl

private theorem algsK_one_b_lim (c : C (sig 1)) (f : ℕ → Tree (sig 1)) :
    (algsK 1).b c (.lim f) = fun g x => .lim fun n => (algsK 1).b c (f n) g x := by
  rw [algsK_one_eq']; rfl

private theorem innerAlgK_one_i_suc (d t : Tree (sig 2)) :
    (innerAlgK 1).i d (.s t) = .lim (dy (fun u => (innerAlgK 1).i u t) d) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem innerAlgK_one_i_lim (d : Tree (sig 2)) (f : ℕ → Tree (sig 2)) :
    (innerAlgK 1).i d (.lim f) = .lim fun n => (innerAlgK 1).i d (f n) := by
  unfold innerAlgK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem algsK_two_i_suc (a b : Tree (sig 2)) :
    (algsK 2).i a (.s b) = .lim (dy (fun e => (algsK 2).i e b) a) := by
  unfold algsK boundedAlgs
  split
  · rfl
  · rw [Ready.alg]; rfl

private theorem evalM_evalStage_nodeB_zero_le_nodeB_fix
    {ds : List (Tree (sig 1))} {c₀ : C (sig 0)} {u₀ : U (sig 0)} {x : Tree (sig 0)}
    (t₀ : Tree (sig 1)) :
    ∀ {c : C (sig 1)},
      (∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x)) →
      ∀ {g : U (sig 1)},
        (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
        ∀ (v : Tree (sig 1)),
          evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
            evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c t₀ g v) x) := by
  induction t₀ with
  | z => intro _ _ _ _ _; exact le_rfl
  | s t₀ ih =>
    intro c hc g hg v
    have hc1 : ∀ g₁, (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c t₀ g₁ w) x) :=
      fun g₁ hg₁ w => (hc g₁ hg₁ w).trans (ConeDownUnrestrictedPsi2.evalM_evalStage_nodeB_gt t₀ hc hg₁ w)
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (nodeB (nodeB c t₀) t₀ g v) x) :=
      (ih hc hg v).trans
        ((ConeDownUnrestrictedPsi2.evalM_evalStage_nodeB_gt .z hc1 hg v).le.trans (ih hc1 hg v))
    have hdy : dy (fun e => nodeB e t₀) c 1 = nodeB (nodeB c t₀) t₀ := rfl
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => nodeB e t₀) c (n + 1) g v) x)) 0)
  | lim f ih =>
    intro c hc g hg v
    conv_rhs => rw [nodeB, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hc hg v).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c (f (n + 1)) g v) x)) 0)
  | ask i f ih =>
    intro c hc g hg v
    have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
    subst heq
    conv_rhs => rw [nodeB, evalStage_ask_new]
    exact ih _ hc hg v

private theorem evalM_evalStage_nodeB_zero_le_foldReqB_fix
    {ds : List (Tree (sig 1))} {c₀ : C (sig 0)} {u₀ : U (sig 0)} {x : Tree (sig 0)}
    (i : Fin (sig 1).length) (H : (sig 1).get i → C (sig 1) → C (sig 1))
    (hH : ∀ z c,
      (∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x)) →
      ∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
      ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (H z c g v) x))
    (t₀ : Tree (sig 1)) :
    ∀ {c : C (sig 1)},
      (∀ g, (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
        ∀ v, evalM 0 (evalStage 0 ds c₀ u₀ (g v) x) < evalM 0 (evalStage 0 ds c₀ u₀ (c g v) x)) →
      ∀ {g : U (sig 1)},
        (∀ v, evalM 0 (evalStage 0 ds c₀ u₀ v x) < evalM 0 (evalStage 0 ds c₀ u₀ (g v) x)) →
        ∀ (v : Tree (sig 1)),
          evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
            evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB i H c t₀ g v) x) := by
  induction t₀ with
  | z =>
    intro c hc g hg v
    have heq : i = newSlot (sig 0) := eq_newSlot_of_not_old i (by simp [sig])
    subst heq
    rw [foldReqB, evalStage_ask_new]
    exact hH _ c hc g hg v
  | s t₀ ih =>
    intro c hc g hg v
    have hc1 : ∀ g₁, (∀ w, evalM 0 (evalStage 0 ds c₀ u₀ w x) < evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x)) →
        ∀ w, evalM 0 (evalStage 0 ds c₀ u₀ (g₁ w) x) < evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB i H c t₀ g₁ w) x) :=
      fun g₁ hg₁ w => (hc g₁ hg₁ w).trans
        ((ConeDownUnrestrictedPsi2.evalM_evalStage_nodeB_gt .z hc hg₁ w).trans_le (ih hc hg₁ w))
    have hstep : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) x) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB i H (foldReqB i H c t₀) t₀ g v) x) :=
      (ih hc hg v).trans
        ((ConeDownUnrestrictedPsi2.evalM_evalStage_nodeB_gt .z hc1 hg v).le.trans (ih hc1 hg v))
    have hdy : dy (fun e => foldReqB i H e t₀) c 1 = foldReqB i H (foldReqB i H c t₀) t₀ := rfl
    conv_rhs => rw [foldReqB, evalStage_lim, evalM_lim_tree]
    exact hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (dy (fun e => foldReqB i H e t₀) c (n + 1) g v) x)) 0)
  | lim f ih =>
    intro c hc g hg v
    conv_rhs => rw [foldReqB, evalStage_lim, evalM_lim_tree]
    exact (ih 1 hc hg v).trans
      (Ordinal.le_iSup (fun n => evalM 0 (evalStage 0 ds c₀ u₀ (foldReqB i H c (f (n + 1)) g v) x)) 0)
  | ask j f ih =>
    intro c hc g hg v
    have heq : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
    subst heq
    conv_rhs => rw [foldReqB, evalStage_ask_new]
    exact ih _ hc hg v

/-- For any globally extensive body `c` and any `y : Tree (sig 1)`, `(algsK 1).b c y`
dominates `nodeB c .z` in `gBodiesRel`. -/
theorem gBodiesRel_nodeB_zero_le_algsK_b {c : C (sig 1)} (hc : GExt c)
    (x y : Tree (sig 1)) :
    gBodiesRel x (nodeB c .z) ((algsK 1).b c y) := by
  intro g hg _ w ds c₀ r hx hc₀ u₀ hu₀
  rw [algsK_one_eq']
  dsimp only [reqAlgs, nodeAlgs]
  exact evalM_evalStage_nodeB_zero_le_foldReqB_fix ⟨0, by simp [sig, extend]⟩ _
    (fun _ _ hc' _ hg' v => evalM_evalStage_nodeB_zero_le_nodeB_fix _ hc' hg' v)
    y (hc ds c₀ r w hx hc₀ u₀ hu₀) (hg ds c₀ r w hx hc₀ u₀ hu₀) x

/-- `(algsK 1).b c y` preserves `GExt` for every `y : Tree (sig 1)`. -/
theorem extStage0_algsK_b_one {c : C (sig 1)} (hc : GExt c) (y : Tree (sig 1)) :
    GExt ((algsK 1).b c y) := by
  intro ds c₀ r w hx hc₀ u₀ hu₀ g hg v
  have hc' := hc ds c₀ r w hx hc₀ u₀ hu₀
  have h1 : evalM 0 (evalStage 0 ds c₀ u₀ (c g v) w) <
      evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) w) :=
    ConeDownUnrestrictedPsi2.evalM_evalStage_nodeB_gt .z hc' hg v
  have h2 : evalM 0 (evalStage 0 ds c₀ u₀ (nodeB c .z g v) w) ≤
      evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c y g v) w) := by
    rw [algsK_one_eq']
    dsimp only [reqAlgs, nodeAlgs]
    exact evalM_evalStage_nodeB_zero_le_foldReqB_fix ⟨0, by simp [sig, extend]⟩ _
      (fun _ _ hc'' _ hg'' v' => evalM_evalStage_nodeB_zero_le_nodeB_fix _ hc'' hg'' v')
      y hc' hg v
  exact (hc' g hg v).trans (h1.trans_le h2)

/-- Successor rise rule (`t ↦ t + 1`) for `gBodies` on globally extensive body families. -/
theorem gBodies_rise {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c)
    (s : C (sig 1) → C (sig 1))
    (sel : ∀ x g c n, IncStage 0 g → IncStageAt (sVal x) g →
      sGroundRel x (dy c g (n + 1)) (s c g))
    (d : gBodies.R p t K) :
    gBodies.R p (t + 1) (fun v => ∃ c, K c ∧ v = s c) := by
  intro q v G pq hG r
  rw [bill, opow_add_one]
  have aux (j : ℕ) : ∃ H, (∀ g, H g → IncStage 0 g) ∧
      sGround.R q (v + ω ^ t * (j : O)) H ∧
      ∀ g, G g → ∀ c, K c → H (c^[j] g) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, add_zero]
      exact ⟨G, hG, r, fun _ hg _ _ => hg⟩
    | succ j ih =>
      obtain ⟨H, hH_inc, rH, hH⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨pair (fun g b => b g) H K, ?_, ?_, fun g hg c hc => ?_⟩
      · rintro _ ⟨g', hg', c', hc', rfl⟩
        exact ConeDownUnrestrictedPsi2.incStage_of_extStage0 (hK c' hc') (hH_inc g' hg')
      · simpa [bill] using d pq hH_inc rH
      · rw [Function.iterate_succ_apply']
        exact ⟨_, hH g hg c hc, c, hc, rfl⟩
  have sub (n : ℕ) : SPart sGround.r sGround.R
      (pair (fun g b => b g) G (fun v => ∃ c, K c ∧ v = s c))
      q (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
    obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
    refine ⟨H, rH, ?_⟩
    rintro x hx _ ⟨g, hg, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, hH g hg c hc, sel x g c n (hG g hg) (incStageAt_mono hx (r.1 hg))⟩
  refine sGround.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa _ z hz _
  have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
  obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
  have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
    hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
  exact ⟨q, qa, _, hj', sub j⟩

/-- **Unconditional base case `SNodesB 0`.** First proved case of `ConeDownLaneSTower.SNodesB`. -/
theorem sNodesB_zero : SNodesB 0 := by
  intro p t K hK d
  rw [opow_zero]
  have hr := gBodies_rise hK (fun c => nodeB c .z)
    (fun x g c n _ _ w ds c₀ r hx hc₀ u₀ hu₀ => by
      change evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (n + 1) x) w) ≤
        evalM 0 (evalStage 0 ds c₀ u₀ (.lim fun j => dy c g j x) w)
      rw [evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup (fun j => evalM 0 (evalStage 0 ds c₀ u₀ (dy c g (j + 1) x) w)) n)
    d
  apply gBodies.project hr
  rintro x _ _ ⟨c, hc, y, _, rfl⟩
  exact ⟨nodeB c .z, ⟨c, hc, rfl⟩, gBodiesRel_nodeB_zero_le_algsK_b (hK c hc) x y⟩

/-- Successor rise rule (`t ↦ t + 1`) at every stage `m` of `stT`. -/
theorem stT_rise : ∀ (m : ℕ) {p t : O} {P : Fam (Tree (sig 2))},
    (stT m).R p t P → (stT m).R p (t + 1) (fun v => ∃ a, P a ∧ v = .s a)
  | 0, p, t, P, d => by
    intro q v K pq hK r
    rw [bill, opow_add_one]
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
        gBodies.R q (v + ω ^ t * (j : O)) H ∧
        ∀ c, K c → ∀ a, P a → H ((fun e => readScoped (zeroK 1) e a)^[j] c) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, r, fun _ hc _ _ => hc⟩
      | succ j ih =>
        obtain ⟨H, hH_ext, rH, hH⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (readScoped (zeroK 1)) H P, ?_, d pq hH_ext rH, fun c hc a ha => ?_⟩
        · rintro _ ⟨c', hc', a', _, rfl⟩
          exact ConeDownUnrestrictedPsi2.extStage0_readScoped_one (hH_ext c' hc') a'
        · rw [Function.iterate_succ_apply']
          exact ⟨_, hH c hc a ha, a, ha, rfl⟩
    have sub (n : ℕ) : SPart gBodies.r gBodies.R
        (pair (readScoped (zeroK 1)) K (fun v => ∃ a, P a ∧ v = .s a))
        q (v + ω ^ t * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, _, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨_, hH c hc a ha, fun g _ _ w ds c₀ r₀ hx hc₀ u₀ hu₀ => ?_⟩
      rw [DotConeOwnerComposition.readScoped.eq_def]; dsimp only
      rw [evalStage_lim, evalM_lim_tree]
      exact Ordinal.le_iSup
        (fun j => evalM 0 (evalStage 0 ds c₀ u₀
          (dy (fun e => readScoped (zeroK 1) e a) c (j + 1) g x) w)) n
    refine gBodies.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa _ z hz _
    have hnorm := (isNormal_add_right v).comp (isNormal_mul_right (opow_pos t omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < v + ω ^ t * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨q, qa, _, hj', sub j⟩
  | m + 1, p, t, P, d =>
    sRise (stT m) (algsK 2).i Tree.s
      (fun x a b n => by
        rw [stT_r]
        intro ds c _ g _ _ w ds₀ c₀ r₀ _ _ u₀ _
        change evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => (algsK 2).i e b) a (n + 1)) x) w) ≤
          evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g ((algsK 2).i a (.s b)) x) w)
        rw [algsK_two_i_suc, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact Ordinal.le_iSup
          (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => (algsK 2).i e b) a (j + 1)) x) w)) n)
      d

/-- Level-0 `evalStage` strict progress of `.s t` over `t` through any `evalStage 1 ds c g · x`. -/
private theorem evalM_evalStage0_evalStage1_lt_succ
    {ds₀ : List (Tree (sig 1))} {c₀ : C (sig 0)} {u₀ : U (sig 0)} {w : Tree (sig 0)}
    {c : C (sig 1)}
    (hc : ∀ g, (∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ v w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w)) →
      ∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (c g v) w))
    {g : U (sig 1)}
    (hg : ∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ v w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (g v) w))
    (x : Tree (sig 1)) (ds : List (Tree (sig 2))) (t : Tree (sig 2)) :
    evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g t x) w) <
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s t) x) w) := by
  induction ds generalizing t with
  | nil =>
    change evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c t g x) w) <
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c (.s t) g x) w)
    have hc1 : ∀ g₁, (∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ v w) < evalM 0 (evalStage 0 ds₀ c₀ u₀ (g₁ v) w)) →
        ∀ v, evalM 0 (evalStage 0 ds₀ c₀ u₀ (g₁ v) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c t g₁ v) w) :=
      fun g₁ hg₁ v => (hc g₁ hg₁ v).trans
        ((lt_add_one _).trans_le
          (evalM_evalStage_readScoped_ge_pub ds₀ c₀ u₀ w t hc hg₁ v))
    have hstep : evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c t g x) w) + 1 ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) (readScoped (zeroK 1) c t) t g x) w) :=
      evalM_evalStage_readScoped_ge_pub ds₀ c₀ u₀ w t hc1 hg x
    have hdy : dy (fun e => readScoped (zeroK 1) e t) c 1 =
        readScoped (zeroK 1) (readScoped (zeroK 1) c t) t := rfl
    change evalM 0 (evalStage 0 ds₀ c₀ u₀ (readScoped (zeroK 1) c t g x) w) <
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (.lim fun n => dy (fun e => readScoped (zeroK 1) e t) c n g x) w)
    rw [evalStage_lim, evalM_lim_tree]
    exact (lt_add_one _).trans_le (hstep.trans (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (dy (fun e => readScoped (zeroK 1) e t) c (n + 1) g x) w)) 0))
  | cons d ds ih =>
    have hnodeI : ∀ (t₀ d₀ : Tree (sig 2)),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d₀ x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (nodeI d₀ t₀) x) w) := by
      intro t₀
      induction t₀ with
      | z => intro d₀; exact ih d₀
      | s t₀ iht =>
        intro d₀
        have hdy : dy (fun a => nodeI a t₀) d₀ 1 = nodeI (nodeI d₀ t₀) t₀ := rfl
        rw [nodeI, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact ((iht d₀).trans (iht (nodeI d₀ t₀))).trans_le (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun a => nodeI a t₀) d₀ (n + 1)) x) w)) 0)
      | lim f ihf =>
        intro d₀
        rw [nodeI, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact (ihf 1 d₀).trans_le (Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (nodeI d₀ (f (n + 1))) x) w)) 0)
      | ask i f ihf =>
        intro d₀
        rw [nodeI]
        by_cases hi : i.val < (sig 1).length
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          rw [evalStage_ask_old]
          have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
          subst hj
          rw [evalStage_ask_new]
          exact ihf _ d₀
        · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
          subst heq
          rw [evalStage_ask_new]
          exact ihf _ d₀
    have hfold : ∀ (r : Fin (sig 2).length)
        (H : (sig 2).get r → Tree (sig 2) → Tree (sig 2))
        (_hH : ∀ z d₀, evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d₀ x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (H z d₀) x) w))
        (t₀ d₀ : Tree (sig 2)),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d₀ x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (foldReqI r H d₀ t₀) x) w) := by
      intro r H hH t₀
      induction t₀ with
      | z =>
        intro d₀; rw [foldReqI]
        by_cases hr : r.val < (sig 1).length
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, r = oldSlot j := ⟨⟨r.val, hr⟩, Fin.ext rfl⟩
          rw [evalStage_ask_old]
          have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
          subst hj
          rw [evalStage_ask_new]
          exact hH _ d₀
        · have heq : r = newSlot (sig 1) := eq_newSlot_of_not_old r hr
          subst heq
          rw [evalStage_ask_new]
          exact hH _ d₀
      | s t₀ iht =>
        intro d₀
        have hdy : dy (fun a => foldReqI r H a t₀) d₀ 1 = foldReqI r H (foldReqI r H d₀ t₀) t₀ := rfl
        rw [foldReqI, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact ((iht d₀).trans (iht (foldReqI r H d₀ t₀))).trans_le (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun a => foldReqI r H a t₀) d₀ (n + 1)) x) w)) 0)
      | lim f ihf =>
        intro d₀
        rw [foldReqI, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact (ihf 1 d₀).trans_le (Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (foldReqI r H d₀ (f (n + 1))) x) w)) 0)
      | ask i f ihf =>
        intro d₀; rw [foldReqI]
        by_cases hi : i.val < (sig 1).length
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          rw [evalStage_ask_old]
          have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
          subst hj
          rw [evalStage_ask_new]
          exact ihf _ d₀
        · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
          subst heq
          rw [evalStage_ask_new]
          exact ihf _ d₀
    have hready : ∀ {G : Config (sig 2)} (R : Ready G) (r : Fin (sig 2).length)
        (t₀ d₀ : Tree (sig 2)),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d₀ x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((R.alg r).i d₀ t₀) x) w) := by
      intro G R r
      induction hrv : r.val using Nat.strong_induction_on generalizing r with
      | h m ihm =>
        intro t₀ d₀
        rw [Ready.alg]; simp only [reqAlgs]
        refine hfold r _ (fun z d₁ => ?_) t₀ d₀
        split
        · exact hnodeI (R.liftReply r z) d₁
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r j hj
          exact ihm j hjlt ⟨j, (R.wellTyped r j hj).trans r.isLt⟩ rfl (R.liftReply r z) d₁
    have hlt_i : ∀ d' t', evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d' x) w) <
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((algsK 2).i d' t') x) w) :=
      fun d' t' => hready (canonEnv 2).R (newSlot (sig 1)) t' d'
    have hstep : evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((algsK 2).i d t) x) w) <
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((algsK 2).i ((algsK 2).i d t) t) x) w) :=
      hlt_i ((algsK 2).i d t) t
    have hdy : dy (fun a => (algsK 2).i a t) d 1 = (algsK 2).i ((algsK 2).i d t) t := rfl
    change evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((algsK 2).i d t) x) w) <
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((algsK 2).i d (.s t)) x) w)
    rw [algsK_two_i_suc, evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact hstep.trans_le (hdy ▸ Ordinal.le_iSup
      (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g (dy (fun a => (algsK 2).i a t) d (n + 1)) x) w)) 0)

/-- Level-0 `evalStage` domination of `(innerAlgK 1).i a t` over `.s a` for any `a t : Tree (sig 2)`. -/
theorem sStageRel_succ_le_innerAlgK_i (x : Tree (sig 1)) (a t : Tree (sig 2)) :
    sStageRel x (.s a) ((innerAlgK 1).i a t) := by
  intro ds c hc g hg _ w ds₀ c₀ r hx hc₀ u₀ hu₀
  have hc' := hc ds₀ c₀ r w hx hc₀ u₀ hu₀
  have hg' := hg ds₀ c₀ r w hx hc₀ u₀ hu₀
  have hlt_s : ∀ d₀, evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d₀ x) w) <
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s d₀) x) w) :=
    fun d₀ => evalM_evalStage0_evalStage1_lt_succ hc' hg' x ds d₀
  have hgt_nodeI : ∀ (t₀ d₀ : Tree (sig 2)),
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d₀ x) w) <
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (nodeI d₀ t₀) x) w) := by
    intro t₀
    induction t₀ with
    | z => intro d₀; exact hlt_s d₀
    | s t₀ iht =>
      intro d₀
      have hdy : dy (fun e => nodeI e t₀) d₀ 1 = nodeI (nodeI d₀ t₀) t₀ := rfl
      rw [nodeI, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact ((iht d₀).trans (iht (nodeI d₀ t₀))).trans_le (hdy ▸ Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (dy (fun e => nodeI e t₀) d₀ (n + 1)) x) w)) 0)
    | lim f ihf =>
      intro d₀
      rw [nodeI, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 d₀).trans_le (Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (nodeI d₀ (f (n + 1))) x) w)) 0)
    | ask i f ihf =>
      intro d₀; rw [nodeI]
      by_cases hi : i.val < (sig 1).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
        subst hj; rw [evalStage_ask_new]; exact ihf _ d₀
      · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
        subst heq; rw [evalStage_ask_new]; exact ihf _ d₀
  have hle_nodeI : ∀ (t₀ d₀ : Tree (sig 2)),
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s d₀) x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (nodeI d₀ t₀) x) w) := by
    intro t₀
    induction t₀ with
    | z => intro _; exact le_rfl
    | s t₀ iht =>
      intro d₀
      have hdy : dy (fun e => nodeI e t₀) d₀ 1 = nodeI (nodeI d₀ t₀) t₀ := rfl
      rw [nodeI, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact ((iht d₀).trans (hgt_nodeI t₀ (nodeI d₀ t₀)).le).trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (dy (fun e => nodeI e t₀) d₀ (n + 1)) x) w)) 0)
    | lim f ihf =>
      intro d₀
      rw [nodeI, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 d₀).trans (Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (nodeI d₀ (f (n + 1))) x) w)) 0)
    | ask i f ihf =>
      intro d₀; rw [nodeI]
      by_cases hi : i.val < (sig 1).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
        subst hj; rw [evalStage_ask_new]; exact ihf _ d₀
      · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
        subst heq; rw [evalStage_ask_new]; exact ihf _ d₀
  have hle_fold : ∀ (r' : Fin (sig 2).length)
      (H : (sig 2).get r' → Tree (sig 2) → Tree (sig 2))
      (_hH_gt : ∀ z d₀, evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d₀ x) w) <
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (H z d₀) x) w))
      (_hH_le : ∀ z d₀, evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s d₀) x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (H z d₀) x) w))
      (t₀ d₀ : Tree (sig 2)),
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s d₀) x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (foldReqI r' H d₀ t₀) x) w) := by
    intro r' H hH_gt hH_le t₀
    have hgt_fold : ∀ (t₁ d₁ : Tree (sig 2)),
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g d₁ x) w) <
          evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (foldReqI r' H d₁ t₁) x) w) := by
      intro t₁
      induction t₁ with
      | z =>
        intro d₁; rw [foldReqI]
        by_cases hr' : r'.val < (sig 1).length
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, r' = oldSlot j := ⟨⟨r'.val, hr'⟩, Fin.ext rfl⟩
          rw [evalStage_ask_old]
          have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
          subst hj; rw [evalStage_ask_new]; exact hH_gt _ d₁
        · have heq : r' = newSlot (sig 1) := eq_newSlot_of_not_old r' hr'
          subst heq; rw [evalStage_ask_new]; exact hH_gt _ d₁
      | s t₁ iht =>
        intro d₁
        have hdy : dy (fun e => foldReqI r' H e t₁) d₁ 1 = foldReqI r' H (foldReqI r' H d₁ t₁) t₁ := rfl
        rw [foldReqI, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact ((iht d₁).trans (iht (foldReqI r' H d₁ t₁))).trans_le (hdy ▸ Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (dy (fun e => foldReqI r' H e t₁) d₁ (n + 1)) x) w)) 0)
      | lim f ihf =>
        intro d₁
        rw [foldReqI, evalStage_lim, evalStage_lim, evalM_lim_tree]
        exact (ihf 1 d₁).trans_le (Ordinal.le_iSup
          (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
            (evalStage 1 ds c g (foldReqI r' H d₁ (f (n + 1))) x) w)) 0)
      | ask i f ihf =>
        intro d₁; rw [foldReqI]
        by_cases hi : i.val < (sig 1).length
        · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
          rw [evalStage_ask_old]
          have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
          subst hj; rw [evalStage_ask_new]; exact ihf _ d₁
        · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
          subst heq; rw [evalStage_ask_new]; exact ihf _ d₁
    induction t₀ with
    | z =>
      intro d₀; rw [foldReqI]
      by_cases hr' : r'.val < (sig 1).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, r' = oldSlot j := ⟨⟨r'.val, hr'⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
        subst hj; rw [evalStage_ask_new]; exact hH_le _ d₀
      · have heq : r' = newSlot (sig 1) := eq_newSlot_of_not_old r' hr'
        subst heq; rw [evalStage_ask_new]; exact hH_le _ d₀
    | s t₀ iht =>
      intro d₀
      have hdy : dy (fun e => foldReqI r' H e t₀) d₀ 1 = foldReqI r' H (foldReqI r' H d₀ t₀) t₀ := rfl
      rw [foldReqI, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact ((iht d₀).trans (hgt_fold t₀ (foldReqI r' H d₀ t₀)).le).trans (hdy ▸ Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (dy (fun e => foldReqI r' H e t₀) d₀ (n + 1)) x) w)) 0)
    | lim f ihf =>
      intro d₀
      rw [foldReqI, evalStage_lim, evalStage_lim, evalM_lim_tree]
      exact (ihf 1 d₀).trans (Ordinal.le_iSup
        (fun n => evalM 0 (evalStage 0 ds₀ c₀ u₀
          (evalStage 1 ds c g (foldReqI r' H d₀ (f (n + 1))) x) w)) 0)
    | ask i f ihf =>
      intro d₀; rw [foldReqI]
      by_cases hi : i.val < (sig 1).length
      · obtain ⟨j, rfl⟩ : ∃ j : Fin (sig 1).length, i = oldSlot j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        rw [evalStage_ask_old]
        have hj : j = newSlot (sig 0) := eq_newSlot_of_not_old j (by simp [sig])
        subst hj; rw [evalStage_ask_new]; exact ihf _ d₀
      · have heq : i = newSlot (sig 1) := eq_newSlot_of_not_old i hi
        subst heq; rw [evalStage_ask_new]; exact ihf _ d₀
  have hle_ready : ∀ {G : Config (sig 2)} (R : Ready G) (r' : Fin (sig 2).length)
      (t₀ d₀ : Tree (sig 2)),
      evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s d₀) x) w) ≤
        evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((R.alg r').i d₀ t₀) x) w) := by
    intro G R r'
    induction hrv : r'.val using Nat.strong_induction_on generalizing r' with
    | h m ihm =>
      intro t₀ d₀
      rw [Ready.alg]; simp only [reqAlgs]
      refine hle_fold r' _ (fun z d₁ => ?_) (fun z d₁ => ?_) t₀ d₀
      · split
        · exact hgt_nodeI (R.liftReply r' z) d₁
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r' j hj
          exact (hlt_s d₁).trans_le
            (ihm j hjlt ⟨j, (R.wellTyped r' j hj).trans r'.isLt⟩ rfl (R.liftReply r' z) d₁)
      · split
        · exact hle_nodeI (R.liftReply r' z) d₁
        · rename_i j hj
          have hjlt : j < m := hrv ▸ R.wellTyped r' j hj
          exact ihm j hjlt ⟨j, (R.wellTyped r' j hj).trans r'.isLt⟩ rfl (R.liftReply r' z) d₁
  change evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g (.s a) x) w) ≤
    evalM 0 (evalStage 0 ds₀ c₀ u₀ (evalStage 1 ds c g ((innerAlgK 1).i a t) x) w)
  unfold innerAlgK boundedAlgs
  split
  · exact hle_nodeI t a
  · exact hle_ready (canonEnv 2).R _ t a

/-- **Unconditional base case `SNodesT m 0`.** First proved case of `ConeDownLaneSTower.SNodesT`. -/
theorem sNodesT_zero (m : ℕ) : SNodesT m 0 := by
  intro p t P d
  rw [opow_zero]
  apply (stT m).project (stT_rise m d)
  rintro x _ _ ⟨a, ha, y, _, rfl⟩
  refine ⟨.s a, ⟨a, ha, rfl⟩, ?_⟩
  rw [stT_r]
  exact sStageRel_succ_le_innerAlgK_i x a (weaken y)

end BaseCases

/-! ### Section 3: Full Transfinite `nodesK` for Ask-Free Level-1 Trees (`AskFree1`) -/

section AskFree1Nodes

/-- Ask-free level-1 trees (`Tree (sig 1)` built from `.z`, `.s`, `.lim` only). -/
inductive AskFree1 : Tree (sig 1) → Prop
  | z : AskFree1 .z
  | s {t} : AskFree1 t → AskFree1 (.s t)
  | lim {f} : (∀ n, AskFree1 (f n)) → AskFree1 (.lim f)

/-- Ask-free level-1 trees of `evalM 1` height at least `i`. -/
def aboveAskFree1 (i : O) : Fam (Tree (sig 1)) :=
  fun y => AskFree1 y ∧ i ≤ evalM 1 y

private theorem gBodiesRel_dy_algsK_b_le_of_askFree1 {i : O} {y : Tree (sig 1)}
    (haf : AskFree1 y) (hy : i < evalM 1 y) (c : C (sig 1)) (x : Tree (sig 1)) (n : ℕ) :
    ∃ w, aboveAskFree1 i w ∧
      gBodiesRel x (dy (fun e => (algsK 1).b e w) c (n + 1)) ((algsK 1).b c y) := by
  induction haf with
  | z =>
    rw [evalM_zero_tree] at hy
    exact False.elim ((not_lt_of_ge (zero_le (a := i))) hy)
  | s haf' _ =>
    rw [evalM_succ_tree] at hy
    refine ⟨_, ⟨haf', Order.lt_add_one_iff.mp hy⟩, ?_⟩
    intro g _ _ w ds c₀ r _ _ u₀ _
    rw [algsK_one_b_suc, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds c₀ u₀
        (dy (fun e => (algsK 1).b e _) c (j + 1) g x) w)) n
  | @lim f _ ih =>
    rw [evalM_lim_tree] at hy
    obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hy
    obtain ⟨w, hw, hle⟩ := ih (b + 1) hb
    refine ⟨w, hw, ?_⟩
    intro g hg hg' w₀ ds c₀ r hx hc₀ u₀ hu₀
    refine (hle g hg hg' w₀ ds c₀ r hx hc₀ u₀ hu₀).trans ?_
    rw [algsK_one_b_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds c₀ u₀ ((algsK 1).b c (f (j + 1)) g x) w₀)) b

/-- **Full transfinite `nodesK` for `gBodies` on ask-free level-1 trees**, for every ordinal `i : O`. -/
theorem gBodies_nodes_askFree1 (i : O) {p t : O} {K : Fam (C (sig 1))}
    (hK : ∀ c, K c → GExt c) (d : gBodies.R p t K) :
    gBodies.R p (t + ω ^ i) (pair (algsK 1).b K (aboveAskFree1 i)) := by
  induction i using Ordinal.limitRecOn generalizing K t with
  | zero =>
    refine sTest_mono_fam gBodies ?_ (sNodesB_zero hK d)
    rintro _ ⟨c, hc, y, _, rfl⟩
    exact ⟨c, hc, y, zero_le (a := sVal y), rfl⟩
  | add_one i ih =>
    rw [opow_add_one]
    have aux (j : ℕ) : ∃ H, (∀ c, H c → GExt c) ∧
        gBodies.R p (t + ω ^ i * (j : O)) H ∧
        ∀ c, K c → ∀ y, aboveAskFree1 i y → H ((fun e => (algsK 1).b e y)^[j] c) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨K, hK, d, fun _ hc _ _ => hc⟩
      | succ j ihj =>
        obtain ⟨H, hH_ext, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨pair (algsK 1).b H (aboveAskFree1 i), ?_, ih hH_ext rH, fun c hc y hy => ?_⟩
        · rintro _ ⟨c', hc', y', _, rfl⟩
          exact extStage0_algsK_b_one (hH_ext c' hc') y'
        · rw [Function.iterate_succ_apply']
          exact ⟨_, hH c hc y hy, y, hy, rfl⟩
    have sub (n : ℕ) : SPart gBodies.r gBodies.R
        (pair (algsK 1).b K (aboveAskFree1 (i + 1)))
        p (t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, _, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨c, hc, y, ⟨haf, hy⟩, rfl⟩
      have hlt : i < evalM 1 y := lt_of_lt_of_le (lt_add_one i) hy
      obtain ⟨w, hw, hle⟩ := gBodiesRel_dy_algsK_b_le_of_askFree1 haf hlt c x n
      exact ⟨_, hH c hc w hw, hle⟩
    refine gBodies.join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < t + ω ^ i * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨p, pa, _, hj', sub j⟩
  | limit i hi ih =>
    have sub (j : O) (hj : j < i) : SPart gBodies.r gBodies.R
        (pair (algsK 1).b K (aboveAskFree1 i)) p (t + ω ^ j) := by
      refine ⟨_, ih j hj hK d, ?_⟩
      rintro x _ _ ⟨c, hc, y, ⟨haf, hy⟩, rfl⟩
      exact ⟨_, ⟨c, hc, y, ⟨haf, hj.le.trans hy⟩, rfl⟩, gBodies.refl x _⟩
    refine gBodies.join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

private theorem sStageRel_dy_innerAlgK_le_of_askFree1 {i : O} {y : Tree (sig 1)}
    (haf : AskFree1 y) (hy : i < evalM 1 y) (a : Tree (sig 2)) (x : Tree (sig 1)) (n : ℕ) :
    ∃ w, aboveAskFree1 i w ∧
      sStageRel x (dy (fun e => (innerAlgK 1).i e (weaken w)) a (n + 1))
        ((innerAlgK 1).i a (weaken y)) := by
  induction haf with
  | z =>
    rw [evalM_zero_tree] at hy
    exact False.elim ((not_lt_of_ge (zero_le (a := i))) hy)
  | s haf' _ =>
    rw [evalM_succ_tree] at hy
    refine ⟨_, ⟨haf', Order.lt_add_one_iff.mp hy⟩, ?_⟩
    intro ds c _ g _ _ w₀ ds₀ c₀ r _ _ u₀ _
    change evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken _)) a (n + 1)) x) w₀) ≤
      evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (.s (weaken _))) x) w₀)
    rw [innerAlgK_one_i_suc, evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g (dy (fun e => (innerAlgK 1).i e (weaken _)) a (j + 1)) x) w₀)) n
  | @lim f _ ih =>
    rw [evalM_lim_tree] at hy
    obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hy
    obtain ⟨w, hw, hle⟩ := ih (b + 1) hb
    refine ⟨w, hw, ?_⟩
    intro ds c hc g hg hg' w₀ ds₀ c₀ r hx hc₀ u₀ hu₀
    refine (hle ds c hc g hg hg' w₀ ds₀ c₀ r hx hc₀ u₀ hu₀).trans ?_
    change evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (b + 1)))) x) w₀) ≤
      evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (.lim fun k => weaken (f k))) x) w₀)
    rw [innerAlgK_one_i_lim, evalStage_lim, evalStage_lim, evalM_lim_tree]
    exact Ordinal.le_iSup
      (fun j => evalM 0 (evalStage 0 ds₀ c₀ u₀
        (evalStage 1 ds c g ((innerAlgK 1).i a (weaken (f (j + 1)))) x) w₀)) b

/-- **Full transfinite `nodesK` at every stage `m` of `stT` on ask-free level-1 trees**,
for every ordinal `i : O`. -/
theorem stT_nodes_askFree1 (m : ℕ) (i : O) {p t : O} {P : Fam (Tree (sig 2))}
    (d : (stT m).R p t P) :
    (stT m).R p (t + ω ^ i)
      (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveAskFree1 i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    refine sTest_mono_fam (stT m) ?_ (sNodesT_zero m d)
    rintro _ ⟨a, ha, y, _, rfl⟩
    exact ⟨a, ha, y, zero_le (a := sVal y), rfl⟩
  | add_one i ih =>
    rw [opow_add_one]
    have aux (j : ℕ) : ∃ H, (stT m).R p (t + ω ^ i * (j : O)) H ∧
        ∀ a, P a → ∀ y, aboveAskFree1 i y →
          H ((fun e => (innerAlgK 1).i e (weaken y))^[j] a) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨P, d, fun _ ha _ _ => ha⟩
      | succ j ihj =>
        obtain ⟨H, rH, hH⟩ := ihj
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, ih rH, fun a ha y hy => ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨_, hH a ha y hy, y, hy, rfl⟩
    have sub (n : ℕ) : SPart (stT m).r (stT m).R
        (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveAskFree1 (i + 1)))
        p (t + ω ^ i * ((2 ^ (n + 1) : ℕ) : O)) := by
      obtain ⟨H, rH, hH⟩ := aux (2 ^ (n + 1))
      refine ⟨H, rH, ?_⟩
      rintro x _ _ ⟨a, ha, y, ⟨haf, hy⟩, rfl⟩
      have hlt : i < evalM 1 y := lt_of_lt_of_le (lt_add_one i) hy
      obtain ⟨w, hw, hle⟩ := sStageRel_dy_innerAlgK_le_of_askFree1 haf hlt a x n
      refine ⟨_, hH a ha w hw, ?_⟩
      rw [stT_r]
      exact hle
    refine (stT m).join ⟨p, le_rfl, _, sub 0⟩ ?_
    intro a _ pa _ z hz _
    have hnorm := (isNormal_add_right t).comp (isNormal_mul_right (opow_pos i omega0_pos))
    obtain ⟨j, hj⟩ := O11Gain2.dyCof hnorm hz
    have hj' : z < t + ω ^ i * ((2 ^ (j + 1) : ℕ) : O) :=
      hj.trans (hnorm.strictMono (by exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self j)))
    exact ⟨p, pa, _, hj', sub j⟩
  | limit i hi ih =>
    have sub (j : O) (hj : j < i) : SPart (stT m).r (stT m).R
        (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveAskFree1 i))
        p (t + ω ^ j) := by
      refine ⟨_, ih j hj d, ?_⟩
      rintro x _ _ ⟨a, ha, y, ⟨haf, hy⟩, rfl⟩
      exact ⟨_, ⟨a, ha, y, ⟨haf, hj.le.trans hy⟩, rfl⟩, (stT m).refl x _⟩
    refine (stT m).join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
    intro a _ pa _ z hz _
    obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

end AskFree1Nodes

/-! ### Section 4: Unconditional Limit Closure & Exact Successor-Step Reduction -/

section LimitAndReduction

/-- **Unconditional limit closure for `SNodesB`.** -/
theorem sNodesB_limit {i : O} (hi : Order.IsSuccLimit i) (ih : ∀ j < i, SNodesB j) :
    SNodesB i := by
  intro p t K hK d
  have sub (j : O) (hj : j < i) : SPart gBodies.r gBodies.R
      (pair (algsK 1).b K (aboveS i)) p (t + ω ^ j) := by
    refine ⟨_, ih j hj hK d, ?_⟩
    rintro x _ _ ⟨c, hc, y, hy, rfl⟩
    exact ⟨_, ⟨c, hc, y, hj.le.trans hy, rfl⟩, gBodies.refl x _⟩
  refine gBodies.join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
  exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

/-- **Unconditional limit closure for `SNodesT`.** -/
theorem sNodesT_limit (m : ℕ) {i : O} (hi : Order.IsSuccLimit i) (ih : ∀ j < i, SNodesT m j) :
    SNodesT m i := by
  intro p t P d
  have sub (j : O) (hj : j < i) : SPart (stT m).r (stT m).R
      (pair (fun a (y : Tree (sig 1)) => (innerAlgK 1).i a (weaken y)) P (aboveS i))
      p (t + ω ^ j) := by
    refine ⟨_, ih j hj d, ?_⟩
    rintro x _ _ ⟨a, ha, y, hy, rfl⟩
    exact ⟨_, ⟨a, ha, y, hj.le.trans hy, rfl⟩, (stT m).refl x _⟩
  refine (stT m).join ⟨p, le_rfl, _, sub 0 hi.pos⟩ ?_
  intro a _ pa _ z hz _
  obtain ⟨y, hy, b⟩ := O11Gain2.pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) hi.pos hz
  exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (hi.add_one_lt hy)⟩

/-- `SNodesB` below `Ω₂` reduces strictly to the successor step `SNodesB i → SNodesB (i + 1)`. -/
theorem sNodesB_all_of_succ (hsucc : ∀ i < ΩN 2, SNodesB i → SNodesB (i + 1)) :
    ∀ i < ΩN 2, SNodesB i := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro _; exact sNodesB_zero
  | add_one i ih =>
    intro hi
    have hi' : i < ΩN 2 := (lt_add_one i).trans hi
    exact hsucc i hi' (ih hi')
  | limit i hlim ih =>
    intro hi
    exact sNodesB_limit hlim (fun j hj => ih j hj (hj.trans hi))

/-- `SNodesT m` below `Ω₂` reduces strictly to the successor step `SNodesT m i → SNodesT m (i + 1)`. -/
theorem sNodesT_all_of_succ (m : ℕ) (hsucc : ∀ i < ΩN 2, SNodesT m i → SNodesT m (i + 1)) :
    ∀ i < ΩN 2, SNodesT m i := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => intro _; exact sNodesT_zero m
  | add_one i ih =>
    intro hi
    have hi' : i < ΩN 2 := (lt_add_one i).trans hi
    exact hsucc i hi' (ih hi')
  | limit i hlim ih =>
    intro hi
    exact sNodesT_limit m hlim (fun j hj => ih j hj (hj.trans hi))

/-- **Exact successor-step reduction for Level 2 of Down.**
Since `zero` and `limit` are discharged unconditionally above, `TopBridge 2 2 ∧ L 2 < H 5`
reduces strictly to the successor steps `SNodesB i → SNodesB (i + 1)` and
`SNodesT m i → SNodesT m (i + 1)` for `i < ΩN 2`. -/
theorem level_two_of_succ_steps
    (hB : ∀ i < ΩN 2, SNodesB i → SNodesB (i + 1))
    (hT : ∀ m, ∀ i < ΩN 2, SNodesT m i → SNodesT m (i + 1)) :
    TopBridge 2 2 le_rfl ∧ L 2 < H 5 :=
  level_two_of_nodes (sNodesB_all_of_succ hB) (fun m => sNodesT_all_of_succ m (hT m))

/-- Diagnostic witness of the `aboveS` floor phenomenon below `Ω₁`:
every level-1 tree (including `.z`) lies in `aboveS i` for all `i ≤ ΩN 1`, so `aboveS i`
coincides with `Set.univ` throughout `[0, ΩN 1]`. -/
theorem aboveS_eq_univ_of_le_omegaN_one {i : O} (hi : i ≤ ΩN 1) (y : Tree (sig 1)) :
    aboveS i y :=
  hi.trans (omegaN_one_le_sVal y)

end LimitAndReduction

#print axioms sCof_union_iff
#print axioms sGround_empty
#print axioms sGround_union
#print axioms sGround_biUnion_finset
#print axioms gBodies_empty
#print axioms gBodies_union
#print axioms gBodies_biUnion_finset
#print axioms stT_empty
#print axioms stT_union
#print axioms stT_biUnion_finset
#print axioms gBodiesRel_nodeB_zero_le_algsK_b
#print axioms extStage0_algsK_b_one
#print axioms gBodies_rise
#print axioms sNodesB_zero
#print axioms stT_rise
#print axioms sStageRel_succ_le_innerAlgK_i
#print axioms sNodesT_zero
#print axioms gBodies_nodes_askFree1
#print axioms stT_nodes_askFree1
#print axioms sNodesB_limit
#print axioms sNodesT_limit
#print axioms sNodesB_all_of_succ
#print axioms sNodesT_all_of_succ
#print axioms level_two_of_succ_steps
#print axioms aboveS_eq_univ_of_le_omegaN_one

end LogicUnity.CrossRepo.ConeDownSTowerNodes
