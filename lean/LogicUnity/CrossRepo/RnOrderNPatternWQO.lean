import LogicUnity.CrossRepo.RnPatternWQODichotomy
import LogicUnity.CrossRepo.RnRespectingForestWQO
import R1Calculator

/-!
# Complete Order-`n` Pattern WQO/Non-WQO Classification Under Exact Embeddings and Coverings, Plus `Fin L`-Labeled Order-1 Exact-Embedding and Order-2 Covering WQO

Component 5 of the I-1 programme (*WQO under coverings & concrete mathematical incompleteness*).

Extends `RnRespectingForestWQO` (A-R1135) and `RnPatternWQODichotomy` (A-R1148) to give the
complete sharp WQO classification across **all** orders `n : ℕ` for both coverings (`CodeCoversN n`)
and exact embeddings (`CodeEmbN n`), together with `Fin L`-labeled (marked/pointed) generalizations:

1. **Exact `GTree` Forest Transfer (`tree_gEmb_exact_transfer`, `forest_gEmb_exact_transfer`):**
   Upgrades `RnRespectingForestWQO.forest_gEmb_transfer` so that `List.SublistForall₂ (GEmb Empty.elim)`
   on `≤₁`-respecting forests produces a strictly monotone, label-preserving, gap-preserving map `g`
   that is **exact on `rel · 1`** (`rel c 1 x y ↔ rel d 1 (g x) (g y)` in both directions).

2. **`Fin L`-Labeled Order-1 Exact-Embedding WQO (`pattern1_labeled_wqo_emb`, `pattern1_wqo_emb`):**
   - For every `L : ℕ`, ALL `Fin L`-labeled valid order-1 patterns (`pattern 1 c`) are WQO under
     label-preserving exact embeddings (`LabeledCodeEmbN 1 L`), with no depth bound.
   - Specializing to `L = 1` gives `pattern1_wqo_emb`, `ii4_pattern1_emb`, and
     `pattern1_wqo_emb_value` (simultaneous monotonicity of `valueIs rows 1` in every pure-`R₁`
     presentation and of `canonicalValue 1`).

3. **`Fin L`-Labeled Bounded-`<₂`-Depth Order-2 Covering-WQO (`pattern2_labeled_boundedDepth_wqo_covers`):**
   - Using the lexicographic `(depth2, label) ↦ depth2 * L + label` encoding into `GTree (k * L) Empty`,
     for every `k L : ℕ`, ALL `Fin L`-labeled valid order-2 patterns with `∀ i < size c, depth2 c i < k`
     are WQO under label-preserving order-2 coverings that are simultaneously **exact on `rel · 1`**
     (`LabeledCodeCovers2Exact1 L`, implying `LabeledCodeCoversN 2 L`).
   - Specializes to pointed/marked bounded-depth order-2 patterns (`L = 2`).
   - *Honest scope caveat:* The single-chain unbounded-depth trick of Carlson (2016) Thm 4.1
     (`pattern2_wqo` for `L = 1`) does not directly lift to `L ≥ 2` without BQO / `ω`-gap-condition,
     so the `Fin L`-labeled order-2 theorem retains the `<₂`-depth bound `k`.

4. **General Order-`n` Non-WQO Lifting (`liftCodeN`, `patternN_not_wqo_emb`, `patternN_height1_not_wqo_covers`):**
   - `liftCodeN m n c` lifts any valid order-`m` code (`m ≤ n`) to a valid order-`n` code with
     trivial higher relations `rel k i j ↔ i = j` (`m < k ≤ n`), reflecting both unordered coverings
     and unordered exact embeddings.
   - For all `n ≥ 2`, valid order-`n` patterns are NOT WQO under `CodeEmbN n` (nor `CodeEmbUnordered n`).
   - For all `n ≥ 3`, valid order-`n` patterns of `<₃`-height ≤ 1 are NOT WQO under `CodeCoversN n`
     (nor `CodeCoversUnordered n`).

5. **Complete Sharp Classification Across All Orders `n : ℕ` (`ii4_coversN_iff`, `ii4_embN_iff`):**
   - `OriginalProblems.Patterns.ii4 n (fun _ => True) (CodeCoversN n) ↔ n ≤ 2`.
   - `OriginalProblems.Patterns.ii4 n (fun _ => True) (CodeEmbN n) ↔ n ≤ 1`.

6. **Concrete `< ε₀` Verification via `R1Calculator` (`by decide`)** corroborating `<₁`-reach below `ε₀`.
-/

namespace LogicUnity.CrossRepo.RnOrderNPatternWQO

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnRespectingForestWQO
open LogicUnity.CrossRepo.RnPatternWQODichotomy
open Proofs.N61

/-! ### 1. Exact `GTree` Forest Transfer (`rel · 1` Preserved and Reflected) -/

section ExactForestTransfer

private theorem sublistForall₂_match' {β : Type*} {R : β → β → Prop} {P Q : ℕ → β → Prop}
    {xs ys : List ℕ} {ts us : List β}
    (hxs : xs.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·))
    (hP : List.Forall₂ P xs ts) (hQ : List.Forall₂ Q ys us)
    (hsub : List.SublistForall₂ R ts us) :
    ∃ φ : ℕ → ℕ,
      (∀ x ∈ xs, φ x ∈ ys) ∧
      (∀ x ∈ xs, ∃ t u, u ∈ us ∧ P x t ∧ Q (φ x) u ∧ R t u) ∧
      (∀ x₁ ∈ xs, ∀ x₂ ∈ xs, x₁ < x₂ → φ x₁ < φ x₂) := by
  induction hsub generalizing xs ys with
  | nil =>
    cases hP
    exact ⟨id, by simp, by simp, by simp⟩
  | @cons t u ts' us' htu hsub' ih =>
    cases hP with
    | cons hxP hP' =>
      cases hQ with
      | cons hyQ hQ' =>
        rename_i x xs' y ys'
        have ⟨hxs_hd, hxs_tl⟩ := List.pairwise_cons.mp hxs
        have ⟨hys_hd, hys_tl⟩ := List.pairwise_cons.mp hys
        obtain ⟨φ', hmem', hrel', hmono'⟩ := ih hxs_tl hys_tl hP' hQ'
        refine ⟨fun a => if a = x then y else φ' a, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · simp
          · have hne : a ≠ x := by have := hxs_hd a ha'; omega
            simp only [if_neg hne]; exact List.mem_cons_of_mem _ (hmem' a ha')
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨t, u, List.mem_cons_self, hxP, by simpa using hyQ, htu⟩
          · have hne : a ≠ x := by have := hxs_hd a ha'; omega
            simp only [if_neg hne]
            obtain ⟨t', u', hu', hp', hq', hr'⟩ := hrel' a ha'
            exact ⟨t', u', List.mem_cons_of_mem _ hu', hp', hq', hr'⟩
        · intro a₁ ha₁ a₂ ha₂ hlt
          rcases List.mem_cons.mp ha₁ with rfl | ha₁'
          · rcases List.mem_cons.mp ha₂ with rfl | ha₂'
            · omega
            · have hne : a₂ ≠ a₁ := by omega
              simp only [↓reduceIte, if_neg hne]; exact hys_hd _ (hmem' a₂ ha₂')
          · rcases List.mem_cons.mp ha₂ with rfl | ha₂'
            · have := hxs_hd a₁ ha₁'; omega
            · have hne1 : a₁ ≠ x := by have := hxs_hd a₁ ha₁'; omega
              have hne2 : a₂ ≠ x := by have := hxs_hd a₂ ha₂'; omega
              simp only [if_neg hne1, if_neg hne2]; exact hmono' a₁ ha₁' a₂ ha₂' hlt
  | @cons_right u ts' us' hsub' ih =>
    cases hQ with
    | cons hyQ hQ' =>
      have ⟨_, hys_tl⟩ := List.pairwise_cons.mp hys
      obtain ⟨φ', hmem', hrel', hmono'⟩ := ih hxs hys_tl hP hQ'
      exact ⟨φ', fun a ha => List.mem_cons_of_mem _ (hmem' a ha),
        fun a ha => by
          obtain ⟨t', u', hu', hp', hq', hr'⟩ := hrel' a ha
          exact ⟨t', u', List.mem_cons_of_mem _ hu', hp', hq', hr'⟩,
        hmono'⟩

private theorem forall₂_exists_of_mem_right' {α β : Type*} {P : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ P xs ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, P x y := by
  induction h with
  | nil => cases hy
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨x, hx, hpx⟩ := ih hy'
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

/-- **Tree-level exact transfer from `GEmb` to a gap-preserving, `rel · 1`-exact subtree embedding.** -/
theorem tree_gEmb_exact_transfer {c d k : ℕ} (hc : pattern 1 c) (hd : pattern 1 d)
    {labc labd : ℕ → Fin k} {i j : ℕ} {t u : GTree k Empty}
    (ht : IsTreeOf c k labc i t) (hu : IsTreeOf d k labd j u)
    (hemb : GEmb Empty.elim t u) :
    ∃ g : ℕ → ℕ,
      (g i < size d ∧ rel d 1 j (g i)) ∧
      (∀ x < size c, rel c 1 i x → g x < size d ∧ rel d 1 (g i) (g x)) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 i y → x < y → g x < g y) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 i y → (rel c 1 x y ↔ rel d 1 (g x) (g y))) ∧
      (∀ x < size c, rel c 1 i x → labd (g x) = labc x) ∧
      (∀ m < size d, rel d 1 j m → rel d 1 m (g i) → labc i ≤ labd m) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 x y →
        ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
          ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
  classical
  have aux : ∀ n (i j : ℕ) (t u : GTree k Empty), u.size ≤ n →
      IsTreeOf c k labc i t → IsTreeOf d k labd j u → GEmb Empty.elim t u →
      ∃ g : ℕ → ℕ,
        (g i < size d ∧ rel d 1 j (g i)) ∧
        (∀ x < size c, rel c 1 i x → g x < size d ∧ rel d 1 (g i) (g x)) ∧
        (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 i y → x < y → g x < g y) ∧
        (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 i y → (rel c 1 x y ↔ rel d 1 (g x) (g y))) ∧
        (∀ x < size c, rel c 1 i x → labd (g x) = labc x) ∧
        (∀ m < size d, rel d 1 j m → rel d 1 m (g i) → labc i ≤ labd m) ∧
        (∀ x < size c, ∀ y < size c, rel c 1 i x → rel c 1 x y →
          ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
            ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
    intro n
    induction n with
    | zero => intro _ _ _ u hu _ _ _; exact absurd u.size_pos (by omega)
    | succ n ih =>
      intro i j t u husz ht hu hemb
      cases ht with
      | mk _ hi chi ts hchi_s hchi_m hts =>
        cases hu with
        | mk _ hj chj us hchj_s hchj_m hus =>
          generalize hl1 : labc i = l1 at hemb
          generalize hl2 : labd j = l2 at hemb
          cases hemb with
          | diveNode hle hu_mem hemb' =>
            rename_i uc
            obtain ⟨b, hb_mem, hub⟩ := forall₂_exists_of_mem_right' hus hu_mem
            have hbc : IsChild1 d j b := (hchj_m b).mp hb_mem
            have huc_sz : uc.size < (GTree.node (labd j) us).size :=
              GTree.size_lt_node_of_mem hu_mem
            obtain ⟨g, hgi, hsub, hmono, hrel1, hlab, hrgap, hpgap⟩ :=
              ih i b _ uc (by omega) (.mk i hi chi ts hchi_s hchi_m hts) hub
                (by rw [hl1]; exact hemb')
            refine ⟨g, ⟨hgi.1, pat1_trans hd hj hbc.1 hgi.1 hbc.2.2.1 hgi.2⟩,
              hsub, hmono, hrel1, hlab, ?_, hpgap⟩
            intro m hm h1jm h1mgi
            have hjm : j ≤ m := pat1_le hd hj hm h1jm
            rcases Nat.eq_or_lt_of_le hjm with rfl | hlt
            · rw [hl2]; exact hle
            · have hbm : b ≤ m := by
                by_contra hlt_mb
                have h1mb : rel d 1 m b :=
                  pat1_comparable hd hm hbc.1 hgi.1 h1mgi hgi.2 (by omega)
                exact hbc.2.2.2 m hlt (by omega) ⟨h1jm, h1mb⟩
              have h1bm : rel d 1 b m :=
                pat1_comparable hd hbc.1 hm hgi.1 hgi.2 h1mgi hbm
              rw [← hl1]; exact hrgap m hm h1bm h1mgi
          | matchNode hsub_tu =>
            have hlab_eq : labc i = labd j := by rw [hl1, hl2]
            obtain ⟨φ, hφ_mem, hφ_rel, hφ_mono⟩ :=
              sublistForall₂_match' hchi_s hchj_s hts hus hsub_tu
            have hchild_g : ∀ a ∈ chi, ∃ g : ℕ → ℕ,
                (g a < size d ∧ rel d 1 (φ a) (g a)) ∧
                (∀ x < size c, rel c 1 a x → g x < size d ∧ rel d 1 (g a) (g x)) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 a y → x < y → g x < g y) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 a y → (rel c 1 x y ↔ rel d 1 (g x) (g y))) ∧
                (∀ x < size c, rel c 1 a x → labd (g x) = labc x) ∧
                (∀ m < size d, rel d 1 (φ a) m → rel d 1 m (g a) → labc a ≤ labd m) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 x y →
                  ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
                    ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
              intro a ha
              obtain ⟨ta, ub, hub_mem, hta, hub, hemb_a⟩ := hφ_rel a ha
              have hub_sz : ub.size < (GTree.node (labd j) us).size :=
                GTree.size_lt_node_of_mem hub_mem
              exact ih a (φ a) ta ub (by omega) hta hub hemb_a
            let ga : ∀ a, a ∈ chi → ℕ → ℕ := fun a ha => Classical.choose (hchild_g a ha)
            have hga : ∀ a (ha : a ∈ chi),
                (ga a ha a < size d ∧ rel d 1 (φ a) (ga a ha a)) ∧
                (∀ x < size c, rel c 1 a x → ga a ha x < size d ∧ rel d 1 (ga a ha a) (ga a ha x)) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 a y → x < y → ga a ha x < ga a ha y) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 a y → (rel c 1 x y ↔ rel d 1 (ga a ha x) (ga a ha y))) ∧
                (∀ x < size c, rel c 1 a x → labd (ga a ha x) = labc x) ∧
                (∀ m < size d, rel d 1 (φ a) m → rel d 1 m (ga a ha a) → labc a ≤ labd m) ∧
                (∀ x < size c, ∀ y < size c, rel c 1 a x → rel c 1 x y →
                  ∀ m < size d, ga a ha x < m → rel d 1 (ga a ha x) m → rel d 1 m (ga a ha y) →
                    ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) :=
              fun a ha => Classical.choose_spec (hchild_g a ha)
            let g : ℕ → ℕ := fun x =>
              if x = i then j
              else if hx : ∃ a, a ∈ chi ∧ rel c 1 a x then
                ga (Classical.choose hx) (Classical.choose_spec hx).1 x
              else 0
            have hg_i : g i = j := by simp [g]
            have hg_child : ∀ a (ha : a ∈ chi) x, x < size c → rel c 1 a x → g x = ga a ha x := by
              intro a ha x hx hax
              have hac : IsChild1 c i a := (hchi_m a).mp ha
              have hia : i < a := hac.2.1
              have hle : a ≤ x := pat1_le hc hac.1 hx hax
              have hne : x ≠ i := by omega
              have hex : ∃ a', a' ∈ chi ∧ rel c 1 a' x := ⟨a, ha, hax⟩
              simp only [g, if_neg hne, dif_pos hex]
              have ha_eq : Classical.choose hex = a :=
                child1_unique hc ((hchi_m _).mp (Classical.choose_spec hex).1) hac hx
                  (Classical.choose_spec hex).2 hax
              subst ha_eq; rfl
            have hg_sub_child : ∀ a (ha : a ∈ chi) x, x < size c → rel c 1 a x →
                g x < size d ∧ rel d 1 (φ a) (g x) ∧ rel d 1 j (g x) := by
              intro a ha x hx hax
              rw [hg_child a ha x hx hax]
              have hφc : IsChild1 d j (φ a) := (hchj_m (φ a)).mp (hφ_mem a ha)
              have ⟨h1, h2⟩ := (hga a ha).2.1 x hx hax
              have hφx : rel d 1 (φ a) (ga a ha x) :=
                pat1_trans hd hφc.1 (hga a ha).1.1 h1 (hga a ha).1.2 h2
              exact ⟨h1, hφx, pat1_trans hd hj hφc.1 h1 hφc.2.2.1 hφx⟩
            have hmono_local : ∀ x < size c, ∀ y < size c,
                rel c 1 i x → rel c 1 i y → x < y → g x < g y := by
              intro x hx y hy h1ix h1iy hxy
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
              · obtain ⟨a, hac, hay⟩ := exists_child1 hc hi hy hxy h1iy
                have ha : a ∈ chi := (hchi_m a).mpr hac
                have hφc : IsChild1 d j (φ a) := (hchj_m (φ a)).mp (hφ_mem a ha)
                have hjφ : j < φ a := hφc.2.1
                have ⟨hgy_sz, hφy, _⟩ := hg_sub_child a ha y hy hay
                have hle : φ a ≤ g y := pat1_le hd hφc.1 hgy_sz hφy
                rw [hg_i]; omega
              · obtain ⟨a₁, ha1c, ha1x⟩ := exists_child1 hc hi hx hltx h1ix
                obtain ⟨a₂, ha2c, ha2y⟩ := exists_child1 hc hi hy (hltx.trans hxy) h1iy
                have ha1 : a₁ ∈ chi := (hchi_m a₁).mpr ha1c
                have ha2 : a₂ ∈ chi := (hchi_m a₂).mpr ha2c
                rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
                · have hφlt : φ a₁ < φ a₂ := hφ_mono a₁ ha1 a₂ ha2 hlt
                  have hφ1c : IsChild1 d j (φ a₁) := (hchj_m (φ a₁)).mp (hφ_mem a₁ ha1)
                  have hφ2c : IsChild1 d j (φ a₂) := (hchj_m (φ a₂)).mp (hφ_mem a₂ ha2)
                  have ⟨hgx_sz, hφ1x, _⟩ := hg_sub_child a₁ ha1 x hx ha1x
                  have ⟨hgy_sz, hφ2y, _⟩ := hg_sub_child a₂ ha2 y hy ha2y
                  exact child1_disjoint_lt hd hφ1c hφ2c hφlt hgx_sz hgy_sz hφ1x hφ2y
                · rw [hg_child a₁ ha1 x hx ha1x, hg_child a₁ ha1 y hy ha2y]
                  exact (hga a₁ ha1).2.2.1 x hx y hy ha1x ha2y hxy
                · exact absurd (child1_disjoint_lt hc ha2c ha1c hgt hy hx ha2y ha1x) (by omega)
            refine ⟨g, ⟨by rw [hg_i]; exact hj, by rw [hg_i]; exact pat1_refl hd hj⟩,
              ?_, hmono_local, ?_, ?_, ?_, ?_⟩
            · -- (2) subtree image
              intro x hx h1ix
              rw [hg_i]
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hlt
              · rw [hg_i]; exact ⟨hj, pat1_refl hd hj⟩
              · obtain ⟨a, hac, hax⟩ := exists_child1 hc hi hx hlt h1ix
                have ⟨h1, _, h3⟩ := hg_sub_child a ((hchi_m a).mpr hac) x hx hax
                exact ⟨h1, h3⟩
            · -- (4) exact `rel c 1` preservation and reflection
              intro x hx y hy h1ix h1iy
              constructor
              · intro h1xy
                rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
                · rw [hg_i]
                  rcases Nat.eq_or_lt_of_le (pat1_le hc hi hy h1iy) with rfl | hlty
                  · rw [hg_i]; exact pat1_refl hd hj
                  · obtain ⟨a, hac, hay⟩ := exists_child1 hc hi hy hlty h1iy
                    exact (hg_sub_child a ((hchi_m a).mpr hac) y hy hay).2.2
                · obtain ⟨a₁, ha1c, ha1x⟩ := exists_child1 hc hi hx hltx h1ix
                  have ha1 : a₁ ∈ chi := (hchi_m a₁).mpr ha1c
                  have ha1y : rel c 1 a₁ y := pat1_trans hc ha1c.1 hx hy ha1x h1xy
                  rw [hg_child a₁ ha1 x hx ha1x, hg_child a₁ ha1 y hy ha1y]
                  exact ((hga a₁ ha1).2.2.2.1 x hx y hy ha1x ha1y).mp h1xy
              · intro h1gxy
                rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
                · exact h1iy
                · rcases Nat.eq_or_lt_of_le (pat1_le hc hi hy h1iy) with rfl | hlty
                  · -- `i < x` and `y = i`, impossible since `g i < g x` and `rel d 1 (g x) (g i)`
                    have hlt_g : g i < g x := hmono_local i hi x hx (pat1_refl hc hi) h1ix hltx
                    obtain ⟨a₁, ha1c, ha1x⟩ := exists_child1 hc hi hx hltx h1ix
                    have hgx_sz : g x < size d :=
                      (hg_sub_child a₁ ((hchi_m a₁).mpr ha1c) x hx ha1x).1
                    have hle_g : g x ≤ g i := by
                      rw [hg_i] at h1gxy ⊢
                      exact pat1_le hd hgx_sz hj h1gxy
                    omega
                  · obtain ⟨a₁, ha1c, ha1x⟩ := exists_child1 hc hi hx hltx h1ix
                    obtain ⟨a₂, ha2c, ha2y⟩ := exists_child1 hc hi hy hlty h1iy
                    have ha1 : a₁ ∈ chi := (hchi_m a₁).mpr ha1c
                    have ha2 : a₂ ∈ chi := (hchi_m a₂).mpr ha2c
                    have hφ1c : IsChild1 d j (φ a₁) := (hchj_m (φ a₁)).mp (hφ_mem a₁ ha1)
                    have hφ2c : IsChild1 d j (φ a₂) := (hchj_m (φ a₂)).mp (hφ_mem a₂ ha2)
                    have ⟨hgx_sz, hφ1x, _⟩ := hg_sub_child a₁ ha1 x hx ha1x
                    have ⟨hgy_sz, hφ2y, _⟩ := hg_sub_child a₂ ha2 y hy ha2y
                    have hφ1y : rel d 1 (φ a₁) (g y) :=
                      pat1_trans hd hφ1c.1 hgx_sz hgy_sz hφ1x h1gxy
                    have hφ_eq : φ a₁ = φ a₂ :=
                      child1_unique hd hφ1c hφ2c hgy_sz hφ1y hφ2y
                    have ha_eq : a₁ = a₂ := by
                      rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
                      · exact absurd hφ_eq (ne_of_lt (hφ_mono a₁ ha1 a₂ ha2 hlt))
                      · rfl
                      · exact absurd hφ_eq (ne_of_gt (hφ_mono a₂ ha2 a₁ ha1 hgt))
                    subst ha_eq
                    rw [hg_child a₁ ha1 x hx ha1x, hg_child a₁ ha1 y hy ha2y] at h1gxy
                    exact ((hga a₁ ha1).2.2.2.1 x hx y hy ha1x ha2y).mpr h1gxy
            · -- (5) label preservation
              intro x hx h1ix
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
              · rw [hg_i]; exact hlab_eq.symm
              · obtain ⟨a, hac, hax⟩ := exists_child1 hc hi hx hltx h1ix
                have ha : a ∈ chi := (hchi_m a).mpr hac
                rw [hg_child a ha x hx hax]
                exact (hga a ha).2.2.2.2.1 x hx hax
            · -- (6) root-gap
              intro m hm h1jm h1mgi
              rw [hg_i] at h1mgi
              have h1 := pat1_le hd hj hm h1jm
              have h2 := pat1_le hd hm hj h1mgi
              have hmj : m = j := by omega
              subst hmj; rw [← hl1]; exact le_of_eq hlab_eq
            · -- (7) path-min-depth
              intro x hx y hy h1ix h1xy m hm hgxm h1gxm h1mgy
              rcases Nat.eq_or_lt_of_le (pat1_le hc hi hx h1ix) with rfl | hltx
              · rw [hg_i] at hgxm h1gxm
                have hiy : i < y := by
                  have hle := pat1_le hc hi hy h1xy
                  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
                  · rw [hg_i] at h1mgy; have := pat1_le hd hm hj h1mgy; omega
                  · exact hlt
                obtain ⟨a, hac, hay⟩ := exists_child1 hc hi hy hiy h1xy
                have ha : a ∈ chi := (hchi_m a).mpr hac
                have hφc : IsChild1 d j (φ a) := (hchj_m (φ a)).mp (hφ_mem a ha)
                have ⟨hgy_sz, hφy, _⟩ := hg_sub_child a ha y hy hay
                have hga_sz : g a < size d := by
                  rw [hg_child a ha a hac.1 (pat1_refl hc hac.1)]; exact (hga a ha).1.1
                have h1φga : rel d 1 (φ a) (g a) := by
                  rw [hg_child a ha a hac.1 (pat1_refl hc hac.1)]; exact (hga a ha).1.2
                have h1gagy : rel d 1 (g a) (g y) := by
                  rw [hg_child a ha a hac.1 (pat1_refl hc hac.1), hg_child a ha y hy hay]
                  exact (hga a ha).2.1 y hy hay |>.2
                have hφm : φ a ≤ m := by
                  by_contra hlt_mφ
                  have h1mφ : rel d 1 m (φ a) :=
                    pat1_comparable hd hm hφc.1 hgy_sz h1mgy hφy (by omega)
                  exact hφc.2.2.2 m hgxm (by omega) ⟨h1gxm, h1mφ⟩
                have h1φm : rel d 1 (φ a) m := pat1_comparable hd hφc.1 hm hgy_sz hφy h1mgy hφm
                rcases le_or_gt m (g a) with hmga | hgam
                · have h1mga : rel d 1 m (g a) :=
                    pat1_comparable hd hm hga_sz hgy_sz h1mgy h1gagy hmga
                  have hgap_a : labc a ≤ labd m := by
                    rw [hg_child a ha a hac.1 (pat1_refl hc hac.1)] at h1mga
                    exact (hga a ha).2.2.2.2.2.1 m hm h1φm h1mga
                  exact ⟨a, hac.1, hac.2.1, hac.2.2.1, hay, hgap_a⟩
                · have h1gam : rel d 1 (g a) m :=
                    pat1_comparable hd hga_sz hm hgy_sz h1gagy h1mgy (by omega)
                  rw [hg_child a ha a hac.1 (pat1_refl hc hac.1)] at hgam h1gam
                  rw [hg_child a ha y hy hay] at h1mgy
                  obtain ⟨z, hz, haz, h1az, h1zy, hlabz⟩ :=
                    (hga a ha).2.2.2.2.2.2 a hac.1 y hy (pat1_refl hc hac.1) hay m hm hgam h1gam h1mgy
                  exact ⟨z, hz, hac.2.1.trans haz, pat1_trans hc hi hac.1 hz hac.2.2.1 h1az, h1zy, hlabz⟩
              · obtain ⟨a, hac, hax⟩ := exists_child1 hc hi hx hltx h1ix
                have ha : a ∈ chi := (hchi_m a).mpr hac
                have hay : rel c 1 a y := pat1_trans hc hac.1 hx hy hax h1xy
                rw [hg_child a ha x hx hax] at hgxm h1gxm
                rw [hg_child a ha y hy hay] at h1mgy
                exact (hga a ha).2.2.2.2.2.2 x hx y hy hax h1xy m hm hgxm h1gxm h1mgy
  exact aux u.size i j t u le_rfl ht hu hemb

/-- **Forest-level exact transfer from `List.SublistForall₂ (GEmb Empty.elim)` to a gap-preserving,
label-preserving, `rel · 1`-exact embedding of `c` into `d`.** -/
theorem forest_gEmb_exact_transfer {c d k : ℕ} (hc : pattern 1 c) (hd : pattern 1 d)
    {labc labd : ℕ → Fin k} {ts us : List (GTree k Empty)}
    (ht : IsForestOf c k labc ts) (hu : IsForestOf d k labd us)
    (hsub : List.SublistForall₂ (GEmb Empty.elim) ts us) :
    ∃ g : ℕ → ℕ,
      (∀ x < size c, g x < size d) ∧
      (∀ x < size c, ∀ y < size c, x < y → g x < g y) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 x y ↔ rel d 1 (g x) (g y)) ∧
      (∀ x < size c, labd (g x) = labc x) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 x y →
        ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
          ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
  classical
  obtain ⟨rc, hrc_s, hrc_m, hrc_t⟩ := ht
  obtain ⟨rd, hrd_s, hrd_m, hrd_t⟩ := hu
  obtain ⟨φ, hφ_mem, hφ_rel, hφ_mono⟩ :=
    sublistForall₂_match' hrc_s hrd_s hrc_t hrd_t hsub
  have hroot_g : ∀ r ∈ rc, ∃ g : ℕ → ℕ,
      (g r < size d ∧ rel d 1 (φ r) (g r)) ∧
      (∀ x < size c, rel c 1 r x → g x < size d ∧ rel d 1 (g r) (g x)) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 r y → x < y → g x < g y) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 r y → (rel c 1 x y ↔ rel d 1 (g x) (g y))) ∧
      (∀ x < size c, rel c 1 r x → labd (g x) = labc x) ∧
      (∀ m < size d, rel d 1 (φ r) m → rel d 1 m (g r) → labc r ≤ labd m) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 x y →
        ∀ m < size d, g x < m → rel d 1 (g x) m → rel d 1 m (g y) →
          ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) := by
    intro r hr
    obtain ⟨tr, ur, _, htr, hur, hembr⟩ := hφ_rel r hr
    exact tree_gEmb_exact_transfer hc hd htr hur hembr
  let gr : ∀ r, r ∈ rc → ℕ → ℕ := fun r hr => Classical.choose (hroot_g r hr)
  have hgr : ∀ r (hr : r ∈ rc),
      (gr r hr r < size d ∧ rel d 1 (φ r) (gr r hr r)) ∧
      (∀ x < size c, rel c 1 r x → gr r hr x < size d ∧ rel d 1 (gr r hr r) (gr r hr x)) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 r y → x < y → gr r hr x < gr r hr y) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 r y → (rel c 1 x y ↔ rel d 1 (gr r hr x) (gr r hr y))) ∧
      (∀ x < size c, rel c 1 r x → labd (gr r hr x) = labc x) ∧
      (∀ m < size d, rel d 1 (φ r) m → rel d 1 m (gr r hr r) → labc r ≤ labd m) ∧
      (∀ x < size c, ∀ y < size c, rel c 1 r x → rel c 1 x y →
        ∀ m < size d, gr r hr x < m → rel d 1 (gr r hr x) m → rel d 1 m (gr r hr y) →
          ∃ z < size c, x < z ∧ rel c 1 x z ∧ rel c 1 z y ∧ labc z ≤ labd m) :=
    fun r hr => Classical.choose_spec (hroot_g r hr)
  let g : ℕ → ℕ := fun x =>
    if hx : ∃ r, r ∈ rc ∧ rel c 1 r x then
      gr (Classical.choose hx) (Classical.choose_spec hx).1 x
    else 0
  have hg_root : ∀ r (hr : r ∈ rc) x, x < size c → rel c 1 r x → g x = gr r hr x := by
    intro r hr x hx hrx
    have hex : ∃ r', r' ∈ rc ∧ rel c 1 r' x := ⟨r, hr, hrx⟩
    simp only [g, dif_pos hex]
    have hr_eq : Classical.choose hex = r :=
      root1_unique hc ((hrc_m _).mp (Classical.choose_spec hex).1) ((hrc_m r).mp hr) hx
        (Classical.choose_spec hex).2 hrx
    subst hr_eq; rfl
  have hg_sub_root : ∀ r (hr : r ∈ rc) x, x < size c → rel c 1 r x →
      g x < size d ∧ rel d 1 (φ r) (g x) := by
    intro r hr x hx hrx
    rw [hg_root r hr x hx hrx]
    have hφr : IsRoot1 d (φ r) := (hrd_m (φ r)).mp (hφ_mem r hr)
    have ⟨h1, h2⟩ := (hgr r hr).2.1 x hx hrx
    exact ⟨h1, pat1_trans hd hφr.1 (hgr r hr).1.1 h1 (hgr r hr).1.2 h2⟩
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hrc, hrx⟩ := exists_root1 hc hx
    exact (hg_sub_root r ((hrc_m r).mpr hrc) x hx hrx).1
  · intro x hx y hy hxy
    obtain ⟨r₁, hr1c, hr1x⟩ := exists_root1 hc hx
    obtain ⟨r₂, hr2c, hr2y⟩ := exists_root1 hc hy
    have hr1 : r₁ ∈ rc := (hrc_m r₁).mpr hr1c
    have hr2 : r₂ ∈ rc := (hrc_m r₂).mpr hr2c
    rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
    · have hφlt : φ r₁ < φ r₂ := hφ_mono r₁ hr1 r₂ hr2 hlt
      have hφ1c : IsRoot1 d (φ r₁) := (hrd_m (φ r₁)).mp (hφ_mem r₁ hr1)
      have hφ2c : IsRoot1 d (φ r₂) := (hrd_m (φ r₂)).mp (hφ_mem r₂ hr2)
      have ⟨hgx_sz, hφ1x⟩ := hg_sub_root r₁ hr1 x hx hr1x
      have ⟨hgy_sz, hφ2y⟩ := hg_sub_root r₂ hr2 y hy hr2y
      exact root1_disjoint_lt hd hφ1c hφ2c hφlt hgx_sz hgy_sz hφ1x hφ2y
    · rw [hg_root r₁ hr1 x hx hr1x, hg_root r₁ hr1 y hy hr2y]
      exact (hgr r₁ hr1).2.2.1 x hx y hy hr1x hr2y hxy
    · exact absurd (root1_disjoint_lt hc hr2c hr1c hgt hy hx hr2y hr1x) (by omega)
  · intro x hx y hy
    constructor
    · intro h1xy
      obtain ⟨r, hrc, hrx⟩ := exists_root1 hc hx
      have hr : r ∈ rc := (hrc_m r).mpr hrc
      have hry : rel c 1 r y := pat1_trans hc hrc.1 hx hy hrx h1xy
      rw [hg_root r hr x hx hrx, hg_root r hr y hy hry]
      exact ((hgr r hr).2.2.2.1 x hx y hy hrx hry).mp h1xy
    · intro h1gxy
      obtain ⟨r₁, hr1c, hr1x⟩ := exists_root1 hc hx
      obtain ⟨r₂, hr2c, hr2y⟩ := exists_root1 hc hy
      have hr1 : r₁ ∈ rc := (hrc_m r₁).mpr hr1c
      have hr2 : r₂ ∈ rc := (hrc_m r₂).mpr hr2c
      have hφ1c : IsRoot1 d (φ r₁) := (hrd_m (φ r₁)).mp (hφ_mem r₁ hr1)
      have hφ2c : IsRoot1 d (φ r₂) := (hrd_m (φ r₂)).mp (hφ_mem r₂ hr2)
      have ⟨hgx_sz, hφ1x⟩ := hg_sub_root r₁ hr1 x hx hr1x
      have ⟨hgy_sz, hφ2y⟩ := hg_sub_root r₂ hr2 y hy hr2y
      have hφ1y : rel d 1 (φ r₁) (g y) :=
        pat1_trans hd hφ1c.1 hgx_sz hgy_sz hφ1x h1gxy
      have hφ_eq : φ r₁ = φ r₂ := root1_unique hd hφ1c hφ2c hgy_sz hφ1y hφ2y
      have hr_eq : r₁ = r₂ := by
        rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
        · exact absurd hφ_eq (ne_of_lt (hφ_mono r₁ hr1 r₂ hr2 hlt))
        · rfl
        · exact absurd hφ_eq (ne_of_gt (hφ_mono r₂ hr2 r₁ hr1 hgt))
      subst hr_eq
      rw [hg_root r₁ hr1 x hx hr1x, hg_root r₁ hr1 y hy hr2y] at h1gxy
      exact ((hgr r₁ hr1).2.2.2.1 x hx y hy hr1x hr2y).mpr h1gxy
  · intro x hx
    obtain ⟨r, hrc, hrx⟩ := exists_root1 hc hx
    have hr : r ∈ rc := (hrc_m r).mpr hrc
    rw [hg_root r hr x hx hrx]
    exact (hgr r hr).2.2.2.2.1 x hx hrx
  · intro x hx y hy h1xy m hm hgxm h1gxm h1mgy
    obtain ⟨r, hrc, hrx⟩ := exists_root1 hc hx
    have hr : r ∈ rc := (hrc_m r).mpr hrc
    have hry : rel c 1 r y := pat1_trans hc hrc.1 hx hy hrx h1xy
    rw [hg_root r hr x hx hrx] at hgxm h1gxm
    rw [hg_root r hr y hy hry] at h1mgy
    exact (hgr r hr).2.2.2.2.2.2 x hx y hy hrx h1xy m hm hgxm h1gxm h1mgy

end ExactForestTransfer

/-! ### 2. `Fin L`-Labeled Order-1 Exact-Embedding WQO & Order-1 Exact-Embedding WQO -/

section Order1ExactEmbWQO

/-- Label-preserving exact order-`n` embedding between `Fin L`-labeled pattern codes. -/
def LabeledCodeEmbN (n L c d : ℕ) (labc labd : ℕ → Fin L) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    StrictMono g ∧ (∀ i : Fin (size c), labd (g i) = labc i) ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ i j : Fin (size c), rel c k i j ↔ rel d k (g i) (g j)

/-- Label-preserving order-`n` covering between `Fin L`-labeled pattern codes. -/
def LabeledCodeCoversN (n L c d : ℕ) (labc labd : ℕ → Fin L) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    StrictMono g ∧ (∀ i : Fin (size c), labd (g i) = labc i) ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ i j : Fin (size c), rel c k i j → rel d k (g i) (g j)

/-- Label-preserving order-2 covering that is simultaneously **exact** on `rel · 1`. -/
def LabeledCodeCovers2Exact1 (L c d : ℕ) (labc labd : ℕ → Fin L) : Prop :=
  ∃ g : Fin (size c) → Fin (size d),
    StrictMono g ∧ (∀ i : Fin (size c), labd (g i) = labc i) ∧
    (∀ i j : Fin (size c), rel c 1 i j ↔ rel d 1 (g i) (g j)) ∧
    (∀ i j : Fin (size c), rel c 2 i j → rel d 2 (g i) (g j))

theorem labeledCodeCovers2Exact1_imp_covers {L c d : ℕ} {labc labd : ℕ → Fin L}
    (h : LabeledCodeCovers2Exact1 L c d labc labd) :
    LabeledCodeCoversN 2 L c d labc labd := by
  obtain ⟨g, hmono, hlab, h1, h2⟩ := h
  refine ⟨g, hmono, hlab, fun k hk1 hk2 i j hrel => ?_⟩
  have hk : k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl
  · exact (h1 i j).mp hrel
  · exact h2 i j hrel

theorem codeEmbN_imp_coversN {n c d : ℕ} (h : CodeEmbN n c d) : CodeCoversN n c d := by
  obtain ⟨g, hmono, hrel⟩ := h
  exact ⟨g, hmono, fun k hk1 hkn i j hr => (hrel k hk1 hkn i j).mp hr⟩

/-- For `Fin L`-labeled valid order-1 patterns, `List.SublistForall₂ (GEmb Empty.elim)`
implies a label-preserving **exact** order-1 embedding `LabeledCodeEmbN 1 L`. -/
theorem forest_gEmb_implies_labeledCodeEmb1 {c d L : ℕ} (hc : pattern 1 c) (hd : pattern 1 d)
    {labc labd : ℕ → Fin L} {ts us : List (GTree L Empty)}
    (ht : IsForestOf c L labc ts) (hu : IsForestOf d L labd us)
    (hsub : List.SublistForall₂ (GEmb Empty.elim) ts us) :
    LabeledCodeEmbN 1 L c d labc labd := by
  obtain ⟨g, hsz, hmono, hrel1, hlab, _⟩ := forest_gEmb_exact_transfer hc hd ht hu hsub
  refine ⟨fun i => ⟨g i.val, hsz i.val i.isLt⟩,
    fun i j hij => Fin.mk_lt_mk.mpr (hmono i.val i.isLt j.val j.isLt hij),
    fun i => hlab i.val i.isLt,
    fun k hk1 hkn i j => ?_⟩
  have hk : k = 1 := by omega
  subst hk
  exact hrel1 i.val i.isLt j.val j.isLt

/-- **Exact-Embedding WQO for All `Fin L`-Labeled Valid Order-1 Patterns (Unbounded Depth).**
Every infinite sequence of `Fin L`-labeled valid order-1 patterns has `i < j` with a
label-preserving exact embedding `LabeledCodeEmbN 1 L`. -/
theorem pattern1_labeled_wqo_emb (L : ℕ) (c : ℕ → ℕ) (lab : ℕ → ℕ → Fin L)
    (hc : ∀ n, pattern 1 (c n)) :
    ∃ i j, i < j ∧ LabeledCodeEmbN 1 L (c i) (c j) (lab i) (lab j) := by
  classical
  let ts : ℕ → List (GTree L Empty) := fun n =>
    Classical.choose (exists_isForestOf (c n) L (lab n))
  have hts : ∀ n, IsForestOf (c n) L (lab n) (ts n) := fun n =>
    Classical.choose_spec (exists_isForestOf (c n) L (lab n))
  obtain ⟨i, j, hij, hsub⟩ := gForest_wqo L ts
  exact ⟨i, j, hij, forest_gEmb_implies_labeledCodeEmb1 (hc i) (hc j) (hts i) (hts j) hsub⟩

/-- **Exact-Embedding WQO for All Valid Order-1 Patterns (`RF₁`).**
Every infinite sequence of valid order-1 patterns has `i < j` with `CodeEmbN 1 (c i) (c j)`. -/
theorem pattern1_wqo_emb (c : ℕ → ℕ) (hc : ∀ n, pattern 1 (c n)) :
    ∃ i j, i < j ∧ CodeEmbN 1 (c i) (c j) := by
  obtain ⟨i, j, hij, g, hmono, _, hrel⟩ :=
    pattern1_labeled_wqo_emb 1 c (fun _ _ => ⟨0, Nat.zero_lt_one⟩) hc
  exact ⟨i, j, hij, g, hmono, hrel⟩

/-- Discharges `OriginalProblems.Patterns.ii4` for ALL valid order-1 patterns under exact
embeddings `CodeEmbN 1`. -/
theorem ii4_pattern1_emb :
    OriginalProblems.Patterns.ii4 1 (fun _ => True) (CodeEmbN 1) := by
  intro f hf
  exact pattern1_wqo_emb f (fun n => (hf n).1)

/-- Order-1 exact-embedding WQO with simultaneous monotonicity of `valueIs rows 1`. -/
theorem pattern1_wqo_emb_value {rows : Rows}
    (c : ℕ → ℕ) (hc : ∀ n, pattern 1 (c n))
    (v : ℕ → Ord) (hv : ∀ n, valueIs rows 1 (c n) (v n)) :
    ∃ i j, i < j ∧ CodeEmbN 1 (c i) (c j) ∧ v i ≤ v j := by
  obtain ⟨i, j, hij, hemb⟩ := pattern1_wqo_emb c hc
  have hcov1 : CodeCovers1 (c i) (c j) :=
    codeCoversN_one_iff.mp (codeEmbN_imp_coversN hemb)
  exact ⟨i, j, hij, hemb, value_le_of_codeCovers1 (hc i).1 hcov1 (hv i) (hv j)⟩

end Order1ExactEmbWQO

/-! ### 3. `Fin L`-Labeled Bounded-`<₂`-Depth Order-2 Covering-WQO (Exact on `≤₁`) -/

section Order2LabeledWQO

/-- Pair `(depth2 c i, lab i)` lexicographically into `Fin (k * L)` when `depth2 c i < k`. -/
private noncomputable def pairLabel (c k L : ℕ) (hk : 0 < k)
    (hbc : ∀ i < size c, depth2 c i < k)
    (lab : ℕ → Fin L) (i : ℕ) : Fin (k * L) :=
  if hi : i < size c then
    ⟨depth2 c i * L + (lab i).val, by
      have hd : depth2 c i + 1 ≤ k := hbc i hi
      have hl : (lab i).val < L := (lab i).isLt
      have h1 : (depth2 c i + 1) * L ≤ k * L := Nat.mul_le_mul_right L hd
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩
  else
    ⟨0, by
      have hl : 0 < L := Nat.pos_of_ne_zero (by
        intro hl0; exact Fin.elim0 (hl0 ▸ lab 0))
      exact Nat.mul_pos hk hl⟩

/-- For `Fin L`-labeled valid order-2 patterns with `depth2 < k`,
`List.SublistForall₂ (GEmb Empty.elim)` on lexicographically `(depth2, lab)`-labeled forests
implies a label-preserving order-2 covering that is simultaneously **exact on `rel · 1`**. -/
theorem forest_gEmb_implies_labeledCodeCovers2Exact1 {c d k L : ℕ} (hk : 0 < k)
    (hc : pattern 2 c) (hd : pattern 2 d)
    (hbc : ∀ i < size c, depth2 c i < k) (hbd : ∀ j < size d, depth2 d j < k)
    {labc labd : ℕ → Fin L} {ts us : List (GTree (k * L) Empty)}
    (ht : IsForestOf c (k * L) (pairLabel c k L hk hbc labc) ts)
    (hu : IsForestOf d (k * L) (pairLabel d k L hk hbd labd) us)
    (hsub : List.SublistForall₂ (GEmb Empty.elim) ts us) :
    LabeledCodeCovers2Exact1 L c d labc labd := by
  have hc1 := pat2_to_pat1 hc
  have hd1 := pat2_to_pat1 hd
  obtain ⟨g, hsz, hmono, hrel1, hlab, hpgap⟩ := forest_gEmb_exact_transfer hc1 hd1 ht hu hsub
  have hlab_split : ∀ i (hi : i < size c),
      depth2 d (g i) = depth2 c i ∧ labd (g i) = labc i := by
    intro i hi
    have hgi : g i < size d := hsz i hi
    have heq := congrArg Fin.val (hlab i hi)
    simp only [pairLabel, dif_pos hi, dif_pos hgi] at heq
    have hld : (labd (g i)).val < L := (labd (g i)).isLt
    have hlc : (labc i).val < L := (labc i).isLt
    have hdep : depth2 d (g i) = depth2 c i := by
      rcases lt_trichotomy (depth2 d (g i)) (depth2 c i) with hlt | heq' | hgt
      · have h1 : (depth2 d (g i) + 1) * L ≤ depth2 c i * L := Nat.mul_le_mul_right L hlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · exact heq'
      · have h1 : (depth2 c i + 1) * L ≤ depth2 d (g i) * L := Nat.mul_le_mul_right L hgt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    refine ⟨hdep, Fin.ext ?_⟩
    rw [hdep] at heq; omega
  refine ⟨fun i => ⟨g i.val, hsz i.val i.isLt⟩,
    fun i j hij => Fin.mk_lt_mk.mpr (hmono i.val i.isLt j.val j.isLt hij),
    fun i => (hlab_split i.val i.isLt).2,
    fun i j => hrel1 i.val i.isLt j.val j.isLt,
    fun i j hrel2 => ?_⟩
  have h1ij : rel c 1 i.val j.val := pat2_sub1 hc i.isLt j.isLt hrel2
  have hle : i.val ≤ j.val := pat1_le hc1 i.isLt j.isLt h1ij
  rcases Nat.eq_or_lt_of_le hle with hEq | hlt
  · have : i = j := Fin.ext hEq
    subst this; exact pat2_refl hd (hsz i.val i.isLt)
  · rw [rel2_iff_depth2_gap hd (hmono i.val i.isLt j.val j.isLt hlt) (hsz j.val j.isLt)]
    refine ⟨(hrel1 i.val i.isLt j.val j.isLt).mp h1ij, fun m hgm hm h1gm h1mgj => ?_⟩
    obtain ⟨z, hz, hiz, h1iz, h1zj, hlabz⟩ :=
      hpgap i.val i.isLt j.val j.isLt h1ij m hm hgm h1gm h1mgj
    have h2iz : rel c 2 i.val z := pat2_respect hc i.isLt hz j.isLt h1iz h1zj hrel2
    have hd_iz : depth2 c i.val < depth2 c z := depth2_lt_of_rel2 hc hiz hz h2iz
    have hli : depth2 d (g i.val) = depth2 c i.val := (hlab_split i.val i.isLt).1
    have hzm_pair : depth2 c z * L + (labc z).val ≤ depth2 d m * L + (labd m).val := by
      have h : (pairLabel c k L hk hbc labc z).val ≤ (pairLabel d k L hk hbd labd m).val := hlabz
      simpa only [pairLabel, dif_pos hz, dif_pos hm] using h
    have hzm : depth2 c z ≤ depth2 d m := by
      by_contra hlt_mz
      have h1 : depth2 d m + 1 ≤ depth2 c z := by omega
      have h2 : (depth2 d m + 1) * L ≤ depth2 c z * L := Nat.mul_le_mul_right L h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have hlm : (labd m).val < L := (labd m).isLt
      omega
    omega

/-- **Covering-WQO (Exact on `≤₁`) for All `Fin L`-Labeled Bounded-`<₂`-Depth Order-2 Patterns.**
For every `k L : ℕ`, every infinite sequence of `Fin L`-labeled valid order-2 patterns with
`<₂`-depth `< k` has `i < j` with `LabeledCodeCovers2Exact1 L (c i) (c j) (lab i) (lab j)`. -/
theorem pattern2_labeled_boundedDepth_wqo_covers_exact1 (k L : ℕ)
    (c : ℕ → ℕ) (lab : ℕ → ℕ → Fin L)
    (hc : ∀ n, pattern 2 (c n)) (hbd : ∀ n, ∀ x < size (c n), depth2 (c n) x < k) :
    ∃ i j, i < j ∧ LabeledCodeCovers2Exact1 L (c i) (c j) (lab i) (lab j) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, 1, Nat.zero_lt_one, ?_⟩
    have hsz0 : size (c 0) = 0 := by
      by_contra hne
      have := hbd 0 0 (Nat.pos_of_ne_zero hne)
      omega
    exact ⟨fun i => (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hsz0)).elim,
      fun i => (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hsz0)).elim,
      fun i => (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hsz0)).elim,
      fun i => (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hsz0)).elim,
      fun i => (Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hsz0)).elim⟩
  · let ts : ℕ → List (GTree (k * L) Empty) := fun n =>
      Classical.choose (exists_isForestOf (c n) (k * L) (pairLabel (c n) k L hk (hbd n) (lab n)))
    have hts : ∀ n, IsForestOf (c n) (k * L) (pairLabel (c n) k L hk (hbd n) (lab n)) (ts n) := fun n =>
      Classical.choose_spec (exists_isForestOf (c n) (k * L) (pairLabel (c n) k L hk (hbd n) (lab n)))
    obtain ⟨i, j, hij, hsub⟩ := gForest_wqo (k * L) ts
    exact ⟨i, j, hij,
      forest_gEmb_implies_labeledCodeCovers2Exact1 hk (hc i) (hc j) (hbd i) (hbd j) (hts i) (hts j) hsub⟩

/-- **Covering-WQO for All `Fin L`-Labeled Bounded-`<₂`-Depth Order-2 Patterns.** -/
theorem pattern2_labeled_boundedDepth_wqo_covers (k L : ℕ)
    (c : ℕ → ℕ) (lab : ℕ → ℕ → Fin L)
    (hc : ∀ n, pattern 2 (c n)) (hbd : ∀ n, ∀ x < size (c n), depth2 (c n) x < k) :
    ∃ i j, i < j ∧ LabeledCodeCoversN 2 L (c i) (c j) (lab i) (lab j) := by
  obtain ⟨i, j, hij, h⟩ := pattern2_labeled_boundedDepth_wqo_covers_exact1 k L c lab hc hbd
  exact ⟨i, j, hij, labeledCodeCovers2Exact1_imp_covers h⟩

/-- **Pointed Bounded-`<₂`-Depth Order-2 Covering-WQO (Exact on `≤₁`):**
Given valid order-2 patterns `c n` with `<₂`-depth `< k` and distinguished points `p n < size (c n)`,
there exist `i < j` and an order-2 covering `g` (exact on `rel · 1`) sending `p i` to `p j`. -/
theorem pointed_pattern2_boundedDepth_wqo_covers (k : ℕ)
    (c p : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n))
    (hp : ∀ n, p n < size (c n))
    (hbd : ∀ n, ∀ x < size (c n), depth2 (c n) x < k) :
    ∃ i j, i < j ∧ ∃ g : Fin (size (c i)) → Fin (size (c j)),
      StrictMono g ∧ (g ⟨p i, hp i⟩).val = p j ∧
      (∀ a b : Fin (size (c i)), rel (c i) 1 a b ↔ rel (c j) 1 (g a) (g b)) ∧
      (∀ a b : Fin (size (c i)), rel (c i) 2 a b → rel (c j) 2 (g a) (g b)) := by
  let lab : ℕ → ℕ → Fin 2 := fun n x => if x = p n then ⟨1, by decide⟩ else ⟨0, by decide⟩
  obtain ⟨i, j, hij, g, hmono, hlab, h1, h2⟩ :=
    pattern2_labeled_boundedDepth_wqo_covers_exact1 k 2 c lab hc hbd
  refine ⟨i, j, hij, g, hmono, ?_, h1, h2⟩
  have hpi := hlab ⟨p i, hp i⟩
  simp only [lab, ↓reduceIte] at hpi
  by_contra hne
  simp only [if_neg hne] at hpi
  exact absurd (congrArg Fin.val hpi) (by decide)

end Order2LabeledWQO

/-! ### 4. Order-`m` → Order-`n` Lifting and Non-WQO for All `n ≥ 2` / `n ≥ 3` -/

section OrderNNonWQO

/-- Lift an order-`m` pattern code `c` to an order-`n` code (`m ≤ n`) by keeping `rel c k` for
`1 ≤ k ≤ m` and setting `rel k i j ↔ i = j` for `m < k ≤ n`. -/
noncomputable def liftCodeN (m n c : ℕ) : ℕ := by
  classical
  exact encodePattern n (size c) (fun k i j =>
    if k ≤ m then decide (rel c k i j) else decide (i = j))

theorem liftCodeN_size (m n c : ℕ) : size (liftCodeN m n c) = size c := by
  unfold liftCodeN; exact encodePattern_size _ _ _

theorem liftCodeN_rel_le {m n c k i j : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n)
    (hi : i < size c) (hj : j < size c) :
    rel (liftCodeN m n c) k i j ↔ rel c k i j := by
  unfold liftCodeN
  rw [encodePattern_rel hk1 (hkm.trans hmn) hi hj]
  simp [hkm]

theorem liftCodeN_rel_gt {m n c k i j : ℕ} (hmk : m < k) (hkn : k ≤ n)
    (hi : i < size c) (hj : j < size c) :
    rel (liftCodeN m n c) k i j ↔ i = j := by
  unfold liftCodeN
  rw [encodePattern_rel (by omega) hkn hi hj]
  have hnot : ¬ k ≤ m := by omega
  simp [hnot]

private lemma pattern_rel_le' {m c : ℕ} (hc : pattern m c) :
    ∀ r ≤ m, ∀ {i j : ℕ}, i < size c → j < size c → rel c r i j → i ≤ j
  | 0, _, _, _, _, _, h => by simpa [rel] using h
  | r + 1, hr, i, j, hi, hj, h =>
      pattern_rel_le' hc r (by omega) hi hj ((hc.2 r (by omega) i hi j hj j hj).2.1 h)

theorem liftCodeN_pattern {m n c : ℕ} (hmn : m ≤ n) (hc : pattern m c) :
    pattern n (liftCodeN m n c) := by
  refine ⟨by rw [liftCodeN_size]; exact hc.1, ?_⟩
  intro r hr x hx y hy z hz
  rw [liftCodeN_size] at hx hy hz
  have h1r : 1 ≤ r + 1 := by omega
  have hrn : r + 1 ≤ n := by omega
  by_cases hrm : r + 1 ≤ m
  · have hstep := hc.2 r (by omega) x hx y hy z hz
    have hrel_r1 (a b : ℕ) (ha : a < size c) (hb : b < size c) :
        rel (liftCodeN m n c) (r + 1) a b ↔ rel c (r + 1) a b :=
      liftCodeN_rel_le h1r hrm hmn ha hb
    have hrel_r (a b : ℕ) (ha : a < size c) (hb : b < size c) :
        rel (liftCodeN m n c) r a b ↔ rel c r a b := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [rel]
      · exact liftCodeN_rel_le hrpos (by omega) hmn ha hb
    refine ⟨(hrel_r1 x x hx hx).mpr hstep.1,
      fun h => (hrel_r x y hx hy).mpr (hstep.2.1 ((hrel_r1 x y hx hy).mp h)),
      fun h1 h2 => (hrel_r1 x z hx hz).mpr (hstep.2.2.1 ((hrel_r1 x y hx hy).mp h1) ((hrel_r1 y z hy hz).mp h2)),
      fun h1 h2 h3 => (hrel_r1 x y hx hy).mpr (hstep.2.2.2 ((hrel_r x y hx hy).mp h1) ((hrel_r y z hy hz).mp h2) ((hrel_r1 x z hx hz).mp h3))⟩
  · have hm_lt : m < r + 1 := by omega
    have hrel_r1 (a b : ℕ) (ha : a < size c) (hb : b < size c) :
        rel (liftCodeN m n c) (r + 1) a b ↔ a = b :=
      liftCodeN_rel_gt hm_lt hrn ha hb
    have hle_of_r : ∀ {a b : ℕ}, a < size c → b < size c → rel (liftCodeN m n c) r a b → a ≤ b := by
      intro a b ha hb hab
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simpa [rel] using hab
      · by_cases hrm' : r ≤ m
        · exact pattern_rel_le' hc r hrm' ha hb ((liftCodeN_rel_le hrpos hrm' hmn ha hb).mp hab)
        · exact ((liftCodeN_rel_gt (by omega) (by omega) ha hb).mp hab).le
    have hrefl_r : rel (liftCodeN m n c) r x x := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [rel]
      · by_cases hrm' : r ≤ m
        · rw [liftCodeN_rel_le hrpos hrm' hmn hx hx]
          have : r = (r - 1) + 1 := by omega
          rw [this]; exact (hc.2 (r - 1) (by omega) x hx x hx x hx).1
        · exact (liftCodeN_rel_gt (by omega) (by omega) hx hx).mpr rfl
    refine ⟨(hrel_r1 x x hx hx).mpr rfl,
      fun h => by
        have hxy : x = y := (hrel_r1 x y hx hy).mp h
        subst hxy; exact hrefl_r,
      fun h1 h2 => (hrel_r1 x z hx hz).mpr (((hrel_r1 x y hx hy).mp h1).trans ((hrel_r1 y z hy hz).mp h2)),
      fun h1 h2 h3 => (hrel_r1 x y hx hy).mpr (by
        have hxz : x = z := (hrel_r1 x z hx hz).mp h3
        subst hxz
        exact le_antisymm (hle_of_r hx hy h1) (hle_of_r hy hx h2))⟩

theorem liftCodeN_depth3_eq {m n c x : ℕ} (hm3 : 3 ≤ m) (hmn : m ≤ n) (hx : x < size c) :
    depth3 (liftCodeN m n c) x = depth3 c x := by
  classical
  simp only [depth3, pred3]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hax => ?_
  exact liftCodeN_rel_le (by omega) hm3 hmn (hax.trans hx) hx

theorem codeEmbUnordered_of_liftCodeN {m n c d : ℕ} (hmn : m ≤ n)
    (h : CodeEmbUnordered n (liftCodeN m n c) (liftCodeN m n d)) :
    CodeEmbUnordered m c d := by
  obtain ⟨g, hinj, hrel⟩ := h
  let ec : Fin (size c) ≃ Fin (size (liftCodeN m n c)) :=
    finCongr (liftCodeN_size m n c).symm
  let ed : Fin (size (liftCodeN m n d)) ≃ Fin (size d) :=
    finCongr (liftCodeN_size m n d)
  refine ⟨fun i => ed (g (ec i)), ed.injective.comp (hinj.comp ec.injective),
    fun k hk1 hkm i j => ?_⟩
  have h1 : rel (liftCodeN m n c) k (ec i).val (ec j).val ↔ rel c k i.val j.val := by
    simpa [ec] using liftCodeN_rel_le (c := c) hk1 hkm hmn i.isLt j.isLt
  have h2 : rel (liftCodeN m n d) k (g (ec i)).val (g (ec j)).val ↔
      rel d k (ed (g (ec i))).val (ed (g (ec j))).val := by
    have hgi : (ed (g (ec i))).val < size d := (ed (g (ec i))).isLt
    have hgj : (ed (g (ec j))).val < size d := (ed (g (ec j))).isLt
    simpa [ed] using liftCodeN_rel_le (c := d) hk1 hkm hmn hgi hgj
  exact h1.symm.trans ((hrel k hk1 (hkm.trans hmn) (ec i) (ec j)).trans h2)

theorem codeCoversUnordered_of_liftCodeN {m n c d : ℕ} (hmn : m ≤ n)
    (h : CodeCoversUnordered n (liftCodeN m n c) (liftCodeN m n d)) :
    CodeCoversUnordered m c d := by
  obtain ⟨g, hinj, hrel⟩ := h
  let ec : Fin (size c) ≃ Fin (size (liftCodeN m n c)) :=
    finCongr (liftCodeN_size m n c).symm
  let ed : Fin (size (liftCodeN m n d)) ≃ Fin (size d) :=
    finCongr (liftCodeN_size m n d)
  refine ⟨fun i => ed (g (ec i)), ed.injective.comp (hinj.comp ec.injective),
    fun k hk1 hkm i j hr => ?_⟩
  have h1 : rel (liftCodeN m n c) k (ec i).val (ec j).val := by
    have := (liftCodeN_rel_le (c := c) hk1 hkm hmn i.isLt j.isLt).mpr hr
    simpa [ec] using this
  have h2 := hrel k hk1 (hkm.trans hmn) (ec i) (ec j) h1
  have hgi : (ed (g (ec i))).val < size d := (ed (g (ec i))).isLt
  have hgj : (ed (g (ec j))).val < size d := (ed (g (ec j))).isLt
  have h3 := (liftCodeN_rel_le (c := d) hk1 hkm hmn hgi hgj).mp (by simpa [ed] using h2)
  exact h3

/-- **For every `n ≥ 2`, valid order-`n` patterns are NOT WQO under exact embeddings
(even unordered).** -/
theorem patternN_not_wqo_emb {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℕ → ℕ, (∀ i, pattern n (c i)) ∧
      ∀ i j, i < j → ¬ CodeEmbUnordered n (c i) (c j) :=
  ⟨fun k => liftCodeN 2 n (embBadCode k),
    fun k => liftCodeN_pattern hn (embBadCode_pattern k),
    fun _ _ hij h => embBadCode_not_emb_unordered hij (codeEmbUnordered_of_liftCodeN hn h)⟩

theorem not_ii4_patternN_emb {n : ℕ} (hn : 2 ≤ n) :
    ¬ OriginalProblems.Patterns.ii4 n (fun _ => True) (CodeEmbN n) := by
  intro hii4
  obtain ⟨c, hc, hbad⟩ := patternN_not_wqo_emb hn
  obtain ⟨i, j, hij, hemb⟩ := hii4 c (fun k => ⟨hc k, trivial⟩)
  exact hbad i j hij (codeEmbN_imp_unordered hemb)

/-- **For every `n ≥ 3`, valid order-`n` patterns of `<₃`-height ≤ 1 are NOT WQO under coverings
(even unordered).** -/
theorem patternN_height1_not_wqo_covers {n : ℕ} (hn : 3 ≤ n) :
    ∃ c : ℕ → ℕ, (∀ i, pattern n (c i) ∧ ∀ x < size (c i), depth3 (c i) x ≤ 1) ∧
      ∀ i j, i < j → ¬ CodeCoversUnordered n (c i) (c j) :=
  ⟨fun k => liftCodeN 3 n (cov3BadCode k),
    fun k => ⟨liftCodeN_pattern hn (cov3BadCode_pattern k), fun x hx => by
      rw [liftCodeN_size] at hx
      rw [liftCodeN_depth3_eq le_rfl hn hx]
      exact cov3BadCode_depth3_le_one k x hx⟩,
    fun _ _ hij h => cov3BadCode_not_covers_unordered hij (codeCoversUnordered_of_liftCodeN hn h)⟩

theorem not_ii4_patternN_covers {n : ℕ} (hn : 3 ≤ n) :
    ¬ OriginalProblems.Patterns.ii4 n (fun _ => True) (CodeCoversN n) := by
  intro hii4
  obtain ⟨c, hc, hbad⟩ := patternN_height1_not_wqo_covers hn
  obtain ⟨i, j, hij, hcov⟩ := hii4 c (fun k => ⟨(hc k).1, trivial⟩)
  exact hbad i j hij (codeCoversN_imp_unordered hcov)

end OrderNNonWQO

/-! ### 5. Complete Sharp Order-`n` (`n : ℕ`) WQO Classification -/

section CompleteClassification

/-- Order-0 patterns (`pattern 0 c`, nonempty finite linear orders) are WQO under exact
embeddings `CodeEmbN 0` (and hence also under `CodeCoversN 0`). -/
theorem pattern0_wqo_emb (c : ℕ → ℕ) :
    ∃ i j, i < j ∧ CodeEmbN 0 (c i) (c j) := by
  classical
  have hwf : WellFounded ((· < ·) : ℕ → ℕ → Prop) := wellFounded_lt
  obtain ⟨i, hi_min⟩ := hwf.has_min (Set.range (fun n => size (c n))) ⟨size (c 0), 0, rfl⟩
  obtain ⟨m, hm⟩ := hi_min.1
  have hle : size (c m) ≤ size (c (m + 1)) := by
    by_contra hlt
    exact hi_min.2 (size (c (m + 1))) ⟨m + 1, rfl⟩ (hm ▸ Nat.lt_of_not_le hlt)
  refine ⟨m, m + 1, Nat.lt_succ_self m,
    fun x => ⟨x.val, lt_of_lt_of_le x.isLt hle⟩,
    fun a b hab => Fin.mk_lt_mk.mpr hab,
    fun k hk1 hk0 => by omega⟩

theorem ii4_pattern0_emb :
    OriginalProblems.Patterns.ii4 0 (fun _ => True) (CodeEmbN 0) :=
  fun f _ => pattern0_wqo_emb f

theorem ii4_pattern0_covers :
    OriginalProblems.Patterns.ii4 0 (fun _ => True) (CodeCoversN 0) := by
  intro f _
  obtain ⟨i, j, hij, hemb⟩ := pattern0_wqo_emb f
  exact ⟨i, j, hij, codeEmbN_imp_coversN hemb⟩

theorem ii4_pattern1_covers :
    OriginalProblems.Patterns.ii4 1 (fun _ => True) (CodeCoversN 1) := by
  intro f hf
  obtain ⟨i, j, hij, hemb⟩ := ii4_pattern1_emb f hf
  exact ⟨i, j, hij, codeEmbN_imp_coversN hemb⟩

theorem ii4_pattern2_coversN :
    OriginalProblems.Patterns.ii4 2 (fun _ => True) (CodeCoversN 2) := by
  intro f hf
  obtain ⟨i, j, hij, hcov⟩ := ii4_pattern2_covers f hf
  exact ⟨i, j, hij, codeCoversN_two_iff.mpr hcov⟩

/-- **Complete Sharp Order-`n` Covering-WQO Classification (`∀ n : ℕ`).**
Valid order-`n` patterns are WQO under order-`n` coverings `CodeCoversN n` if and only if `n ≤ 2`. -/
theorem ii4_coversN_iff (n : ℕ) :
    OriginalProblems.Patterns.ii4 n (fun _ => True) (CodeCoversN n) ↔ n ≤ 2 := by
  constructor
  · intro hii4
    by_contra hgt
    exact not_ii4_patternN_covers (by omega) hii4
  · intro hn
    interval_cases n
    · exact ii4_pattern0_covers
    · exact ii4_pattern1_covers
    · exact ii4_pattern2_coversN

/-- **Complete Sharp Order-`n` Exact-Embedding WQO Classification (`∀ n : ℕ`).**
Valid order-`n` patterns are WQO under order-`n` exact embeddings `CodeEmbN n` if and only if `n ≤ 1`. -/
theorem ii4_embN_iff (n : ℕ) :
    OriginalProblems.Patterns.ii4 n (fun _ => True) (CodeEmbN n) ↔ n ≤ 1 := by
  constructor
  · intro hii4
    by_contra hgt
    exact not_ii4_patternN_emb (by omega) hii4
  · intro hn
    interval_cases n
    · exact ii4_pattern0_emb
    · exact ii4_pattern1_emb

/-- Standalone WQO formulation of the complete order-`n` covering classification. -/
theorem orderN_wqo_covers_iff (n : ℕ) :
    (∀ f : ℕ → ℕ, (∀ i, pattern n (f i)) → ∃ i j, i < j ∧ CodeCoversN n (f i) (f j)) ↔ n ≤ 2 := by
  rw [← ii4_coversN_iff n]
  exact ⟨fun h f hf => h f (fun i => (hf i).1),
    fun h f hf => h f (fun i => ⟨hf i, trivial⟩)⟩

/-- Standalone WQO formulation of the complete order-`n` exact-embedding classification. -/
theorem orderN_wqo_emb_iff (n : ℕ) :
    (∀ f : ℕ → ℕ, (∀ i, pattern n (f i)) → ∃ i j, i < j ∧ CodeEmbN n (f i) (f j)) ↔ n ≤ 1 := by
  rw [← ii4_embN_iff n]
  exact ⟨fun h f hf => h f (fun i => (hf i).1),
    fun h f hf => h f (fun i => ⟨hf i, trivial⟩)⟩

end CompleteClassification

/-! ### 6. Concrete `< ε₀` Verification via `R1Calculator` (`by decide`) -/

section R1CalculatorChecks

/-- Pure-`R₁` `<₁`-reach checks below `ε₀` via `R1Calculator.endpoint` and `intervalCheck`:
`ω ↦ ω + 1`, `ω² ↦ ω² + 2`, `ω^ω ↦ ω^ω + ω + 1`, and `ω^(ω²) ↦ ω^(ω²) + ω² + 2`. -/
theorem r1calc_order1_landmarks_check :
    let n1 : ONote := ONote.oadd .zero 1 .zero
    let n2 : ONote := ONote.oadd .zero 2 .zero
    let nw : ONote := ONote.oadd n1 1 .zero
    let nw1 : ONote := ONote.oadd n1 1 n1
    let nw2 : ONote := ONote.oadd n2 1 .zero
    let nw2_2 : ONote := ONote.oadd n2 1 n2
    let nww : ONote := ONote.oadd nw 1 .zero
    let nww_end : ONote := ONote.oadd nw 1 nw1
    let nww2 : ONote := ONote.oadd nw2 1 .zero
    let nww2_end : ONote := ONote.oadd nw2 1 nw2_2
    R1Calculator.endpoint nw = nw1 ∧
      R1Calculator.endpoint nw2 = nw2_2 ∧
      R1Calculator.endpoint nww = nww_end ∧
      R1Calculator.endpoint nww2 = nww2_end ∧
      R1Calculator.intervalCheck ⟨nw, by decide⟩ ⟨nw1, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nw2, by decide⟩ ⟨nw2_2, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nww, by decide⟩ ⟨nww_end, by decide⟩ = true ∧
      R1Calculator.intervalCheck ⟨nww2, by decide⟩ ⟨nww2_end, by decide⟩ = true := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.RnOrderNPatternWQO

#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.tree_gEmb_exact_transfer
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.forest_gEmb_exact_transfer
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.pattern1_labeled_wqo_emb
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.pattern1_wqo_emb
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.ii4_pattern1_emb
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.pattern1_wqo_emb_value
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.pattern2_labeled_boundedDepth_wqo_covers_exact1
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.pattern2_labeled_boundedDepth_wqo_covers
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.pointed_pattern2_boundedDepth_wqo_covers
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.liftCodeN_pattern
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.patternN_not_wqo_emb
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.not_ii4_patternN_emb
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.patternN_height1_not_wqo_covers
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.not_ii4_patternN_covers
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.ii4_coversN_iff
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.ii4_embN_iff
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.orderN_wqo_covers_iff
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.orderN_wqo_emb_iff
#print axioms LogicUnity.CrossRepo.RnOrderNPatternWQO.r1calc_order1_landmarks_check
