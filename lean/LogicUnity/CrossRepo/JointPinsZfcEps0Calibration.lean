import LogicUnity.CrossRepo.JointPinsCoreLocation
import R1Calculator.Correctness

/-! # Unconditional ZFC `ε₀` Calibration of `S_top` and `C_E`, and `ε₀ · ω` Lower Bound for `Tri`

Addresses active target `JOINTPINS` in `ROADMAP.md` (continuing from A-R1520
`JointPinsCoreLocation` and non-overlapping with `1850`, `1855`, `1900`, `1910-pointwise-least`):

1. **General positive-reflection lower-bound theorem (`PosReflect`, `PosTree`):**
   For any binary relation `R` on `Ordinal.{0}` that is downward-closed on the right and
   positively finitely reflecting (`PosReflect R`), we define finite nested positive trees
   `PosTree` with ordinal values `val T < ε₀` (realizing every tower `ω ↑↑ n` via `towerTree n`),
   and prove by structural induction on `PosTree` and well-founded induction on `val T` that any
   realization of `T` strictly inside `(a, b)` forces `a + val T ≤ b` (`realTree_le`).
   Moreover, any strictly increasing `R`-clique of size `treeSize T` inside `(a, b)` realizes `T`
   (`realTree_of_clique`).

2. **Unconditional ZFC `ε₀` calibration of `S_top`, `C_E`, and all `Core` points:**
   Instantiating `PosReflect` with `JointPins.Reach` (`posReflect_reach`) and using ZFC
   unboundedness of `Core` in `Ordinal.{0}` (`exists_core_gt`), we obtain unconditionally in ZFC:
   - For every `Core a` in `Ordinal.{0}`: `∀ x < a, x + eps0 ≤ a`, `eps0 ≤ a`, and `a % eps0 = 0`
     (`core_add_eps0_le`, `core_eps0_le`, `core_mod_eps0`).
   - Using the unparameterized width-0 clique demands `cliqueDemand k : PosDemand (k + 1)`:
     `eps0 ≤ S_top ≤ C_E` unconditionally in ZFC (`eps0_le_S_top`, `eps0_le_least_core`), where
     `S_top = (iterCore ordinal_omegaRegular 1).1` and `C_E = coreLimit ordinal_omegaRegular`.

3. **Unconditional ZFC `ε₀ · ω` lower bound for `Tri` (`E 1`) and proper shift rows (`Shift (n + 1)`):**
   For any `E (n + 1) x y` with `Shift (n + 1) x y` in `Ordinal.{0}`:
   - `{v < x 0 | Reach v (x 0)}` is cofinal in `x 0` (`shift_succ_reach_cofinal`), hence `x 0`
     cannot satisfy `Min1E` (`shift_succ_not_min1E`).
   - `∀ u < x 0, u + eps0 * ω ≤ x 0`, `eps0 * ω ≤ x 0`, and `x 0 % (eps0 * ω) = 0`
     (`shift_succ_add_eps0_mul_omega_le`, `shift_succ_eps0_mul_omega_le`,
     `shift_succ_mod_eps0_mul_omega`), specializing directly to `Tri a b c` (`tri_eps0_mul_omega_le`).
   - Conditionally, if any proper `Shift (n + 1)` row (in particular any `Tri` row) exists in
     `Ordinal.{0}`, then `eps0 * ω < S_top ≤ C_E` (`eps0_mul_omega_lt_S_top_of_shift_succ`).

4. **`R1Calculator` checks below `ε₀` (`by decide`):**
   Kernel-verified `endpoint` and `intervalCheck` checks at `ω`, `ω²`, `ω^ω`, `ω^(ω²)`, and
   `ω^(ω^ω)`.
-/

namespace LogicUnity.CrossRepo.JointPinsZfcEps0Calibration

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

/-! ### 1. Positive finite reflection (`PosReflect`) and nested positive trees (`PosTree`) -/

section PosTreeTheory

/-- A binary relation `R` on `Ordinal.{0}` that is downward-closed on the right and positively
finitely reflecting. -/
structure PosReflect (R : O → O → Prop) : Prop where
  down : ∀ {a b c : O}, R a c → a ≤ b → b ≤ c → R a b
  reflect : ∀ {a c : O}, R a c → ∀ F : Finset O, (∀ p ∈ F, p < c) →
    ∃ h : O → O,
      (∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q) ∧
      (∀ p ∈ F, p < a → h p = p) ∧
      (∀ p ∈ F, h p < a) ∧
      (∀ u ∈ F, ∀ v ∈ F, R u v → R (h u) (h v))

/-- Finite rooted trees representing nested positive `R`-configurations below `ε₀`. -/
inductive PosTree : Type
  | node : List PosTree → PosTree

mutual
/-- Ordinal value of a `PosTree`: `val (.node cs) = ω ^ (valF cs)`. -/
noncomputable def PosTree.val : PosTree → O
  | .node cs => ω ^ (PosTree.valF cs)

/-- Ordinal value of a forest of `PosTree`s (right-associated sum of tree values). -/
noncomputable def PosTree.valF : List PosTree → O
  | [] => 0
  | t :: ts => t.val + PosTree.valF ts
end

@[simp] theorem PosTree.val_node (cs : List PosTree) :
    (PosTree.node cs).val = ω ^ (PosTree.valF cs) := by
  simp [PosTree.val]

@[simp] theorem PosTree.val_leaf : (PosTree.node []).val = 1 := by
  simp [PosTree.val, PosTree.valF]

@[simp] theorem PosTree.valF_nil : PosTree.valF [] = 0 := by
  simp [PosTree.valF]

@[simp] theorem PosTree.valF_cons (t : PosTree) (ts : List PosTree) :
    PosTree.valF (t :: ts) = t.val + PosTree.valF ts := by
  simp [PosTree.valF]

@[simp] theorem PosTree.valF_singleton (t : PosTree) : PosTree.valF [t] = t.val := by
  simp [PosTree.valF]

theorem PosTree.valF_append (us vs : List PosTree) :
    PosTree.valF (us ++ vs) = PosTree.valF us + PosTree.valF vs := by
  induction us with
  | nil => simp
  | cons u us ih => simp [ih, add_assoc]

theorem PosTree.val_pos (T : PosTree) : 0 < T.val := by
  cases T with
  | node cs =>
    rw [PosTree.val_node]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos

theorem PosTree.val_le_valF_of_mem {t : PosTree} {fs : List PosTree} (ht : t ∈ fs) :
    t.val ≤ PosTree.valF fs := by
  induction fs with
  | nil => cases ht
  | cons u us ih =>
    rw [PosTree.valF_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact le_self_add
    · exact (ih hmem).trans le_add_self

theorem PosTree.valF_replicate (n : ℕ) (T : PosTree) :
    PosTree.valF (List.replicate n T) = T.val * (n : O) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, PosTree.valF_cons, ih]
    calc T.val + T.val * (n : O)
        = T.val * 1 + T.val * (n : O) := by rw [mul_one]
      _ = T.val * (1 + (n : O)) := by rw [← mul_add]
      _ = T.val * ((n + 1 : ℕ) : O) := by
          congr 1
          rw [← Nat.cast_one, ← Nat.cast_add, add_comm]

private theorem list_exists_concat_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ us last, l = us ++ [last] :=
  ⟨l.dropLast, l.getLast h, (List.dropLast_append_getLast h).symm⟩

/-- Fundamental sequence of forests for a nonempty child list `cs`. -/
def predForest : List PosTree → ℕ → List PosTree
  | [], _ => []
  | [t], n =>
    match t with
    | .node [] => List.replicate (n + 1) (.node [])
    | .node (d :: ds) => [.node (predForest (d :: ds) n)]
  | u :: u' :: us, n =>
    match h : (u' :: us).getLast (by simp) with
    | .node [] => List.replicate (n + 1) (.node (u :: (u' :: us).dropLast))
    | .node (d :: ds) => [.node (u :: (u' :: us).dropLast ++ predForest (d :: ds) n)]
termination_by cs _ => sizeOf cs
decreasing_by
  · simp_wf; omega
  · have hmem : (u' :: us).getLast (by simp) ∈ u' :: us := List.getLast_mem _
    have hlt := List.sizeOf_lt_of_mem hmem
    rw [h] at hlt
    simp only [PosTree.node.sizeOf_spec, List.cons.sizeOf_spec] at hlt ⊢
    simp_wf
    omega

theorem predForest_eq_append (us : List PosTree) (last : PosTree) (n : ℕ) :
    predForest (us ++ [last]) n =
      match last with
      | .node [] => List.replicate (n + 1) (.node us)
      | .node (d :: ds) => [.node (us ++ predForest (d :: ds) n)] := by
  cases us with
  | nil =>
    cases last with
    | node cs =>
      cases cs <;> simp [predForest]
  | cons u us' =>
    cases us' with
    | nil =>
      cases last with
      | node cs =>
        cases cs <;> simp [predForest]
    | cons u' us'' =>
      have hlast' : (u' :: (us'' ++ [last])).getLast (by simp) = last := by simp
      have hdrop' : (u' :: (us'' ++ [last])).dropLast = u' :: us'' := by
        simpa [List.cons_append] using (List.dropLast_concat (l₁ := u' :: us'') (b := last))
      cases last with
      | node cs =>
        cases cs with
        | nil =>
          simp only [List.cons_append, predForest, hdrop']
          split
          · rfl
          · rename_i d ds h; rw [hlast'] at h; cases h
        | cons d ds =>
          simp only [List.cons_append, predForest, hdrop', List.cons_append]
          split
          · rename_i h; rw [hlast'] at h; cases h
          · rename_i d' ds' h
            rw [hlast'] at h
            cases h
            rfl

theorem predForest_ne_nil {cs : List PosTree} (hcs : cs ≠ []) (n : ℕ) :
    predForest cs n ≠ [] := by
  obtain ⟨us, last, rfl⟩ := list_exists_concat_of_ne_nil hcs
  rw [predForest_eq_append]
  cases last with
  | node ds =>
    cases ds <;> simp

theorem valF_predForest_lt_and_iSup :
    ∀ (cs : List PosTree), cs ≠ [] →
      (∀ n : ℕ, PosTree.valF (predForest cs n) < (PosTree.node cs).val) ∧
      (⨆ n : ℕ, PosTree.valF (predForest cs n)) = (PosTree.node cs).val := by
  suffices ∀ N : ℕ, ∀ cs : List PosTree, sizeOf cs = N → cs ≠ [] →
      (∀ n : ℕ, PosTree.valF (predForest cs n) < (PosTree.node cs).val) ∧
      (⨆ n : ℕ, PosTree.valF (predForest cs n)) = (PosTree.node cs).val from
    fun cs hcs => this (sizeOf cs) cs rfl hcs
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro cs hN hcs
    obtain ⟨us, last, rfl⟩ := list_exists_concat_of_ne_nil hcs
    cases last with
    | node ds =>
      cases ds with
      | nil =>
        have hval : (PosTree.node (us ++ [.node []])).val = (PosTree.node us).val * ω := by
          rw [PosTree.val_node, PosTree.valF_append, PosTree.valF_singleton, PosTree.val_leaf,
            Ordinal.opow_add, Ordinal.opow_one, PosTree.val_node]
        have hstep (n : ℕ) : PosTree.valF (predForest (us ++ [.node []]) n) =
            (PosTree.node us).val * ((n + 1 : ℕ) : O) := by
          rw [predForest_eq_append, PosTree.valF_replicate]
        constructor
        · intro n
          rw [hstep n, hval]
          exact (Ordinal.isNormal_mul_right (PosTree.val_pos _)).strictMono
            (Ordinal.natCast_lt_omega0 (n + 1))
        · simp_rw [hstep]
          rw [hval]
          apply le_antisymm
          · refine Ordinal.iSup_le fun n => ?_
            exact ((Ordinal.isNormal_mul_right (PosTree.val_pos _)).strictMono
              (Ordinal.natCast_lt_omega0 (n + 1))).le
          · have hsup : (PosTree.node us).val * ω =
                ⨆ n : ℕ, (PosTree.node us).val * (n : O) := by
              rw [← Ordinal.iSup_natCast,
                (Ordinal.isNormal_mul_right (PosTree.val_pos _)).map_iSup Ordinal.bddAbove_of_small]
            rw [hsup]
            refine Ordinal.iSup_le fun n => ?_
            exact le_trans
              ((Ordinal.isNormal_mul_right (PosTree.val_pos _)).monotone
                (Nat.cast_le.mpr (Nat.le_succ n)))
              (Ordinal.le_iSup (fun m : ℕ => (PosTree.node us).val * ((m + 1 : ℕ) : O)) n)
      | cons d ds =>
        have hlt_size : sizeOf (d :: ds) < N := by
          have hmem : PosTree.node (d :: ds) ∈ us ++ [.node (d :: ds)] := by simp
          have h1 := List.sizeOf_lt_of_mem hmem
          simp only [PosTree.node.sizeOf_spec] at h1
          omega
        obtain ⟨ih_lt, ih_sup⟩ := ih (sizeOf (d :: ds)) hlt_size (d :: ds) rfl (by simp)
        have hstep (n : ℕ) : PosTree.valF (predForest (us ++ [.node (d :: ds)]) n) =
            ω ^ (PosTree.valF us + PosTree.valF (predForest (d :: ds) n)) := by
          rw [predForest_eq_append, PosTree.valF_singleton, PosTree.val_node, PosTree.valF_append]
        have hval : (PosTree.node (us ++ [.node (d :: ds)])).val =
            ω ^ (PosTree.valF us + (PosTree.node (d :: ds)).val) := by
          rw [PosTree.val_node, PosTree.valF_append, PosTree.valF_singleton]
        constructor
        · intro n
          rw [hstep n, hval]
          exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
            ((Ordinal.isNormal_add_right (PosTree.valF us)).strictMono (ih_lt n))
        · simp_rw [hstep]
          rw [hval, ← ih_sup]
          have h1 : ω ^ (PosTree.valF us + ⨆ n : ℕ, PosTree.valF (predForest (d :: ds) n)) =
              ω ^ (⨆ n : ℕ, (PosTree.valF us + PosTree.valF (predForest (d :: ds) n))) := by
            rw [(Ordinal.isNormal_add_right (PosTree.valF us)).map_iSup Ordinal.bddAbove_of_small]
          rw [h1, (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]

/-! #### Witness realization of `PosTree` and forests inside `(a, b)` -/

mutual
/-- `S` witnesses a positive realization of `T` inside `(a, b)` using only `<` and `R`. -/
def RealTreeIn (R : O → O → Prop) (S : Finset O) : PosTree → O → O → Prop
  | .node [], a, b => ∃ p ∈ S, a < p ∧ p < b
  | .node (t :: ts), a, b =>
      ∃ r ∈ S, ∃ d ∈ S, a < r ∧ r < d ∧ d < b ∧ R r d ∧ RealForestIn R S (t :: ts) r d

/-- `S` witnesses a positive realization of a forest `fs` inside `(a, b)`. -/
def RealForestIn (R : O → O → Prop) (S : Finset O) : List PosTree → O → O → Prop
  | [], a, b => a < b
  | [t], a, b => RealTreeIn R S t a b
  | t :: t' :: ts, a, b =>
      ∃ m ∈ S, a < m ∧ m < b ∧ RealTreeIn R S t a m ∧ RealForestIn R S (t' :: ts) m b
end

/-- `T` is realized strictly inside `(a, b)` by some finite witness set `S ⊆ (a, b)`. -/
def RealTree (R : O → O → Prop) (T : PosTree) (a b : O) : Prop :=
  ∃ S : Finset O, (∀ p ∈ S, a < p ∧ p < b) ∧ RealTreeIn R S T a b

/-- Forest `fs` is realized strictly inside `(a, b)` by some finite witness set `S ⊆ (a, b)`. -/
def RealForest (R : O → O → Prop) (fs : List PosTree) (a b : O) : Prop :=
  ∃ S : Finset O, (∀ p ∈ S, a < p ∧ p < b) ∧ RealForestIn R S fs a b

mutual
theorem realTreeIn_mono_set {R : O → O → Prop} {S S' : Finset O} (hSS' : S ⊆ S') :
    ∀ {T : PosTree} {a b : O}, RealTreeIn R S T a b → RealTreeIn R S' T a b
  | .node [], _, _, ⟨p, hp, hap, hpb⟩ => ⟨p, hSS' hp, hap, hpb⟩
  | .node (_ :: _), _, _, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ =>
      ⟨r, hSS' hr, d, hSS' hd, har, hrd, hdb, hR, realForestIn_mono_set hSS' hf⟩

theorem realForestIn_mono_set {R : O → O → Prop} {S S' : Finset O} (hSS' : S ⊆ S') :
    ∀ {fs : List PosTree} {a b : O}, RealForestIn R S fs a b → RealForestIn R S' fs a b
  | [], _, _, hab => hab
  | [_], _, _, ht => realTreeIn_mono_set hSS' ht
  | _ :: _ :: _, _, _, ⟨m, hm, ham, hmb, ht, hf⟩ =>
      ⟨m, hSS' hm, ham, hmb, realTreeIn_mono_set hSS' ht, realForestIn_mono_set hSS' hf⟩
end

mutual
theorem realTreeIn_filter {R : O → O → Prop} {S : Finset O} :
    ∀ {T : PosTree} {a b : O}, RealTreeIn R S T a b →
      RealTreeIn R (S.filter fun x => a < x ∧ x < b) T a b
  | .node [], _, _, ⟨p, hp, hap, hpb⟩ =>
      ⟨p, Finset.mem_filter.mpr ⟨hp, hap, hpb⟩, hap, hpb⟩
  | .node (_ :: _), a, b, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ => by
      refine ⟨r, Finset.mem_filter.mpr ⟨hr, har, hrd.trans hdb⟩,
        d, Finset.mem_filter.mpr ⟨hd, har.trans hrd, hdb⟩, har, hrd, hdb, hR, ?_⟩
      have hsub : (S.filter fun x => r < x ∧ x < d) ⊆ (S.filter fun x => a < x ∧ x < b) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hrx, hxd⟩
        exact Finset.mem_filter.mpr ⟨hxS, har.trans hrx, hxd.trans hdb⟩
      exact realForestIn_mono_set hsub (realForestIn_filter hf)

theorem realForestIn_filter {R : O → O → Prop} {S : Finset O} :
    ∀ {fs : List PosTree} {a b : O}, RealForestIn R S fs a b →
      RealForestIn R (S.filter fun x => a < x ∧ x < b) fs a b
  | [], _, _, hab => hab
  | [_], _, _, ht => realTreeIn_filter ht
  | _ :: _ :: _, a, b, ⟨m, hm, ham, hmb, ht, hf⟩ => by
      refine ⟨m, Finset.mem_filter.mpr ⟨hm, ham, hmb⟩, ham, hmb, ?_, ?_⟩
      · have hsub1 : (S.filter fun x => a < x ∧ x < m) ⊆ (S.filter fun x => a < x ∧ x < b) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hax, hxm⟩
          exact Finset.mem_filter.mpr ⟨hxS, hax, hxm.trans hmb⟩
        exact realTreeIn_mono_set hsub1 (realTreeIn_filter ht)
      · have hsub2 : (S.filter fun x => m < x ∧ x < b) ⊆ (S.filter fun x => a < x ∧ x < b) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hmx, hxb⟩
          exact Finset.mem_filter.mpr ⟨hxS, ham.trans hmx, hxb⟩
        exact realForestIn_mono_set hsub2 (realForestIn_filter hf)
end

mutual
theorem realTreeIn_map {R : O → O → Prop} {S F : Finset O} {h : O → O}
    (hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    (hkeep : ∀ u ∈ F, ∀ v ∈ F, R u v → R (h u) (h v))
    (hSF : S ⊆ F) :
    ∀ {T : PosTree} {a b : O}, a ∈ F → b ∈ F → RealTreeIn R S T a b →
      RealTreeIn R (S.image h) T (h a) (h b)
  | .node [], a, b, haF, hbF, ⟨p, hp, hap, hpb⟩ =>
      ⟨h p, Finset.mem_image_of_mem h hp,
        hmono a haF p (hSF hp) hap, hmono p (hSF hp) b hbF hpb⟩
  | .node (_ :: _), a, b, haF, hbF, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ =>
      ⟨h r, Finset.mem_image_of_mem h hr, h d, Finset.mem_image_of_mem h hd,
        hmono a haF r (hSF hr) har, hmono r (hSF hr) d (hSF hd) hrd,
        hmono d (hSF hd) b hbF hdb, hkeep r (hSF hr) d (hSF hd) hR,
        realForestIn_map hmono hkeep hSF (hSF hr) (hSF hd) hf⟩

theorem realForestIn_map {R : O → O → Prop} {S F : Finset O} {h : O → O}
    (hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    (hkeep : ∀ u ∈ F, ∀ v ∈ F, R u v → R (h u) (h v))
    (hSF : S ⊆ F) :
    ∀ {fs : List PosTree} {a b : O}, a ∈ F → b ∈ F → RealForestIn R S fs a b →
      RealForestIn R (S.image h) fs (h a) (h b)
  | [], a, b, haF, hbF, hab => hmono a haF b hbF hab
  | [_], _, _, haF, hbF, ht => realTreeIn_map hmono hkeep hSF haF hbF ht
  | _ :: _ :: _, a, b, haF, hbF, ⟨m, hm, ham, hmb, ht, hf⟩ =>
      ⟨h m, Finset.mem_image_of_mem h hm,
        hmono a haF m (hSF hm) ham, hmono m (hSF hm) b hbF hmb,
        realTreeIn_map hmono hkeep hSF haF (hSF hm) ht,
        realForestIn_map hmono hkeep hSF (hSF hm) hbF hf⟩
end

theorem realForestIn_append_of_split {R : O → O → Prop} {S : Finset O}
    {us vs : List PosTree} (hus : us ≠ []) (hvs : vs ≠ [])
    {a m b : O} (hm : m ∈ S) (ham : a < m) (hmb : m < b)
    (hu : RealForestIn R S us a m) (hv : RealForestIn R S vs m b) :
    RealForestIn R S (us ++ vs) a b := by
  induction us generalizing a with
  | nil => exact (hus rfl).elim
  | cons u us' ih =>
    cases us' with
    | nil =>
      cases vs with
      | nil => exact (hvs rfl).elim
      | cons v vs' =>
        exact ⟨m, hm, ham, hmb, hu, hv⟩
    | cons u' us'' =>
      rcases hu with ⟨m₁, hm₁, ham₁, hm₁m, htu, hfu⟩
      have hrec := ih (by simp) hm₁m hfu
      exact ⟨m₁, hm₁, ham₁, hm₁m.trans hmb, htu, hrec⟩

theorem realForestIn_split_concat {R : O → O → Prop} {S : Finset O}
    {us : List PosTree} (hus : us ≠ []) {last : PosTree} {a b : O}
    (h : RealForestIn R S (us ++ [last]) a b) :
    ∃ m ∈ S, a < m ∧ m < b ∧ RealForestIn R S us a m ∧ RealTreeIn R S last m b := by
  induction us generalizing a with
  | nil => exact (hus rfl).elim
  | cons u us' ih =>
    cases us' with
    | nil =>
      rcases h with ⟨m, hm, ham, hmb, htu, htl⟩
      exact ⟨m, hm, ham, hmb, htu, htl⟩
    | cons u' us'' =>
      rcases h with ⟨m₁, hm₁, ham₁, hm₁b, htu, hrest⟩
      obtain ⟨m, hm, hm₁m, hmb, hfu', htl⟩ := ih (by simp) hrest
      exact ⟨m, hm, ham₁.trans hm₁m, hmb, ⟨m₁, hm₁, ham₁, hm₁m, htu, hfu'⟩, htl⟩

theorem realTree_mono_interval {R : O → O → Prop} {T : PosTree} {a a' b b' : O}
    (haa' : a' ≤ a) (hbb' : b ≤ b') (h : RealTree R T a b) :
    RealTree R T a' b' := by
  obtain ⟨S, hS, hT⟩ := h
  refine ⟨S, fun p hp => ⟨haa'.trans_lt (hS p hp).1, (hS p hp).2.trans_le hbb'⟩, ?_⟩
  cases T with
  | node cs =>
    cases cs with
    | nil =>
      rcases hT with ⟨p, hp, hap, hpb⟩
      exact ⟨p, hp, haa'.trans_lt hap, hpb.trans_le hbb'⟩
    | cons t ts =>
      rcases hT with ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩
      exact ⟨r, hr, d, hd, haa'.trans_lt har, hrd, hdb.trans_le hbb', hR, hf⟩

/-- Iterating a step that produces a `RealTree R T cur next` with `cur < next < r` yields
`RealForest R (List.replicate (n + 1) T) a r`. -/
theorem realForest_replicate_of_step {R : O → O → Prop} {T : PosTree} {r : O}
    (hstep : ∀ cur < r, ∃ next, cur < next ∧ next < r ∧ RealTree R T cur next) :
    ∀ (n : ℕ) {a : O}, a < r → RealForest R (List.replicate (n + 1) T) a r
  | 0, a, har => by
    obtain ⟨next, _, hnr, hT⟩ := hstep a har
    rw [List.replicate_one]
    exact realTree_mono_interval le_rfl hnr.le hT
  | n + 1, a, har => by
    obtain ⟨next, han, hnr, ⟨S₁, hS₁, hT₁⟩⟩ := hstep a har
    obtain ⟨S₂, hS₂, hF₂⟩ := realForest_replicate_of_step hstep n hnr
    let S : Finset O := insert next (S₁ ∪ S₂)
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_union] at hp
      rcases hp with rfl | hp | hp
      · exact ⟨han, hnr⟩
      · exact ⟨(hS₁ p hp).1, (hS₁ p hp).2.trans hnr⟩
      · exact ⟨han.trans (hS₂ p hp).1, (hS₂ p hp).2⟩
    · rw [List.replicate_succ]
      change ∃ m ∈ S, a < m ∧ m < r ∧ RealTreeIn R S T a m ∧
        RealForestIn R S (List.replicate (n + 1) T) m r
      refine ⟨next, Finset.mem_insert_self _ _, han, hnr, ?_, ?_⟩
      · exact realTreeIn_mono_set
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hT₁
      · exact realForestIn_mono_set
          (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hF₂

theorem realForestIn_mono_right {R : O → O → Prop} {S : Finset O} :
    ∀ {fs : List PosTree} {a b b' : O}, b ≤ b' → RealForestIn R S fs a b →
      RealForestIn R S fs a b'
  | [], _, _, _, hbb', hab => hab.trans_le hbb'
  | [t], _, _, _, hbb', ht => by
      cases t with
      | node cs =>
        cases cs with
        | nil =>
          rcases ht with ⟨p, hp, hap, hpb⟩
          exact ⟨p, hp, hap, hpb.trans_le hbb'⟩
        | cons u us =>
          rcases ht with ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩
          exact ⟨r, hr, d, hd, har, hrd, hdb.trans_le hbb', hR, hf⟩
  | _ :: _ :: _, _, _, _, hbb', ⟨m, hm, ham, hmb, ht, hf⟩ =>
      ⟨m, hm, ham, hmb.trans_le hbb', ht, realForestIn_mono_right hbb' hf⟩

/-- **Positive reflection descent for `PosTree`:** if `R` satisfies `PosReflect R`, then any
realization of `.node cs` (`cs ≠ []`) in `(a, b)` yields realizations of every `predForest cs n`
in `(a, b)`. -/
theorem realTree_predForest {R : O → O → Prop} (hR : PosReflect R) :
    ∀ (cs : List PosTree), cs ≠ [] →
      ∀ {a b : O}, RealTree R (.node cs) a b →
        ∀ n : ℕ, RealForest R (predForest cs n) a b := by
  suffices ∀ N : ℕ, ∀ cs : List PosTree, sizeOf cs = N → cs ≠ [] →
      ∀ {a b : O}, RealTree R (.node cs) a b →
        ∀ n : ℕ, RealForest R (predForest cs n) a b from
    fun cs hcs {_ _} hT n => this (sizeOf cs) cs rfl hcs hT n
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro cs hN hcs a b hT n
    obtain ⟨us, last, rfl⟩ := list_exists_concat_of_ne_nil hcs
    obtain ⟨S, hS, hTin⟩ := hT
    have hne_cons : ∃ t ts, us ++ [last] = t :: ts := by
      cases us with
      | nil => exact ⟨last, [], rfl⟩
      | cons u us' => exact ⟨u, us' ++ [last], rfl⟩
    obtain ⟨t₀, ts₀, heq⟩ := hne_cons
    rw [heq] at hTin
    rcases hTin with ⟨r, hr, d, hd, har, hrd, hdb, hRrd, hf⟩
    rw [← heq] at hf
    cases last with
    | node ds =>
      cases ds with
      | nil =>
        rw [predForest_eq_append]
        have hstep : ∀ cur < r, ∃ next, cur < next ∧ next < r ∧ RealTree R (.node us) cur next := by
          intro cur hcur
          cases us with
          | nil =>
            -- Reflect {cur, r} below r via R r d, twice to get cur < p < next < r.
            let F₁ : Finset O := {cur, r}
            have low₁ : ∀ x ∈ F₁, x < d := by
              intro x hx
              simp only [F₁, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hcur.trans hrd
              · exact hrd
            obtain ⟨h₁, hm₁, hfix₁, hbd₁, _⟩ := hR.reflect hRrd F₁ low₁
            have hcur₁ : h₁ cur = cur := hfix₁ cur (by simp [F₁]) hcur
            have hp_lt : cur < h₁ r := by
              rw [← hcur₁]; exact hm₁ cur (by simp [F₁]) r (by simp [F₁]) hcur
            have hp_r : h₁ r < r := hbd₁ r (by simp [F₁])
            let F₂ : Finset O := {h₁ r, r}
            have low₂ : ∀ x ∈ F₂, x < d := by
              intro x hx
              simp only [F₂, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hp_r.trans hrd
              · exact hrd
            obtain ⟨h₂, hm₂, hfix₂, hbd₂, _⟩ := hR.reflect hRrd F₂ low₂
            have hfix_p : h₂ (h₁ r) = h₁ r := hfix₂ (h₁ r) (by simp [F₂]) hp_r
            have hnext_gt : h₁ r < h₂ r := by
              rw [← hfix_p]; exact hm₂ (h₁ r) (by simp [F₂]) r (by simp [F₂]) hp_r
            have hnext_r : h₂ r < r := hbd₂ r (by simp [F₂])
            exact ⟨h₂ r, hp_lt.trans hnext_gt, hnext_r,
              ⟨{h₁ r}, by simp [hp_lt, hnext_gt], ⟨h₁ r, Finset.mem_singleton_self _, hp_lt, hnext_gt⟩⟩⟩
          | cons u us' =>
            obtain ⟨m, hm, hrm, hmd, hfus, htleaf⟩ := realForestIn_split_concat (by simp) hf
            rcases htleaf with ⟨p, hp, hmp, hpd⟩
            have hRrm : R r m := hR.down hRrd hrm.le hmd.le
            let Sus : Finset O := S.filter fun x => r < x ∧ x < m
            have hfus' : RealForestIn R Sus (u :: us') r m := realForestIn_filter hfus
            let F : Finset O := insert cur (insert r (insert m (insert p Sus)))
            have lowF : ∀ x ∈ F, x < d := by
              intro x hx
              simp only [F, Finset.mem_insert] at hx
              rcases hx with rfl | rfl | rfl | rfl | hx
              · exact hcur.trans hrd
              · exact hrd
              · exact hmd
              · exact hpd
              · exact (Finset.mem_filter.mp hx).2.2.trans hmd
            obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := hR.reflect hRrd F lowF
            have mcur : cur ∈ F := Finset.mem_insert_self _ _
            have mr : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have mm : m ∈ F :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            have mp : p ∈ F := Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
            have hSusF : Sus ⊆ F := fun x hx =>
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)))
            have hcur_eq : h cur = cur := hfixF cur mcur hcur
            have h1 : cur < h r := by rw [← hcur_eq]; exact hmF cur mcur r mr hcur
            have h2 : h r < h m := hmF r mr m mm hrm
            have h3 : h m < h p := hmF m mm p mp hmp
            have h4 : h p < r := hbdF p mp
            have hRhm : R (h r) (h m) := hkeepF r mr m mm hRrm
            have hfus_img : RealForestIn R (Sus.image h) (u :: us') (h r) (h m) :=
              realForestIn_map hmF hkeepF hSusF mr mm hfus'
            let Snew : Finset O := insert (h r) (insert (h m) (Sus.image h))
            refine ⟨h p, h1.trans (h2.trans h3), h4, ⟨Snew, ?_, ?_⟩⟩
            · intro x hx
              simp only [Snew, Finset.mem_insert, Finset.mem_image] at hx
              rcases hx with rfl | rfl | ⟨y, hy, rfl⟩
              · exact ⟨h1, h2.trans h3⟩
              · exact ⟨h1.trans h2, h3⟩
              · rcases Finset.mem_filter.mp hy with ⟨_, hry, hym⟩
                exact ⟨h1.trans (hmF r mr y (hSusF hy) hry),
                  (hmF y (hSusF hy) m mm hym).trans h3⟩
            · exact ⟨h r, Finset.mem_insert_self _ _, h m,
                Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                h1, h2, h3, hRhm,
                realForestIn_mono_set
                  ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) hfus_img⟩
        obtain ⟨S', hS', hF'⟩ := realForest_replicate_of_step hstep n har
        exact ⟨S', fun p hp => ⟨(hS' p hp).1, (hS' p hp).2.trans (hrd.trans hdb)⟩,
          realForestIn_mono_right (hrd.trans hdb).le hF'⟩
      | cons d₀ ds₀ =>
        rw [predForest_eq_append]
        have hlt_size : sizeOf (d₀ :: ds₀) < N := by
          have hmem : PosTree.node (d₀ :: ds₀) ∈ us ++ [.node (d₀ :: ds₀)] := by simp
          have h1 := List.sizeOf_lt_of_mem hmem
          simp only [PosTree.node.sizeOf_spec] at h1
          omega
        cases us with
        | nil =>
          have hTds : RealTree R (.node (d₀ :: ds₀)) r d :=
            ⟨S.filter fun x => r < x ∧ x < d,
              fun x hx => (Finset.mem_filter.mp hx).2,
              realTreeIn_filter hf⟩
          obtain ⟨S', hS', hF'⟩ := ih (sizeOf (d₀ :: ds₀)) hlt_size (d₀ :: ds₀) rfl (by simp) hTds n
          have hne_pf : predForest (d₀ :: ds₀) n ≠ [] := predForest_ne_nil (by simp) n
          obtain ⟨q, qs, hpf⟩ := List.exists_cons_of_ne_nil hne_pf
          let Snew : Finset O := insert r (insert d S')
          refine ⟨Snew, ?_, ?_⟩
          · intro x hx
            simp only [Snew, Finset.mem_insert] at hx
            rcases hx with rfl | rfl | hx
            · exact ⟨har, hrd.trans hdb⟩
            · exact ⟨har.trans hrd, hdb⟩
            · exact ⟨har.trans (hS' x hx).1, (hS' x hx).2.trans hdb⟩
          · simp only [List.nil_append, RealForestIn, hpf]
            refine ⟨r, Finset.mem_insert_self _ _, d,
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              har, hrd, hdb, hRrd, ?_⟩
            rw [← hpf]
            exact realForestIn_mono_set
              ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) hF'
        | cons u us' =>
          obtain ⟨m, hm, hrm, hmd, hfus, hTds_in⟩ := realForestIn_split_concat (by simp) hf
          have hTds : RealTree R (.node (d₀ :: ds₀)) m d :=
            ⟨S.filter fun x => m < x ∧ x < d,
              fun x hx => (Finset.mem_filter.mp hx).2,
              realTreeIn_filter hTds_in⟩
          obtain ⟨S', hS', hF'⟩ := ih (sizeOf (d₀ :: ds₀)) hlt_size (d₀ :: ds₀) rfl (by simp) hTds n
          have hne_pf : predForest (d₀ :: ds₀) n ≠ [] := predForest_ne_nil (by simp) n
          let Sus : Finset O := S.filter fun x => r < x ∧ x < m
          let Snew : Finset O := insert r (insert d (insert m (Sus ∪ S')))
          refine ⟨Snew, ?_, ?_⟩
          · intro x hx
            simp only [Snew, Finset.mem_insert, Finset.mem_union] at hx
            rcases hx with rfl | rfl | rfl | hx | hx
            · exact ⟨har, hrd.trans hdb⟩
            · exact ⟨har.trans hrd, hdb⟩
            · exact ⟨har.trans hrm, hmd.trans hdb⟩
            · rcases Finset.mem_filter.mp hx with ⟨_, hrx, hxm⟩
              exact ⟨har.trans hrx, (hxm.trans hmd).trans hdb⟩
            · exact ⟨(har.trans hrm).trans (hS' x hx).1, (hS' x hx).2.trans hdb⟩
          · simp only [RealForestIn, List.cons_append]
            refine ⟨r, Finset.mem_insert_self _ _, d,
              Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              har, hrd, hdb, hRrd, ?_⟩
            have hsub_us : Sus ⊆ Snew := fun x hx =>
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))
            have hsub_pf : S' ⊆ Snew := fun x hx =>
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
            have hfus' : RealForestIn R Snew (u :: us') r m :=
              realForestIn_mono_set hsub_us (realForestIn_filter hfus)
            have hF'' : RealForestIn R Snew (predForest (d₀ :: ds₀) n) m d :=
              realForestIn_mono_set hsub_pf hF'
            have hm_in : m ∈ Snew :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            exact realForestIn_append_of_split (by simp) hne_pf hm_in hrm hmd hfus' hF''

/-- **Main positive-reflection lower bound (`PosTree`):** under `PosReflect R`, any realization of
`T` strictly inside `(a, b)` forces `a + T.val ≤ b`. -/
theorem realTree_le {R : O → O → Prop} (hR : PosReflect R) :
    ∀ {T : PosTree} {a b : O}, RealTree R T a b → a + T.val ≤ b := by
  have hmain : ∀ α : O, ∀ (T : PosTree) (a b : O), T.val = α → RealTree R T a b → a + α ≤ b := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hforest : ∀ (fs : List PosTree), (∀ t ∈ fs, t.val < α) →
          ∀ a b : O, RealForest R fs a b → a + PosTree.valF fs ≤ b := by
        intro fs
        induction fs with
        | nil =>
          intro _ a b ⟨_, _, hab⟩
          simpa using hab.le
        | cons t ts ihf =>
          intro hlt a b hF
          cases ts with
          | nil =>
            simpa using ih t.val (hlt t (by simp)) t a b rfl hF
          | cons t' ts' =>
            obtain ⟨S, hS, m, hm, ham, hmb, hTt, hFrest⟩ := hF
            have h1 : a + t.val ≤ m :=
              ih t.val (hlt t (by simp)) t a m rfl
                ⟨S.filter fun x => a < x ∧ x < m, fun x hx => (Finset.mem_filter.mp hx).2,
                  realTreeIn_filter hTt⟩
            have h2 : m + PosTree.valF (t' :: ts') ≤ b :=
              ihf (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) m b
                ⟨S.filter fun x => m < x ∧ x < b, fun x hx => (Finset.mem_filter.mp hx).2,
                  realForestIn_filter hFrest⟩
            rw [PosTree.valF_cons, ← add_assoc]
            exact (add_le_add h1 le_rfl).trans h2
      intro T a b hval hT
      cases T with
      | node cs =>
        cases cs with
        | nil =>
          rw [← hval, PosTree.val_leaf]
          obtain ⟨_, _, p, _, hap, hpb⟩ := hT
          exact (Order.add_one_le_of_lt hap).trans hpb.le
        | cons c cs' =>
          obtain ⟨hlt_pf, hsup_pf⟩ := valF_predForest_lt_and_iSup (c :: cs') (by simp)
          have hbound (n : ℕ) : a + PosTree.valF (predForest (c :: cs') n) ≤ b := by
            refine hforest (predForest (c :: cs') n) (fun t ht => ?_) a b
              (realTree_predForest hR (c :: cs') (by simp) hT n)
            rw [← hval]
            exact (PosTree.val_le_valF_of_mem ht).trans_lt (hlt_pf n)
          rw [← hval, ← hsup_pf,
            (Ordinal.isNormal_add_right a).map_iSup Ordinal.bddAbove_of_small]
          exact Ordinal.iSup_le hbound
  intro T a b hT
  exact hmain T.val T a b rfl hT

/-! #### Tower trees, `ε₀`, and clique realization -/

/-- The finite `ω`-power tower `ω ↑↑ n`: `1, ω, ω^ω, ω^(ω^ω), ...`. -/
noncomputable def omegaTower : ℕ → O
  | 0 => 1
  | n + 1 => ω ^ (omegaTower n)

/-- `ε₀ := ⨆ n : ℕ, ω ↑↑ n`, the least fixed point of `α ↦ ω ^ α`. -/
noncomputable def eps0 : O := ⨆ n : ℕ, omegaTower n

theorem omegaTower_le_eps0 (n : ℕ) : omegaTower n ≤ eps0 :=
  Ordinal.le_iSup omegaTower n

theorem omegaTower_pos (n : ℕ) : 0 < omegaTower n := by
  cases n with
  | zero => exact zero_lt_one
  | succ n => exact Ordinal.opow_pos _ Ordinal.omega0_pos

theorem omegaTower_strictMono : StrictMono omegaTower := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero =>
    simp [omegaTower, Ordinal.one_lt_omega0]
  | succ n ih =>
    simpa [omegaTower] using (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono ih

theorem omegaTower_lt_eps0 (n : ℕ) : omegaTower n < eps0 :=
  (omegaTower_strictMono (Nat.lt_succ_self n)).trans_le (omegaTower_le_eps0 (n + 1))

theorem eps0_pos : 0 < eps0 :=
  (omegaTower_pos 0).trans_le (omegaTower_le_eps0 0)

theorem omega_opow_eps0 : ω ^ eps0 = eps0 := by
  rw [eps0, (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => omegaTower_le_eps0 (n + 1)
  · refine Ordinal.iSup_le fun n => ?_
    cases n with
    | zero =>
      exact (omegaTower_strictMono (Nat.zero_lt_one)).le.trans
        (Ordinal.le_iSup (fun m : ℕ => ω ^ omegaTower m) 0)
    | succ n =>
      exact Ordinal.le_iSup (fun m : ℕ => ω ^ omegaTower m) n

theorem eps0_le_of_opow_eq {γ : O} (hγ : ω ^ γ = γ) : eps0 ≤ γ := by
  refine Ordinal.iSup_le fun n => ?_
  induction n with
  | zero =>
    have hpos : 0 < γ := by
      rw [← hγ]
      exact Ordinal.opow_pos _ Ordinal.omega0_pos
    exact Order.one_le_iff_pos.mpr hpos
  | succ n ih =>
    rw [omegaTower, ← hγ]
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone ih

/-- The `n`-th tower tree realizing `omegaTower n`. -/
def towerTree : ℕ → PosTree
  | 0 => .node []
  | n + 1 => .node [towerTree n]

theorem towerTree_val (n : ℕ) : (towerTree n).val = omegaTower n := by
  induction n with
  | zero => simp [towerTree, omegaTower]
  | succ n ih => simp [towerTree, omegaTower, ih]

/-- Any strictly increasing `R`-clique of size `2 * n + 1` inside `(a, b)` realizes `towerTree n`
inside `(a, b)`. -/
theorem realTree_towerTree_of_clique {R : O → O → Prop} :
    ∀ (n : ℕ) {a b : O} (c : Fin (2 * n + 1) → O),
      StrictMono c →
      (∀ i, a < c i ∧ c i < b) →
      (∀ i j, i < j → R (c i) (c j)) →
      RealTree R (towerTree n) a b
  | 0, a, b, c, _, hcb, _ =>
    ⟨{c 0}, by simp [hcb 0], ⟨c 0, Finset.mem_singleton_self _, (hcb 0).1, (hcb 0).2⟩⟩
  | n + 1, a, b, c, hmono, hcb, hR => by
    let c' : Fin (2 * n + 1) → O := fun i => c ⟨i.1 + 1, by omega⟩
    have hmono' : StrictMono c' := fun i j hij =>
      hmono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
    have hcb' : ∀ i, c 0 < c' i ∧ c' i < c (Fin.last (2 * (n + 1))) := fun i =>
      ⟨hmono (Fin.lt_def.mpr (by simp)),
        hmono (Fin.lt_def.mpr (by simp [Fin.last]; omega))⟩
    have hR' : ∀ i j, i < j → R (c' i) (c' j) := fun i j hij =>
      hR _ _ (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
    obtain ⟨S', hS', hTin'⟩ := realTree_towerTree_of_clique n c' hmono' hcb' hR'
    let r := c 0
    let d := c (Fin.last (2 * (n + 1)))
    have hrd : r < d := hmono (Fin.lt_def.mpr (by simp [Fin.last]))
    have hRrd : R r d := hR _ _ (Fin.lt_def.mpr (by simp [Fin.last]))
    let S : Finset O := insert r (insert d S')
    refine ⟨S, ?_, ?_⟩
    · intro x hx
      simp only [S, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact hcb 0
      · exact hcb (Fin.last _)
      · exact ⟨(hcb 0).1.trans (hS' x hx).1, (hS' x hx).2.trans (hcb (Fin.last _)).2⟩
    · exact ⟨r, Finset.mem_insert_self _ _, d,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
        (hcb 0).1, hrd, (hcb (Fin.last _)).2, hRrd,
        realTreeIn_mono_set ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)) hTin'⟩

/-- **Clique lower bound for `PosReflect`:** any strictly increasing `R`-clique of size `2 * n + 1`
strictly inside `(a, b)` forces `a + omegaTower n ≤ b`. -/
theorem add_omegaTower_le_of_clique {R : O → O → Prop} (hR : PosReflect R)
    (n : ℕ) {a b : O} (c : Fin (2 * n + 1) → O)
    (hmono : StrictMono c)
    (hcb : ∀ i, a < c i ∧ c i < b)
    (hRc : ∀ i j, i < j → R (c i) (c j)) :
    a + omegaTower n ≤ b := by
  rw [← towerTree_val n]
  exact realTree_le hR (realTree_towerTree_of_clique n c hmono hcb hRc)

end PosTreeTheory

/-! ### 2. Unconditional ZFC `ε₀` calibration of `Core`, `S_top`, and `C_E` -/

section ZfcEps0Calibration

/-- `JointPins.Reach` (`E 0`) on `Ordinal.{0}` satisfies `PosReflect`. -/
theorem posReflect_reach : PosReflect (Reach (Ω := O)) where
  down := fun h hab hbc => h.lower hab hbc
  reflect := fun {a c} h F low => by
    obtain ⟨f, r⟩ := h.respond F low
    refine ⟨f, r.mono, r.fix, r.bound, fun u hu v hv huv => ?_⟩
    exact r.keep 0 (fun _ => u) (fun _ => v) huv (fun _ _ => ⟨hu, hv⟩)

/-- Any `Core a` with arbitrarily large `Reach`-cliques strictly above `a` satisfies
`∀ x < a, x + ε₀ ≤ a`. -/
theorem core_add_eps0_le_of_clique_above {a : O} (ha : Core a)
    (hclique : ∀ n : ℕ, ∃ c : Fin (2 * n + 1) → O,
      StrictMono c ∧ (∀ i, a < c i) ∧ (∀ i j, i < j → Reach (c i) (c j))) :
    ∀ x < a, x + eps0 ≤ a := by
  intro x hx
  rw [eps0, (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun n => ?_
  obtain ⟨c, hmono, hac, hRc⟩ := hclique n
  let top : O := c (Fin.last (2 * n)) + 1
  have htop_gt : a < top := (hac (Fin.last (2 * n))).trans (lt_add_one _)
  have hReach : Reach a top := ha top htop_gt
  let F : Finset O := insert x ((Finset.univ : Finset (Fin (2 * n + 1))).image c)
  have lowF : ∀ p ∈ F, p < top := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨i, rfl⟩
    · exact hx.trans htop_gt
    · exact (hmono.monotone (Fin.le_last i)).trans_lt (lt_add_one _)
  obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := posReflect_reach.reflect hReach F lowF
  have mx : x ∈ F := Finset.mem_insert_self _ _
  have mc (i : Fin (2 * n + 1)) : c i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i))
  have hx_fix : h x = x := hfixF x mx hx
  refine add_omegaTower_le_of_clique posReflect_reach n (fun i => h (c i)) ?_ ?_ ?_
  · intro i j hij
    exact hmF (c i) (mc i) (c j) (mc j) (hmono hij)
  · intro i
    refine ⟨?_, hbdF (c i) (mc i)⟩
    rw [← hx_fix]
    exact hmF x mx (c i) (mc i) (hx.trans (hac i))
  · intro i j hij
    exact hkeepF (c i) (mc i) (c j) (mc j) (hRc i j hij)

/-- Every initial segment `Set.Iio a` of `Ordinal.{0}` is `Small.{0}`. -/
instance small_Iio_ordinal (a : O) : Small.{0} (Set.Iio a) := by
  induction a using Ordinal.inductionOn with
  | type α r =>
    let f : α → Set.Iio (Ordinal.type r) := fun x => ⟨Ordinal.typein r x, Ordinal.typein_lt_type r x⟩
    have hf : Function.Bijective f :=
      ⟨fun x y hxy => (Ordinal.typein_inj r).mp (congrArg Subtype.val hxy),
       fun ⟨b, hb⟩ => by
         obtain ⟨x, hx⟩ := Ordinal.typein_surj r hb
         exact ⟨x, Subtype.ext hx⟩⟩
    exact ⟨α, ⟨(Equiv.ofBijective f hf).symm⟩⟩

instance small_paramDemand (a : O) (m : ℕ) : Small.{0} (ParamDemand a m) :=
  ⟨(Fin m → Option (Shrink.{0} (Set.Iio a))) × PosDemand m,
    ⟨(Equiv.arrowCongr (Equiv.refl (Fin m))
      (Equiv.optionCongr (equivShrink.{0} (Set.Iio a)))).prodCongr (Equiv.refl (PosDemand m))⟩⟩

open Classical in
/-- One-step `ParamDemand` least-top closure on `Ordinal.{0}` (works for all `a : Ordinal.{0}`,
countable or uncountable). -/
noncomputable def stepCoreOrd (a : O) : O :=
  max a (⨆ (p : Σ k : ℕ, ParamDemand a (k + 1)),
    if h : ∃ t, LeastTopParam p.2 t then h.choose + 1 else 0)

theorem le_stepCoreOrd (a : O) : a ≤ stepCoreOrd a := le_max_left _ _

open Classical in
theorem lt_stepCoreOrd_of_leastTopParam {a : O} {k : ℕ} {q : ParamDemand a (k + 1)} {t : O}
    (ht : LeastTopParam q t) : t < stepCoreOrd a := by
  have hex : ∃ t', LeastTopParam q t' := ⟨t, ht⟩
  have huniq : hex.choose = t := by
    obtain ⟨v, hv, hvt⟩ := ht.1
    obtain ⟨v', hv', hvt'⟩ := hex.choose_spec.1
    exact le_antisymm (hvt ▸ hex.choose_spec.2 v hv) (hvt' ▸ ht.2 v' hv')
  have hle : (if h : ∃ t', LeastTopParam q t' then h.choose + 1 else 0) ≤
      ⨆ (p : Σ m : ℕ, ParamDemand a (m + 1)),
        if h : ∃ t', LeastTopParam p.2 t' then h.choose + 1 else 0 :=
    Ordinal.le_iSup (fun p : Σ m : ℕ, ParamDemand a (m + 1) =>
      if h : ∃ t', LeastTopParam p.2 t' then h.choose + 1 else 0) ⟨k, q⟩
  rw [dif_pos hex, huniq] at hle
  exact (lt_add_one t).trans_le (hle.trans (le_max_right _ _))

noncomputable def iterCoreOrd (a : O) : ℕ → O
  | 0 => a
  | n + 1 => stepCoreOrd (iterCoreOrd a n)

theorem iterCoreOrd_mono (a : O) : Monotone (iterCoreOrd a) :=
  monotone_nat_of_le_succ fun n => le_stepCoreOrd (iterCoreOrd a n)

noncomputable def limCoreOrd (a : O) : O := ⨆ n : ℕ, iterCoreOrd a n

theorem le_limCoreOrd (a : O) : a ≤ limCoreOrd a :=
  Ordinal.le_iSup (iterCoreOrd a) 0

theorem limCoreOrd_isCore (a : O) : Core (limCoreOrd a) := by
  haveI : NoMaxOrder O := ordinal_omegaRegular.noMaxOrder
  haveI : Uncountable O := ordinal_omegaRegular.uncountable
  rw [core_iff_param_demands]
  intro k q t ht
  have fin_stage : ∃ N : ℕ, ∀ i : Fin (k + 1), ∀ p, q.1 i = some p → p.1 < iterCoreOrd a N := by
    have hpt : ∀ i : Fin (k + 1), ∃ N : ℕ, ∀ p, q.1 i = some p → p.1 < iterCoreOrd a N := by
      intro i
      cases hi : q.1 i with
      | none => exact ⟨0, by simp⟩
      | some p =>
        obtain ⟨n, hpn⟩ := (Ordinal.lt_iSup_iff).mp p.2
        exact ⟨n, fun p' hp' => by rw [Option.some.inj hp'.symm]; exact hpn⟩
    choose f hf using hpt
    refine ⟨(Finset.univ : Finset (Fin (k + 1))).sup f, fun i p hp => ?_⟩
    exact (hf i p hp).trans_le
      (iterCoreOrd_mono a (Finset.le_sup (f := f) (Finset.mem_univ i)))
  obtain ⟨N, hN⟩ := fin_stage
  let qN : ParamDemand (iterCoreOrd a N) (k + 1) :=
    (fun i => match hq : q.1 i with
      | none => none
      | some p => some ⟨p.1, hN i p hq⟩, q.2)
  have hreal : ∀ v, RealizesParam q v ↔ RealizesParam qN v := by
    intro v
    constructor
    · rintro ⟨hv, hp⟩
      refine ⟨hv, fun i p' hp' => ?_⟩
      dsimp only [qN] at hp'
      split at hp'
      · cases hp'
      · rename_i p hq
        have heq := Option.some.inj hp'
        subst heq
        exact hp i p hq
    · rintro ⟨hv, hp⟩
      refine ⟨hv, fun i p hq => ?_⟩
      refine hp i ⟨p.1, hN i p hq⟩ ?_
      dsimp only [qN]
      split
      · rename_i hnone; rw [hq] at hnone; cases hnone
      · rename_i p' hsome
        have heq : p' = p := Option.some.inj (hsome.symm.trans hq)
        subst heq; rfl
  have htN : LeastTopParam qN t :=
    ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
     fun v hv => ht.2 v ((hreal v).mpr hv)⟩
  exact (lt_stepCoreOrd_of_leastTopParam htN).trans_le
    (Ordinal.le_iSup (iterCoreOrd a) (N + 1))

/-- **Unboundedness of `Core` in `Ordinal.{0}` (unconditional in ZFC):** for every `a : Ordinal.{0}`,
there is a `Core` point strictly above `a`. -/
theorem exists_core_gt (a : O) : ∃ b : O, a < b ∧ Core b :=
  ⟨limCoreOrd (a + 1), (lt_add_one a).trans_le (le_limCoreOrd (a + 1)), limCoreOrd_isCore (a + 1)⟩

/-- Helper sequence of strictly increasing `Core` points above `a`. -/
noncomputable def coreChainAbove (a : O) : ℕ → {b : O // a < b ∧ Core b}
  | 0 => ⟨(exists_core_gt a).choose, (exists_core_gt a).choose_spec⟩
  | n + 1 =>
      let prev := coreChainAbove a n
      let h := exists_core_gt prev.1
      ⟨h.choose, prev.2.1.trans h.choose_spec.1, h.choose_spec.2⟩

/-- Above any `a : Ordinal.{0}`, there are arbitrarily large finite `Reach`-cliques (in ZFC). -/
theorem exists_reach_clique_above (a : O) (m : ℕ) :
    ∃ c : Fin m → O, StrictMono c ∧ (∀ i, a < c i) ∧ (∀ i j, i < j → Reach (c i) (c j)) := by
  have hmono : StrictMono (fun n => (coreChainAbove a n).1) :=
    strictMono_nat_of_lt_succ fun n => (exists_core_gt (coreChainAbove a n).1).choose_spec.1
  refine ⟨fun i => (coreChainAbove a i.1).1, fun i j hij => hmono hij,
    fun i => (coreChainAbove a i.1).2.1, fun i j hij => ?_⟩
  exact (coreChainAbove a i.1).2.2 _ (hmono hij)

/-- **Unconditional ZFC `ε₀` additive closure on every `Core` point:**
for every `Core a` in `Ordinal.{0}` and every `x < a`, `x + ε₀ ≤ a`. -/
theorem core_add_eps0_le {a : O} (ha : Core a) : ∀ x < a, x + eps0 ≤ a :=
  core_add_eps0_le_of_clique_above ha (fun n => exists_reach_clique_above a (2 * n + 1))

/-- **Unconditional ZFC `ε₀` lower bound on every `Core` point.** -/
theorem core_eps0_le {a : O} (ha : Core a) : eps0 ≤ a := by
  have hpos : (0 : O) < a := zero_le.trans_lt (core_ne_bot ordinal_omegaRegular ha)
  simpa using core_add_eps0_le ha 0 hpos

/-- **Unconditional ZFC divisibility by `ε₀` on every `Core` point:** `a % ε₀ = 0`. -/
theorem core_mod_eps0 {a : O} (ha : Core a) : a % eps0 = 0 := by
  by_contra hne
  have hmod_pos : 0 < a % eps0 := pos_iff_ne_zero.mpr hne
  have hmod_lt : a % eps0 < eps0 := Ordinal.mod_lt a eps0_pos.ne'
  have hdiv_lt : eps0 * (a / eps0) < a := by
    conv_rhs => rw [← Ordinal.div_add_mod a eps0]
    exact lt_add_of_pos_right _ hmod_pos
  have hle := core_add_eps0_le ha (eps0 * (a / eps0)) hdiv_lt
  conv_rhs at hle => rw [← Ordinal.div_add_mod a eps0]
  exact (not_le_of_gt hmod_lt) ((add_le_add_iff_left _).mp hle)

/-- Unparameterized width-0 `PosDemand (k + 1)` requiring `Reach (v i) (v j)` for all `i < j`. -/
def cliqueDemand (k : ℕ) : PosDemand (k + 1) :=
  (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p => p.1 < p.2) |>.image
    (fun p => ⟨⟨0, Nat.zero_lt_succ k⟩, (fun _ => p.1, fun _ => p.2)⟩)

theorem realizes_cliqueDemand_iff (k : ℕ) (v : Fin (k + 1) → O) :
    Realizes (cliqueDemand k) v ↔
      StrictMono v ∧ ∀ i j : Fin (k + 1), i < j → Reach (v i) (v j) := by
  constructor
  · rintro ⟨hmono, hreqs⟩
    refine ⟨hmono, fun i j hij => ?_⟩
    let r : RowReq (k + 1) := ⟨⟨0, Nat.zero_lt_succ k⟩, (fun _ => i, fun _ => j)⟩
    have hr : r ∈ cliqueDemand k := by
      simp only [cliqueDemand, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(i, j), hij, rfl⟩
    have hE := hreqs r hr
    refine hE.congr (fun m hm => ?_) (fun m hm => ?_)
    · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; simp [r, padIdx]
    · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; simp [r, padIdx]
  · rintro ⟨hmono, hReach⟩
    refine ⟨hmono, fun r hr => ?_⟩
    simp only [cliqueDemand, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := hr
    refine (hReach i j hij).congr (fun m hm => ?_) (fun m hm => ?_)
    · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; simp [padIdx]
    · have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
      subst hm0; simp [padIdx]

/-- Stage 1 of the `ω`-stage closure: `S_top = (iterCore ordinal_omegaRegular 1).1`,
the strict supremum of least tops of realizable unparameterized finite positive `E`-demands. -/
noncomputable abbrev S_top : O := (iterCore ordinal_omegaRegular 1).1

/-- Least core point `C_E = coreLimit ordinal_omegaRegular` in `Ordinal.{0}`. -/
noncomputable abbrev C_E : O := coreLimit ordinal_omegaRegular

theorem S_top_le_C_E : S_top ≤ C_E :=
  iterCore_le_core ordinal_omegaRegular (coreLimit_isCore ordinal_omegaRegular) 1

/-- Every `omegaTower n` is strictly below `S_top` unconditionally in ZFC (witnessed by the
unparameterized width-0 clique demand `cliqueDemand (2 * n + 2)`). -/
theorem omegaTower_lt_S_top (n : ℕ) : omegaTower n < S_top := by
  have hex : ∃ v : Fin (2 * n + 3) → O, Realizes (cliqueDemand (2 * n + 2)) v := by
    obtain ⟨c, hmono, _, hRc⟩ := exists_reach_clique_above 0 (2 * n + 3)
    exact ⟨c, (realizes_cliqueDemand_iff (2 * n + 2) c).mpr ⟨hmono, hRc⟩⟩
  have hne : {t : O | ∃ v, Realizes (cliqueDemand (2 * n + 2)) v ∧
      v (Fin.last (2 * n + 2)) = t}.Nonempty := by
    obtain ⟨v, hv⟩ := hex
    exact ⟨v (Fin.last (2 * n + 2)), v, hv, rfl⟩
  let t := (wellFounded_lt.has_min _ hne).choose
  have ht : LeastTop (cliqueDemand (2 * n + 2)) t := by
    refine ⟨(wellFounded_lt.has_min _ hne).choose_spec.1, fun v hv => ?_⟩
    exact not_lt.mp ((wellFounded_lt.has_min _ hne).choose_spec.2
      (v (Fin.last (2 * n + 2))) ⟨v, hv, rfl⟩)
  have ht_lt : t < S_top := by
    have hmem : t ∈ Set.Iio S_top := by
      rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular]
      exact Set.mem_iUnion.mpr ⟨⟨2 * n + 2, cliqueDemand (2 * n + 2)⟩, t, ht, le_rfl⟩
    exact hmem
  obtain ⟨v, hv, hvt⟩ := ht.1
  obtain ⟨hmono, hRc⟩ := (realizes_cliqueDemand_iff (2 * n + 2) v).mp hv
  let c : Fin (2 * n + 1) → O := fun i => v ⟨i.1 + 1, by omega⟩
  have hle : v 0 + omegaTower n ≤ t := by
    rw [← hvt]
    refine add_omegaTower_le_of_clique posReflect_reach n c ?_ ?_ ?_
    · intro i j hij
      exact hmono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
    · intro i
      exact ⟨hmono (Fin.lt_def.mpr (by simp)),
        hmono (Fin.lt_def.mpr (by simp [Fin.last]; omega))⟩
    · intro i j hij
      exact hRc _ _ (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
  exact (le_add_self.trans hle).trans_lt ht_lt

/-- **Unconditional ZFC `ε₀` calibration of `S_top`:** `ε₀ ≤ S_top`. -/
theorem eps0_le_S_top : eps0 ≤ S_top :=
  Ordinal.iSup_le fun n => (omegaTower_lt_S_top n).le

/-- **Unconditional ZFC `ε₀` calibration of `C_E`:** `ε₀ ≤ C_E`. -/
theorem eps0_le_C_E : eps0 ≤ C_E :=
  eps0_le_S_top.trans S_top_le_C_E

end ZfcEps0Calibration

/-! ### 3. Unconditional ZFC `ε₀ · ω` lower bound for `Tri` (`E 1`) and proper shift rows -/

section ShiftSuccLowerBound

/-- Minimal witness predicate (matching `Min1E` in `JointPinsCoreHardWalls`): no `v < a` reaches
`a`. -/
def Min1E (a : O) : Prop := ¬ ∃ v < a, Reach v a

/-- **Cofinal incoming `Reach` below the base of any proper shift row:**
if `E (n + 1) x y` and `Shift (n + 1) x y`, then `{v < x 0 | Reach v (x 0)}` is cofinal in `x 0`. -/
theorem shift_succ_reach_cofinal {n : ℕ} {x y : ℕ → O}
    (hE : E (n + 1) x y) (hShift : Shift (n + 1) x y) :
    ∀ u < x 0, ∃ v : O, u < v ∧ v < x 0 ∧ Reach v (x 0) := by
  have hx0y0 : x 0 < y 0 := by
    have h1 := hE.shape.left 0 1 (by omega) (by omega)
    rw [hShift 0 (by omega)] at h1
    exact h1
  have hy0top : y 0 < y (n + 1) := hE.shape.right 0 (n + 1) (by omega) le_rfl
  have hReach0 : Reach (x 0) (y 0) := hE.floor hShift 0 (Nat.zero_le _)
  intro u hu
  let F : Finset O := {u, x 0, y 0}
  have lowF : ∀ p ∈ F, p < y (n + 1) := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hu.trans (hx0y0.trans hy0top)
    · exact hx0y0.trans hy0top
    · exact hy0top
  obtain ⟨f, r⟩ := hE.respond F lowF
  have mu : u ∈ F := by simp [F]
  have mx0 : x 0 ∈ F := by simp [F]
  have my0 : y 0 ∈ F := by simp [F]
  have hfu : f u = u := r.fix u mu hu
  have hfy0 : f (y 0) = x 0 := r.pin 0 (by omega) my0
  have hlt1 : u < f (x 0) := by
    conv_lhs => rw [← hfu]
    exact r.mono u mu (x 0) mx0 hu
  have hlt2 : f (x 0) < x 0 := by
    conv_rhs => rw [← hfy0]
    exact r.mono (x 0) mx0 (y 0) my0 hx0y0
  have hRf : Reach (f (x 0)) (x 0) := by
    conv_rhs => rw [← hfy0]
    exact r.keep 0 (fun _ => x 0) (fun _ => y 0) hReach0 (fun _ _ => ⟨mx0, my0⟩)
  exact ⟨f (x 0), hlt1, hlt2, hRf⟩

/-- No proper shift row `E (n + 1)` can start at a `Min1E` point. -/
theorem shift_succ_not_min1E {n : ℕ} {x y : ℕ → O}
    (hE : E (n + 1) x y) (hShift : Shift (n + 1) x y) (hpos : 0 < x 0) :
    ¬ Min1E (x 0) := by
  intro hmin
  obtain ⟨v, _, hvx, hRv⟩ := shift_succ_reach_cofinal hE hShift 0 hpos
  exact hmin ⟨v, hvx, hRv⟩

/-- Helper cofinal sequence of incoming `Reach` witnesses below `b` above `u`. -/
noncomputable def incomingChain {b : O}
    (hcof : ∀ w < b, ∃ v : O, w < v ∧ v < b ∧ Reach v b) (u : O) (hu : u < b) :
    ℕ → {v : O // u < v ∧ v < b ∧ Reach v b}
  | 0 => ⟨(hcof u hu).choose, (hcof u hu).choose_spec⟩
  | k + 1 =>
      let prev := incomingChain hcof u hu k
      let h := hcof prev.1 prev.2.2.1
      ⟨h.choose, prev.2.1.trans h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2⟩

/-- **Unconditional ZFC `ε₀ · ω` additive closure on the base of any proper shift row:**
for any `E (n + 1) x y` with `Shift (n + 1) x y` in `Ordinal.{0}`, `∀ u < x 0, u + ε₀ · ω ≤ x 0`. -/
theorem shift_succ_add_eps0_mul_omega_le {n : ℕ} {x y : ℕ → O}
    (hE : E (n + 1) x y) (hShift : Shift (n + 1) x y) :
    ∀ u < x 0, u + eps0 * ω ≤ x 0 := by
  have hcof := shift_succ_reach_cofinal hE hShift
  intro u hu
  let g := incomingChain hcof u hu
  have hg_mono : StrictMono (fun k => (g k).1) :=
    strictMono_nat_of_lt_succ fun k => (hcof (g k).1 (g k).2.2.1).choose_spec.1
  have hg_reach : ∀ {i j : ℕ}, i < j → Reach (g i).1 (g j).1 := fun {i j} hij =>
    posReflect_reach.down (g i).2.2.2 (hg_mono hij).le (g j).2.2.1.le
  -- Every `g k` is `ε₀`-additively closed: `∀ w < g k, w + eps0 ≤ g k`.
  have hg_eps0 : ∀ k : ℕ, ∀ w < (g k).1, w + eps0 ≤ (g k).1 := by
    intro k w hw
    rw [eps0, (Ordinal.isNormal_add_right w).map_iSup Ordinal.bddAbove_of_small]
    refine Ordinal.iSup_le fun m => ?_
    let c : Fin (2 * m + 1) → O := fun i => (g (k + 1 + i.1)).1
    let F : Finset O := insert w ((Finset.univ : Finset (Fin (2 * m + 1))).image c)
    have lowF : ∀ p ∈ F, p < x 0 := by
      intro p hp
      simp only [F, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
      rcases hp with rfl | ⟨i, rfl⟩
      · exact hw.trans (g k).2.2.1
      · exact (g (k + 1 + i.1)).2.2.1
    obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := posReflect_reach.reflect (g k).2.2.2 F lowF
    have mw : w ∈ F := Finset.mem_insert_self _ _
    have mc (i : Fin (2 * m + 1)) : c i ∈ F :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ i))
    have hw_fix : h w = w := hfixF w mw hw
    refine add_omegaTower_le_of_clique posReflect_reach m (fun i => h (c i)) ?_ ?_ ?_
    · intro i j hij
      exact hmF (c i) (mc i) (c j) (mc j) (hg_mono (by omega))
    · intro i
      refine ⟨?_, hbdF (c i) (mc i)⟩
      rw [← hw_fix]
      exact hmF w mw (c i) (mc i) (hw.trans (hg_mono (by omega)))
    · intro i j hij
      exact hkeepF (c i) (mc i) (c j) (mc j) (hg_reach (by omega))
  -- By induction on `k`, `u + eps0 * (k + 1) ≤ g k`.
  have hg_mul : ∀ k : ℕ, u + eps0 * ((k + 1 : ℕ) : O) ≤ (g k).1 := by
    intro k
    induction k with
    | zero =>
      simpa using hg_eps0 0 u (g 0).2.1
    | succ k ih =>
      have h1 : (g k).1 + eps0 ≤ (g (k + 1)).1 :=
        hg_eps0 (k + 1) (g k).1 (hg_mono (Nat.lt_succ_self k))
      have h2 : u + eps0 * ((k + 2 : ℕ) : O) = (u + eps0 * ((k + 1 : ℕ) : O)) + eps0 := by
        rw [add_assoc]
        congr 1
        rw [show ((k + 2 : ℕ) : O) = ((k + 1 : ℕ) : O) + 1 by norm_cast, mul_add, mul_one]
      rw [h2]
      exact (add_le_add_left ih eps0).trans h1
  have hsup : u + eps0 * ω = ⨆ k : ℕ, (u + eps0 * (k : O)) := by
    rw [← Ordinal.iSup_natCast,
      (Ordinal.isNormal_mul_right eps0_pos).map_iSup Ordinal.bddAbove_of_small,
      (Ordinal.isNormal_add_right u).map_iSup Ordinal.bddAbove_of_small]
  rw [hsup]
  refine Ordinal.iSup_le fun k => ?_
  have hle1 : u + eps0 * (k : O) ≤ u + eps0 * ((k + 1 : ℕ) : O) :=
    add_le_add le_rfl ((Ordinal.isNormal_mul_right eps0_pos).monotone
      (Nat.cast_le.mpr (Nat.le_succ k)))
  exact (hle1.trans (hg_mul k)).trans (g k).2.2.1.le

/-- The base of any proper shift row `E (n + 1)` is strictly positive. -/
theorem shift_succ_base_pos {n : ℕ} {x y : ℕ → O}
    (hE : E (n + 1) x y) (hShift : Shift (n + 1) x y) : 0 < x 0 := by
  by_contra! hle
  have hx0 : x 0 = 0 := le_antisymm hle zero_le
  have hy0pos : 0 < y 0 := by
    have h1 := hE.shape.left 0 1 (by omega) (by omega)
    rw [hShift 0 (by omega), hx0] at h1
    exact h1
  have hy0top : y 0 < y (n + 1) := hE.shape.right 0 (n + 1) (by omega) le_rfl
  let F : Finset O := {0, y 0}
  have lowF : ∀ p ∈ F, p < y (n + 1) := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hy0pos.trans hy0top
    · exact hy0top
  obtain ⟨f, r⟩ := hE.respond F lowF
  have hfy0 : f (y 0) = 0 := by
    rw [← hx0]
    exact r.pin 0 (by omega) (by simp [F])
  have hlt : f 0 < 0 := by
    conv_rhs => rw [← hfy0]
    exact r.mono 0 (by simp [F]) (y 0) (by simp [F]) hy0pos
  exact (not_lt_of_ge zero_le) hlt

theorem shift_succ_eps0_mul_omega_le {n : ℕ} {x y : ℕ → O}
    (hE : E (n + 1) x y) (hShift : Shift (n + 1) x y) :
    eps0 * ω ≤ x 0 := by
  simpa using shift_succ_add_eps0_mul_omega_le hE hShift 0 (shift_succ_base_pos hE hShift)

theorem shift_succ_mod_eps0_mul_omega {n : ℕ} {x y : ℕ → O}
    (hE : E (n + 1) x y) (hShift : Shift (n + 1) x y) :
    x 0 % (eps0 * ω) = 0 := by
  have hpos : 0 < eps0 * ω := mul_pos eps0_pos Ordinal.omega0_pos
  by_contra hne
  have hmod_pos : 0 < x 0 % (eps0 * ω) := pos_iff_ne_zero.mpr hne
  have hmod_lt : x 0 % (eps0 * ω) < eps0 * ω := Ordinal.mod_lt (x 0) hpos.ne'
  have hdiv_lt : (eps0 * ω) * (x 0 / (eps0 * ω)) < x 0 := by
    conv_rhs => rw [← Ordinal.div_add_mod (x 0) (eps0 * ω)]
    exact lt_add_of_pos_right _ hmod_pos
  have hle := shift_succ_add_eps0_mul_omega_le hE hShift ((eps0 * ω) * (x 0 / (eps0 * ω))) hdiv_lt
  conv_rhs at hle => rw [← Ordinal.div_add_mod (x 0) (eps0 * ω)]
  exact (not_le_of_gt hmod_lt) ((add_le_add_iff_left _).mp hle)

/-- Width-1 shift row `Tri a b c := E 1 (a, b) (b, c)`. -/
abbrev Tri (a b c : O) : Prop :=
  E 1 (fun i => if i = 0 then a else b) (fun i => if i = 0 then b else c)

/-- **Unconditional ZFC `ε₀ · ω` lower bound for `Tri` (`E 1`):**
if `Tri a b c` holds in `Ordinal.{0}`, then `ε₀ · ω ≤ a` and `a % (ε₀ · ω) = 0`. -/
theorem tri_eps0_mul_omega_le {a b c : O} (h : Tri a b c) :
    eps0 * ω ≤ a := by
  have hShift : Shift 1 (fun i => if i = 0 then a else b) (fun i => if i = 0 then b else c) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  simpa using shift_succ_eps0_mul_omega_le h hShift

theorem tri_mod_eps0_mul_omega {a b c : O} (h : Tri a b c) :
    a % (eps0 * ω) = 0 := by
  have hShift : Shift 1 (fun i => if i = 0 then a else b) (fun i => if i = 0 then b else c) := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0; simp
  simpa using shift_succ_mod_eps0_mul_omega h hShift

/-- Unparameterized `PosDemand (n + 3)` encoding a proper shift row `E (n + 1)` on `v 0, ..., v (n+2)`. -/
def shiftSuccDemand (n : ℕ) : PosDemand (n + 3) :=
  {⟨⟨n + 1, by omega⟩,
    (fun i : Fin (n + 2) => ⟨i.1, by omega⟩,
     fun i : Fin (n + 2) => ⟨i.1 + 1, by omega⟩)⟩}

/-- **Conditional strict bound `ε₀ · ω < S_top ≤ C_E`:** if any proper shift row `E (n + 1)`
(in particular any `Tri a b c`) exists in `Ordinal.{0}`, then `ε₀ · ω < S_top ≤ C_E`. -/
theorem eps0_mul_omega_lt_S_top_of_shift_succ {n : ℕ} {x y : ℕ → O}
    (hE : E (n + 1) x y) (hShift : Shift (n + 1) x y) :
    eps0 * ω < S_top := by
  let v₀ : Fin (n + 3) → O := fun i => if h : i.1 ≤ n + 1 then x i.1 else y (n + 1)
  have hv₀_mono : StrictMono v₀ := by
    intro i j hij
    simp only [Fin.lt_def] at hij
    by_cases hj : j.1 ≤ n + 1
    · have hi : i.1 ≤ n + 1 := by omega
      simp only [v₀, dif_pos hi, dif_pos hj]
      exact hE.shape.left i.1 j.1 hij hj
    · have hi : i.1 ≤ n + 1 := by omega
      simp only [v₀, dif_pos hi, dif_neg hj]
      have h1 : x i.1 ≤ x (n + 1) := by
        rcases eq_or_lt_of_le hi with heq | hlt
        · rw [heq]
        · exact (hE.shape.left i.1 (n + 1) hlt le_rfl).le
      have h2 : x (n + 1) = y n := hShift n (by omega)
      have h3 : y n < y (n + 1) := hE.shape.right n (n + 1) (by omega) le_rfl
      exact h1.trans_lt (h2 ▸ h3)
  have hv₀_real : Realizes (shiftSuccDemand n) v₀ := by
    refine ⟨hv₀_mono, fun r hr => ?_⟩
    simp only [shiftSuccDemand, Finset.mem_singleton] at hr
    subst hr
    refine hE.congr (fun i hi => ?_) (fun i hi => ?_)
    · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), v₀, dif_pos hi]
    · simp only [padIdx, dif_pos (Nat.lt_succ_of_le hi), v₀]
      by_cases hlt : i < n + 1
      · have hle : i + 1 ≤ n + 1 := by omega
        rw [dif_pos hle]
        exact (hShift i hlt).symm
      · have heq : i = n + 1 := by omega
        subst heq
        rw [dif_neg (by omega)]
  have hne : {t : O | ∃ v, Realizes (shiftSuccDemand n) v ∧
      v (Fin.last (n + 2)) = t}.Nonempty :=
    ⟨v₀ (Fin.last (n + 2)), v₀, hv₀_real, rfl⟩
  let t := (wellFounded_lt.has_min _ hne).choose
  have ht : LeastTop (shiftSuccDemand n) t := by
    refine ⟨(wellFounded_lt.has_min _ hne).choose_spec.1, fun v hv => ?_⟩
    exact not_lt.mp ((wellFounded_lt.has_min _ hne).choose_spec.2
      (v (Fin.last (n + 2))) ⟨v, hv, rfl⟩)
  have ht_lt : t < S_top := by
    have hmem : t ∈ Set.Iio S_top := by
      rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular]
      exact Set.mem_iUnion.mpr ⟨⟨n + 2, shiftSuccDemand n⟩, t, ht, le_rfl⟩
    exact hmem
  obtain ⟨v, hv, hvt⟩ := ht.1
  have hvE : E (n + 1)
      (padIdx v (v 0) (fun i : Fin (n + 2) => ⟨i.1, by omega⟩))
      (padIdx v (v 0) (fun i : Fin (n + 2) => ⟨i.1 + 1, by omega⟩)) :=
    hv.2 _ (Finset.mem_singleton_self _)
  have hvShift : Shift (n + 1)
      (padIdx v (v 0) (fun i : Fin (n + 2) => ⟨i.1, by omega⟩))
      (padIdx v (v 0) (fun i : Fin (n + 2) => ⟨i.1 + 1, by omega⟩)) := by
    intro i hi
    simp only [padIdx, dif_pos (show i + 1 < n + 2 by omega), dif_pos (show i < n + 2 by omega)]
  have hbase : eps0 * ω ≤ v 0 := by
    simpa [padIdx] using shift_succ_eps0_mul_omega_le hvE hvShift
  have hv0_lt_t : v 0 < t := by
    rw [← hvt]
    exact hv.1 (by simp [Fin.lt_def, Fin.last])
  exact (hbase.trans_lt hv0_lt_t).trans ht_lt

end ShiftSuccLowerBound

/-! ### 4. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator in
/-- Kernel-verified `R1Calculator` checks at `ω`, `ω²`, `ω^ω`, `ω^(ω²)`, and `ω^(ω^ω)` below `ε₀`. -/
theorem r1check_towers_below_eps0 :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaSq := ONote.oadd oTwo 1 0
    let oOmegaOmega := ONote.oadd oOmega 1 0
    let oOmegaOmegaSq := ONote.oadd oOmegaSq 1 0
    let oOmegaTower3 := ONote.oadd oOmegaOmega 1 0
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    endpoint oOmegaOmega = .oadd oOmega 1 (.oadd oOne 1 oOne) ∧
    endpoint oOmegaOmegaSq = .oadd oOmegaSq 1 (.oadd oTwo 1 oTwo) ∧
    endpoint oOmegaTower3 = .oadd oOmegaOmega 1 (.oadd oOmega 1 (.oadd oOne 1 oOne)) ∧
    intervalCheck ⟨oOmegaOmegaSq, by decide⟩
      ⟨.oadd oOmegaSq 1 (.oadd oTwo 1 oTwo), by decide⟩ = true ∧
    intervalCheck ⟨oOmegaOmegaSq, by decide⟩
      ⟨.oadd oOmegaSq 1 (.oadd oTwo 1 (.oadd 0 3 0)), by decide⟩ = false ∧
    intervalCheck ⟨oOmegaTower3, by decide⟩
      ⟨.oadd oOmegaOmega 1 (.oadd oOmega 1 (.oadd oOne 1 oOne)), by decide⟩ = true ∧
    intervalCheck ⟨oOmegaTower3, by decide⟩
      ⟨.oadd oOmegaOmega 1 (.oadd oOmega 1 (.oadd oOne 1 oTwo)), by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsZfcEps0Calibration

#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.realTree_le
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.add_omegaTower_le_of_clique
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.omega_opow_eps0
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0_le_of_opow_eq
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.posReflect_reach
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.exists_core_gt
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.core_add_eps0_le
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.core_eps0_le
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.core_mod_eps0
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.omegaTower_lt_S_top
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0_le_S_top
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0_le_C_E
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.shift_succ_reach_cofinal
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.shift_succ_not_min1E
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.shift_succ_add_eps0_mul_omega_le
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.shift_succ_eps0_mul_omega_le
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.shift_succ_mod_eps0_mul_omega
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.tri_eps0_mul_omega_le
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.tri_mod_eps0_mul_omega
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.eps0_mul_omega_lt_S_top_of_shift_succ
#print axioms LogicUnity.CrossRepo.JointPinsZfcEps0Calibration.r1check_towers_below_eps0
