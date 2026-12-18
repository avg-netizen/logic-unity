import LogicUnity.CrossRepo.JointPinsStageOne
import LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
import LogicUnity.CrossRepo.JointPinsPointwiseLeast
import R1Calculator.Correctness

/-! # Below-`ε₀` Exact Collapse of `JointPins.E` to Carlson's Pure `R₁` and Unconditional ZFC `PinnedDown ε₀`

Addresses Active Target 2 (`JOINTPINS` + stage-1 `INVARIANCE`) in `ROADMAP.md` unconditionally
in ZFC:

1. **Exact positive-reflection `PosTree` lower bound (`ExactTreeIn`, `exactTree_root_le`):**
   Sharpens `JointPinsZfcEps0Calibration`'s strict-interior `RealTreeIn` to exact endpoint
   witnesses (`d ≤ b`, leaves `a < b`) so that every `ONote` below `ε₀` matches its exact
   Carlson `endpoint` without any `+1` slack. Under `PosReflect R`, any `ExactTreeIn R S
   (.node (t :: ts)) a b` with root `r` forces `a + (PosTree.node (t :: ts)).val ≤ r`.

2. **Exact greedy realization of `forestOfONote` in `PureR1.R1` below `ε₀`:**
   Converts every normal `ONote` `a` into a `PosTree` forest `forestOfONote a` with
   `PosTree.valF (forestOfONote a) = a.repr`, realized by `PureR1.R1` inside `(r, r + principalSum a]`
   for every `r` whose last exponent dominates `a`. Deduces:
   - `exists_relative_isominimal`: relative positive `R₁`-isominimal finite witnesses below `c`;
   - `not_eq_of_R1_preserving`: for every `α < β < ε₀`, a finite `F ⊂ β + 1` preventing any
     strictly increasing `PureR1.R1`-preserving map from sending `β ↦ α`.

3. **Exact ZFC characterization of `JointPins.E` for ALL widths `n : ℕ` below `ε₀`:**
   - `reach_iff_pureR1_of_lt_eps0`: for all `a, b < ε₀`, `Reach a b ↔ PureR1.R1 a b`.
   - `E_succ_iff_of_lt_eps0`: for all `k : ℕ` and `x, y` with `y (k + 1) < ε₀`,
     `E (k + 1) x y ↔ Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧
       ∃ r, y k < r ∧ r ≤ x (k + 1) ∧ PureR1.R1 r (y (k + 1))`.
   - `E_eq_below_top_of_lt_eps0`: no non-top entry of `E n x y` moves when `y n < ε₀`.
   - `E_one_omega_sq_succ_not_pureR1`: concrete witness showing `E 1 (0, ω² + 1) (0, ω² + 2)`
     holds while `¬ PureR1.R1 (ω² + 1) (ω² + 2)`.

4. **Unconditional ZFC `PinnedDown ε₀`, `ε₀ ≤ S_PL`, and exact `LeastTop` characterization below `ε₀`:**
   - Every `α < ε₀` occurs as a coordinate of a `PointwiseLeast` width-0 `PosDemand`
     (`exists_pointwiseLeast_coord_of_lt_eps0`), hence `PinnedDown ε₀` (extending
     `JointPinsStageOne.pinnedDown_omega_mul_two` from `ω * 2` to `ε₀`) and
     `ε₀ ≤ S_PL ≤ S_top ≤ S_min ≤ C_E` in ZFC.
   - `leastTop_iff_r1HardWall_of_lt_eps0`: for `α < ε₀`, `α` is the `LeastTop` of an
     unparameterized finite positive `E`-demand iff `∀ r ≤ α, PureR1.R1 r (α + 1) → False`
     (i.e. `α` is a pure-`R₁` hard wall). In particular, no nonzero limit `< ε₀` is a `LeastTop`,
     and even successor non-walls such as `ω² + 1` are `PinnedBelow` but not `LeastTop`.

5. **`R1Calculator` kernel checks (`by decide`)** for concrete ordinals below `ε₀`.
-/

namespace LogicUnity.CrossRepo.JointPinsBelowEps0Collapse

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsPointwiseLeast

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

/-! ### 1. Exact positive-reflection `PosTree` lower bound -/

section ExactPosTree

mutual
/-- Exact positive realization of a `PosTree` inside `(a, b]`:
leaves require only `a < b`; internal nodes require `a < r < d ≤ b`, `R r d`, and an exact
realization of the child forest inside `(r, d]`. -/
def ExactTreeIn (R : O → O → Prop) (S : Finset O) : PosTree → O → O → Prop
  | .node [], a, b => a < b
  | .node (t :: ts), a, b =>
      ∃ r ∈ S, ∃ d ∈ S, a < r ∧ r < d ∧ d ≤ b ∧ R r d ∧ ExactForestIn R S (t :: ts) r d

/-- Exact positive realization of a `PosTree` forest inside `(a, b]`. -/
def ExactForestIn (R : O → O → Prop) (S : Finset O) : List PosTree → O → O → Prop
  | [], a, b => a ≤ b
  | [t], a, b => ExactTreeIn R S t a b
  | t :: t' :: ts, a, b =>
      ∃ m ∈ S, a < m ∧ m < b ∧ ExactTreeIn R S t a m ∧ ExactForestIn R S (t' :: ts) m b
end

/-- `ExactTree R T a b`: `T` has an exact realization with all witness points in `(a, b]`. -/
def ExactTree (R : O → O → Prop) (T : PosTree) (a b : O) : Prop :=
  ∃ S : Finset O, (∀ p ∈ S, a < p ∧ p ≤ b) ∧ ExactTreeIn R S T a b

/-- `ExactForest R fs a b`: `fs` has an exact realization with all witness points in `(a, b]`. -/
def ExactForest (R : O → O → Prop) (fs : List PosTree) (a b : O) : Prop :=
  ∃ S : Finset O, (∀ p ∈ S, a < p ∧ p ≤ b) ∧ ExactForestIn R S fs a b

mutual
theorem exactTreeIn_mono_set {R : O → O → Prop} {S S' : Finset O} (hSS' : S ⊆ S') :
    ∀ {T : PosTree} {a b : O}, ExactTreeIn R S T a b → ExactTreeIn R S' T a b
  | .node [], _, _, hab => hab
  | .node (_ :: _), _, _, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ =>
      ⟨r, hSS' hr, d, hSS' hd, har, hrd, hdb, hR, exactForestIn_mono_set hSS' hf⟩

theorem exactForestIn_mono_set {R : O → O → Prop} {S S' : Finset O} (hSS' : S ⊆ S') :
    ∀ {fs : List PosTree} {a b : O}, ExactForestIn R S fs a b → ExactForestIn R S' fs a b
  | [], _, _, hab => hab
  | [_], _, _, ht => exactTreeIn_mono_set hSS' ht
  | _ :: _ :: _, _, _, ⟨m, hm, ham, hmb, ht, hf⟩ =>
      ⟨m, hSS' hm, ham, hmb, exactTreeIn_mono_set hSS' ht, exactForestIn_mono_set hSS' hf⟩
end

mutual
theorem exactTreeIn_filter {R : O → O → Prop} {S : Finset O} :
    ∀ {T : PosTree} {a b : O}, ExactTreeIn R S T a b →
      ExactTreeIn R (S.filter fun x => a < x ∧ x ≤ b) T a b
  | .node [], _, _, hab => hab
  | .node (_ :: _), a, b, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ => by
      refine ⟨r, Finset.mem_filter.mpr ⟨hr, har, hrd.le.trans hdb⟩,
        d, Finset.mem_filter.mpr ⟨hd, har.trans hrd, hdb⟩, har, hrd, hdb, hR, ?_⟩
      have hsub : (S.filter fun x => r < x ∧ x ≤ d) ⊆ (S.filter fun x => a < x ∧ x ≤ b) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxS, hrx, hxd⟩
        exact Finset.mem_filter.mpr ⟨hxS, har.trans hrx, hxd.trans hdb⟩
      exact exactForestIn_mono_set hsub (exactForestIn_filter hf)

theorem exactForestIn_filter {R : O → O → Prop} {S : Finset O} :
    ∀ {fs : List PosTree} {a b : O}, ExactForestIn R S fs a b →
      ExactForestIn R (S.filter fun x => a < x ∧ x ≤ b) fs a b
  | [], _, _, hab => hab
  | [_], _, _, ht => exactTreeIn_filter ht
  | _ :: _ :: _, a, b, ⟨m, hm, ham, hmb, ht, hf⟩ => by
      refine ⟨m, Finset.mem_filter.mpr ⟨hm, ham, hmb.le⟩, ham, hmb, ?_, ?_⟩
      · have hsub : (S.filter fun x => a < x ∧ x ≤ m) ⊆ (S.filter fun x => a < x ∧ x ≤ b) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hax, hxm⟩
          exact Finset.mem_filter.mpr ⟨hxS, hax, hxm.trans hmb.le⟩
        exact exactTreeIn_mono_set hsub (exactTreeIn_filter ht)
      · have hsub : (S.filter fun x => m < x ∧ x ≤ b) ⊆ (S.filter fun x => a < x ∧ x ≤ b) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxS, hmx, hxb⟩
          exact Finset.mem_filter.mpr ⟨hxS, ham.trans hmx, hxb⟩
        exact exactForestIn_mono_set hsub (exactForestIn_filter hf)
end

mutual
theorem exactTreeIn_map {R : O → O → Prop} {S F : Finset O} {h : O → O}
    (hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    (hkeep : ∀ u ∈ F, ∀ v ∈ F, R u v → R (h u) (h v))
    (hSF : S ⊆ F) :
    ∀ {T : PosTree} {a b : O}, a ∈ F → b ∈ F → ExactTreeIn R S T a b →
      ExactTreeIn R (S.image h) T (h a) (h b)
  | .node [], a, b, haF, hbF, hab => hmono a haF b hbF hab
  | .node (_ :: _), a, b, haF, hbF, ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ => by
      have hle : h d ≤ h b := by
        rcases hdb.lt_or_eq with hlt | rfl
        · exact (hmono d (hSF hd) b hbF hlt).le
        · exact le_rfl
      exact ⟨h r, Finset.mem_image_of_mem h hr, h d, Finset.mem_image_of_mem h hd,
        hmono a haF r (hSF hr) har, hmono r (hSF hr) d (hSF hd) hrd, hle,
        hkeep r (hSF hr) d (hSF hd) hR,
        exactForestIn_map hmono hkeep hSF (hSF hr) (hSF hd) hf⟩

theorem exactForestIn_map {R : O → O → Prop} {S F : Finset O} {h : O → O}
    (hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → h p < h q)
    (hkeep : ∀ u ∈ F, ∀ v ∈ F, R u v → R (h u) (h v))
    (hSF : S ⊆ F) :
    ∀ {fs : List PosTree} {a b : O}, a ∈ F → b ∈ F → ExactForestIn R S fs a b →
      ExactForestIn R (S.image h) fs (h a) (h b)
  | [], a, b, haF, hbF, hab => by
      rcases hab.lt_or_eq with hlt | rfl
      · exact (hmono a haF b hbF hlt).le
      · exact le_rfl
  | [_], _, _, haF, hbF, ht => exactTreeIn_map hmono hkeep hSF haF hbF ht
  | _ :: _ :: _, a, b, haF, hbF, ⟨m, hm, ham, hmb, ht, hf⟩ =>
      ⟨h m, Finset.mem_image_of_mem h hm,
        hmono a haF m (hSF hm) ham, hmono m (hSF hm) b hbF hmb,
        exactTreeIn_map hmono hkeep hSF haF (hSF hm) ht,
        exactForestIn_map hmono hkeep hSF (hSF hm) hbF hf⟩
end

theorem exactTreeIn_mono_right {R : O → O → Prop} {S : Finset O} :
    ∀ {T : PosTree} {a b b' : O}, b ≤ b' → ExactTreeIn R S T a b → ExactTreeIn R S T a b'
  | .node [], _, _, _, hbb', hab => by
      change _ < _ at hab ⊢
      exact hab.trans_le hbb'
  | .node (_ :: _), _, _, _, hbb', ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩ =>
      ⟨r, hr, d, hd, har, hrd, hdb.trans hbb', hR, hf⟩

theorem exactTree_mono_interval {R : O → O → Prop} {T : PosTree} {a a' b b' : O}
    (haa' : a' ≤ a) (hbb' : b ≤ b') (h : ExactTree R T a b) :
    ExactTree R T a' b' := by
  obtain ⟨S, hS, hT⟩ := h
  refine ⟨S, fun p hp => ⟨haa'.trans_lt (hS p hp).1, (hS p hp).2.trans hbb'⟩, ?_⟩
  cases T with
  | node cs =>
    cases cs with
    | nil => exact haa'.trans_lt (hT.trans_le hbb')
    | cons t ts =>
      rcases hT with ⟨r, hr, d, hd, har, hrd, hdb, hR, hf⟩
      exact ⟨r, hr, d, hd, haa'.trans_lt har, hrd, hdb.trans hbb', hR, hf⟩

theorem exactForestIn_append_of_split {R : O → O → Prop} {S : Finset O}
    {us vs : List PosTree} (hus : us ≠ []) (hvs : vs ≠ [])
    {a m b : O} (hm : m ∈ S) (ham : a < m) (hmb : m < b)
    (hu : ExactForestIn R S us a m) (hv : ExactForestIn R S vs m b) :
    ExactForestIn R S (us ++ vs) a b := by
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

theorem exactForestIn_split_concat {R : O → O → Prop} {S : Finset O}
    {us : List PosTree} (hus : us ≠ []) {last : PosTree} {a b : O}
    (h : ExactForestIn R S (us ++ [last]) a b) :
    ∃ m ∈ S, a < m ∧ m < b ∧ ExactForestIn R S us a m ∧ ExactTreeIn R S last m b := by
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

theorem exactForest_replicate_of_step {R : O → O → Prop} {T : PosTree} {r : O}
    (hstep : ∀ cur < r, ∃ next, cur < next ∧ next < r ∧ ExactTree R T cur next) :
    ∀ (n : ℕ) {a : O}, a < r → ExactForest R (List.replicate (n + 1) T) a r
  | 0, a, har => by
    obtain ⟨next, _, hnr, hT⟩ := hstep a har
    rw [List.replicate_one]
    exact exactTree_mono_interval le_rfl hnr.le hT
  | n + 1, a, har => by
    obtain ⟨next, han, hnr, ⟨S₁, hS₁, hT₁⟩⟩ := hstep a har
    obtain ⟨S₂, hS₂, hF₂⟩ := exactForest_replicate_of_step hstep n hnr
    let S : Finset O := insert next (S₁ ∪ S₂)
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      simp only [S, Finset.mem_insert, Finset.mem_union] at hp
      rcases hp with rfl | hp | hp
      · exact ⟨han, hnr.le⟩
      · exact ⟨(hS₁ p hp).1, (hS₁ p hp).2.trans hnr.le⟩
      · exact ⟨han.trans (hS₂ p hp).1, (hS₂ p hp).2⟩
    · rw [List.replicate_succ]
      change ∃ m ∈ S, a < m ∧ m < r ∧ ExactTreeIn R S T a m ∧
        ExactForestIn R S (List.replicate (n + 1) T) m r
      refine ⟨next, Finset.mem_insert_self _ _, han, hnr, ?_, ?_⟩
      · exact exactTreeIn_mono_set
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hT₁
      · exact exactForestIn_mono_set
          (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hF₂

/-- Core reflection step for `ExactTree`: given `a < r < d`, `R r d`, and an exact realization of
a nonempty child forest `cs` in `(r, d]`, every `predForest cs n` is realized inside `(a, r]`. -/
theorem exactTree_predForest {R : O → O → Prop} (hR : PosReflect R) :
    ∀ (cs : List PosTree), cs ≠ [] →
      ∀ {S : Finset O} {a r d : O},
        a < r → r < d → R r d → ExactForestIn R S cs r d →
        ∀ n : ℕ, ExactForest R (predForest cs n) a r := by
  suffices ∀ N : ℕ, ∀ cs : List PosTree, sizeOf cs = N → cs ≠ [] →
      ∀ {S : Finset O} {a r d : O},
        a < r → r < d → R r d → ExactForestIn R S cs r d →
        ∀ n : ℕ, ExactForest R (predForest cs n) a r from
    fun cs hcs => this (sizeOf cs) cs rfl hcs
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro cs hN hcs S a r d har hrd hRrd hFcs n
    have hconcat : ∃ us last, cs = us ++ [last] :=
      ⟨cs.dropLast, cs.getLast hcs, (List.dropLast_append_getLast hcs).symm⟩
    obtain ⟨us, last, rfl⟩ := hconcat
    rw [predForest_eq_append]
    cases last with
    | node ds =>
      cases ds with
      | nil =>
        -- `last = .node []`: produce `replicate (n + 1) (.node us)` inside `(a, r]`.
        cases us with
        | nil =>
          -- `cs = [.node []]`: any `cur < r` has `cur < h r < r` via `R r d`.
          refine exactForest_replicate_of_step (fun cur hcur => ?_) n har
          let F : Finset O := {cur, r}
          have hlow : ∀ p ∈ F, p < d := by
            intro p hp
            simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact hcur.trans hrd
            · exact hrd
          obtain ⟨h, hmF, hfixF, hbdF, _⟩ := hR.reflect hRrd F hlow
          have hcur_fix : h cur = cur := hfixF cur (by simp [F]) hcur
          have hlt1 : cur < h r := by
            rw [← hcur_fix]; exact hmF cur (by simp [F]) r (by simp [F]) hcur
          have hlt2 : h r < r := hbdF r (by simp [F])
          exact ⟨h r, hlt1, hlt2, ⟨∅, by simp, hlt1⟩⟩
        | cons u us' =>
          -- `cs = (u :: us') ++ [.node []]`: split at `m < d` and reflect `u :: us'` into `< r`.
          obtain ⟨m, hm, hrm, hmd, hFus, _⟩ := exactForestIn_split_concat (by simp) hFcs
          have hRrm : R r m := hR.down hRrd hrm.le hmd.le
          let S' : Finset O := S.filter fun x => r < x ∧ x ≤ m
          have hFus' : ExactForestIn R S' (u :: us') r m := exactForestIn_filter hFus
          refine exactForest_replicate_of_step (fun cur hcur => ?_) n har
          let F : Finset O := insert cur (insert r (insert m S'))
          have hlow : ∀ p ∈ F, p < d := by
            intro p hp
            simp only [F, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact hcur.trans hrd
            · exact hrd
            · exact hmd
            · exact (Finset.mem_filter.mp hp).2.2.trans_lt hmd
          obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := hR.reflect hRrd F hlow
          have mcur : cur ∈ F := Finset.mem_insert_self _ _
          have mr : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have mm : m ∈ F :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hS'F : S' ⊆ F := fun p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
          have hcur_fix : h cur = cur := hfixF cur mcur hcur
          have hcr' : cur < h r := by rw [← hcur_fix]; exact hmF cur mcur r mr hcur
          have hr'm' : h r < h m := hmF r mr m mm hrm
          have hm'r : h m < r := hbdF m mm
          have hRr'm' : R (h r) (h m) := hkeepF r mr m mm hRrm
          have hFimg : ExactForestIn R (S'.image h) (u :: us') (h r) (h m) :=
            exactForestIn_map hmF hkeepF hS'F mr mm hFus'
          let Snew : Finset O := insert (h r) (insert (h m) (S'.image h))
          refine ⟨h m, hcr'.trans hr'm', hm'r, ⟨Snew, ?_, ?_⟩⟩
          · intro p hp
            simp only [Snew, Finset.mem_insert, Finset.mem_image] at hp
            rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
            · exact ⟨hcr', hr'm'.le⟩
            · exact ⟨hcr'.trans hr'm', le_rfl⟩
            · rcases Finset.mem_filter.mp hq with ⟨_, hrq, hqm⟩
              have hq_lt : h r < h q := hmF r mr q (hS'F hq) hrq
              have hq_le : h q ≤ h m := by
                rcases hqm.lt_or_eq with hlt | rfl
                · exact (hmF q (hS'F hq) m mm hlt).le
                · exact le_rfl
              exact ⟨hcr'.trans hq_lt, hq_le⟩
          · refine ⟨h r, Finset.mem_insert_self _ _,
              h m, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              hcr', hr'm', le_rfl, hRr'm', ?_⟩
            exact exactForestIn_mono_set
              (fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)) hFimg
      | cons e es =>
        -- `last = .node (e :: es)`: use IH on `e :: es` (strictly smaller `sizeOf`), then reflect `< r`.
        have hlt_size : sizeOf (e :: es) < N := by
          have hmem : PosTree.node (e :: es) ∈ us ++ [.node (e :: es)] := by simp
          have h1 := List.sizeOf_lt_of_mem hmem
          simp only [PosTree.node.sizeOf_spec] at h1
          omega
        have hne_pf : predForest (e :: es) n ≠ [] := predForest_ne_nil (by simp) n
        -- Extract `(m, hFus_opt, r', d')` where `r < r' < d' ≤ d`, `R r' d'`, and `e :: es` in `(r', d']`.
        cases us with
        | nil =>
          -- `cs = [.node (e :: es)]`: `hFcs : ExactTreeIn R S (.node (e :: es)) r d`.
          rcases hFcs with ⟨r', _, d', _, hrr', hr'd', hd'd, hRr'd', hFes⟩
          have hr'd : r' < d := hr'd'.trans_le hd'd
          have hRrr' : R r r' := hR.down hRrd hrr'.le hr'd.le
          obtain ⟨Spf, hSpf, hFpf⟩ :=
            ih (sizeOf (e :: es)) hlt_size (e :: es) rfl (by simp) hrr' hr'd' hRr'd' hFes n
          -- Reflect `{a, r, r'} ∪ Spf ⊂ d` into `< r` using `R r d`.
          let F : Finset O := insert a (insert r (insert r' Spf))
          have hlow : ∀ p ∈ F, p < d := by
            intro p hp
            simp only [F, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact har.trans hrd
            · exact hrd
            · exact hr'd
            · exact (hSpf p hp).2.trans_lt hr'd
          obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := hR.reflect hRrd F hlow
          have ma : a ∈ F := Finset.mem_insert_self _ _
          have mr : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have mr' : r' ∈ F :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hSpfF : Spf ⊆ F := fun p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
          have ha_fix : h a = a := hfixF a ma har
          have har1 : a < h r := by rw [← ha_fix]; exact hmF a ma r mr har
          have hr1r2 : h r < h r' := hmF r mr r' mr' hrr'
          have hr2r : h r' < r := hbdF r' mr'
          have hRr1r2 : R (h r) (h r') := hkeepF r mr r' mr' hRrr'
          have hFimg : ExactForestIn R (Spf.image h) (predForest (e :: es) n) (h r) (h r') :=
            exactForestIn_map hmF hkeepF hSpfF mr mr' hFpf
          let Snew : Finset O := insert (h r) (insert (h r') (Spf.image h))
          refine ⟨Snew, ?_, ?_⟩
          · intro p hp
            simp only [Snew, Finset.mem_insert, Finset.mem_image] at hp
            rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
            · exact ⟨har1, (hr1r2.trans hr2r).le⟩
            · exact ⟨har1.trans hr1r2, hr2r.le⟩
            · have hq1 : h r < h q := hmF r mr q (hSpfF hq) (hSpf q hq).1
              have hq2 : h q ≤ h r' := by
                rcases (hSpf q hq).2.lt_or_eq with hlt | rfl
                · exact (hmF q (hSpfF hq) r' mr' hlt).le
                · exact le_rfl
              exact ⟨har1.trans hq1, hq2.trans hr2r.le⟩
          · change ExactTreeIn R Snew (.node (predForest (e :: es) n)) a r
            cases hpf : predForest (e :: es) n with
            | nil => exact (hne_pf hpf).elim
            | cons p ps =>
              rw [hpf] at hFimg
              refine ⟨h r, Finset.mem_insert_self _ _,
                h r', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                har1, hr1r2, hr2r.le, hRr1r2, ?_⟩
              exact exactForestIn_mono_set
                (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hFimg
        | cons u us' =>
          -- `cs = (u :: us') ++ [.node (e :: es)]`: split at `m`, use IH on `e :: es`, combine, reflect.
          obtain ⟨m, hm, hrm, hmd, hFus, hTlast⟩ := exactForestIn_split_concat (by simp) hFcs
          rcases hTlast with ⟨r', _, d', _, hmr', hr'd', hd'd, hRr'd', hFes⟩
          have hr'd : r' < d := hr'd'.trans_le hd'd
          have hrr' : r < r' := hrm.trans hmr'
          have hRrr' : R r r' := hR.down hRrd hrr'.le hr'd.le
          obtain ⟨Spf, hSpf, hFpf⟩ :=
            ih (sizeOf (e :: es)) hlt_size (e :: es) rfl (by simp) hmr' hr'd' hRr'd' hFes n
          let Sus : Finset O := S.filter fun x => r < x ∧ x ≤ m
          have hFus' : ExactForestIn R Sus (u :: us') r m := exactForestIn_filter hFus
          let Scomb : Finset O := insert m (Sus ∪ Spf)
          have hFcomb : ExactForestIn R Scomb ((u :: us') ++ predForest (e :: es) n) r r' :=
            exactForestIn_append_of_split (by simp) hne_pf (Finset.mem_insert_self _ _) hrm hmr'
              (exactForestIn_mono_set
                (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hFus')
              (exactForestIn_mono_set
                (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hFpf)
          have hScomb_bounds : ∀ p ∈ Scomb, r < p ∧ p ≤ r' := by
            intro p hp
            simp only [Scomb, Finset.mem_insert, Finset.mem_union] at hp
            rcases hp with rfl | hp | hp
            · exact ⟨hrm, hmr'.le⟩
            · rcases Finset.mem_filter.mp hp with ⟨_, hrp, hpm⟩
              exact ⟨hrp, hpm.trans hmr'.le⟩
            · exact ⟨hrm.trans (hSpf p hp).1, (hSpf p hp).2⟩
          -- Reflect `{a, r, r'} ∪ Scomb ⊂ d` into `< r` using `R r d`.
          let F : Finset O := insert a (insert r (insert r' Scomb))
          have hlow : ∀ p ∈ F, p < d := by
            intro p hp
            simp only [F, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact har.trans hrd
            · exact hrd
            · exact hr'd
            · exact (hScomb_bounds p hp).2.trans_lt hr'd
          obtain ⟨h, hmF, hfixF, hbdF, hkeepF⟩ := hR.reflect hRrd F hlow
          have ma : a ∈ F := Finset.mem_insert_self _ _
          have mr : r ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have mr' : r' ∈ F :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hScombF : Scomb ⊆ F := fun p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
          have ha_fix : h a = a := hfixF a ma har
          have har1 : a < h r := by rw [← ha_fix]; exact hmF a ma r mr har
          have hr1r2 : h r < h r' := hmF r mr r' mr' hrr'
          have hr2r : h r' < r := hbdF r' mr'
          have hRr1r2 : R (h r) (h r') := hkeepF r mr r' mr' hRrr'
          have hFimg : ExactForestIn R (Scomb.image h)
              ((u :: us') ++ predForest (e :: es) n) (h r) (h r') :=
            exactForestIn_map hmF hkeepF hScombF mr mr' hFcomb
          let Snew : Finset O := insert (h r) (insert (h r') (Scomb.image h))
          refine ⟨Snew, ?_, ?_⟩
          · intro p hp
            simp only [Snew, Finset.mem_insert, Finset.mem_image] at hp
            rcases hp with rfl | rfl | ⟨q, hq, rfl⟩
            · exact ⟨har1, (hr1r2.trans hr2r).le⟩
            · exact ⟨har1.trans hr1r2, hr2r.le⟩
            · have hq1 : h r < h q := hmF r mr q (hScombF hq) (hScomb_bounds q hq).1
              have hq2 : h q ≤ h r' := by
                rcases (hScomb_bounds q hq).2.lt_or_eq with hlt | rfl
                · exact (hmF q (hScombF hq) r' mr' hlt).le
                · exact le_rfl
              exact ⟨har1.trans hq1, hq2.trans hr2r.le⟩
          · change ExactTreeIn R Snew (.node ((u :: us') ++ predForest (e :: es) n)) a r
            refine ⟨h r, Finset.mem_insert_self _ _,
              h r', Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
              har1, hr1r2, hr2r.le, hRr1r2, ?_⟩
            exact exactForestIn_mono_set
              (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hFimg

/-- **Exact positive-reflection lower bound:** under `PosReflect R`, any exact realization of `T`
inside `(a, b]` forces `a + T.val ≤ b`, and for an internal node `.node (c :: cs)` with root `r`,
even `a + (PosTree.node (c :: cs)).val ≤ r`. -/
theorem exactTree_le {R : O → O → Prop} (hR : PosReflect R) :
    ∀ {T : PosTree} {a b : O}, ExactTree R T a b → a + T.val ≤ b := by
  have hmain : ∀ α : O, ∀ (T : PosTree) (a b : O), T.val = α → ExactTree R T a b → a + α ≤ b := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hforest : ∀ (fs : List PosTree), (∀ t ∈ fs, t.val < α) →
          ∀ a b : O, ExactForest R fs a b → a + PosTree.valF fs ≤ b := by
        intro fs
        induction fs with
        | nil =>
          intro _ a b ⟨_, _, hab⟩
          change a ≤ b at hab
          simpa using hab
        | cons t ts ihf =>
          intro hlt a b hF
          cases ts with
          | nil =>
            simpa using ih t.val (hlt t (by simp)) t a b rfl hF
          | cons t' ts' =>
            obtain ⟨S, hS, m, hm, ham, hmb, hTt, hFrest⟩ := hF
            have h1 : a + t.val ≤ m :=
              ih t.val (hlt t (by simp)) t a m rfl
                ⟨S.filter fun x => a < x ∧ x ≤ m, fun x hx => (Finset.mem_filter.mp hx).2,
                  exactTreeIn_filter hTt⟩
            have h2 : m + PosTree.valF (t' :: ts') ≤ b :=
              ihf (fun u hu => hlt u (List.mem_cons_of_mem _ hu)) m b
                ⟨S.filter fun x => m < x ∧ x ≤ b, fun x hx => (Finset.mem_filter.mp hx).2,
                  exactForestIn_filter hFrest⟩
            rw [PosTree.valF_cons, ← add_assoc]
            exact (add_le_add h1 le_rfl).trans h2
      intro T a b hval hT
      cases T with
      | node cs =>
        cases cs with
        | nil =>
          rw [← hval, PosTree.val_leaf]
          obtain ⟨_, _, hab⟩ := hT
          change a < b at hab
          exact Order.add_one_le_of_lt hab
        | cons c cs' =>
          obtain ⟨S, _, r, _, d, _, har, hrd, hdb, hRrd, hFcs⟩ := hT
          obtain ⟨hlt_pf, hsup_pf⟩ := valF_predForest_lt_and_iSup (c :: cs') (by simp)
          have hbound (n : ℕ) : a + PosTree.valF (predForest (c :: cs') n) ≤ r := by
            refine hforest (predForest (c :: cs') n) (fun t ht => ?_) a r
              (exactTree_predForest hR (c :: cs') (by simp) har hrd hRrd hFcs n)
            rw [← hval]
            exact (PosTree.val_le_valF_of_mem ht).trans_lt (hlt_pf n)
          have hle_r : a + α ≤ r := by
            rw [← hval, ← hsup_pf,
              (Ordinal.isNormal_add_right a).map_iSup Ordinal.bddAbove_of_small]
            exact Ordinal.iSup_le hbound
          exact hle_r.trans (hrd.le.trans hdb)
  intro T a b hT
  exact hmain T.val T a b rfl hT

/-- Root-level sharpening of `exactTree_le`: for a nonempty child forest `c :: cs`, `a + ω^(valF (c :: cs)) ≤ r`. -/
theorem exactTree_root_le {R : O → O → Prop} (hR : PosReflect R)
    {S : Finset O} {c : PosTree} {cs : List PosTree} {a r d : O}
    (har : a < r) (hrd : r < d) (hRrd : R r d)
    (hFcs : ExactForestIn R S (c :: cs) r d) :
    a + (PosTree.node (c :: cs)).val ≤ r := by
  obtain ⟨hlt_pf, hsup_pf⟩ := valF_predForest_lt_and_iSup (c :: cs) (by simp)
  have hforest : ∀ (fs : List PosTree) (a' b' : O), ExactForest R fs a' b' →
      a' + PosTree.valF fs ≤ b' := by
    intro fs
    induction fs with
    | nil =>
      intro a' b' ⟨_, _, hab⟩
      change a' ≤ b' at hab
      simpa using hab
    | cons t ts ihf =>
      intro a' b' hF
      cases ts with
      | nil => simpa using exactTree_le hR hF
      | cons t' ts' =>
        obtain ⟨S', _, m, _, ham, hmb, hTt, hFrest⟩ := hF
        have h1 : a' + t.val ≤ m :=
          exactTree_le hR ⟨S'.filter fun x => a' < x ∧ x ≤ m,
            fun x hx => (Finset.mem_filter.mp hx).2, exactTreeIn_filter hTt⟩
        have h2 : m + PosTree.valF (t' :: ts') ≤ b' :=
          ihf m b' ⟨S'.filter fun x => m < x ∧ x ≤ b',
            fun x hx => (Finset.mem_filter.mp hx).2, exactForestIn_filter hFrest⟩
        rw [PosTree.valF_cons, ← add_assoc]
        exact (add_le_add h1 le_rfl).trans h2
  rw [← hsup_pf, (Ordinal.isNormal_add_right a).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n =>
    hforest (predForest (c :: cs) n) a r
      (exactTree_predForest hR (c :: cs) (by simp) har hrd hRrd hFcs n)

end ExactPosTree

/-! ### 2. `ONote` coverage of `< ε₀`, exact greedy `PureR1` realization, and positive `R₁`-rigidity -/

section GreedyPureR1

/-- Normal notation for `ω ↑↑ n` (`omegaTower n`). -/
def towerNote : ℕ → NONote
  | 0 => ⟨ONote.oadd 0 1 0, ONote.NF.zero.oadd 1 ONote.NFBelow.zero⟩
  | n + 1 =>
      let t := towerNote n
      ⟨ONote.oadd t.val 1 0, t.2.oadd 1 ONote.NFBelow.zero⟩

theorem towerNote_repr : ∀ n : ℕ, (towerNote n).repr = omegaTower n
  | 0 => by simp [towerNote, omegaTower, NONote.repr, ONote.repr]
  | n + 1 => by
      change (ONote.oadd (towerNote n).val 1 0).repr = ω ^ omegaTower n
      rw [← towerNote_repr n]
      simp [ONote.repr, NONote.repr]

/-- Every ordinal strictly below `ε₀` is denoted by a normal notation `a : NONote`. -/
theorem exists_nonote_of_lt_eps0 {α : O} (hα : α < eps0) :
    ∃ a : NONote, a.repr = α := by
  have hlt : ∃ n : ℕ, α < omegaTower n := by
    by_contra! hall
    exact not_le_of_gt hα (Ordinal.iSup_le hall)
  obtain ⟨n, hn⟩ := hlt
  rw [← towerNote_repr n] at hn
  exact R1Calculator.exists_nonote_repr_of_lt (towerNote n) hn

/-- Every `ONote` denotes an ordinal strictly below `ε₀`. -/
theorem onote_repr_lt_eps0 : ∀ a : ONote, a.repr < eps0
  | .zero => eps0_pos
  | .oadd e n t => by
      have he : e.repr < eps0 := onote_repr_lt_eps0 e
      have ht : t.repr < eps0 := onote_repr_lt_eps0 t
      have hpow : ω ^ e.repr < eps0 := by
        rw [← omega_opow_eps0]
        exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono he
      have hmul : ω ^ e.repr * (n : O) < eps0 := by
        have h1 : ω ^ e.repr * (n : O) < ω ^ e.repr * ω :=
          (Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).strictMono
            (Ordinal.natCast_lt_omega0 n)
        have h2 : ω ^ e.repr * ω = ω ^ (e.repr + 1) := by
          rw [Ordinal.opow_add, Ordinal.opow_one]
        have h3 : e.repr + 1 < eps0 := by
          have hlim : Order.IsSuccLimit eps0 := by
            rw [← omega_opow_eps0]
            exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 eps0_pos.ne'
          exact hlim.add_one_lt he
        have h4 : ω ^ (e.repr + 1) < eps0 := by
          rw [← omega_opow_eps0]
          exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono h3
        exact h1.trans (h2 ▸ h4)
      have hadd : ω ^ e.repr * (n : O) + t.repr < eps0 := by
        rw [← omega_opow_eps0]
        exact Ordinal.isPrincipal_add_omega0_opow eps0 (by simpa [omega_opow_eps0] using hmul)
          (by simpa [omega_opow_eps0] using ht)
      simpa [ONote.repr] using hadd

theorem nonote_repr_lt_eps0 (a : NONote) : a.repr < eps0 :=
  onote_repr_lt_eps0 a.val

/-- Convert any `ONote` into a `PosTree` forest whose `PosTree.valF` equals `a.repr`. -/
def forestOfONote : ONote → List PosTree
  | .zero => []
  | .oadd e n t => List.replicate n.1 (.node (forestOfONote e)) ++ forestOfONote t

theorem valF_forestOfONote : ∀ a : ONote, PosTree.valF (forestOfONote a) = a.repr
  | .zero => by simp [forestOfONote]
  | .oadd e n t => by
      simp [forestOfONote, PosTree.valF_append, PosTree.valF_replicate, PosTree.val_node,
        valF_forestOfONote e, valF_forestOfONote t, ONote.repr]
      rfl

theorem forestOfONote_ne_nil {a : ONote} (ha : a ≠ 0) : forestOfONote a ≠ [] := by
  cases a with
  | zero => exact (ha rfl).elim
  | oadd e n t =>
    simp only [forestOfONote, ne_eq, List.append_eq_nil_iff, List.replicate_eq_nil_iff, not_and]
    intro hn
    exact absurd hn n.pos.ne'

/-- Helper: concatenate two `ExactForest` witnesses on consecutive intervals `(a, m]` and `(m, b]`. -/
theorem exactForest_append {R : O → O → Prop} {us vs : List PosTree} {a m b : O}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hu : ExactForest R us a m) (hv : ExactForest R vs m b) :
    ExactForest R (us ++ vs) a b := by
  cases us with
  | nil =>
    obtain ⟨Sv, hSv, hFv⟩ := hv
    refine ⟨Sv, fun p hp => ⟨ham.trans_lt (hSv p hp).1, (hSv p hp).2⟩, ?_⟩
    cases vs with
    | nil => exact ham.trans hmb
    | cons v vs' =>
      cases vs' with
      | nil =>
        have h : ExactTree R v m b := ⟨Sv, hSv, hFv⟩
        exact (exactTree_mono_interval ham le_rfl h).choose_spec.2 |> fun _ =>
          by
            -- directly adjust `a ≤ m` on `ExactTreeIn`
            cases v with
            | node cs =>
              cases cs with
              | nil => change m < b at hFv; exact ham.trans_lt hFv
              | cons c cs' =>
                rcases hFv with ⟨r, hr, d, hd, hmr, hrd, hdb, hR, hf⟩
                exact ⟨r, hr, d, hd, ham.trans_lt hmr, hrd, hdb, hR, hf⟩
      | cons v' vs'' =>
        rcases hFv with ⟨m', hm', hmm', hm'b, htv, hfv⟩
        refine ⟨m', hm', ham.trans_lt hmm', hm'b, ?_, hfv⟩
        cases v with
        | node cs =>
          cases cs with
          | nil => change m < m' at htv; exact ham.trans_lt htv
          | cons c cs' =>
            rcases htv with ⟨r, hr, d, hd, hmr, hrd, hdm', hR, hf⟩
            exact ⟨r, hr, d, hd, ham.trans_lt hmr, hrd, hdm', hR, hf⟩
  | cons u us' =>
    cases vs with
    | nil =>
      rw [List.append_nil]
      obtain ⟨Su, hSu, hFu⟩ := hu
      refine ⟨Su, fun p hp => ⟨(hSu p hp).1, (hSu p hp).2.trans hmb⟩, ?_⟩
      -- lift `m ≤ b` on `ExactForestIn`
      have lift : ∀ (fs : List PosTree) (x y z : O), y ≤ z →
          ExactForestIn R Su fs x y → ExactForestIn R Su fs x z := by
        intro fs
        induction fs with
        | nil => intro x y z hyz hxy; change x ≤ y at hxy; exact hxy.trans hyz
        | cons t ts ih =>
          intro x y z hyz hF
          cases ts with
          | nil => exact exactTreeIn_mono_right hyz hF
          | cons t' ts' =>
            rcases hF with ⟨m', hm', hxm', hm'y, htt, hft⟩
            exact ⟨m', hm', hxm', hm'y.trans_le hyz, htt, ih m' y z hyz hft⟩
      exact lift (u :: us') a m b hmb hFu
    | cons v vs' =>
      obtain ⟨Su, hSu, hFu⟩ := hu
      obtain ⟨Sv, hSv, hFv⟩ := hv
      -- Since `u :: us'` and `v :: vs'` are nonempty, `a < m` and `m < b` follow from `hFu`, `hFv`.
      have hne_lt : ∀ (fs : List PosTree) (S : Finset O) (x y : O), fs ≠ [] →
          ExactForestIn R S fs x y → x < y := by
        intro fs S x y hne hF
        cases fs with
        | nil => exact (hne rfl).elim
        | cons t ts =>
          cases ts with
          | nil =>
            cases t with
            | node cs =>
              cases cs with
              | nil => exact hF
              | cons c cs' =>
                rcases hF with ⟨r, _, d, _, hxr, hrd, hdy, _, _⟩
                exact hxr.trans (hrd.trans_le hdy)
          | cons t' ts' =>
            rcases hF with ⟨m', _, hxm', hm'y, _, _⟩
            exact hxm'.trans hm'y
      have ham_lt : a < m := hne_lt (u :: us') Su a m (by simp) hFu
      have hmb_lt : m < b := hne_lt (v :: vs') Sv m b (by simp) hFv
      let S : Finset O := insert m (Su ∪ Sv)
      refine ⟨S, ?_, ?_⟩
      · intro p hp
        simp only [S, Finset.mem_insert, Finset.mem_union] at hp
        rcases hp with rfl | hp | hp
        · exact ⟨ham_lt, hmb⟩
        · exact ⟨(hSu p hp).1, (hSu p hp).2.trans hmb⟩
        · exact ⟨ham_lt.trans (hSv p hp).1, (hSv p hp).2⟩
      · exact exactForestIn_append_of_split (by simp) (by simp)
          (Finset.mem_insert_self _ _) ham_lt hmb_lt
          (exactForestIn_mono_set
            (Finset.subset_union_left.trans (Finset.subset_insert _ _)) hFu)
          (exactForestIn_mono_set
            (Finset.subset_union_right.trans (Finset.subset_insert _ _)) hFv)

/-- **Exact greedy realization in `PureR1.R1`:** for every normal notation `a` and every normal
base `r`, `forestOfONote a` is realized by `PureR1.R1` inside `(r.repr, r.repr + (principalSum a).repr]`. -/
theorem exactForest_pureR1_greedy :
    ∀ {a : ONote}, a.NF → ∀ (r : NONote),
      ExactForest R1Calculator.PureR1.R1 (forestOfONote a)
        r.repr (r.repr + (R1Calculator.principalSum a).repr)
  | .zero, _, r => by
      refine ⟨∅, by simp, ?_⟩
      change r.repr ≤ r.repr + (R1Calculator.principalSum 0).repr
      simp [R1Calculator.principalSum]
  | .oadd e n t, ha, r => by
      haveI : ONote.NF r.val := r.2
      haveI : ONote.NF e := ha.fst
      haveI : ONote.NF t := ha.snd
      haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf ha.fst
      -- Step block for one copy of `.node (forestOfONote e)` starting at any `b : NONote`:
      let block : ONote := ONote.oadd e 1 0 + R1Calculator.principalSum e
      have hblock_nf : ONote.NF block := ONote.add_nf _ _
      have hblock_repr : block.repr = ω ^ e.repr + (R1Calculator.principalSum e).repr := by
        simp [block, ONote.repr_add, ONote.repr]
      have hstep_copy : ∀ (b : NONote),
          ExactTree R1Calculator.PureR1.R1 (.node (forestOfONote e))
            b.repr (b.repr + block.repr) := by
        intro b
        haveI : ONote.NF b.val := b.2
        by_cases he0 : e = 0
        · subst he0
          refine ⟨∅, by simp, ?_⟩
          change b.repr < b.repr + block.repr
          rw [hblock_repr]
          simp [R1Calculator.principalSum]
        · haveI : ONote.NF (ONote.oadd e 1 0) := ha.fst.oadd 1 ONote.NFBelow.zero
          let r1 : NONote := ⟨b.val + ONote.oadd e 1 0, ONote.add_nf b.val (ONote.oadd e 1 0)⟩
          have hr1_repr : r1.repr = b.repr + ω ^ e.repr := by
            simp [r1, NONote.repr, ONote.repr_add, ONote.repr]
          have hd_eq : (R1Calculator.endpointNF r1).repr = b.repr + block.repr := by
            have h := R1Calculator.endpoint_add_right_repr b.2
              (ha.fst.oadd 1 ONote.NFBelow.zero) (by intro h; cases h)
            have hep : (R1Calculator.endpoint (ONote.oadd e 1 0)).repr =
                ω ^ e.repr + (R1Calculator.principalSum e).repr := by
              rw [R1Calculator.endpoint_principal_repr e ha.fst]
              simp [ONote.repr]
            change (R1Calculator.endpoint (b.val + ONote.oadd e 1 0)).repr = _
            rw [h, hep, hblock_repr]
            rfl
          have hR1 : R1Calculator.PureR1.R1 r1.repr (b.repr + block.repr) := by
            rw [← hd_eq]
            exact (R1Calculator.PureR1.endpoint_isGreatest r1).1
          have hbr1 : b.repr < r1.repr := by
            rw [hr1_repr]
            exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)
          have hr1d : r1.repr < b.repr + block.repr := by
            rw [hr1_repr, hblock_repr, ← add_assoc]
            exact lt_add_of_pos_right _ (R1Calculator.principalSum_repr_pos ha.fst he0)
          obtain ⟨Se, hSe, hFe⟩ := exactForest_pureR1_greedy ha.fst r1
          have hFe_eq : r1.repr + (R1Calculator.principalSum e).repr = b.repr + block.repr := by
            rw [hr1_repr, hblock_repr, add_assoc]
          rw [hFe_eq] at hSe hFe
          let S : Finset O := insert r1.repr (insert (b.repr + block.repr) Se)
          refine ⟨S, ?_, ?_⟩
          · intro p hp
            simp only [S, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | hp
            · exact ⟨hbr1, hr1d.le⟩
            · exact ⟨hbr1.trans hr1d, le_rfl⟩
            · exact ⟨hbr1.trans (hSe p hp).1, (hSe p hp).2⟩
          · cases hfe : forestOfONote e with
            | nil => exact (forestOfONote_ne_nil he0 hfe).elim
            | cons c cs =>
              rw [hfe] at hFe
              exact ⟨r1.repr, Finset.mem_insert_self _ _,
                b.repr + block.repr, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                hbr1, hr1d, le_rfl, hR1,
                exactForestIn_mono_set
                  (fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) hFe⟩
      -- Iterate `k` copies of `block`:
      have hiter : ∀ (k : ℕ) (b : NONote),
          ∃ (b' : NONote),
            b'.repr = b.repr + block.repr * (k : O) ∧
            ExactForest R1Calculator.PureR1.R1
              (List.replicate k (.node (forestOfONote e))) b.repr b'.repr := by
        intro k
        induction k with
        | zero =>
          intro b
          exact ⟨b, by simp, ⟨∅, by simp, le_rfl⟩⟩
        | succ k ih =>
          intro b
          let b1 : NONote := ⟨b.val + block, ONote.add_nf b.val block⟩
          have hb1_repr : b1.repr = b.repr + block.repr := by
            simp [b1, NONote.repr, ONote.repr_add]
          have h1 : ExactForest R1Calculator.PureR1.R1
              [.node (forestOfONote e)] b.repr b1.repr := by
            rw [hb1_repr]
            exact hstep_copy b
          obtain ⟨b2, hb2_repr, h2⟩ := ih b1
          refine ⟨b2, ?_, ?_⟩
          · rw [hb2_repr, hb1_repr, add_assoc]
            congr 1
            calc block.repr + block.repr * (k : O)
                = block.repr * 1 + block.repr * (k : O) := by rw [mul_one]
              _ = block.repr * (1 + (k : O)) := by rw [← mul_add]
              _ = block.repr * ((k + 1 : ℕ) : O) := by
                  congr 1; rw [← Nat.cast_one, ← Nat.cast_add, add_comm]
          · have hrep : List.replicate (k + 1) (PosTree.node (forestOfONote e)) =
                [PosTree.node (forestOfONote e)] ++ List.replicate k (PosTree.node (forestOfONote e)) := rfl
            rw [hrep]
            exact exactForest_append
              (by rw [hb1_repr]; exact le_self_add)
              (by rw [hb2_repr]; exact le_self_add) h1 h2
      obtain ⟨bn, hbn_repr, hFn⟩ := hiter n.1 r
      have hFt := exactForest_pureR1_greedy ha.snd bn
      have hsum : bn.repr + (R1Calculator.principalSum t).repr =
          r.repr + (R1Calculator.principalSum (.oadd e n t)).repr := by
        rw [hbn_repr, R1Calculator.principalSum_step_repr n ha, hblock_repr, add_assoc]
        rfl
      rw [hsum] at hFt
      simpa [forestOfONote] using
        exactForest_append (by rw [hbn_repr]; exact le_self_add)
          (by rw [← hsum]; exact le_self_add) hFn hFt

/-- Drop the last unit `ω^(lastExponent a)` from a normal `ONote` `a`. -/
def initPart : ONote → ONote
  | .zero => .zero
  | .oadd e n .zero =>
      if h : 1 < n.1 then .oadd e ⟨n.1 - 1, by omega⟩ .zero else .zero
  | .oadd e n (.oadd f m t) => .oadd e n (initPart (.oadd f m t))

theorem initPart_nfBelow : ∀ {a : ONote} {d : O}, ONote.NFBelow a d →
    ONote.NFBelow (initPart a) d
  | .zero, _, _ => ONote.NFBelow.zero
  | .oadd e n .zero, d, h => by
      simp only [initPart]
      split_ifs with h1
      · exact ONote.NFBelow.oadd h.fst ONote.NFBelow.zero h.lt
      · exact ONote.NFBelow.zero
  | .oadd e n (.oadd f m t), d, h => by
      simp only [initPart]
      exact ONote.NFBelow.oadd h.fst (initPart_nfBelow h.snd) h.lt

theorem initPart_nf : ∀ {a : ONote}, a.NF → (initPart a).NF
  | .zero, _ => ONote.NF.zero
  | .oadd e n .zero, h => by
      simp only [initPart]
      split_ifs with h1
      · exact h.fst.oadd _ ONote.NFBelow.zero
      · exact ONote.NF.zero
  | .oadd e n (.oadd f m t), h => by
      simp only [initPart]
      exact h.fst.oadd n (initPart_nfBelow h.snd')

theorem initPart_add_lastExponent : ∀ {a : ONote}, a.NF → a ≠ 0 →
    (initPart a).repr + ω ^ (R1Calculator.lastExponent a).repr = a.repr
  | .zero, _, ha0 => (ha0 rfl).elim
  | .oadd e n .zero, _, _ => by
      simp only [initPart, R1Calculator.lastExponent, ONote.repr, add_zero]
      split_ifs with h1
      · simp only [ONote.repr, add_zero]
        calc ω ^ e.repr * ((n.1 - 1 : ℕ) : O) + ω ^ e.repr
            = ω ^ e.repr * ((n.1 - 1 : ℕ) : O) + ω ^ e.repr * 1 := by rw [mul_one]
          _ = ω ^ e.repr * (((n.1 - 1 : ℕ) : O) + 1) := by rw [← mul_add]
          _ = ω ^ e.repr * (n.1 : O) := by
              congr 1
              have : (n.1 - 1) + 1 = n.1 := by omega
              exact_mod_cast this
      · have hpos : 0 < n.1 := n.pos
        have hn1 : n.1 = 1 := by omega
        have hn1' : (n : ℕ) = 1 := hn1
        simp [hn1']
  | .oadd e n (.oadd f m t), h, _ => by
      simp only [initPart, R1Calculator.lastExponent, ONote.repr]
      rw [add_assoc, initPart_add_lastExponent h.snd (by intro hz; cases hz)]
      rfl

theorem initPart_repr_lt {a : ONote} (ha : a.NF) (ha0 : a ≠ 0) :
    (initPart a).repr < a.repr := by
  rw [← initPart_add_lastExponent ha ha0]
  exact lt_add_of_pos_right _ (Ordinal.opow_pos _ Ordinal.omega0_pos)

/-- `PosReflect` instance for `PureR1.R1`. -/
theorem posReflect_pureR1 : PosReflect R1Calculator.PureR1.R1 where
  down h hab hbc := R1Calculator.PureR1.R1_between h hab hbc
  reflect h F hlow := by
    have href := (R1Calculator.PureR1.R1_iff_finiteReflection _ _).mp h
    obtain ⟨f, hbd, hfix, hpres⟩ := href.2 F hlow
    exact ⟨f, fun p hp q hq hpq => (hpres.2.1 p hp q hq).mpr hpq, hfix, hbd,
      fun u hu v hv huv => (hpres.2.2 u hu v hv).mpr huv⟩

/-- **Relative positive `R₁`-isominimality below `c`:**
if `b < α < c < ε₀` and every `s ∈ (b, α]` has `endpoint s < c`, then there is a finite
`U ⊂ c` containing `{b, α}` such that every strictly increasing `PureR1.R1`-preserving map
`h : U → O` with `b ≤ h b` satisfies `α ≤ h α`. -/
theorem exists_relative_isominimal {b α c : O}
    (hbα : b < α) (hαc : α < c) (hc : c < eps0)
    (hend : ∀ s, b < s → s ≤ α → ∀ r : NONote, r.repr = s →
      (R1Calculator.endpointNF r).repr < c) :
    ∃ U : Finset O, (∀ x ∈ U, x < c) ∧ b ∈ U ∧ α ∈ U ∧
      ∀ h : O → O,
        (∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y) →
        (∀ x ∈ U, ∀ y ∈ U, R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y)) →
        b ≤ h b → α ≤ h α := by
  induction α using WellFoundedLT.induction generalizing b with
  | ind α ih =>
    obtain ⟨a, ha_eq⟩ := exists_nonote_of_lt_eps0 (hαc.trans hc)
    have ha0 : a.val ≠ 0 := by
      intro hz
      have : α = 0 := by rw [← ha_eq]; simp [NONote.repr, hz]
      exact not_lt_zero (this ▸ hbα)
    let σ : O := (initPart a.val).repr
    let e : ONote := R1Calculator.lastExponent a.val
    have he_nf : e.NF := R1Calculator.lastExponent_nf a.2
    have hσα : σ + ω ^ e.repr = α := by
      rw [← ha_eq]; exact initPart_add_lastExponent a.2 ha0
    have hσ_lt : σ < α := by
      rw [← ha_eq]; exact initPart_repr_lt a.2 ha0
    have hep_lt : (R1Calculator.endpointNF a).repr < c := hend α hbα le_rfl a ha_eq
    have hep_eq : (R1Calculator.endpointNF a).repr = α + (R1Calculator.principalSum e).repr := by
      change (R1Calculator.endpoint a.val).repr = _
      haveI : ONote.NF a.val := a.2
      haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf he_nf
      rw [R1Calculator.endpoint, ONote.repr_add]
      change a.repr + _ = _
      rw [ha_eq]
    -- Helper: build a finite witness `U_T ⊆ [α, endpoint a]` giving `base < h α → base + ω^e ≤ h α`.
    have htree_step : ∀ (base : O), base < α → base + ω ^ e.repr = α →
        ∃ UT : Finset O, (∀ x ∈ UT, x < c) ∧ α ∈ UT ∧
          ∀ h : O → O,
            (∀ x ∈ UT, ∀ y ∈ UT, x < y → h x < h y) →
            (∀ x ∈ UT, ∀ y ∈ UT, R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y)) →
            base < h α → α ≤ h α := by
      intro base hbase_lt hbase_eq
      by_cases he0 : e = 0
      · refine ⟨{α}, fun x hx => by simp at hx; rwa [hx], Finset.mem_singleton_self _,
          fun h _ _ hlt => ?_⟩
        have h1 : base + 1 = α := by rw [← hbase_eq, he0]; simp
        have h2 := Order.add_one_le_of_lt hlt
        rwa [h1] at h2
      · obtain ⟨Se, hSe, hFe⟩ := exactForest_pureR1_greedy he_nf a
        rw [ha_eq, ← hep_eq] at hSe hFe
        have hR1 : R1Calculator.PureR1.R1 α (R1Calculator.endpointNF a).repr := by
          rw [← ha_eq]; exact (R1Calculator.PureR1.endpoint_isGreatest a).1
        have hα_lt_ep : α < (R1Calculator.endpointNF a).repr := by
          rw [hep_eq]
          exact lt_add_of_pos_right _ (R1Calculator.principalSum_repr_pos he_nf he0)
        let UT : Finset O := insert α (insert (R1Calculator.endpointNF a).repr Se)
        refine ⟨UT, ?_, Finset.mem_insert_self _ _, fun h hmono hkeep hbase_hα => ?_⟩
        · intro x hx
          simp only [UT, Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · exact hαc
          · exact hep_lt
          · exact (hSe x hx).2.trans_lt hep_lt
        · have mα : α ∈ UT := Finset.mem_insert_self _ _
          have mep : (R1Calculator.endpointNF a).repr ∈ UT :=
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have hSeUT : Se ⊆ UT := fun x hx =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
          have hFimg : ExactForestIn R1Calculator.PureR1.R1 (Se.image h)
              (forestOfONote e) (h α) (h (R1Calculator.endpointNF a).repr) :=
            exactForestIn_map hmono hkeep hSeUT mα mep hFe
          have hRh : R1Calculator.PureR1.R1 (h α) (h (R1Calculator.endpointNF a).repr) :=
            hkeep α mα _ mep hR1
          have hlt_h : h α < h (R1Calculator.endpointNF a).repr :=
            hmono α mα _ mep hα_lt_ep
          cases hfe : forestOfONote e with
          | nil => exact (forestOfONote_ne_nil he0 hfe).elim
          | cons t ts =>
            rw [hfe] at hFimg
            have hle := exactTree_root_le posReflect_pureR1 hbase_hα hlt_h hRh hFimg
            rw [PosTree.val_node, ← hfe, valF_forestOfONote, hbase_eq] at hle
            exact hle
    by_cases hσb : σ ≤ b
    · -- Subcase 1: `σ ≤ b < α = σ + ω^e`, so `b + ω^e = α`.
      have hb_eq : b + ω ^ e.repr = α := by
        have hsub_lt : b - σ < ω ^ e.repr := by
          have := Ordinal.add_sub_cancel_of_le hσb
          rw [← hσα] at hbα
          rw [← this] at hbα
          exact (add_lt_add_iff_left σ).mp hbα
        calc b + ω ^ e.repr = (σ + (b - σ)) + ω ^ e.repr := by
              rw [Ordinal.add_sub_cancel_of_le hσb]
          _ = σ + ((b - σ) + ω ^ e.repr) := by rw [add_assoc]
          _ = σ + ω ^ e.repr := by rw [Ordinal.add_of_omega0_opow_le hsub_lt le_rfl]
          _ = α := hσα
      obtain ⟨UT, hUTc, hαUT, hUT⟩ := htree_step b hbα hb_eq
      let U : Finset O := insert b UT
      refine ⟨U, ?_, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hαUT,
        fun h hmono hkeep hbh => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hbα.trans hαc
        · exact hUTc x hx
      · have hsub : UT ⊆ U := Finset.subset_insert _ _
        have hbhα : b < h α := hbh.trans_lt
          (hmono b (Finset.mem_insert_self _ _) α (Finset.mem_insert_of_mem hαUT) hbα)
        exact hUT h (fun x hx y hy => hmono x (hsub hx) y (hsub hy))
          (fun x hx y hy => hkeep x (hsub hx) y (hsub hy)) hbhα
    · -- Subcase 2: `b < σ < α < c`.
      have hbσ : b < σ := lt_of_not_ge hσb
      obtain ⟨Uσ, hUσc, hbUσ, hσUσ, hUσ⟩ := ih σ hσ_lt hbσ (hσ_lt.trans hαc)
        (fun s hbs hsσ r hr => hend s hbs (hsσ.trans hσ_lt.le) r hr)
      obtain ⟨UT, hUTc, hαUT, hUT⟩ := htree_step σ hσ_lt hσα
      let U : Finset O := Uσ ∪ UT
      refine ⟨U, ?_, Finset.mem_union_left _ hbUσ, Finset.mem_union_right _ hαUT,
        fun h hmono hkeep hbh => ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hUσc x hx
        · exact hUTc x hx
      · have hσh : σ ≤ h σ := hUσ h
          (fun x hx y hy => hmono x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
          (fun x hx y hy => hkeep x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy))
          hbh
        have hσhα : σ < h α := hσh.trans_lt
          (hmono σ (Finset.mem_union_left _ hσUσ) α (Finset.mem_union_right _ hαUT) hσ_lt)
        exact hUT h
          (fun x hx y hy => hmono x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
          (fun x hx y hy => hkeep x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy))
          hσhα

/-- **Unanchored positive `R₁`-isominimality below `c`:**
if `α < c < ε₀` and every `s ≤ α` has `endpoint s < c`, then there is a finite `U ⊂ c`
with `α ∈ U` such that every strictly increasing `PureR1.R1`-preserving `h : U → O`
satisfies `α ≤ h α`. -/
theorem exists_isominimal_below {α c : O} (hαc : α < c) (hc : c < eps0)
    (hend : ∀ s ≤ α, ∀ r : NONote, r.repr = s →
      (R1Calculator.endpointNF r).repr < c) :
    ∃ U : Finset O, (∀ x ∈ U, x < c) ∧ α ∈ U ∧
      ∀ h : O → O,
        (∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y) →
        (∀ x ∈ U, ∀ y ∈ U, R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y)) →
        α ≤ h α := by
  by_cases hα0 : α = 0
  · subst hα0
    exact ⟨{0}, fun x hx => by simp at hx; rwa [hx], Finset.mem_singleton_self _,
      fun _ _ _ => zero_le⟩
  · have hpos : (0 : O) < α := pos_iff_ne_zero.mpr hα0
    obtain ⟨U, hUc, _, hαU, hU⟩ :=
      exists_relative_isominimal hpos hαc hc (fun s _ hs r hr => hend s hs r hr)
    exact ⟨U, hUc, hαU, fun h hmono hkeep => hU h hmono hkeep (zero_le)⟩

/-- Shift invariance of `PureR1.R1` on positive offsets below `ε₀`:
for any `r, u : NONote` with `u ≠ 0` and any `v : O`, `R1 (r + u) (r + v) ↔ R1 u v`. -/
theorem pureR1_add_left_iff (r u : NONote) (hu0 : u.val ≠ 0) (v : O) :
    R1Calculator.PureR1.R1 (r.repr + u.repr) (r.repr + v) ↔
      R1Calculator.PureR1.R1 u.repr v := by
  let ru : NONote := ⟨r.val + u.val, ONote.add_nf r.val u.val⟩
  have hru_repr : ru.repr = r.repr + u.repr := by
    simp [ru, NONote.repr, ONote.repr_add]
  have hep : (R1Calculator.endpointNF ru).repr = r.repr + (R1Calculator.endpointNF u).repr := by
    change (R1Calculator.endpoint (r.val + u.val)).repr = _
    exact R1Calculator.endpoint_add_right_repr r.2 u.2 hu0
  rw [← hru_repr, R1Calculator.PureR1.endpoint_semantic ru, R1Calculator.PureR1.endpoint_semantic u,
    hru_repr, hep, add_le_add_iff_left, add_le_add_iff_left]

/-- **Positive `R₁`-rigidity for pinned non-top moves:**
for every `α < β < ε₀`, there exists a finite `F ⊂ β + 1` with `β ∈ F` such that no
strictly increasing `PureR1.R1`-preserving map `h : F → O` can send `h β = α`. -/
theorem not_eq_of_R1_preserving {α β : O} (hαβ : α < β) (hβ : β < eps0) :
    ∃ F : Finset O, (∀ x ∈ F, x ≤ β) ∧ β ∈ F ∧
      ∀ h : O → O,
        (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) →
        (∀ x ∈ F, ∀ y ∈ F, R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y)) →
        h β ≠ α := by
  induction α using WellFoundedLT.induction generalizing β with
  | ind α ih =>
    by_cases hreach : ∃ r ≤ α, R1Calculator.PureR1.R1 r β
    · -- Case I: some `r ≤ α` satisfies `R1 r β`. Take the least such `r`.
      let r : O := WellFounded.min Ordinal.lt_wf {r : O | r ≤ α ∧ R1Calculator.PureR1.R1 r β} hreach
      have hr_mem : r ≤ α ∧ R1Calculator.PureR1.R1 r β :=
        WellFounded.min_mem Ordinal.lt_wf _ hreach
      have hr_min : ∀ u < r, ¬ (u ≤ α ∧ R1Calculator.PureR1.R1 u β) :=
        fun u hu hmem => WellFounded.not_lt_min Ordinal.lt_wf _ hmem hu
      have hr_min_alpha : ∀ u < r, ¬ R1Calculator.PureR1.R1 u α := by
        intro u hur huα
        have hu_le_r : u ≤ r := hur.le
        have hu_le_α : u ≤ α := hu_le_r.trans hr_mem.1
        have hu_r : R1Calculator.PureR1.R1 u r :=
          R1Calculator.PureR1.R1_between huα hu_le_r hr_mem.1
        exact hr_min u hur ⟨hu_le_α, R1Calculator.PureR1.R1_trans hu_r hr_mem.2⟩
      rcases hr_mem.1.eq_or_lt with hreq | hrα
      · -- Subcase Ia: `r = α`, so `α` is `Min1` and `R1 α β`.
        refine ⟨{α, β}, ?_, by simp, fun h hmono hkeep hEq => ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hαβ.le
          · exact le_rfl
        · have hlt : h α < α := hEq ▸ hmono α (by simp) β (by simp) hαβ
          have hR : R1Calculator.PureR1.R1 (h α) α :=
            hEq ▸ hkeep α (by simp) β (by simp) (hreq ▸ hr_mem.2)
          exact hr_min_alpha (h α) (hreq.symm ▸ hlt) hR
      · -- Subcase Ib: `r < α < β` and `R1 r β`. Shift down by `r`!
        obtain ⟨rn, hrn_eq⟩ := exists_nonote_of_lt_eps0 (hrα.trans (hαβ.trans hβ))
        have hr_ne0 : r ≠ 0 := by
          intro hz
          have h0 : R1Calculator.PureR1.R1 0 β := hz ▸ hr_mem.2
          have h0_eq : β = 0 := by
            have := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ β).mp
              (by simpa [NONote.repr] using h0)
            have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
              simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
            rw [hep0] at this
            exact le_antisymm this.2 (zero_le)
          exact not_lt_zero (h0_eq ▸ hαβ)
        have hrn_ne0 : rn.val ≠ 0 := by
          intro hz; apply hr_ne0; rw [← hrn_eq]; simp [NONote.repr, hz]
        let e : ONote := R1Calculator.lastExponent rn.val
        have he_nf : e.NF := R1Calculator.lastExponent_nf rn.2
        have hβ_le_ep : β ≤ (R1Calculator.endpointNF rn).repr :=
          ((R1Calculator.PureR1.endpoint_semantic rn β).mp (hrn_eq.symm ▸ hr_mem.2)).2
        have hep_eq : (R1Calculator.endpointNF rn).repr = r + (R1Calculator.principalSum e).repr := by
          change (R1Calculator.endpoint rn.val).repr = _
          haveI : ONote.NF rn.val := rn.2
          haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf he_nf
          rw [R1Calculator.endpoint, ONote.repr_add]
          change rn.repr + _ = _
          rw [hrn_eq]
        have hβ_lt_add : β < r + ω ^ e.repr := by
          refine hβ_le_ep.trans_lt ?_
          rw [hep_eq]
          exact (Ordinal.isNormal_add_right r).strictMono
            (R1Calculator.principalSum_repr_lt_omega_opow he_nf)
        have he_le_r : ω ^ e.repr ≤ r := by
          rw [← hrn_eq]
          change ω ^ e.repr ≤ rn.val.repr
          rw [← initPart_add_lastExponent rn.2 hrn_ne0]
          exact le_add_self
        let α' : O := α - r
        let β' : O := β - r
        have hα'_add : r + α' = α := Ordinal.add_sub_cancel_of_le hrα.le
        have hβ'_add : r + β' = β := Ordinal.add_sub_cancel_of_le (hrα.le.trans hαβ.le)
        have hα'β' : α' < β' := by
          rw [← add_lt_add_iff_left r, hα'_add, hβ'_add]
          exact hαβ
        have hα'_lt_α : α' < α := by
          have h1 : α' < ω ^ e.repr := by
            rw [← add_lt_add_iff_left r, hα'_add]
            exact hαβ.trans hβ_lt_add
          exact h1.trans_le (he_le_r.trans hrα.le)
        have hβ'_lt_eps0 : β' < eps0 := (Ordinal.sub_le_self β r).trans_lt hβ
        obtain ⟨F', hF'le, hβ'F', hF'⟩ := ih α' hα'_lt_α hα'β' hβ'_lt_eps0
        let F : Finset O := insert r (F'.image (r + ·))
        refine ⟨F, ?_, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨β', hβ'F', hβ'_add⟩),
          fun h hmono hkeep hEq => ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hrα.le.trans hαβ.le
          · rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
            calc r + u ≤ r + β' := add_le_add_right (hF'le u hu) r
              _ = β := hβ'_add
        · have mr : r ∈ F := Finset.mem_insert_self _ _
          have mβ : β ∈ F := Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨β', hβ'F', hβ'_add⟩)
          have hr_le_hr : r ≤ h r := by
            by_contra! hlt
            exact hr_min_alpha (h r) hlt (hEq ▸ hkeep r mr β mβ hr_mem.2)
          let h' : O → O := fun u => h (r + u) - r
          have hh'_add : ∀ u ∈ F', r + h' u = h (r + u) := by
            intro u hu
            have hle : r ≤ h (r + u) := by
              by_cases hu0 : u = 0
              · simpa [hu0] using hr_le_hr
              · have hru_gt : r < r + u :=
                  lt_add_of_pos_right r (pos_iff_ne_zero.mpr hu0)
                have mru : r + u ∈ F :=
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hu)
                exact hr_le_hr.trans (hmono r mr (r + u) mru hru_gt).le
            exact Ordinal.add_sub_cancel_of_le hle
          have hh'_mono : ∀ u ∈ F', ∀ v ∈ F', u < v → h' u < h' v := by
            intro u hu v hv huv
            have mu : r + u ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hu)
            have mv : r + v ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hv)
            rw [← add_lt_add_iff_left r, hh'_add u hu, hh'_add v hv]
            exact hmono (r + u) mu (r + v) mv ((Ordinal.isNormal_add_right r).strictMono huv)
          have hh'_keep : ∀ u ∈ F', ∀ v ∈ F',
              R1Calculator.PureR1.R1 u v → R1Calculator.PureR1.R1 (h' u) (h' v) := by
            intro u hu v hv huv
            by_cases hu0 : u = 0
            · subst hu0
              have hv0 : v = 0 := by
                have := (R1Calculator.PureR1.endpoint_semantic ⟨0, ONote.NF.zero⟩ v).mp
                  (by simpa [NONote.repr] using huv)
                have hep0 : (R1Calculator.endpointNF ⟨0, ONote.NF.zero⟩).repr = 0 := by
                  simp [R1Calculator.endpointNF, R1Calculator.endpoint, NONote.repr]
                rw [hep0] at this
                exact le_antisymm this.2 (zero_le)
              subst hv0
              exact R1Calculator.PureR1.R1_refl _
            · obtain ⟨un, hun_eq⟩ := exists_nonote_of_lt_eps0
                ((hF'le u hu).trans_lt hβ'_lt_eps0)
              have hun_ne0 : un.val ≠ 0 := by
                intro hz; apply hu0; rw [← hun_eq]; simp [NONote.repr, hz]
              have hRru : R1Calculator.PureR1.R1 (r + u) (r + v) := by
                rw [← hrn_eq, ← hun_eq]
                exact (pureR1_add_left_iff rn un hun_ne0 v).mpr (hun_eq.symm ▸ huv)
              have mu : r + u ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hu)
              have mv : r + v ∈ F := Finset.mem_insert_of_mem (Finset.mem_image_of_mem (r + ·) hv)
              have hRh : R1Calculator.PureR1.R1 (h (r + u)) (h (r + v)) :=
                hkeep (r + u) mu (r + v) mv hRru
              have hh'u_pos : (0 : O) < h' u := by
                have hru_gt : r < r + u :=
                  lt_add_of_pos_right r (pos_iff_ne_zero.mpr hu0)
                have hlt : r < h (r + u) := hr_le_hr.trans_lt (hmono r mr (r + u) mu hru_gt)
                rw [← hh'_add u hu] at hlt
                by_contra! hle0
                have h0 : h' u = 0 := le_antisymm hle0 (zero_le)
                rw [h0, add_zero] at hlt
                exact lt_irrefl _ hlt
              have hh'u_lt_eps0 : h' u < eps0 := by
                have h1 : h (r + u) ≤ h β := by
                  rcases (hF'le u hu).lt_or_eq with hlt | heq
                  · exact (hmono (r + u) mu β mβ
                      (by rw [← hβ'_add]; exact (Ordinal.isNormal_add_right r).strictMono hlt)).le
                  · rw [heq, hβ'_add]
                have h2 : r + h' u ≤ α := by rw [hh'_add u hu, ← hEq]; exact h1
                exact le_add_self.trans_lt (h2.trans_lt (hαβ.trans hβ))
              obtain ⟨h'un, hh'un_eq⟩ := exists_nonote_of_lt_eps0 hh'u_lt_eps0
              have hh'un_ne0 : h'un.val ≠ 0 := by
                intro hz; apply hh'u_pos.ne'; rw [← hh'un_eq]; simp [NONote.repr, hz]
              rw [← hh'_add u hu, ← hh'_add v hv, ← hrn_eq, ← hh'un_eq] at hRh
              exact hh'un_eq ▸ (pureR1_add_left_iff rn h'un hh'un_ne0 (h' v)).mp hRh
          have hh'β' : h' β' = α' := by
            have h1 : r + h' β' = r + α' := by
              rw [hh'_add β' hβ'F', hβ'_add, hEq, hα'_add]
            exact (Ordinal.isNormal_add_right r).strictMono.injective h1
          exact hF' h' hh'_mono hh'_keep hh'β'
    · -- Case II: no `r ≤ α` satisfies `R1 r β`, so every `r ≤ α` has `endpoint r < β`.
      push Not at hreach
      have hend : ∀ s ≤ α, ∀ rn : NONote, rn.repr = s →
          (R1Calculator.endpointNF rn).repr < β := by
        intro s hs rn hrn
        by_contra! hge
        exact hreach s hs ((R1Calculator.PureR1.endpoint_semantic rn β).mpr
          ⟨hrn.symm ▸ (hs.trans hαβ.le), hge⟩ |> fun h => hrn ▸ h)
      obtain ⟨U, hUβ, hαU, hU⟩ := exists_isominimal_below hαβ hβ hend
      let F : Finset O := insert β U
      refine ⟨F, ?_, Finset.mem_insert_self _ _, fun h hmono hkeep hEq => ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · exact (hUβ x hx).le
      · have hsub : U ⊆ F := Finset.subset_insert _ _
        have hα_le : α ≤ h α := hU h (fun x hx y hy => hmono x (hsub hx) y (hsub hy))
          (fun x hx y hy => hkeep x (hsub hx) y (hsub hy))
        have hlt : h α < h β :=
          hmono α (Finset.mem_insert_of_mem hαU) β (Finset.mem_insert_self _ _) hαβ
        exact not_lt_of_ge hα_le (hEq ▸ hlt)

end GreedyPureR1

/-! ### 3. Exact below-`ε₀` characterization of `JointPins.E` for all widths -/

section BelowEps0Collapse

/-- **General bridge lemma (all ordinals):** if `Shape (k + 1) x y`, all non-top entries are
fixed (`∀ i ≤ k, x i = y i`), and some `r ∈ (y k, x (k + 1)]` satisfies `Reach r (y (k + 1))`,
then `E (k + 1) x y` holds. -/
theorem E_of_reach_between {k : ℕ} {x y : ℕ → O} (hsh : Shape (k + 1) x y)
    (heq : ∀ i ≤ k, x i = y i) {r : O} (hyr : y k < r) (hrx : r ≤ x (k + 1))
    (hreach : Reach r (y (k + 1))) :
    E (k + 1) x y := by
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  obtain ⟨h, hr⟩ := hreach.respond F hlow
  refine ⟨h, hr.mono, ?_, ?_, ?_, hr.keep⟩
  · intro p hp hpx0
    have hx0_lt_r : x 0 < r := by
      rw [heq 0 (Nat.zero_le k)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hyr
      · exact (hsh.right 0 k hk (by omega)).trans hyr
    exact hr.fix p hp (hpx0.trans hx0_lt_r)
  · intro i hi hyiF
    have hlt_top : i ≤ k := by
      by_contra hge
      have hEq : i = k + 1 := by omega
      exact lt_irrefl _ (hEq ▸ hlow (y i) hyiF)
    have hyi_lt_r : y i < r := by
      rcases lt_or_eq_of_le hlt_top with hlt | rfl
      · exact (hsh.right i k hlt (by omega)).trans hyr
      · exact hyr
    rw [hr.fix (y i) hyiF hyi_lt_r, heq i hlt_top]
  · intro p hp
    exact (hr.bound p hp).trans_le hrx

/-- Exact specification of `JointPins.E n x y` below `ε₀`. -/
def BelowEps0Spec : ℕ → (ℕ → O) → (ℕ → O) → Prop
  | 0, x, y => R1Calculator.PureR1.R1 (x 0) (y 0)
  | k + 1, x, y =>
      Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧
        ∃ r : O, y k < r ∧ r ≤ x (k + 1) ∧ R1Calculator.PureR1.R1 r (y (k + 1))

/-- **Main Exact Below-`ε₀` Collapse Theorem (unconditional in ZFC):**
for every `c < ε₀`, every width `n : ℕ`, and all `x, y : ℕ → O` with `y n = c`,
`E n x y ↔ BelowEps0Spec n x y`. -/
theorem E_below_eps0_iff :
    ∀ c : O, c < eps0 → ∀ (n : ℕ) (x y : ℕ → O), y n = c →
      (E n x y ↔ BelowEps0Spec n x y) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc
    -- Helper: `Reach ↔ PureR1.R1` for all `d < c`.
    have ih_reach : ∀ {a d : O}, d < c → (Reach a d ↔ R1Calculator.PureR1.R1 a d) := by
      intro a d hdc
      exact ih d hdc (hdc.trans hc) 0 (fun _ => a) (fun _ => d) rfl
    -- Step A: `PureR1.R1 a c → Reach a c`.
    have hR1_to_reach : ∀ {a : O}, R1Calculator.PureR1.R1 a c → Reach a c := by
      classical
      intro a hR1
      have hac : a ≤ c := R1Calculator.PureR1.R1_le hR1
      refine unfold_E.mpr ⟨⟨fun i j ij j0 => by omega, fun i j ij j0 => by omega,
        fun i hi => hac⟩, fun F hlow => ?_⟩
      -- Enlarge `F` to `F'` by adding one `PureR1`-witness `r` for every `(m+1)`-tuple in `F`
      -- satisfying `BelowEps0Spec`. Since `F` is finite, there are only finitely many such pairs
      -- `(y k, y (k + 1))` in `F × F` with `y k < x (k + 1) ≤ y (k + 1)`.
      let witnessSet : Finset O :=
        ((F ×ˢ F) ×ˢ F).biUnion fun ⟨⟨yk, xtop⟩, ytop⟩ =>
          if h : ∃ r : O, yk < r ∧ r ≤ xtop ∧ R1Calculator.PureR1.R1 r ytop then
            {Classical.choose h}
          else ∅
      let F' : Finset O := F ∪ witnessSet
      have hFF' : F ⊆ F' := Finset.subset_union_left
      have hlow' : ∀ p ∈ F', p < c := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hlow p hp
        · rcases Finset.mem_biUnion.mp hp with ⟨⟨⟨yk, xtop⟩, ytop⟩, hmem, hp'⟩
          dsimp only at hp'
          split_ifs at hp' with h
          · simp only [Finset.mem_singleton] at hp'
            subst hp'
            have hspec := Classical.choose_spec h
            have hxtopF : xtop ∈ F := (Finset.mem_product.mp (Finset.mem_product.mp hmem).1).2
            exact hspec.2.1.trans_lt (hlow xtop hxtopF)
          · exact absurd hp' (Finset.notMem_empty _)
      have href := (R1Calculator.PureR1.R1_iff_finiteReflection a c).mp hR1
      obtain ⟨h, hbd, hfix, hpres⟩ := href.2 F' hlow'
      refine ⟨h, fun p hp q hq hpq => (hpres.2.1 p (hFF' hp) q (hFF' hq)).mpr hpq,
        fun p hp hpa => hfix p (hFF' hp) hpa,
        fun i hi hyiF => by
          have : i = 0 := by omega
          subst this
          exact absurd (hlow _ hyiF) (lt_irrefl _),
        fun p hp => hbd p (hFF' hp), ?_⟩
      intro m u v hEuv hinF
      have hvm_lt_c : v m < c := hlow (v m) (hinF m le_rfl).2
      have hspec := (ih (v m) hvm_lt_c (hvm_lt_c.trans hc) m u v rfl).mp hEuv
      have hhvm_lt_c : h (v m) < c := (hbd (v m) (hFF' (hinF m le_rfl).2)).trans_le hac
      refine (ih (h (v m)) hhvm_lt_c (hhvm_lt_c.trans hc) m (h ∘ u) (h ∘ v) rfl).mpr ?_
      cases m with
      | zero =>
        exact (hpres.2.2 (u 0) (hFF' (hinF 0 le_rfl).1) (v 0) (hFF' (hinF 0 le_rfl).2)).mpr hspec
      | succ k =>
        rcases hspec with ⟨hsh, heq, hex⟩
        have hmem_triple : ((v k, u (k + 1)), v (k + 1)) ∈ (F ×ˢ F) ×ˢ F :=
          Finset.mem_product.mpr
            ⟨Finset.mem_product.mpr ⟨(hinF k (by omega)).2, (hinF (k + 1) le_rfl).1⟩,
              (hinF (k + 1) le_rfl).2⟩
        let r : O := Classical.choose hex
        have hr_spec : v k < r ∧ r ≤ u (k + 1) ∧ R1Calculator.PureR1.R1 r (v (k + 1)) :=
          Classical.choose_spec hex
        have hrF' : r ∈ F' := by
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨((v k, u (k + 1)), v (k + 1)),
            hmem_triple, ?_⟩)
          simp [hex, r]
        refine ⟨⟨fun i j ij jk => (hpres.2.1 _ (hFF' (hinF i (by omega)).1) _
            (hFF' (hinF j jk).1)).mpr (hsh.left i j ij jk),
          fun i j ij jk => (hpres.2.1 _ (hFF' (hinF i (by omega)).2) _
            (hFF' (hinF j jk).2)).mpr (hsh.right i j ij jk),
          fun i hi => by
            rcases (hsh.le i hi).lt_or_eq with hlt | heqi
            · exact ((hpres.2.1 _ (hFF' (hinF i hi).1) _ (hFF' (hinF i hi).2)).mpr hlt).le
            · simp [Function.comp_apply, heqi]⟩,
          fun i hi => by simp [Function.comp_apply, heq i hi],
          ⟨h r, (hpres.2.1 _ (hFF' (hinF k (by omega)).2) _ hrF').mpr hr_spec.1,
            by
              rcases hr_spec.2.1.lt_or_eq with hlt | heqr
              · exact ((hpres.2.1 _ hrF' _ (hFF' (hinF (k + 1) le_rfl).1)).mpr hlt).le
              · rw [heqr]; exact le_rfl,
            (hpres.2.2 _ hrF' _ (hFF' (hinF (k + 1) le_rfl).2)).mpr hr_spec.2.2⟩⟩
    -- Step B: `Reach a c → PureR1.R1 a c`.
    have hreach_to_R1 : ∀ {a : O}, Reach a c → R1Calculator.PureR1.R1 a c := by
      intro a hreach
      have hac : a ≤ c := hreach.shape.le 0 le_rfl
      rcases hac.eq_or_lt with rfl | hac_lt
      · exact R1Calculator.PureR1.R1_refl _
      · obtain ⟨an, han_eq⟩ := exists_nonote_of_lt_eps0 (hac_lt.trans hc)
        refine (R1Calculator.PureR1.endpoint_semantic an c).mpr ⟨han_eq.symm ▸ hac, ?_⟩ |>
          fun h => han_eq ▸ h
        by_contra! hep_lt
        have han0 : an.val ≠ 0 := by
          intro hz
          have ha0 : a = 0 := by rw [← han_eq]; simp [NONote.repr, hz]
          subst ha0
          -- `Reach 0 c` with `0 < c` contradicts `reach_add_one_add_omega_le` (via `0 + ω ≤ 0`).
          have h01 : Reach (0 : O) 1 :=
            posReflect_reach.down hreach (zero_le) (Order.one_le_iff_pos.mpr hac_lt)
          have hlim : ∀ x < (0 : O), x + ω ≤ 0 := by
            intro x hx; exact absurd hx (not_lt_zero)
          -- Directly reflect `F = {0}` below `1` into `< 0`:
          obtain ⟨f, rf⟩ := h01.respond {0} (fun p hp => by simp at hp; rw [hp]; exact zero_lt_one)
          exact not_lt_zero (rf.bound 0 (Finset.mem_singleton_self 0))
        let σ : O := (initPart an.val).repr
        let e : ONote := R1Calculator.lastExponent an.val
        have he_nf : e.NF := R1Calculator.lastExponent_nf an.2
        have hσα : σ + ω ^ e.repr = a := by
          rw [← han_eq]; exact initPart_add_lastExponent an.2 han0
        have hσ_lt : σ < a := by
          rw [← han_eq]; exact initPart_repr_lt an.2 han0
        by_cases he0 : e = 0
        · -- `a = σ + 1` is a successor, impossible since `Reach a c` with `a < c` gives `a + 1 ≤ c`.
          have h1 : σ + 1 = a := by rw [← hσα, he0]; simp
          have ha1 : Reach a (a + 1) :=
            posReflect_reach.down hreach le_self_add (Order.add_one_le_of_lt hac_lt)
          obtain ⟨f, rf⟩ := ha1.respond {σ, a} (fun p hp => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with hp | hp
            · rw [hp]; exact hσ_lt.trans (lt_add_one a)
            · rw [hp]; exact lt_add_one a)
          have hfixσ : f σ = σ := rf.fix σ (by simp) hσ_lt
          have hlt1 : σ < f a := by rw [← hfixσ]; exact rf.mono σ (by simp) a (by simp) hσ_lt
          have hlt2 : f a < a := rf.bound a (by simp)
          exact not_le_of_gt hlt2 (h1.symm.le.trans (Order.add_one_le_of_lt hlt1))
        · -- `e ≠ 0`: build `ExactForest PureR1.R1 (forestOfONote e) a (endpoint an)` strictly `< c`.
          have hep_eq : (R1Calculator.endpointNF an).repr = a + (R1Calculator.principalSum e).repr := by
            change (R1Calculator.endpoint an.val).repr = _
            haveI : ONote.NF an.val := an.2
            haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf he_nf
            rw [R1Calculator.endpoint, ONote.repr_add]
            change an.repr + _ = _
            rw [han_eq]
          obtain ⟨Se, hSe, hFe⟩ := exactForest_pureR1_greedy he_nf an
          rw [han_eq, ← hep_eq] at hSe hFe
          have ha_lt_ep : a < (R1Calculator.endpointNF an).repr := by
            rw [hep_eq]
            exact lt_add_of_pos_right _ (R1Calculator.principalSum_repr_pos he_nf he0)
          -- Convert `PureR1.R1` inside `hFe` to `Reach` using `ih_reach` (all points ≤ `endpoint an < c`).
          have hSe_lt_c : ∀ p ∈ Se, p < c := fun p hp => (hSe p hp).2.trans_lt hep_lt
          have hFe_reach : ExactForestIn Reach Se (forestOfONote e) a (R1Calculator.endpointNF an).repr := by
            -- Map along `id` using `ih_reach` on `F0 = insert a (insert (endpoint an) Se) ⊂ c`.
            let F0 : Finset O := insert a (insert (R1Calculator.endpointNF an).repr Se)
            have hconv : ∀ {fs : List PosTree} {u v : O},
                u ∈ F0 → v ∈ F0 → ExactForestIn R1Calculator.PureR1.R1 Se fs u v →
                ExactForestIn Reach Se fs u v := by
              have hboth :
                  (∀ (T : PosTree) (u v : O), u ∈ F0 → v ∈ F0 →
                    ExactTreeIn R1Calculator.PureR1.R1 Se T u v → ExactTreeIn Reach Se T u v) ∧
                  (∀ (fs : List PosTree) (u v : O), u ∈ F0 → v ∈ F0 →
                    ExactForestIn R1Calculator.PureR1.R1 Se fs u v → ExactForestIn Reach Se fs u v) := by
                suffices ∀ N : ℕ,
                    (∀ (T : PosTree), sizeOf T ≤ N → ∀ (u v : O), u ∈ F0 → v ∈ F0 →
                      ExactTreeIn R1Calculator.PureR1.R1 Se T u v → ExactTreeIn Reach Se T u v) ∧
                    (∀ (fs : List PosTree), sizeOf fs ≤ N → ∀ (u v : O), u ∈ F0 → v ∈ F0 →
                      ExactForestIn R1Calculator.PureR1.R1 Se fs u v → ExactForestIn Reach Se fs u v) from
                  ⟨fun T => (this (sizeOf T)).1 T le_rfl, fun fs => (this (sizeOf fs)).2 fs le_rfl⟩
                intro N
                induction N using Nat.strongRecOn with
                | ind N ihN =>
                  constructor
                  · intro T hTN u v hu hv hT
                    cases T with
                    | node cs =>
                      cases cs with
                      | nil => exact hT
                      | cons t ts =>
                        rcases hT with ⟨r, hr, d, hd, hur, hrd, hdv, hRrd, hFcs⟩
                        have hd_lt_c : d < c := hSe_lt_c d hd
                        have hsub : sizeOf (t :: ts) < N := by
                          simp only [PosTree.node.sizeOf_spec] at hTN; omega
                        exact ⟨r, hr, d, hd, hur, hrd, hdv, (ih_reach hd_lt_c).mpr hRrd,
                          (ihN _ hsub).2 (t :: ts) le_rfl r d
                            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))
                            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hd)) hFcs⟩
                  · intro fs hfsN u v hu hv hF
                    cases fs with
                    | nil => exact hF
                    | cons t ts =>
                      cases ts with
                      | nil =>
                        have hsub : sizeOf t < N := by
                          simp only [List.cons.sizeOf_spec] at hfsN; omega
                        exact (ihN _ hsub).1 t le_rfl u v hu hv hF
                      | cons t' ts' =>
                        rcases hF with ⟨m, hm, hum, hmv, hTt, hFts⟩
                        have hsub1 : sizeOf t < N := by
                          simp only [List.cons.sizeOf_spec] at hfsN; omega
                        have hsub2 : sizeOf (t' :: ts') < N := by
                          rw [List.cons.sizeOf_spec] at hfsN; omega
                        have hmF0 : m ∈ F0 :=
                          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)
                        exact ⟨m, hm, hum, hmv,
                          (ihN _ hsub1).1 t le_rfl u m hu hmF0 hTt,
                          (ihN _ hsub2).2 (t' :: ts') le_rfl m v hmF0 hv hFts⟩
              exact fun {fs u v} hu hv hF => hboth.2 fs u v hu hv hF
            exact hconv (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hFe
          -- Reflect `F = insert σ (insert a (insert (endpoint an) Se)) ⊂ c` into `< a` using `Reach a c`!
          let F : Finset O := insert σ (insert a (insert (R1Calculator.endpointNF an).repr Se))
          have hlowF : ∀ p ∈ F, p < c := by
            intro p hp
            simp only [F, Finset.mem_insert] at hp
            rcases hp with rfl | rfl | rfl | hp
            · exact hσ_lt.trans hac_lt
            · exact hac_lt
            · exact hep_lt
            · exact hSe_lt_c p hp
          obtain ⟨h, hr⟩ := hreach.respond F hlowF
          have mσ : σ ∈ F := Finset.mem_insert_self _ _
          have ma : a ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have mep : (R1Calculator.endpointNF an).repr ∈ F :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hSeF : Se ⊆ F := fun p hp =>
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp))
          have hfixσ : h σ = σ := hr.fix σ mσ hσ_lt
          have hσha : σ < h a := by rw [← hfixσ]; exact hr.mono σ mσ a ma hσ_lt
          have hha_ep : h a < h (R1Calculator.endpointNF an).repr := hr.mono a ma _ mep ha_lt_ep
          have hha_lt_a : h a < a := hr.bound a ma
          have hRa_ep : Reach a (R1Calculator.endpointNF an).repr :=
            posReflect_reach.down hreach ha_lt_ep.le hep_lt.le
          have hRh : Reach (h a) (h (R1Calculator.endpointNF an).repr) :=
            hr.keep 0 (fun _ => a) (fun _ => (R1Calculator.endpointNF an).repr) hRa_ep
              (fun _ _ => ⟨ma, mep⟩)
          have hFimg : ExactForestIn Reach (Se.image h) (forestOfONote e)
              (h a) (h (R1Calculator.endpointNF an).repr) :=
            exactForestIn_map hr.mono
              (fun u hu v hv huv => hr.keep 0 (fun _ => u) (fun _ => v) huv (fun _ _ => ⟨hu, hv⟩))
              hSeF ma mep hFe_reach
          cases hfe : forestOfONote e with
          | nil => exact (forestOfONote_ne_nil he0 hfe).elim
          | cons t ts =>
            rw [hfe] at hFimg
            have hle := exactTree_root_le posReflect_reach hσha hha_ep hRh hFimg
            rw [PosTree.val_node, ← hfe, valF_forestOfONote, hσα] at hle
            exact not_lt_of_ge hle hha_lt_a
    -- Now prove the main equivalence for arbitrary width `n` with `y n = c`.
    intro n x y hyc
    cases n with
    | zero =>
      have hE0 : E 0 x y ↔ Reach (x 0) (y 0) :=
        ⟨fun h => h.congr (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])
          (fun i hi => by rw [Nat.eq_zero_of_le_zero hi]),
         fun h => h.congr (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])
          (fun i hi => by rw [Nat.eq_zero_of_le_zero hi])⟩
      change E 0 x y ↔ R1Calculator.PureR1.R1 (x 0) (y 0)
      rw [hE0, hyc]
      exact ⟨hreach_to_R1, hR1_to_reach⟩
    | succ k =>
      constructor
      · intro hE
        have hsh : Shape (k + 1) x y := hE.shape
        -- Step 1: prove `∀ i ≤ k, x i = y i` using `not_eq_of_R1_preserving`.
        have heq : ∀ i ≤ k, x i = y i := by
          intro i hi
          rcases (hsh.le i (by omega)).lt_or_eq with hlt | heqi
          · exfalso
            have hyi_lt_c : y i < c := hyc ▸ hsh.right i (k + 1) (by omega) le_rfl
            obtain ⟨F, hFle, hyiF, hF⟩ := not_eq_of_R1_preserving hlt (hyi_lt_c.trans hc)
            have hlowF : ∀ p ∈ F, p < y (k + 1) := fun p hp =>
              (hFle p hp).trans_lt (hyc.symm ▸ hyi_lt_c)
            obtain ⟨h, hr⟩ := hE.respond F hlowF
            have hkeepR1 : ∀ u ∈ F, ∀ v ∈ F,
                R1Calculator.PureR1.R1 u v → R1Calculator.PureR1.R1 (h u) (h v) := by
              intro u hu v hv huv
              have hv_lt_c : v < c := (hFle v hv).trans_lt hyi_lt_c
              have hRuv : Reach u v := (ih_reach hv_lt_c).mpr huv
              have hRh : Reach (h u) (h v) :=
                hr.keep 0 (fun _ => u) (fun _ => v) hRuv (fun _ _ => ⟨hu, hv⟩)
              have hhv_lt_c : h v < c :=
                (hr.bound v hv).trans_le (hyc ▸ hsh.le (k + 1) le_rfl)
              exact (ih_reach hhv_lt_c).mp hRh
            exact hF h hr.mono hkeepR1 (hr.pin i (by omega) hyiF)
          · exact heqi
        -- Step 2: prove `∃ r, y k < r ∧ r ≤ x (k + 1) ∧ PureR1.R1 r (y (k + 1))`.
        refine ⟨hsh, heq, ?_⟩
        by_contra! hno
        have hxk_lt : x (k + 1) < y (k + 1) := by
          rcases (hsh.le (k + 1) le_rfl).lt_or_eq with hlt | heqtop
          · exact hlt
          · exfalso
            have hyk_lt : y k < x (k + 1) := by
              rw [heqtop]; exact hsh.right k (k + 1) (by omega) le_rfl
            exact hno (x (k + 1)) hyk_lt le_rfl (heqtop ▸ R1Calculator.PureR1.R1_refl _)
        have hyk_lt_xtop : y k < x (k + 1) := by
          rw [← heq k le_rfl]; exact hsh.left k (k + 1) (by omega) le_rfl
        have hend : ∀ s, y k < s → s ≤ x (k + 1) → ∀ rn : NONote, rn.repr = s →
            (R1Calculator.endpointNF rn).repr < c := by
          intro s hs1 hs2 rn hrn
          by_contra! hge
          have hR1 : R1Calculator.PureR1.R1 s (y (k + 1)) := by
            rw [← hrn, hyc]
            exact (R1Calculator.PureR1.endpoint_semantic rn c).mpr
              ⟨hrn.symm ▸ (hs2.trans hxk_lt.le |> fun h => hyc ▸ h), hge⟩
          exact hno s hs1 hs2 hR1
        obtain ⟨U, hUc, hykU, hxtopU, hU⟩ :=
          exists_relative_isominimal hyk_lt_xtop (hyc ▸ hxk_lt) hc hend
        have hlowU : ∀ p ∈ U, p < y (k + 1) := fun p hp => hyc.symm ▸ hUc p hp
        obtain ⟨h, hr⟩ := hE.respond U hlowU
        have hkeepR1 : ∀ u ∈ U, ∀ v ∈ U,
            R1Calculator.PureR1.R1 u v → R1Calculator.PureR1.R1 (h u) (h v) := by
          intro u hu v hv huv
          have hRuv : Reach u v := (ih_reach (hUc v hv)).mpr huv
          have hRh : Reach (h u) (h v) :=
            hr.keep 0 (fun _ => u) (fun _ => v) hRuv (fun _ _ => ⟨hu, hv⟩)
          have hhv_lt_c : h v < c := (hr.bound v hv).trans_le (hyc ▸ hsh.le (k + 1) le_rfl)
          exact (ih_reach hhv_lt_c).mp hRh
        have hpin_yk : y k ≤ h (y k) := by
          rw [hr.pin k (by omega) hykU, heq k le_rfl]
        have hxtop_le : x (k + 1) ≤ h (x (k + 1)) := hU h hr.mono hkeepR1 hpin_yk
        exact not_lt_of_ge hxtop_le (hr.bound (x (k + 1)) hxtopU)
      · rintro ⟨hsh, heq, r, hyr, hrx, hR1⟩
        exact E_of_reach_between hsh heq hyr hrx (by rw [hyc]; exact hR1_to_reach (hyc ▸ hR1))

/-- **Exact equivalence `Reach ↔ PureR1.R1` below `ε₀` (unconditional in ZFC).** -/
theorem reach_iff_pureR1_of_lt_eps0 {a b : O} (hb : b < eps0) :
    Reach a b ↔ R1Calculator.PureR1.R1 a b :=
  E_below_eps0_iff b hb 0 (fun _ => a) (fun _ => b) rfl

/-- **Exact characterization of `E (k + 1)` below `ε₀` (unconditional in ZFC).** -/
theorem E_succ_iff_of_lt_eps0 {k : ℕ} {x y : ℕ → O} (hy : y (k + 1) < eps0) :
    E (k + 1) x y ↔
      Shape (k + 1) x y ∧ (∀ i ≤ k, x i = y i) ∧
        ∃ r : O, y k < r ∧ r ≤ x (k + 1) ∧ R1Calculator.PureR1.R1 r (y (k + 1)) :=
  E_below_eps0_iff (y (k + 1)) hy (k + 1) x y rfl

/-- **No non-top entry of `E n x y` moves below `ε₀` (unconditional in ZFC).** -/
theorem E_eq_below_top_of_lt_eps0 {n : ℕ} {x y : ℕ → O} (hE : E n x y) (hy : y n < eps0) :
    ∀ i < n, x i = y i := by
  cases n with
  | zero => intro i hi; omega
  | succ k =>
    intro i hi
    exact ((E_succ_iff_of_lt_eps0 hy).mp hE).2.1 i (by omega)

/-- **Concrete sharpness witness:** `E 1 (0, ω² + 1) (0, ω² + 2)` holds unconditionally in ZFC,
even though `¬ PureR1.R1 (ω² + 1) (ω² + 2)` (showing why the intermediate root `r = ω²` in
`E_succ_iff_of_lt_eps0` cannot be replaced by `PureR1.R1 (x (k + 1)) (y (k + 1))`). -/
theorem E_one_omega_sq_succ_not_pureR1 :
    E 1 (fun i => if i = 0 then (0 : O) else ω ^ (2 : O) + 1)
        (fun i => if i = 0 then (0 : O) else ω ^ (2 : O) + 2) ∧
    ¬ R1Calculator.PureR1.R1 (ω ^ (2 : O) + 1) (ω ^ (2 : O) + 2) := by
  let w2 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 0, by decide⟩
  let w2p1 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0), by decide⟩
  let w2p2 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0), by decide⟩
  have hw2 : w2.repr = ω ^ (2 : O) := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 0).repr = ω ^ (2 : O)
    simp [ONote.repr]
  have hw2p1 : w2p1.repr = ω ^ (2 : O) + 1 := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0)).repr = ω ^ (2 : O) + 1
    simp [ONote.repr]
  have hw2p2 : w2p2.repr = ω ^ (2 : O) + 2 := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0)).repr = ω ^ (2 : O) + 2
    simp [ONote.repr]
  have hR1_w2 : R1Calculator.PureR1.R1 (ω ^ (2 : O)) (ω ^ (2 : O) + 2) := by
    rw [← hw2p2, ← hw2]
    exact (R1Calculator.PureR1.intervalCheck_iff_R1 w2 w2p2).mp (by decide)
  have hnot_R1 : ¬ R1Calculator.PureR1.R1 (ω ^ (2 : O) + 1) (ω ^ (2 : O) + 2) := by
    rw [← hw2p1, ← hw2p2, ← R1Calculator.PureR1.intervalCheck_iff_R1 w2p1 w2p2]
    decide
  refine ⟨?_, hnot_R1⟩
  have hy_lt : (ω ^ (2 : O) + 2) < eps0 := hw2p2 ▸ nonote_repr_lt_eps0 w2p2
  refine (E_succ_iff_of_lt_eps0 (by simpa using hy_lt)).mpr ?_
  have hw2_pos : (0 : O) < ω ^ (2 : O) := Ordinal.opow_pos _ Ordinal.omega0_pos
  have h12 : (1 : O) < 2 := by norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ω ^ (2 : O), ?_, ?_, hR1_w2⟩
  · intro i j ij j1
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi; subst hj; simp [hw2_pos.trans (lt_add_one _)]
  · intro i j ij j1
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi; subst hj
    simp only [↓reduceIte, one_ne_zero]
    exact hw2_pos.trans (lt_add_of_pos_right _ (by norm_num))
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp
    · have : i = 1 := by omega
      subst this
      simp only [one_ne_zero, ↓reduceIte]
      exact add_le_add_right h12.le _
  · intro i hi
    have : i = 0 := by omega
    subst this; rfl
  · simpa using hw2_pos
  · simp

end BelowEps0Collapse

/-! ### 4. Unconditional ZFC `PinnedDown ε₀`, `ε₀ ≤ S_PL`, and exact `LeastTop` characterization below `ε₀` -/

section PinnedDownEps0

/-- Build a width-0 (`Reach`-only) `PosDemand` encoding all `Reach` pairs held by a strictly
increasing tuple `v : Fin (k + 1) → O`. -/
noncomputable def reachDemandOfTuple {k : ℕ} (v : Fin (k + 1) → O) : PosDemand (k + 1) := by
  classical
  exact (((Finset.univ : Finset (Fin (k + 1))) ×ˢ (Finset.univ : Finset (Fin (k + 1)))).filter
    (fun p : Fin (k + 1) × Fin (k + 1) => Reach (v p.1) (v p.2))).image
    (fun p => ⟨0, fun _ => p.1, fun _ => p.2⟩)

theorem reachDemandOfTuple_isWidthZero {k : ℕ} (v : Fin (k + 1) → O) :
    IsWidthZero (reachDemandOfTuple v) := by
  classical
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨p, _, rfl⟩
  rfl

theorem realizes_reachDemandOfTuple_iff {k : ℕ} {v : Fin (k + 1) → O} (_ : StrictMono v)
    (w : Fin (k + 1) → O) :
    Realizes (reachDemandOfTuple v) w ↔
      StrictMono w ∧ ∀ i j : Fin (k + 1), Reach (v i) (v j) → Reach (w i) (w j) := by
  classical
  constructor
  · rintro ⟨hw, hrows⟩
    refine ⟨hw, fun i j hR => ?_⟩
    have hmem : ⟨0, (fun _ => i, fun _ => j)⟩ ∈ reachDemandOfTuple v := by
      refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hR⟩, rfl⟩
    have hE := hrows _ hmem
    exact hE.congr
      (fun m hm => by rw [Nat.eq_zero_of_le_zero hm]; simp [padIdx])
      (fun m hm => by rw [Nat.eq_zero_of_le_zero hm]; simp [padIdx])
  · rintro ⟨hw, hkeep⟩
    refine ⟨hw, fun r hr => ?_⟩
    rcases Finset.mem_image.mp hr with ⟨⟨i, j⟩, hmem, rfl⟩
    have hR : Reach (v i) (v j) := (Finset.mem_filter.mp hmem).2
    exact (hkeep i j hR).congr
      (fun m hm => by rw [Nat.eq_zero_of_le_zero hm]; simp [padIdx])
      (fun m hm => by rw [Nat.eq_zero_of_le_zero hm]; simp [padIdx])

theorem realizes_reachDemandOfTuple_self {k : ℕ} {v : Fin (k + 1) → O} (hv : StrictMono v) :
    Realizes (reachDemandOfTuple v) v :=
  (realizes_reachDemandOfTuple_iff hv v).mpr ⟨hv, fun _ _ h => h⟩

/-- Any ordinal `< ε₀` is realized as a coordinate of a `PointwiseLeast` width-0 `PosDemand`
in ZFC, and its witness top lies strictly below `ε₀`. -/
theorem exists_pointwiseLeast_coord_of_lt_eps0 {α : O} (hα : α < eps0) :
    ∃ (k : ℕ) (D : PosDemand (k + 1)) (v : Fin (k + 1) → O) (i : Fin (k + 1)),
      IsWidthZero D ∧ PointwiseLeast D v ∧ v i = α ∧ v (Fin.last k) < eps0 := by
  -- Choose `c < ε₀` strictly above `endpoint s` for all `s ≤ α`:
  -- pick `n : ℕ` with `α < omegaTower n`, then `endpoint s < omegaTower (n + 1)` for all `s ≤ α`.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, α < omegaTower n := by
    by_contra! hall
    exact not_le_of_gt hα (Ordinal.iSup_le hall)
  let c : O := omegaTower (n + 1)
  have hc_lt_eps0 : c < eps0 := omegaTower_lt_eps0 (n + 1)
  have hαc : α < c := hn.trans (omegaTower_strictMono (Nat.lt_succ_self n))
  have hend : ∀ s ≤ α, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < c := by
    intro s hs rn hrn
    have hs_lt : rn.repr < ω ^ omegaTower n := by
      rw [hrn]; exact (hs.trans_lt hn).trans (omegaTower_strictMono (Nat.lt_succ_self n))
    change (R1Calculator.endpoint rn.val).repr < ω ^ omegaTower n
    exact R1Calculator.endpoint_lt_principal_bound rn.2 hs_lt
  obtain ⟨U, hUc, hαU, hU⟩ := exists_isominimal_below hαc hc_lt_eps0 hend
  have hUne : U.Nonempty := ⟨α, hαU⟩
  have hcard : 0 < U.card := Finset.card_pos.mpr hUne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, U.card = k + 1 := ⟨U.card - 1, by omega⟩
  let e : Fin (k + 1) ≃o U := (U.orderIsoOfFin hk)
  let vU : Fin (k + 1) → O := fun j => (e j).1
  have hvU_mono : StrictMono vU := fun i j hij => e.strictMono hij
  have hvU_mem : ∀ j, vU j ∈ U := fun j => (e j).2
  have hvU_lt_c : ∀ j, vU j < c := fun j => hUc _ (hvU_mem j)
  let iα : Fin (k + 1) := e.symm ⟨α, hαU⟩
  have hvU_iα : vU iα = α := by simp [vU, iα]
  let D : PosDemand (k + 1) := reachDemandOfTuple vU
  have hD0 : IsWidthZero D := reachDemandOfTuple_isWidthZero vU
  have hself : Realizes D vU := realizes_reachDemandOfTuple_self hvU_mono
  obtain ⟨v, hv⟩ := exists_pointwiseLeast_widthZero hD0 ⟨vU, hself⟩
  -- Show `α ≤ v iα` using `hU` (since `v j ≤ vU j < c < ε₀`, `Reach ↔ PureR1.R1` on both!).
  have hv_le_vU : ∀ j, v j ≤ vU j := hv.2 vU hself
  have hv_lt_c : ∀ j, v j < c := fun j => (hv_le_vU j).trans_lt (hvU_lt_c j)
  let h : O → O := fun x => if hx : x ∈ U then v (e.symm ⟨x, hx⟩) else 0
  have hh_eq : ∀ j, h (vU j) = v j := by
    intro j
    have hm : vU j ∈ U := hvU_mem j
    simp only [h, dif_pos hm]
    congr 1
    exact e.symm_apply_apply j
  have hh_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y := by
    intro x hx y hy hxy
    have h1 : x = vU (e.symm ⟨x, hx⟩) := by simp [vU]
    have h2 : y = vU (e.symm ⟨y, hy⟩) := by simp [vU]
    rw [h1, h2, hh_eq, hh_eq]
    have hlt : e.symm ⟨x, hx⟩ < e.symm ⟨y, hy⟩ := by
      simpa using hxy
    exact hv.1.1 hlt
  have hh_keep : ∀ x ∈ U, ∀ y ∈ U,
      R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y) := by
    intro x hx y hy hxy
    let ix := e.symm ⟨x, hx⟩
    let iy := e.symm ⟨y, hy⟩
    have hx_eq : vU ix = x := by simp [vU, ix]
    have hy_eq : vU iy = y := by simp [vU, iy]
    have hR : Reach (vU ix) (vU iy) := by
      rw [hx_eq, hy_eq]
      exact (reach_iff_pureR1_of_lt_eps0 ((hUc y hy).trans hc_lt_eps0)).mpr hxy
    have hRh : Reach (v ix) (v iy) :=
      ((realizes_reachDemandOfTuple_iff hvU_mono v).mp hv.1).2 ix iy hR
    have hhx : h x = v ix := by rw [← hx_eq, hh_eq]
    have hhy : h y = v iy := by rw [← hy_eq, hh_eq]
    rw [hhx, hhy]
    exact (reach_iff_pureR1_of_lt_eps0 ((hv_lt_c iy).trans hc_lt_eps0)).mp hRh
  have hα_le : α ≤ v iα := by
    have := hU h hh_mono hh_keep
    rw [← hvU_iα, hh_eq] at this
    exact hvU_iα ▸ this
  have hviα_eq : v iα = α := le_antisymm (hvU_iα ▸ hv_le_vU iα) hα_le
  exact ⟨k, D, v, iα, hD0, hv, hviα_eq, (hv_lt_c (Fin.last k)).trans hc_lt_eps0⟩

/-- **Unconditional ZFC `PinnedBelow` for all ordinals `< ε₀`:**
every `α < ε₀` is `PinnedBelow` in `Ordinal.{0}`. -/
theorem pinnedBelow_of_lt_eps0 {α : O} (hα : α < eps0) : PinnedBelow α := by
  obtain ⟨k, D, v, i, _, hv, hvi, _⟩ := exists_pointwiseLeast_coord_of_lt_eps0 hα
  exact hvi ▸ pinnedBelow_of_pointwiseLeast hv i

/-- **Unconditional ZFC `PinnedDown ε₀`:** sharpens `JointPinsStageOne.pinnedDown_omega_mul_two`
from `ω * 2` all the way to `ε₀`. -/
theorem pinnedDown_eps0 : PinnedDown eps0 :=
  fun _ hα => pinnedBelow_of_lt_eps0 hα

/-- Pointwise-least supremum `S_PL` on `Ordinal.{0}`: the supremum of all tops of
`PointwiseLeast` realizations of unparameterized finite positive `E`-demands. -/
noncomputable def plBound : O := by
  classical
  exact ⨆ (p : Σ k : ℕ, PosDemand (k + 1)),
    if h : ∃ v : Fin (p.1 + 1) → O, PointwiseLeast p.2 v then
      (Classical.choose h) (Fin.last p.1)
    else 0

/-- **Unconditional ZFC calibration of `S_PL`:** `ε₀ ≤ S_PL ≤ S_top ≤ S_min ≤ C_E`. -/
theorem eps0_le_plBound_le_stageOne :
    eps0 ≤ plBound ∧
    plBound ≤ (iterCore ordinal_omegaRegular 1).1 ∧
    (iterCore ordinal_omegaRegular 1).1 ≤ coordMinBound ordinal_omegaRegular ∧
    coordMinBound ordinal_omegaRegular ≤ coreLimit ordinal_omegaRegular := by
  classical
  refine ⟨?_, ?_, stageOne_le_coordMinBound ordinal_omegaRegular,
    coordMinBound_le_coreLimit ordinal_omegaRegular⟩
  · -- `eps0 ≤ plBound`: every `α < eps0` is `≤` some `PointwiseLeast` top `v (last k) ≤ plBound`.
    rw [eps0]
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨k, D, v, i, _, hv, hvi, _⟩ := exists_pointwiseLeast_coord_of_lt_eps0 (omegaTower_lt_eps0 n)
    have hle_top : omegaTower n ≤ v (Fin.last k) := by
      rw [← hvi]
      rcases (Fin.le_last i).lt_or_eq with hlt | rfl
      · exact (hv.1.1 hlt).le
      · exact le_rfl
    have hex : ∃ v' : Fin (k + 1) → O, PointwiseLeast D v' := ⟨v, hv⟩
    have hchoose_eq : (Classical.choose hex) (Fin.last k) = v (Fin.last k) := by
      have hspec := Classical.choose_spec hex
      exact le_antisymm (hspec.2 v hv.1 (Fin.last k)) (hv.2 _ hspec.1 (Fin.last k))
    have hle_pl : v (Fin.last k) ≤ plBound := by
      have h1 := Ordinal.le_iSup
        (fun p : Σ k : ℕ, PosDemand (k + 1) =>
          if h : ∃ v : Fin (p.1 + 1) → O, PointwiseLeast p.2 v then
            (Classical.choose h) (Fin.last p.1)
          else 0)
        ⟨k, D⟩
      simp only [dif_pos hex, hchoose_eq] at h1
      exact h1
    exact hle_top.trans hle_pl
  · -- `plBound ≤ S_top`: every `PointwiseLeast` top is a `LeastTop`, hence `< S_top`.
    refine Ordinal.iSup_le fun ⟨k, D⟩ => ?_
    split_ifs with h
    · have hspec := Classical.choose_spec h
      have hlt : LeastTop D ((Classical.choose h) (Fin.last k)) :=
        ⟨⟨Classical.choose h, hspec.1, rfl⟩, fun w hw => hspec.2 w hw (Fin.last k)⟩
      exact (pinnedBelow_lt_stageOne ordinal_omegaRegular (pinnedBelow_of_leastTop hlt)).le
    · exact zero_le

/-- **Exact characterization of `LeastTop` below `ε₀` (unconditional in ZFC):**
an ordinal `α < ε₀` is the `LeastTop` of an unparameterized finite positive `E`-demand iff
it is a pure-`R₁` hard wall (`∀ r ≤ α, ¬ PureR1.R1 r (α + 1)`). -/
theorem leastTop_iff_r1HardWall_of_lt_eps0 {α : O} (hα : α < eps0) :
    (∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D α) ↔
      ∀ r ≤ α, ¬ R1Calculator.PureR1.R1 r (α + 1) := by
  have hlim_eps0 : Order.IsSuccLimit eps0 := by
    rw [← omega_opow_eps0]
    exact Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 eps0_pos.ne'
  have hα1_lt : α + 1 < eps0 := hlim_eps0.add_one_lt hα
  constructor
  · rintro ⟨k, D, hlt⟩ r hrα hR1
    have hreach : Reach r (α + 1) := (reach_iff_pureR1_of_lt_eps0 hα1_lt).mpr hR1
    obtain ⟨v, hv, hvtop⟩ := hlt.1
    let F : Finset O := Finset.univ.image v
    have hlowF : ∀ p ∈ F, p < α + 1 := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      have hj : v j ≤ v (Fin.last k) := by
        rcases (Fin.le_last j).lt_or_eq with hltj | rfl
        · exact (hv.1 hltj).le
        · exact le_rfl
      exact (hj.trans_eq hvtop).trans_lt (lt_add_one α)
    obtain ⟨h, hresp⟩ := hreach.respond F hlowF
    have hsub : ∀ j, v j ∈ F := fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)
    have hreal : Realizes D (h ∘ v) := hv.map hsub hresp.mono hresp.keep
    have htop_le : α ≤ h (v (Fin.last k)) := hlt.2 (h ∘ v) hreal
    have htop_lt : h (v (Fin.last k)) < r := hresp.bound (v (Fin.last k)) (hsub (Fin.last k))
    exact not_lt_of_ge (hrα.trans htop_le) htop_lt
  · intro hwall
    have hend : ∀ s ≤ α, ∀ rn : NONote, rn.repr = s → (R1Calculator.endpointNF rn).repr < α + 1 := by
      intro s hs rn hrn
      by_contra! hge
      have hR1 : R1Calculator.PureR1.R1 s (α + 1) := by
        rw [← hrn]
        exact (R1Calculator.PureR1.endpoint_semantic rn (α + 1)).mpr
          ⟨hrn.symm ▸ (hs.trans (le_self_add)), hge⟩
      exact hwall s hs hR1
    obtain ⟨U, hUα1, hαU, hU⟩ := exists_isominimal_below (lt_add_one α) hα1_lt hend
    have hUne : U.Nonempty := ⟨α, hαU⟩
    have hcard : 0 < U.card := Finset.card_pos.mpr hUne
    obtain ⟨k, hk⟩ : ∃ k : ℕ, U.card = k + 1 := ⟨U.card - 1, by omega⟩
    let e : Fin (k + 1) ≃o U := U.orderIsoOfFin hk
    let vU : Fin (k + 1) → O := fun j => (e j).1
    have hvU_mono : StrictMono vU := fun i j hij => e.strictMono hij
    have hvU_mem : ∀ j, vU j ∈ U := fun j => (e j).2
    have hvU_le : ∀ j, vU j ≤ α := fun j => Order.le_of_lt_add_one (hUα1 _ (hvU_mem j))
    let iα : Fin (k + 1) := e.symm ⟨α, hαU⟩
    have hvU_iα : vU iα = α := by simp [vU, iα]
    have hvU_last : vU (Fin.last k) = α := by
      apply le_antisymm (hvU_le (Fin.last k))
      rw [← hvU_iα]
      rcases (Fin.le_last iα).lt_or_eq with hlt | heq
      · exact (hvU_mono hlt).le
      · rw [heq]
    let D : PosDemand (k + 1) := reachDemandOfTuple vU
    refine ⟨k, D, ⟨vU, realizes_reachDemandOfTuple_self hvU_mono, hvU_last⟩, fun w hw => ?_⟩
    -- Either `w (last k) ≥ α` directly, or `w (last k) < α < ε₀` and `hU` gives `α ≤ w (last k)`!
    by_contra! hw_lt
    have hw_lt_eps0 : ∀ j, w j < eps0 := by
      intro j
      have hj : w j ≤ w (Fin.last k) := by
        rcases (Fin.le_last j).lt_or_eq with hlt | rfl
        · exact (hw.1 hlt).le
        · exact le_rfl
      exact (hj.trans_lt hw_lt).trans hα
    let h : O → O := fun x => if hx : x ∈ U then w (e.symm ⟨x, hx⟩) else 0
    have hh_eq : ∀ j, h (vU j) = w j := by
      intro j
      have hm : vU j ∈ U := hvU_mem j
      simp only [h, dif_pos hm]
      congr 1
      exact e.symm_apply_apply j
    have hh_mono : ∀ x ∈ U, ∀ y ∈ U, x < y → h x < h y := by
      intro x hx y hy hxy
      have h1 : x = vU (e.symm ⟨x, hx⟩) := by simp [vU]
      have h2 : y = vU (e.symm ⟨y, hy⟩) := by simp [vU]
      rw [h1, h2, hh_eq, hh_eq]
      exact hw.1 (by simpa using hxy)
    have hh_keep : ∀ x ∈ U, ∀ y ∈ U,
        R1Calculator.PureR1.R1 x y → R1Calculator.PureR1.R1 (h x) (h y) := by
      intro x hx y hy hxy
      let ix := e.symm ⟨x, hx⟩
      let iy := e.symm ⟨y, hy⟩
      have hx_eq : vU ix = x := by simp [vU, ix]
      have hy_eq : vU iy = y := by simp [vU, iy]
      have hR : Reach (vU ix) (vU iy) := by
        rw [hx_eq, hy_eq]
        exact (reach_iff_pureR1_of_lt_eps0 ((Order.le_of_lt_add_one (hUα1 y hy)).trans_lt hα)).mpr hxy
      have hRh : Reach (w ix) (w iy) :=
        ((realizes_reachDemandOfTuple_iff hvU_mono w).mp hw).2 ix iy hR
      have hhx : h x = w ix := by rw [← hx_eq, hh_eq]
      have hhy : h y = w iy := by rw [← hy_eq, hh_eq]
      rw [hhx, hhy]
      exact (reach_iff_pureR1_of_lt_eps0 (hw_lt_eps0 iy)).mp hRh
    have hα_le : α ≤ w iα := by
      have := hU h hh_mono hh_keep
      rw [← hvU_iα, hh_eq] at this
      exact hvU_iα ▸ this
    have hiα_le : w iα ≤ w (Fin.last k) := by
      rcases (Fin.le_last iα).lt_or_eq with hlt | heq
      · exact (hw.1 hlt).le
      · rw [heq]
    exact not_lt_of_ge (hα_le.trans hiα_le) hw_lt

/-- **No nonzero limit ordinal `< ε₀` is a `LeastTop` of any unparameterized `PosDemand`**
(generalizing `JointPinsStageOne.not_leastTop_omega` to all nonzero limits `< ε₀`). -/
theorem not_leastTop_of_isSuccLimit_lt_eps0 {α : O} (hα : α < eps0)
    (hlim : Order.IsSuccLimit α) :
    ¬ ∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D α := by
  rw [leastTop_iff_r1HardWall_of_lt_eps0 hα]
  intro hwall
  obtain ⟨an, han_eq⟩ := exists_nonote_of_lt_eps0 hα
  have han0 : an.val ≠ 0 := by
    intro hz
    have h0 : α = 0 := by rw [← han_eq]; simp [NONote.repr, hz]
    exact hlim.ne_bot (by simpa [Order.IsSuccLimit] using h0)
  let e : ONote := R1Calculator.lastExponent an.val
  have he_nf : e.NF := R1Calculator.lastExponent_nf an.2
  have he0 : e ≠ 0 := by
    intro hz
    have hσα : (initPart an.val).repr + ω ^ e.repr = an.repr :=
      initPart_add_lastExponent an.2 han0
    rw [han_eq, hz] at hσα
    have h1 : (initPart an.val).repr + 1 = α := by simpa using hσα
    exact not_le_of_gt (hlim.add_one_lt (han_eq ▸ initPart_repr_lt an.2 han0)) h1.ge
  have h1_le_ps : (1 : O) ≤ (R1Calculator.principalSum e).repr :=
    Order.one_le_iff_pos.mpr (R1Calculator.principalSum_repr_pos he_nf he0)
  have hR1 : R1Calculator.PureR1.R1 α (α + 1) := by
    rw [← han_eq]
    refine (R1Calculator.PureR1.endpoint_semantic an (an.repr + 1)).mpr ⟨le_self_add, ?_⟩
    change an.repr + 1 ≤ (R1Calculator.endpoint an.val).repr
    haveI : ONote.NF an.val := an.2
    haveI : ONote.NF (R1Calculator.principalSum e) := R1Calculator.principalSum_nf he_nf
    rw [R1Calculator.endpoint, ONote.repr_add]
    exact add_le_add_right h1_le_ps an.repr
  exact hwall α le_rfl hR1

/-- **Even successor non-walls `< ε₀` fail to be `LeastTop`:** `ω² + 1` is `PinnedBelow`
(in fact a coordinate of a `PointwiseLeast` width-0 demand) yet is NOT the `LeastTop` of any
unparameterized finite positive `E`-demand. -/
theorem not_leastTop_omega_sq_add_one :
    PinnedBelow (ω ^ (2 : O) + 1) ∧
    ¬ ∃ (k : ℕ) (D : PosDemand (k + 1)), LeastTop D (ω ^ (2 : O) + 1) := by
  let w2 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 0, by decide⟩
  let w2p1 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0), by decide⟩
  let w2p2 : NONote := ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0), by decide⟩
  have hw2 : w2.repr = ω ^ (2 : O) := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 0).repr = ω ^ (2 : O); simp [ONote.repr]
  have hw2p1 : w2p1.repr = ω ^ (2 : O) + 1 := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0)).repr = ω ^ (2 : O) + 1
    simp [ONote.repr]
  have hw2p2 : w2p2.repr = ω ^ (2 : O) + 2 := by
    change (ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0)).repr = ω ^ (2 : O) + 2
    simp [ONote.repr]
  have hlt : ω ^ (2 : O) + 1 < eps0 := hw2p1 ▸ nonote_repr_lt_eps0 w2p1
  refine ⟨pinnedBelow_of_lt_eps0 hlt, ?_⟩
  rw [leastTop_iff_r1HardWall_of_lt_eps0 hlt]
  intro hwall
  have hR1 : R1Calculator.PureR1.R1 (ω ^ (2 : O)) (ω ^ (2 : O) + 1 + 1) := by
    have h2 : (ω ^ (2 : O) + 1 + 1 : O) = ω ^ (2 : O) + 2 := by
      rw [add_assoc]; norm_num
    rw [h2, ← hw2p2, ← hw2]
    exact (R1Calculator.PureR1.intervalCheck_iff_R1 w2 w2p2).mp (by decide)
  exact hwall (ω ^ (2 : O)) le_self_add hR1

end PinnedDownEps0

/-! ### 5. `R1Calculator` `< ε₀` kernel checks (`by decide`) -/

section R1Checks

open R1Calculator

/-- `endpoint (ω²) = ω² + 2`. -/
example : endpoint (ONote.oadd (ONote.oadd 0 2 0) 1 0) =
    ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0) := by decide

/-- `ω² ≤₁ ω² + 2`, while `¬ (ω² + 1 ≤₁ ω² + 2)` and `¬ (ω² ≤₁ ω² + 3)`. -/
example : intervalCheck
    ⟨ONote.oadd (ONote.oadd 0 2 0) 1 0, by decide⟩
    ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0), by decide⟩ = true := by decide

example : intervalCheck
    ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 1 0), by decide⟩
    ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 2 0), by decide⟩ = false := by decide

example : intervalCheck
    ⟨ONote.oadd (ONote.oadd 0 2 0) 1 0, by decide⟩
    ⟨ONote.oadd (ONote.oadd 0 2 0) 1 (ONote.oadd 0 3 0), by decide⟩ = false := by decide

/-- `endpoint (ω³) = ω³ + 3` and `endpoint (ω^ω) = ω^ω + ω + 1`. -/
example : endpoint (ONote.oadd (ONote.oadd 0 3 0) 1 0) =
    ONote.oadd (ONote.oadd 0 3 0) 1 (ONote.oadd 0 3 0) := by decide

example : endpoint (ONote.oadd (ONote.oadd (ONote.oadd 0 1 0) 1 0) 1 0) =
    ONote.oadd (ONote.oadd (ONote.oadd 0 1 0) 1 0) 1
      (ONote.oadd (ONote.oadd 0 1 0) 1 (ONote.oadd 0 1 0)) := by decide

end R1Checks

end LogicUnity.CrossRepo.JointPinsBelowEps0Collapse

#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.exactTree_root_le
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.exactForest_pureR1_greedy
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.not_eq_of_R1_preserving
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.E_below_eps0_iff
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.reach_iff_pureR1_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.E_succ_iff_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.E_eq_below_top_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.E_one_omega_sq_succ_not_pureR1
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.exists_pointwiseLeast_coord_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.pinnedBelow_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.pinnedDown_eps0
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.eps0_le_plBound_le_stageOne
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.leastTop_iff_r1HardWall_of_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.not_leastTop_of_isSuccLimit_lt_eps0
#print axioms LogicUnity.CrossRepo.JointPinsBelowEps0Collapse.not_leastTop_omega_sq_add_one
