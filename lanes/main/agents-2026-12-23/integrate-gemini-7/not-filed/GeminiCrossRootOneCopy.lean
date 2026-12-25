import LogicUnity.CrossRepo.RoadCrossRootOutsideFour

/-!
# Resolution of `N:one-copy` (CROSS-ROOT Row 32)

This file formalizes three results on raw literal tapes (`HasRankRaw`):

1. **Refutation of `N:one-copy` §3**: The pair of copy ranks `(x₁, x₂)` of a valid limit tape
   `P = U ++ D ++ [nodeRow b (b + D.length)]` (`b = U.length + 1`) does **not** uniquely determine
   `rank P`. We construct an explicit 6-row vs 7-row counterexample `(P1, P2)` with
   `x₁(P1) = x₁(P2) = ω^ω` and `x₂(P1) = x₂(P2) = ω^(ω^ω)`, while
   `rank P1 = ε₀` and `rank P2 = ω^(ω^(ω^ω)) < ε₀`.
   (Note: `x₀(P1) = ω ≠ ω² = x₀(P2)`, so whether `(x₀, x₁, x₂)` determines `rank P`
   remains open.)

2. **Formalization of `N:one-copy` §1**: `rank (V ++ D)` is not determined by `rank V`
   (explicitly proved at finite rank `2` giving `4 ≠ 3`, and at infinite rank `ω` giving
   `ω^ω ≠ ω²`).

3. **Positive rank-invariance for `N:one-copy` §2**: Appending an `Isolated` suffix `D`
   (external entries `≤ 2`) via `inflate` or closing an `Isolated` block with `nodeRow 3`
   (external entries `≤ 3`) yields a rank determined solely by the prefix rank.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootOneCopy

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
open LogicUnity.CrossRepo.BOPath.Above
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour
open JointPinsFullDemandReduction
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## Part 1: The squaring fragment `SqBlock` and refutation of `N:one-copy` §3 -/

/-- The single transient row `[4, j, j + 1]/1` that copies a `SqBlock` `U`
    via `jump 0 U.length`, squaring its rank (`x ↦ x * x`). -/
def sqRow (j : ℕ) : Row × ℕ := ([4, j, j + 1], 1)

/-- Ordinal squaring. -/
def sq (x : O) : O := x * x

/-- Rows in the squaring fragment: either a 3-element high row `[c, j, j+1]/1` with `4 ≤ c`,
    or a link row `([0, 1, 2] ++ w, 3)` with `w.length = 3` and `High w`.
    Every such row has `suitable = false`, so every valid `SqLinked` tape is automatically `Stable`. -/
inductive SqForm : Row × ℕ → Prop
  | sq {r : Row × ℕ} : r.1.length = 3 → r.2 = 1 → (∀ x ∈ r.1, 4 ≤ x) → SqForm r
  | link {w : Row} : w.length = 3 → High w → SqForm ([0, 1, 2] ++ w, 3)

def SqLinked (U : Pat) : Prop := ∀ r ∈ U, SqForm r

structure SqBlock (U : Pat) (a : O) : Prop where
  linked : SqLinked U
  root : Root (stem ++ U)
  rank : HasRankRaw (stem ++ U) a

theorem SqForm.shell {r : Row × ℕ} (h : SqForm r) : Shell r := by
  cases h with
  | sq _ _ hi => exact .high fun x mx => by have := hi x mx; omega
  | link w z => exact .node w z

theorem SqForm.suitable_false {r : Row × ℕ} (h : SqForm r) : suitable r.1 = false := by
  cases h with
  | @sq r len _ _ =>
    obtain ⟨s, l⟩ := r
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp len
    simp [suitable]
  | @link w len _ =>
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp len
    simp [suitable]

theorem SqForm.map {r : Row × ℕ} (h : SqForm r) {f : ℕ → ℕ}
    (v3 : ∀ x, 3 ≤ x → 3 ≤ f x) (v4 : ∀ x, 4 ≤ x → 4 ≤ f x)
    (l012 : [0, 1, 2].map f = [0, 1, 2]) : SqForm (mapRow f r) := by
  cases h with
  | sq len l hi =>
    refine .sq (by simpa [mapRow] using len) l fun y my => ?_
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp my
    exact v4 x (hi x mx)
  | @link w len hi =>
    simp only [mapRow, List.map_append, l012]
    refine .link (by simpa using len) fun y my => ?_
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp my
    exact v3 x (hi x mx)

theorem SqLinked.cat {U V : Pat} : SqLinked (U ++ V) ↔ SqLinked U ∧ SqLinked V := by
  simp [SqLinked, or_imp, forall_and]

theorem SqLinked.lift {V : Pat} (h : SqLinked V) {c : ℕ} (hc : 3 ≤ c) (d : ℕ) :
    SqLinked (liftAt c d V) := by
  intro r m
  obtain ⟨t, j, rfl⟩ := List.mem_map.mp m
  exact (h t j).map (by intro x bx; unfold sh; split <;> omega)
    (by intro x bx; unfold sh; split <;> omega)
    (by simp [sh, show 0 < c by omega, show 1 < c by omega, show 2 < c by omega])

theorem SqLinked.relabel0 {V : Pat} (h : SqLinked V) (d : ℕ) :
    SqLinked (relabel 0 d V) := by
  intro r m
  obtain ⟨t, j, rfl⟩ := List.mem_map.mp m
  exact (h t j).map (by intro x bx; simp [jump, sh]; split_ifs <;> omega)
    (by intro x bx; simp [jump, sh]; split_ifs <;> omega)
    (by simp [jump, sh])

theorem SqLinked.node {U : Pat} (s : SqLinked U) {p i : ℕ} (hi : 3 ≤ p) (lt : p < i) :
    SqLinked (U ++ [nodeRow p i]) := by
  refine SqLinked.cat.mpr ⟨s, ?_⟩
  intro r m
  obtain rfl := List.mem_singleton.mp m
  rw [nodeRow, if_neg (show p ≠ 0 by omega)]
  refine SqForm.link (w := [p, i, i + 1]) rfl ?_
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  omega

theorem SqLinked.stable {U : Pat} (h : SqLinked U) : Stable (stem ++ U) := by
  have hs : Stable stem := leaf_solid.root.stable
  induction U using List.reverseRecOn with
  | nil => simpa using hs
  | append_singleton U r ih =>
    rw [← List.append_assoc]
    have ⟨hU, hr⟩ := SqLinked.cat.mp h
    exact stable_append_unsuitable (ih hU) ((hr r (by simp)).suitable_false)

theorem SqBlock.powered {U : Pat} {a : O} (h : SqBlock U a) : Powered U a := by
  have e : base ++ (BOPath.Above.BOPath.Above.leaf ++ U) = stem ++ U := (List.append_assoc ..).symm
  refine ⟨⟨by simp [BOPath.Above.leaf], e.symm ▸ h.root.valid, e.symm ▸ h.root.stable,
    isolated_append leaf_solid.iso (fun t m => (h.linked t m).shell), e.symm ▸ h.rank⟩, ?_⟩
  rw [e]; exact h.root.free

theorem SqBlock.ofSolid {U : Pat} {a : O} (s : SqLinked U) (h : Solid (BOPath.Above.BOPath.Above.leaf ++ U) a) : SqBlock U a := by
  have e : stem ++ U = base ++ (BOPath.Above.BOPath.Above.leaf ++ U) := List.append_assoc ..
  exact ⟨s, e.symm ▸ h.root, e.symm ▸ h.rank⟩

theorem SqBlock.unit : SqBlock [] 1 :=
  SqBlock.ofSolid (by simp [SqLinked]) (by simpa using leaf_solid)

theorem SqBlock.first {U : Pat} {a : O} (h : SqBlock U a) :
    SqBlock (U ++ [nodeRow 3 ((stem ++ U).length + 1)]) (a * ω) := by
  have e : point (BOPath.Above.BOPath.Above.leaf ++ U) = (stem ++ U).length + 1 := by rw [point, ← List.append_assoc]; rfl
  refine SqBlock.ofSolid (h.linked.node le_rfl (by simp)) ?_
  have r := basic.step h.powered
  rwa [push, e, List.append_assoc] at r

theorem SqBlock.close {U V : Pat} {a : O} {g : ℕ → O} (h : SqBlock (U ++ V) a) (l : 0 < V.length)
    (k : ∀ m, SqBlock (Product.sequence U V (2 ^ (m + 1))) (g m)) :
    SqBlock (closeAt U V) (⨆ m, g m) := by
  have u : 3 < slot U := by rw [slot_eq]; omega
  have t : slot U < slot (U ++ V) := by rw [slot_eq, slot_eq, List.length_append]; omega
  have v : Solid (BOPath.Above.leaf ++ U ++ V) a := by rw [List.append_assoc]; exact h.powered
  have f := basic.close (D := BOPath.Above.leaf ++ U) (U := V) (a := a) (g := g) v (by rwa [as_point]) l
    (fun m => by rw [repeats, as_point, List.append_assoc]; exact (k m).powered)
  rw [BOPath.Above.push, List.append_assoc leaf U V, as_point, as_point, List.append_assoc] at f
  exact SqBlock.ofSolid (h.linked.node u.le t) f

theorem SqBlock.prefix {D : Pat} {t : Row × ℕ} {b : O} (h : SqBlock (D ++ [t]) b) :
    ∃ c, SqBlock D c ∧ Reaches (stem ++ (D ++ [t])) (stem ++ D) := by
  have e := RawStablePrefixAccess.complete_prefix_reached h.root.valid h.root.stable
    h.root.ranked (show 2 ≤ (stem ++ D).length by simp; omega) (by simp)
  rw [← List.append_assoc, List.take_left] at e
  rw [List.append_assoc] at e
  have f := h.root.reached e
  obtain ⟨c, j⟩ := f.ranked
  exact ⟨c, ⟨(SqLinked.cat.mp h.linked).1, f, j⟩, e⟩

/-! ### Preservation of `SqLinked` under `Product.body` -/

private theorem apEntry_props {t : Row × ℕ} {i x y : ℕ}
    (vr : RowAt i t) (ht : High t.1) (lo : 4 ≤ cutLo t) (e : apEntry t.1 t.2 x = some y) :
    (x < 3 → y = x) ∧ (3 ≤ x → 3 ≤ y) ∧ (4 ≤ x → 4 ≤ y) := by
  have sz := vr.nontrivial
  have sp := vr.step
  have head_ge3 : 3 ≤ t.1.headD 0 := by
    cases hs : t.1 with
    | nil => simp [hs] at sz
    | cons a as => simpa [hs] using ht a (by simp [hs])
  have hidx_cut : t.1.length - (t.2 + 2) < t.1.length - 2 := by
    rcases sp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hlt2 : t.1.length - 2 < t.1.length := by omega
  have hcut_lt_i : cutLo t < i := by
    have pw := List.pairwise_iff_getElem.mp vr.increasing _ _ (hidx_cut.trans hlt2) hlt2 hidx_cut
    rw [cutLo, fromEnd, List.getD_eq_getElem _ _ (hidx_cut.trans hlt2)]
    have own := vr.own
    rw [fromEnd, List.getD_eq_getElem _ _ hlt2] at own
    omega
  have hcut_eq : fromEnd t.1 (t.2 + 2) = cutLo t := rfl
  unfold apEntry at e
  rw [vr.own, hcut_eq] at e
  split_ifs at e with h1 h2 h3 h4
  · cases e
  · injection e with e; subst y; exact ⟨fun _ => rfl, id, id⟩
  · injection e with e; subst y
    have idx_lt : t.1.idxOf x < t.1.length := List.idxOf_lt_length_iff.mpr h4
    have hidx_lt_cut : t.1.idxOf x < t.1.length - (t.2 + 2) := by
      by_contra hge
      have hle : t.1.length - (t.2 + 2) ≤ t.1.idxOf x := Nat.le_of_not_lt hge
      have hval : cutLo t ≤ x := by
        rw [cutLo, fromEnd, List.getD_eq_getElem _ _ (hidx_cut.trans hlt2)]
        have hx := List.getElem_idxOf idx_lt
        rcases hle.eq_or_lt with eq | lt
        · exact le_of_eq (by rw [← hx]; congr 1)
        · exact (List.pairwise_iff_getElem.mp vr.increasing _ _ (hidx_cut.trans hlt2) idx_lt lt).le.trans (le_of_eq hx)
      omega
    have nxt_lt : t.1.idxOf x + t.2 < t.1.length := by omega
    have pos_l : 0 < t.2 := vr.step_pos
    have gt : x < t.1.getD (t.1.idxOf x + t.2) 0 := by
      rw [List.getD_eq_getElem _ _ nxt_lt]
      have hx : t.1[t.1.idxOf x] = x := List.getElem_idxOf idx_lt
      have pw := List.pairwise_iff_getElem.mp vr.increasing _ _ idx_lt nxt_lt (by omega)
      omega
    exact ⟨fun hx => by omega, fun hx => by omega, fun hx => by omega⟩
  · cases e
  · injection e with e; subst y
    exact ⟨fun hx => by omega, fun _ => by omega, fun _ => by omega⟩

private theorem optMap_props {f : ℕ → Option ℕ} {xs ys : List ℕ}
    (h : optMap f xs = some ys) :
    ys.length = xs.length ∧ (∀ y ∈ ys, ∃ x ∈ xs, f x = some y) := by
  induction xs generalizing ys with
  | nil => simp [optMap] at h; subst h; simp
  | cons a xs ih =>
    simp only [optMap] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      simp only [ha] at h
      cases hxs : optMap f xs with
      | none => simp [hxs] at h
      | some bs =>
        simp only [hxs, Option.some.injEq] at h
        subst ys
        obtain ⟨hl, hm⟩ := ih hxs
        refine ⟨by simp [hl], fun y my => ?_⟩
        rcases List.mem_cons.mp my with rfl | my
        · exact ⟨a, by simp, ha⟩
        · obtain ⟨x, mx, hx⟩ := hm y my
          exact ⟨x, List.mem_cons_of_mem _ mx, hx⟩

private theorem optMap_append {f : ℕ → Option ℕ} {xs ys zs : List ℕ}
    (h : optMap f (xs ++ ys) = some zs) :
    ∃ u v, optMap f xs = some u ∧ optMap f ys = some v ∧ zs = u ++ v := by
  induction xs generalizing zs with
  | nil => exact ⟨[], zs, rfl, h, rfl⟩
  | cons a xs ih =>
    simp only [List.cons_append, optMap] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      simp only [ha] at h
      cases hrest : optMap f (xs ++ ys) with
      | none => simp [hrest] at h
      | some rest =>
        simp only [hrest, Option.some.injEq] at h
        subst zs
        obtain ⟨u, v, hu, hv, rfl⟩ := ih hrest
        exact ⟨b :: u, v, by simp [optMap, ha, hu], hv, rfl⟩

private theorem remap_sqForm {t r r' : Row × ℕ} {i : ℕ}
    (vr : RowAt i t) (ht : High t.1) (lo : 4 ≤ cutLo t)
    (hr : SqForm r) (e : remap t r = some r') : SqForm r' := by
  unfold remap at e
  cases hap : ap r.1 t.1 t.2 with
  | none => simp [hap] at e
  | some ys =>
    simp only [hap, Option.map_some, Option.some.injEq] at e
    subst r'
    change optMap (apEntry t.1 t.2) r.1 = some ys at hap
    cases hr with
    | sq len l hi =>
      obtain ⟨hlen, hmem⟩ := optMap_props hap
      refine .sq (by simp [hlen, len]) l fun y my => ?_
      obtain ⟨x, mx, hx⟩ := hmem y my
      exact (apEntry_props vr ht lo hx).2.2 (hi x mx)
    | @link w len hi =>
      obtain ⟨u, v, hu, hv, rfl⟩ := optMap_append hap
      have hu_eq : u = [0, 1, 2] := by
        simp only [optMap] at hu
        cases h0 : apEntry t.1 t.2 0 with
        | none => simp [h0] at hu
        | some y0 =>
          cases h1 : apEntry t.1 t.2 1 with
          | none => simp [h0, h1] at hu
          | some y1 =>
            cases h2 : apEntry t.1 t.2 2 with
            | none => simp [h0, h1, h2] at hu
            | some y2 =>
              simp only [h0, h1, h2, Option.some.injEq] at hu
              subst u
              have e0 := (apEntry_props vr ht lo h0).1 (by omega)
              have e1 := (apEntry_props vr ht lo h1).1 (by omega)
              have e2 := (apEntry_props vr ht lo h2).1 (by omega)
              simp [e0, e1, e2]
      subst u
      obtain ⟨hlen, hmem⟩ := optMap_props hv
      refine .link (by simp [hlen, len]) fun y my => ?_
      obtain ⟨x, mx, hx⟩ := hmem y my
      exact (apEntry_props vr ht lo hx).2.1 (hi x mx)

private theorem copy_sqLinked {D W : Pat} {t : Row × ℕ}
    (v : Valid (stem ++ D ++ [t])) (ht : High t.1) (lo : 4 ≤ cutLo t)
    (iso : SqLinked D) (e : Product.body D t = some W) : SqLinked W := by
  have vr := rowAt_last v
  intro r' mr'
  change optMap (remap t) (spanRows (stem ++ D) t) = some W at e
  have span_sub : ∀ r ∈ spanRows (stem ++ D) t, r ∈ D := by
    intro r mr
    unfold spanRows at mr
    have hdrop : (stem ++ D).drop (cutLo t - 1) = D.drop (cutLo t - 4) := by
      rw [List.drop_append_of_le_length (by simp; omega), stem_len]
      congr 1; omega
    rw [hdrop] at mr
    exact List.mem_of_mem_drop (List.mem_of_mem_take mr)
  have hrec : ∀ {L R : Pat}, optMap (remap t) L = some R → (∀ r ∈ L, SqForm r) → SqLinked R := by
    intro L
    induction L with
    | nil => intro R h _; simp [optMap] at h; subst h; simp [SqLinked]
    | cons a L ih =>
      intro R h hL
      simp only [optMap] at h
      cases ha : remap t a with
      | none => simp [ha] at h
      | some b =>
        simp only [ha] at h
        cases hrest : optMap (remap t) L with
        | none => simp [hrest] at h
        | some rest =>
          simp only [hrest, Option.some.injEq] at h
          subst R
          intro q mq
          rcases List.mem_cons.mp mq with rfl | mq
          · exact remap_sqForm vr ht lo (hL a (by simp)) ha
          · exact ih hrest (fun x mx => hL x (List.mem_cons_of_mem _ mx)) q mq
  exact hrec e (fun r mr => iso r (span_sub r mr)) r' mr'

/-! ### `SqBlock.mul`: multiplying any two `SqBlock`s via `layer 0` -/

private def SqSame (U : Pat) (F G : Option Pat) : Prop :=
  ∀ Q, F = some Q → ∃ W, Q = stem ++ W ∧ G = some (lay 0 U W) ∧ SqLinked W

private theorem sqSame_of_map {U : Pat} {F G out : Option Pat}
    (x : F = out.map (stem ++ ·)) (y : G = out.map (lay 0 U)) (z : ∀ W, out = some W → SqLinked W) :
    SqSame U F G := by
  intro Q e
  rw [x] at e
  obtain ⟨W, h, rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨W, rfl, by rw [y, h]; rfl, z W h⟩

private theorem sq_iterate_at_cut {U D : Pat} {a : ℕ} (u : Valid (stem ++ U)) (v : Valid (stem ++ D))
    (iso : SqLinked D) (ha : 4 ≤ a) (fit : a < (stem ++ D).length + 1) (m : ℕ) :
    ∃ out : Option Pat,
      Eiter a m (stem ++ D) = out.map (stem ++ ·) ∧
      Eiter (a + U.length) m (lay 0 U D) = out.map (lay 0 U) ∧
      ∀ Y, out = some Y → SqLinked Y := by
  induction m generalizing D with
  | zero => exact ⟨some D, rfl, rfl, fun Y e => Option.some.inj e ▸ iso⟩
  | succ m ih =>
    let t : Row × ℕ := ([a, (stem ++ D).length + 1, (stem ++ D).length + 2], 1)
    have e := extend_at_cut (pivot := 0) u v ha fit
    change Estep a (stem ++ D) = (Product.body D t).map (stem ++ D ++ ·) ∧
      Estep (a + U.length) (lay 0 U D) = (Product.body D t).map (fun W => lay 0 U (D ++ W)) at e
    simp only [Eiter, e.1, e.2]
    cases h : Product.body D t with
    | none => exact ⟨none, rfl, rfl, by simp⟩
    | some W =>
      have rt : RowAt ((stem ++ D).length + 1) t := by
        refine ⟨?_, le_rfl, rfl, rfl, Or.inl ⟨by decide, by decide⟩⟩
        simp only [t, Increasing, List.pairwise_cons, List.pairwise_nil, List.mem_cons, List.not_mem_nil, or_false]; omega
      have vt : Valid (stem ++ D ++ [t]) := valid_snoc v rt
      have caseCopy : copied (stem ++ D ++ [t]) = some (stem ++ (D ++ W)) := by
        rw [copy_stem vt (show 4 ≤ cutLo t from ha), h, Option.map_some, List.append_assoc]
      have validW := copied_valid vt caseCopy
      have ht : High t.1 := by
        intro x mx; simp only [t, List.mem_cons, List.not_mem_nil, or_false] at mx; rcases mx with rfl | rfl | rfl <;> omega
      have hW := copy_sqLinked vt ht (show 4 ≤ cutLo t from ha) iso h
      have k : a < (stem ++ (D ++ W)).length + 1 := by simp only [List.length_append] at fit ⊢; omega
      simpa only [Option.map_some, Option.bind_some, List.append_assoc] using
        ih validW (SqLinked.cat.mpr ⟨iso, hW⟩) k

private theorem sq_assemble {U V : Pat} {a b : O} (h : SqBlock U a) (k : SqBlock V b)
    (free : NoDel (lay 0 U V)) (rank : HasRankRaw (lay 0 U V) (a * b)) :
    SqBlock (layer 0 U V) (a * b) := by
  have sl : SqLinked (layer 0 U V) := SqLinked.cat.mpr ⟨h.linked, k.linked.relabel0 U.length⟩
  have st : Stable (stem ++ layer 0 U V) := sl.stable
  rw [as_layer] at free rank
  exact ⟨sl, ⟨as_layer ▸ lay_valid h.root.valid k.root.valid, st, free, _, rank⟩, rank⟩

private def SqPrev (U : Pat) (a : O) (P : Pat) : Prop :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, SqBlock W c → ∀ X, StepR rawStep X P → Reaches X (stem ++ W) →
    SqBlock (layer 0 U W) (a * c)

private theorem sq_build {U V : Pat} {a b : O} (h : SqBlock U a) (k : SqBlock V b)
    (ih : SqPrev U a (stem ++ V)) :
    SqBlock (layer 0 U V) (a * b) := by
  rcases nil_or_last V with rfl | ⟨D, t, rfl⟩
  · simpa [layer, relabel, hasRankRaw_unique k.rank SqBlock.unit.rank, mul_one] using h
  have v := k.root.valid
  rw [← List.append_assoc] at v
  have ht_form := k.linked t (by simp)
  cases ht_form with
  | @sq _ len l hi =>
    have hhi : High t.1 := fun x mx => by have := hi x mx; omega
    have lo : 4 ≤ cutLo t := by
      obtain ⟨s, l'⟩ := t
      simp only at len l hi
      obtain ⟨c, x, y, rfl⟩ := List.length_eq_three.mp len
      subst l'
      simpa [cutLo, fromEnd] using hi c (by simp)
    have c1 := copy_stem v lo
    have c2 := copy_lay (pivot := 0) h.root.valid v lo
    rw [← lay_snoc] at c2
    have hkd : ∀ {P : Pat}, 2 ≤ P.length → ∀ {r : Row × ℕ}, High r.1 → Raw.kind (P ++ [r]) = .M := by
      intro P hP r hr
      obtain ⟨s, l'⟩ := r
      rw [kind_concat (by omega)]
      have ne012 : s.take 3 ≠ [0, 1, 2] := by
        intro eq
        have z : 0 ∈ s.take 3 := by simp [eq]
        have := hr 0 (List.mem_of_mem_take z); omega
      simp [ne012]
    have tag1 : Raw.case (stem ++ D ++ [t]) = (if (Product.body D t).isNone then .del else .M) := by
      rw [Raw.case, if_neg (by simp; omega), c1]
      cases Product.body D t <;> simp [hkd (by simp; omega) hhi]
    have hhi' : High (mapRow (jump 0 U.length) t).1 := by
      intro x mx
      obtain ⟨q, mq, rfl⟩ := List.mem_map.mp mx
      exact keeps _ _ (hhi q mq)
    have tag2 : Raw.case (lay 0 U (D ++ [t])) = (if (Product.body D t).isNone then .del else .M) := by
      rw [lay_snoc, Raw.case, if_neg (by simp [lay]; omega), ← lay_snoc, c2]
      cases Product.body D t <;> simp [hkd (by simp [lay]; omega) hhi']
    have nd := k.root.free.here
    rw [← List.append_assoc, tag1] at nd
    have ne_none : ¬ (Product.body D t).isNone = true := by
      intro e; rw [if_pos e] at nd; contradiction
    rw [if_neg ne_none] at tag1 tag2
    cases hb : Product.body D t with
    | none => simp [hb] at ne_none
    | some W =>
      rw [hb, Option.map_some] at c1 c2
      have hW := copy_sqLinked v hhi lo (SqLinked.cat.mp k.linked).1 hb
      have slDW : SqLinked (D ++ W) := SqLinked.cat.mpr ⟨(SqLinked.cat.mp k.linked).1, hW⟩
      have slUDW : SqLinked (layer 0 U (D ++ W)) := SqLinked.cat.mpr ⟨h.linked, slDW.relabel0 U.length⟩
      have st1 : Stable (stem ++ D ++ W) := by rw [List.append_assoc]; exact slDW.stable
      have st2 : Stable (lay 0 U (D ++ W)) := by rw [as_layer]; exact slUDW.stable
      have m1 : M (stem ++ (D ++ [t])) = some (stem ++ (D ++ W)) := by
        rw [← List.append_assoc]
        have := M_of_triv c1 (fun r mr => st1 [] r mr)
        simpa [List.append_assoc] using this
      have m2 : M (lay 0 U (D ++ [t])) = some (lay 0 U (D ++ W)) := by
        exact M_of_triv c2 (fun r mr => st2 [] r mr)
      rw [List.append_assoc] at tag1
      obtain ⟨Q, hQ, rQ⟩ := rank_m tag1 k.rank
      rw [m1, Option.some.injEq] at hQ; subst Q
      have step0 : rawStep (stem ++ (D ++ [t])) 0 = some (stem ++ (D ++ W)) := by
        simp [rawStep, tag1, m1]
      have rDW : Root (stem ++ (D ++ W)) := k.root.step step0
      have res := ih ⟨slDW, rDW, rQ⟩ (stem ++ (D ++ W)) ⟨0, step0⟩ (.refl _)
      refine sq_assemble h k ?_ (.trans tag2 m2 (as_layer.symm ▸ res.rank))
      apply start (by rw [tag2]; decide)
      intro i X x
      by_cases di : i = 0
      · have w : lay 0 U (D ++ W) = X := by simpa [rawStep, tag2, di, m2] using x
        exact w ▸ (as_layer.symm ▸ res.root.free)
      · simp [rawStep, tag2, di] at x
  | @link w len hi =>
    obtain ⟨p, a0, b0, rfl⟩ := List.length_eq_three.mp len
    have vr := rowAt_last v
    have ph : 3 ≤ p := hi _ (by simp)
    have x0 : a0 = (stem ++ D).length + 1 := vr.own
    have y0 : b0 = (stem ++ D).length + 2 := vr.next
    have inc := vr.increasing
    have lt : p < (stem ++ D).length + 1 := by simp [Increasing, List.pairwise_cons, x0, y0] at inc; omega
    have teq : ([0, 1, 2] ++ [p, a0, b0], 3) = nodeRow p ((stem ++ D).length + 1) := by
      simp [x0, y0, nodeRow, show p ≠ 0 by omega]
    rw [teq] at k ⊢
    rcases ph.eq_or_lt with rfl | hp4
    · obtain ⟨c, j, rch⟩ := k.prefix
      have small : SqBlock (layer 0 U D) (a * c) := by
        cases rch with
        | refl => have := congrArg List.length (rfl : stem ++ (D ++ [nodeRow 3 ((stem ++ D).length + 1)]) = stem ++ D); simp at this
        | tail w e => exact ih j _ e w
      rw [hasRankRaw_unique k.rank j.first.rank, layer_node (by simp) le_rfl,
        show jump 0 U.length 3 = 3 from rfl, ← mul_assoc]
      exact small.first
    · obtain ⟨_, j, _⟩ := k.prefix
      obtain ⟨z, g⟩ := node_tags (pivot := 0) (U := U) (D := D) (by omega : 3 ≤ p) (by simp)
      obtain ⟨f, q, rfl, ef, rf⟩ := rank_lim z k.rank
      have sm : ∀ m, SqSame U (E (stem ++ (D ++ [nodeRow p ((stem ++ D).length + 1)])) (m + 1))
          (E (lay 0 U (D ++ [nodeRow p ((stem ++ D).length + 1)])) (m + 1)) := by
        intro m
        rw [← List.append_assoc, lay_node _ _ (by omega) (by simp), raised _ _ (by omega : 4 ≤ p),
          expand_node (by omega), expand_node (by omega)]
        obtain ⟨out, l1, l2, l3⟩ := sq_iterate_at_cut h.root.valid j.root.valid j.linked (by omega) lt (m + 1)
        exact sqSame_of_map l1 l2 l3
      have step_ih : ∀ m, ∃ R, E (lay 0 U (D ++ [nodeRow p ((stem ++ D).length + 1)])) (m + 1) = some R ∧
          NoDel R ∧ HasRankRaw R (a * f m) := by
        intro m
        have st : rawStep (stem ++ (D ++ [nodeRow p ((stem ++ D).length + 1)])) m = some (q m) := by
          simpa [rawStep, z] using ef m
        obtain ⟨W, hW, hG, slW⟩ := sm m (q m) (ef m)
        have rQ := k.root.step st
        have res := ih ⟨slW, hW ▸ rQ, hW ▸ rf m⟩ (q m) ⟨m, st⟩ (by rw [hW]; exact .refl _)
        exact ⟨lay 0 U W, hG, as_layer.symm ▸ res.root.free, as_layer.symm ▸ res.rank⟩
      choose R stepR safeR rankR using step_ih
      apply sq_assemble h k (limit_free g fun m => ⟨R m, stepR m, safeR m⟩)
      rw [Ordinal.mul_iSup]
      exact .lim _ R g stepR rankR

private theorem sq_accessible {U P : Pat} {a : O} (h : SqBlock U a) (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, SqBlock V b → Reaches P (stem ++ V) → SqBlock (layer 0 U V) (a * b) := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl =>
      apply sq_build h k
      intro W c q X e z
      exact ih X e q z
    | tail w e => exact ih _ e k w

theorem SqBlock.mul {U V : Pat} {a b : O} (h : SqBlock U a) (k : SqBlock V b) :
    SqBlock (layer 0 U V) (a * b) :=
  sq_accessible h (raw_calls_accessible k.rank) k (.refl _)

/-! ### `SqBlock.square_rank` and `SqLaw` for `sqRow` -/

theorem sq_at {j : ℕ} (g : 4 < j) : RowAt j (sqRow j) := by
  refine ⟨?_, le_rfl, rfl, rfl, Or.inl ⟨by decide, by decide⟩⟩
  simp [sqRow, Increasing, List.pairwise_cons]; omega

theorem sq_sqForm {j : ℕ} (g : 4 < j) : SqForm (sqRow j) :=
  .sq rfl rfl fun x mx => by
    simp only [sqRow, List.mem_cons, List.not_mem_nil, or_false] at mx
    rcases mx with rfl | rfl | rfl <;> omega

theorem sq_entry (d : ℕ) {k : ℕ} (l : k ≤ 4 + d) :
    apEntry (sqRow (4 + d)).1 1 k = some (jump 0 d k) := by
  change (if 4 + d < k then none else if k < 4 then some k else if k < 4 then
    (if k ∈ [4, 4 + d, 4 + d + 1] then some
      ([4, 4 + d, 4 + d + 1].getD ([4, 4 + d, 4 + d + 1].idxOf k + 1) 0) else none)
      else some (4 + d + k - 4)) = _
  rw [if_neg (by omega)]
  by_cases h : k < 4
  · rw [if_pos h]
    have hj : jump 0 d k = k := by simp [jump, sh]; split_ifs <;> omega
    rw [hj]
  · rw [if_neg h, if_neg h]
    have hj : jump 0 d k = k + d := by simp [jump, sh]; split_ifs <;> omega
    rw [hj]
    congr 1; omega

theorem sq_remap (d : ℕ) {r : Row × ℕ} (l : ∀ x ∈ r.1, x ≤ 4 + d) :
    remap (sqRow (4 + d)) r = some (mapRow (jump 0 d) r) := by
  have e : ap r.1 (sqRow (4 + d)).1 1 = some (r.1.map (jump 0 d)) := by
    change optMap (apEntry (sqRow (4 + d)).1 1) r.1 = _
    exact optMap_eq_map fun x h => sq_entry d (l x h)
  unfold remap
  rw [show (sqRow (4 + d)).2 = 1 from rfl, e]
  rfl

theorem square_copy {U : Pat} (v : Valid (stem ++ U)) (n : 0 < U.length) :
    copied (stem ++ U ++ [sqRow (slot U)]) = some (stem ++ layer 0 U U) := by
  have g : 4 < slot U := by rw [slot_eq]; omega
  have z : Valid (stem ++ U ++ [sqRow (slot U)]) := valid_snoc v (sq_at g)
  have b := valid_suffix_bounds (B := U) (U := stem) v rfl (show stem.length + 1 = 4 from rfl)
  rw [copy_stem z (by exact le_rfl), Product.body]
  have span : spanRows (stem ++ U) (sqRow (slot U)) = U := by
    change ((stem ++ U).drop stem.length).take (slot U - 4) = U
    rw [List.drop_left, slot_eq, Nat.add_sub_cancel_left, List.take_length]
  rw [span, slot_eq, optMap_eq_map (g := mapRow (jump 0 U.length)) (fun r m => sq_remap _ (b r m))]
  simp only [Option.map_some, layer, relabel, List.append_assoc]

theorem SqBlock.square_rank {U : Pat} {a : O} (h : SqBlock U a) (n : 0 < U.length) :
    SqBlock (U ++ [sqRow (slot U)]) (sq a) := by
  have g : 4 < slot U := by rw [slot_eq]; omega
  have k : SqBlock (layer 0 U U) (a * a) := h.mul h
  have cp := square_copy h.root.valid n
  have tag : Raw.case (stem ++ U ++ [sqRow (slot U)]) = .M := by
    have len : (stem ++ U ++ [sqRow (slot U)]).length ≠ 2 := by simp; omega
    rw [Raw.case, if_neg len, cp, if_neg (by simp)]
    exact kind_concat (q := stem ++ U) (s := [4, slot U, slot U + 1]) (l := 1) (by simp; omega)
  have step := M_of_triv cp (fun r m z => by simpa using k.root.stable [] r m z)
  have r := HasRankRaw.trans tag step k.rank
  have f : NoDel (stem ++ U ++ [sqRow (slot U)]) := by
    apply start (by rw [tag]; decide)
    intro i Q e
    by_cases t : i = 0
    · have eq : stem ++ layer 0 U U = Q := by
        simpa only [rawStep, tag, t, if_true, step, Option.some.injEq] using e
      exact eq ▸ k.root.free
    simp only [rawStep, tag, if_neg t, reduceCtorEq] at e
  rw [List.append_assoc] at f r
  refine ⟨SqLinked.cat.mpr ⟨h.linked, ?_⟩,
    ⟨by rw [← List.append_assoc]; exact valid_snoc h.root.valid (sq_at g),
     by rw [← List.append_assoc]; exact stable_append_unsuitable h.root.stable (by simp [suitable, sqRow]),
     f, _, r⟩, r⟩
  intro t m
  obtain rfl := List.mem_singleton.mp m
  exact sq_sqForm g

/-- Step law on `SqBlock`s (shift-equivariant, nonempty, rank-transforming, inflationary). -/
structure SqLaw (T : ℕ → Pat) (F : O → O) : Prop where
  shift : ∀ j, 4 < j → ∀ c, 4 < c → c ≤ j → ∀ d, liftAt c d (T j) = T (j + d)
  pos : ∀ j, 4 < j → 0 < (T j).length
  act : ∀ ⦃U x⦄, SqBlock U x → 0 < U.length → SqBlock (U ++ T (slot U)) (F x)
  infl : ∀ x, 1 < x → x ≤ F x

private theorem sq_sup_sub {f : ℕ → O} (hm : Monotone f) (g : ℕ → ℕ) (hg : ∀ n, n ≤ g n) :
    (⨆ n : ℕ, f (g n)) = ⨆ n : ℕ, f n :=
  le_antisymm
    (Ordinal.iSup_le fun n => Ordinal.le_iSup f (g n))
    (Ordinal.iSup_le fun n => (hm (hg n)).trans (Ordinal.le_iSup (fun k => f (g k)) n))

theorem SqLaw.iter_large {T : ℕ → Pat} {F : O → O} (s : SqLaw T F) {x : O} (h : 1 < x) :
    ∀ n, 1 < F^[n] x
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (s.iter_large h n).trans_le (s.infl _ (s.iter_large h n))

theorem SqLaw.iter_mono {T : ℕ → Pat} {F : O → O} (s : SqLaw T F) {x : O} (h : 1 < x) :
    Monotone (fun n => F^[n] x) :=
  monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact s.infl _ (s.iter_large h n)

theorem SqLaw.iterates {T : ℕ → Pat} {F : O → O} (s : SqLaw T F) {U : Pat} {x : O}
    (u : SqBlock U x) (l : 0 < U.length) :
    ∀ n, SqBlock (Product.sequence U (T (slot U)) n) (F^[n] x)
  | 0 => by simpa [sequence_zero] using u
  | n + 1 => by
    rw [Function.iterate_succ_apply', sequence_step, sequence_slot,
      s.shift _ (slot_gt l) _ (slot_gt l) le_rfl]
    have prev := s.iterates u l n
    have pos : 0 < (Product.sequence U (T (slot U)) n).length := by
      simp [Product.sequence]; omega
    exact s.act prev pos

theorem SqLaw.cap {T : ℕ → Pat} {F : O → O} (s : SqLaw T F) :
    SqLaw (cap T) (lim F) where
  shift j g c hc cj d := by
    have e := s.shift j g c hc cj d
    have len : (T (j + d)).length = (T j).length := by rw [← e, Above.lift_len]
    unfold cap
    rw [len, lift_append, e, lift_node hc cj (by omega) d,
      show j + d + (T j).length = j + (T j).length + d by omega]
  pos j _ := by unfold cap; simp
  act U x u l := by
    have p := s.pos _ (slot_gt l)
    have hx : 1 < x := by
      have v : HasRankRaw stem 1 := leaf_solid.rank
      have e := prefix_gap u.root.valid u.root.stable u.root.free u.rank v
        (List.prefix_append ..) (by simp) (by simp [l])
      exact lt_of_lt_of_le (lt_add_one _) e
    have a := SqBlock.close (U := U) (V := T (slot U))
      (g := fun n => F^[2 ^ (n + 1)] x) (a := F x) (s.act u l) p
      (fun n => s.iterates u l (2 ^ (n + 1)))
    have e : (⨆ n : ℕ, F^[2 ^ (n + 1)] x) = lim F x :=
      sq_sup_sub (s.iter_mono hx) (fun n => 2 ^ (n + 1))
        (fun n => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))
    rw [e, ← cap_at] at a
    exact a
  infl x h := (s.infl x h).trans (le_lim F x)

theorem SqLaw.caps {T : ℕ → Pat} {F : O → O} (s : SqLaw T F) :
    ∀ n, SqLaw (cap^[n] T) (lim^[n] F)
  | 0 => s
  | n + 1 => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact (s.caps n).cap

theorem SqLaw.lap {T : ℕ → Pat} {F : O → O} (s : SqLaw T F) :
    SqLaw (lap T) (Lim F) where
  shift j g c hc cj d := by
    have e := s.shift j g c hc cj d
    have len : (T (j + d)).length = (T j).length := by rw [← e, Above.lift_len]
    unfold lap
    rw [len, lift_append, lift_append, e, lift_node hc cj (by omega) d,
      lift_node hc (by omega) (by omega) d,
      show j + d + (T j).length = j + (T j).length + d by omega,
      show j + (T j).length + 1 + d = j + (T j).length + d + 1 by omega]
  pos j _ := by unfold lap; simp
  act U x u l := by
    have p := s.pos _ (slot_gt l)
    have a := SqBlock.close (U := U ++ T (slot U))
      (V := [nodeRow (slot U) (slot U + (T (slot U)).length)])
      (g := fun n => (lim^[2 ^ (n + 1)] F) x) (a := lim F x)
      (by rw [List.append_assoc]; exact s.cap.act u l) (by simp)
      (fun n => by rw [lap_seq l p]; exact (s.caps _).act u l)
    have e : (⨆ n : ℕ, (lim^[2 ^ (n + 1)] F) x) = Lim F x :=
      sq_sup_sub (lims_mono F x) (fun n => 2 ^ (n + 1))
        (fun n => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)))
    rw [e] at a
    have r : closeAt (U ++ T (slot U)) [nodeRow (slot U) (slot U + (T (slot U)).length)] =
        U ++ lap T (slot U) := by
      unfold closeAt lap
      simp only [slot_add, List.append_assoc, List.length_append, List.length_singleton, ← Nat.add_assoc]
    rwa [r] at a
  infl x h := (s.infl x h).trans (Ordinal.le_iSup (fun n : ℕ => (lim^[n] F) x) 0)

theorem law_sq : SqLaw (fun j => [sqRow j]) sq where
  shift j _ c hc cj d := by
    have a := sh_low (d := d) hc
    have b := sh_up (d := d) cj
    have e := sh_up (d := d) (show c ≤ j + 1 by omega)
    simp only [liftAt, sqRow, List.map_cons, List.map_nil, mapRow, a, b, e]
    congr 3; omega
  pos _ _ := by simp
  act _ _ u l := SqBlock.square_rank u l
  infl x h := by
    change x ≤ x * x
    simpa only [mul_one] using mul_le_mul_right h.le x

theorem one_sqBlock : SqBlock oneRow (ω : O) := by
  refine ⟨?_, one_block.root, one_block.rank⟩
  intro r mr
  obtain rfl := List.mem_singleton.mp mr
  exact SqForm.link (w := [3, 4, 5]) rfl (by intro x mx; simp at mx; omega)

/-! ### Exact ordinal values for iterated closings of `sq` -/

theorem sq_iter (x : O) (n : ℕ) : sq^[n] x = x ^ ((2 ^ n : ℕ) : O) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change x ^ ((2 ^ n : ℕ) : O) * x ^ ((2 ^ n : ℕ) : O) = _
    rw [← opow_add, ← Nat.cast_add, Nat.pow_succ, Nat.mul_two]

theorem lim_sq {x : O} (h : 1 < x) : lim sq x = x ^ (ω : O) := by
  unfold lim
  rw [iSup_congr (sq_iter x)]
  have mono : Monotone (fun n : ℕ => x ^ (n : O)) :=
    fun _ _ hle => (isNormal_opow h).monotone (by exact_mod_cast hle)
  have e : (⨆ n : ℕ, x ^ ((2 ^ n : ℕ) : O)) = ⨆ n : ℕ, x ^ (n : O) :=
    sq_sup_sub mono (fun n => 2 ^ n) (fun n => (Nat.lt_two_pow_self).le)
  rw [e, ← (isNormal_opow h).map_iSup bddAbove_of_small, iSup_natCast]

theorem sq_caps_iter {a x : O} (hx : 1 < x) (ha : 1 < a)
    (F : O → O) (hF : ∀ y, 1 < y → F y = y ^ a) :
    ∀ n : ℕ, F^[n] x = x ^ (a ^ (n : O))
  | 0 => by simp
  | n + 1 => by
    have ih := sq_caps_iter hx ha F hF n
    have pos : (0 : O) < a ^ (n : O) := opow_pos _ (zero_lt_one.trans ha)
    have gt1 : 1 < F^[n] x := by
      rw [ih]
      exact one_lt_opow.mpr ⟨hx, pos.ne'⟩
    rw [Function.iterate_succ_apply', hF _ gt1, ih, ← opow_mul, Nat.cast_succ, opow_add_one]

theorem sq_caps (n : ℕ) {x : O} (hx : 1 < x) :
    (lim^[n + 1] sq) x = x ^ ((ω : O) ^ ((ω : O) ^ (n : O))) := by
  induction n generalizing x with
  | zero =>
    change lim sq x = _
    simpa only [Nat.cast_zero, opow_zero, opow_one] using lim_sq hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have ha : (1 : O) < (ω : O) ^ ((ω : O) ^ (n : O)) :=
      one_lt_opow.mpr ⟨one_lt_omega0, (opow_pos _ omega0_pos).ne'⟩
    have iter := sq_caps_iter hx ha (lim^[n + 1] sq) (fun _ hy => ih hy)
    change (⨆ k : ℕ, (lim^[n + 1] sq)^[k] x) = _
    rw [iSup_congr iter, ← (isNormal_opow hx).map_iSup bddAbove_of_small,
      ← (isNormal_opow ha).map_iSup bddAbove_of_small, iSup_natCast,
      ← opow_mul, Nat.cast_succ, opow_add_one]

theorem sq_lap_omega : Lim sq (ω : O) = (ω : O) ^ ((ω : O) ^ ((ω : O) ^ (ω : O))) := by
  have e : Lim sq (ω : O) = ⨆ n : ℕ, (ω : O) ^ ((ω : O) ^ ((ω : O) ^ (n : O))) := by
    unfold Lim
    rw [← sq_sup_sub (lims_mono sq (ω : O)) (fun n => n + 1) (fun n => by omega)]
    exact iSup_congr fun n => sq_caps n one_lt_omega0
  rw [e, ← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
    ← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,
    ← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small, iSup_natCast]

theorem sq_lap_lt_eps0 : (ω : O) ^ ((ω : O) ^ ((ω : O) ^ (ω : O))) < ε_ 0 := by
  have h1 : (ω : O) < ε_ 0 := omega0_lt_epsilon 0
  have step : ∀ y : O, y < ε_ 0 → (ω : O) ^ y < ε_ 0 := fun y hy => by
    calc (ω : O) ^ y < (ω : O) ^ ε_ 0 := (isNormal_opow one_lt_omega0).strictMono hy
      _ = ε_ 0 := omega0_opow_epsilon 0
  exact step _ (step _ (step _ h1))

/-! ### The 6-row vs 7-row counterexample pair `(P1, P2)` -/

/-- 6-row limit tape: `S (0,1,2,3,4,5)/3 (3,4,5,6)/1 (0,1,2,5,6,7)/3`, rank `ε₀`. -/
def U1 : Pat := stem ++ oneRow
def D1 : Pat := [BOGainMultiplication.stub 5]
def P1 : Pat := U1 ++ D1 ++ [nodeRow 5 6]

/-- 7-row limit tape: `S (0,1,2,3,4,5)/3 (4,5,6)/1 (0,1,2,5,6,7)/3 (0,1,2,6,7,8)/3`,
    rank `ω^(ω^(ω^ω)) < ε₀`. -/
def U2 : Pat := stem ++ oneRow ++ [sqRow 5]
def D2 : Pat := [nodeRow 5 6]
def P2 : Pat := U2 ++ D2 ++ [nodeRow 6 7]

theorem P1_rank : P1.length = 6 ∧ Valid P1 ∧ Raw.case P1 = .limit ∧ HasRankRaw P1 (ε_ 0) := by
  have h := law_self.cap.act one_block (by decide)
  rw [lim_self le_rfl, end_omega] at h
  have eq : stem ++ (oneRow ++ cap (fun j => [BOGainMultiplication.stub j]) (slot oneRow)) = P1 := by
    decide
  rw [eq] at h
  exact ⟨rfl, h.root.valid, by decide, h.rank⟩

theorem P2_rank :
    P2.length = 7 ∧ Valid P2 ∧ Raw.case P2 = .limit ∧
    HasRankRaw P2 ((ω : O) ^ ((ω : O) ^ ((ω : O) ^ (ω : O)))) := by
  have h := law_sq.lap.act one_sqBlock (by decide)
  rw [sq_lap_omega] at h
  have eq : stem ++ (oneRow ++ lap (fun j => [sqRow j]) (slot oneRow)) = P2 := by
    decide
  rw [eq] at h
  exact ⟨rfl, h.root.valid, by decide, h.rank⟩

theorem sp_sp_omega : sp (sp (ω : O)) = (ω : O) ^ ((ω : O) ^ (ω : O)) := by
  change ((ω : O) ^ (ω : O)) ^ ((ω : O) ^ (ω : O)) = _
  rw [← opow_mul]
  congr 1
  calc (ω : O) * (ω : O) ^ (ω : O)
      = (ω : O) ^ (1 : O) * (ω : O) ^ (ω : O) := by rw [opow_one]
    _ = (ω : O) ^ ((1 : O) + (ω : O)) := (opow_add (ω : O) 1 (ω : O)).symm
    _ = (ω : O) ^ (ω : O) := by rw [one_add_omega0]

theorem P1_copies :
    HasRankRaw (U1 ++ copies 5 D1 0) (ω : O) ∧
    HasRankRaw (U1 ++ copies 5 D1 1) ((ω : O) ^ (ω : O)) ∧
    HasRankRaw (U1 ++ copies 5 D1 2) ((ω : O) ^ ((ω : O) ^ (ω : O))) := by
  have h0 : HasRankRaw (stem ++ oneRow) (ω : O) := one_block.rank
  have h1 := law_self.iterates one_block (by decide) 1
  have h2 := law_self.iterates one_block (by decide) 2
  have eq0 : U1 ++ copies 5 D1 0 = stem ++ oneRow := by decide
  have eq1 : U1 ++ copies 5 D1 1 = stem ++ Product.sequence oneRow [BOGainMultiplication.stub (slot oneRow)] 1 := by
    decide
  have eq2 : U1 ++ copies 5 D1 2 = stem ++ Product.sequence oneRow [BOGainMultiplication.stub (slot oneRow)] 2 := by
    decide
  refine ⟨eq0 ▸ h0, eq1 ▸ h1.rank, ?_⟩
  rw [eq2]
  have r2 := h2.rank
  change HasRankRaw _ (sp (sp (ω : O))) at r2
  rwa [sp_sp_omega] at r2

theorem P2_copies :
    HasRankRaw (U2 ++ copies 6 D2 0) ((ω : O) * (ω : O)) ∧
    HasRankRaw (U2 ++ copies 6 D2 1) ((ω : O) ^ (ω : O)) ∧
    HasRankRaw (U2 ++ copies 6 D2 2) ((ω : O) ^ ((ω : O) ^ (ω : O))) := by
  have h0 := (law_sq.caps 0).act one_sqBlock (by decide)
  have h1 := (law_sq.caps 1).act one_sqBlock (by decide)
  have h2 := (law_sq.caps 2).act one_sqBlock (by decide)
  have eq0 : U2 ++ copies 6 D2 0 = stem ++ (oneRow ++ (cap^[0] (fun j => [sqRow j])) (slot oneRow)) := by
    decide
  have eq1 : U2 ++ copies 6 D2 1 = stem ++ (oneRow ++ (cap^[1] (fun j => [sqRow j])) (slot oneRow)) := by
    decide
  have eq2 : U2 ++ copies 6 D2 2 = stem ++ (oneRow ++ (cap^[2] (fun j => [sqRow j])) (slot oneRow)) := by
    decide
  refine ⟨eq0 ▸ h0.rank, ?_, ?_⟩
  · rw [eq1]
    have r1 := h1.rank
    simpa only [Function.iterate_one, lim_sq one_lt_omega0] using r1
  · rw [eq2]
    have r2 := h2.rank
    have v2 : (lim^[2] sq) (ω : O) = (ω : O) ^ ((ω : O) ^ (ω : O)) := by
      simpa only [Nat.cast_one, opow_one] using sq_caps 1 one_lt_omega0
    rwa [v2] at r2

/-- **Refutation of `N:one-copy` §3**: There is no function `f : O → O → O` that recovers
    `rank P` from the 1-copy and 2-copy ranks `(x₁, x₂)` of a valid limit tape
    `P = U ++ D ++ [nodeRow b (b + D.length)]` with `b = U.length + 1`. -/
theorem refute_one_copy_section3 :
    ¬ ∃ f : O → O → O,
      ∀ (P U D : Pat) (b : ℕ) (x x1 x2 : O),
        Valid P → Raw.case P = .limit →
        P = U ++ D ++ [nodeRow b (b + D.length)] →
        b = U.length + 1 →
        HasRankRaw (U ++ copies b D 1) x1 →
        HasRankRaw (U ++ copies b D 2) x2 →
        HasRankRaw P x → x = f x1 x2 := by
  rintro ⟨f, hf⟩
  have h1 := hf P1 U1 D1 5 (ε_ 0) ((ω : O) ^ (ω : O)) ((ω : O) ^ ((ω : O) ^ (ω : O)))
    P1_rank.2.1 P1_rank.2.2.1 rfl rfl P1_copies.2.1 P1_copies.2.2 P1_rank.2.2.2
  have h2 := hf P2 U2 D2 6 ((ω : O) ^ ((ω : O) ^ ((ω : O) ^ (ω : O))))
    ((ω : O) ^ (ω : O)) ((ω : O) ^ ((ω : O) ^ (ω : O)))
    P2_rank.2.1 P2_rank.2.2.1 rfl rfl P2_copies.2.1 P2_copies.2.2 P2_rank.2.2.2
  exact sq_lap_lt_eps0.ne (h2.trans h1.symm)

/-! ## Part 2: Formalization of `N:one-copy` §1 (finite-rank counterexample) -/

/-- `S (3,4,5)/1`: valid tape of rank 2. -/
def V1_fin : Pat := stem ++ [([3, 4, 5], 1)]
/-- `S (0,1,2,4,5)/2`: valid tape of rank 2. -/
def V2_fin : Pat := stem ++ [([0, 1, 2, 4, 5], 2)]
/-- Shared 1-row suffix `(4,5,6)/1`. -/
def D_fin : Pat := [([4, 5, 6], 1)]

private theorem rank_base : HasRankRaw base 0 := .zero (by decide)

private theorem rank_stem : HasRankRaw stem 1 := by
  have h := HasRankRaw.succ (p := stem) (by decide) (by change HasRankRaw base 0; exact rank_base)
  rwa [zero_add] at h

theorem V2_fin_rank : Valid V2_fin ∧ HasRankRaw V2_fin 2 := by
  refine ⟨valid_iff_syntax.mpr (by decide), ?_⟩
  have h := HasRankRaw.succ (p := V2_fin) (by decide) (by change HasRankRaw stem 1; exact rank_stem)
  rwa [one_add_one_eq_two] at h

theorem V1_fin_rank : Valid V1_fin ∧ HasRankRaw V1_fin 2 := by
  refine ⟨valid_iff_syntax.mpr (by decide), ?_⟩
  exact HasRankRaw.trans (by decide) (show M V1_fin = some V2_fin by decide) V2_fin_rank.2

theorem V2_fin_D_rank : Valid (V2_fin ++ D_fin) ∧ HasRankRaw (V2_fin ++ D_fin) 3 := by
  refine ⟨valid_iff_syntax.mpr (by decide), ?_⟩
  let Q := V2_fin ++ [([0, 1, 2, 5, 6], 2)]
  have r3 : HasRankRaw Q 3 := by
    have h := HasRankRaw.succ (p := Q) (by decide) (by change HasRankRaw V2_fin 2; exact V2_fin_rank.2)
    rwa [show (2 : O) + 1 = 3 by norm_num] at h
  exact HasRankRaw.trans (by decide) (show M (V2_fin ++ D_fin) = some Q by decide) r3

theorem V1_fin_D_rank : Valid (V1_fin ++ D_fin) ∧ HasRankRaw (V1_fin ++ D_fin) 4 := by
  refine ⟨valid_iff_syntax.mpr (by decide), ?_⟩
  let Q1 := V1_fin ++ [([3, 5, 6], 1)]
  let Q2 := V1_fin ++ [([0, 1, 2, 5, 6], 2), ([5, 6, 7], 1)]
  let Q3 := V1_fin ++ [([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2)]
  let Q2' := V1_fin ++ [([0, 1, 2, 5, 6], 2)]
  have r3 : HasRankRaw Q2' 3 := by
    have h := HasRankRaw.succ (p := Q2') (by decide) (by change HasRankRaw V1_fin 2; exact V1_fin_rank.2)
    rwa [show (2 : O) + 1 = 3 by norm_num] at h
  have r4 : HasRankRaw Q3 4 := by
    have h := HasRankRaw.succ (p := Q3) (by decide) (by change HasRankRaw Q2' 3; exact r3)
    rwa [show (3 : O) + 1 = 4 by norm_num] at h
  have rQ2 : HasRankRaw Q2 4 :=
    HasRankRaw.trans (by decide) (show M Q2 = some Q3 by decide) r4
  have rQ1 : HasRankRaw Q1 4 :=
    HasRankRaw.trans (by decide) (show M Q1 = some Q2 by decide) rQ2
  exact HasRankRaw.trans (by decide) (show M (V1_fin ++ D_fin) = some Q1 by decide) rQ1

/-- **Formalization of `N:one-copy` §1 (finite rank)**:
    `V1_fin` and `V2_fin` both have rank `2`, yet appending the same 1-row suffix `D_fin`
    produces valid tapes of different ranks (`4 ≠ 3`). -/
theorem one_copy_section1_finite :
    Valid V1_fin ∧ Valid V2_fin ∧
    HasRankRaw V1_fin 2 ∧ HasRankRaw V2_fin 2 ∧
    Valid (V1_fin ++ D_fin) ∧ Valid (V2_fin ++ D_fin) ∧
    HasRankRaw (V1_fin ++ D_fin) 4 ∧ HasRankRaw (V2_fin ++ D_fin) 3 ∧
    (4 : O) ≠ 3 :=
  ⟨V1_fin_rank.1, V2_fin_rank.1, V1_fin_rank.2, V2_fin_rank.2,
   V1_fin_D_rank.1, V2_fin_D_rank.1, V1_fin_D_rank.2, V2_fin_D_rank.2, by norm_num⟩

/-! ## Part 3: Positive rank-invariance for `N:one-copy` §2 (`old ⊆ {0,1,2}` and `nodeRow 3`) -/

/-- For any `Isolated` suffix `D` (external entries `≤ 2`), `rank (inflate U D)` depends
    only on `rank U` (and `rank (base ++ D)`). -/
theorem section2_isolated_rank_invariance {U1 U2 D : Pat} {x a : O}
    (u1 : Valid U1) (su1 : Stable U1) (r1 : HasRankRaw U1 x)
    (u2 : Valid U2) (su2 : Stable U2) (r2 : HasRankRaw U2 x)
    (vd : Valid (base ++ D)) (iso : Isolated D) (rd : HasRankRaw (base ++ D) a) :
    HasRankRaw (inflate U1 D) (x + a) ∧ HasRankRaw (inflate U2 D) (x + a) :=
  ⟨add_isolated u1 su1 vd iso r1 rd, add_isolated u2 su2 vd iso r2 rd⟩

/-- For `nodeRow 3` (external entries `≤ 3`) appended to any nonempty valid stable `Isolated`
    block `B` after `base`, `rank (omegaPointer B)` depends only on `rank (base ++ B)`. -/
theorem section2_omega_pointer_rank_invariance {B1 B2 : Pat} {x : O}
    (p1 : 0 < B1.length) (v1 : Valid (base ++ B1)) (s1 : Stable (base ++ B1))
    (i1 : Isolated B1) (r1 : HasRankRaw (base ++ B1) x)
    (p2 : 0 < B2.length) (v2 : Valid (base ++ B2)) (s2 : Stable (base ++ B2))
    (i2 : Isolated B2) (r2 : HasRankRaw (base ++ B2) x) :
    HasRankRaw (omegaPointer B1) (x * ω) ∧ HasRankRaw (omegaPointer B2) (x * ω) :=
  ⟨omega_pointer_rank p1 v1 s1 i1 r1, omega_pointer_rank p2 v2 s2 i2 r2⟩

end LogicUnity.CrossRepo.GeminiCrossRootOneCopy

#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.SqBlock.mul
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.law_sq
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.sq_lap_omega
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.sq_lap_lt_eps0
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.P1_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.P2_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.P1_copies
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.P2_copies
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.refute_one_copy_section3
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.one_copy_section1_finite
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.section2_isolated_rank_invariance
#print axioms LogicUnity.CrossRepo.GeminiCrossRootOneCopy.section2_omega_pointer_rank_invariance

