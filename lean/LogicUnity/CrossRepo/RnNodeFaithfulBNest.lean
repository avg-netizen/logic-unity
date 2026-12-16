import LogicUnity.CrossRepo.RnNodeFaithfulB
import LogicUnity.CrossRepo.RnDepthTwoBound
import LogicUnity.CrossRepo.RnRootPower
import LogicUnity.CrossRepo.RnSharedExactCover

/-!
# Nesting the init inside the pair restores faithfulness with the limit-row sources

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-NODE-FAITHFUL-B-draft.md`.

`RnNodeFaithfulB.not_faithful_limitRow`: under `E`, the B(j) key `repeated 0 j` (rank `ε_j`)
lands above `σ`, the limit-row source `source k` (rank `ε_{ω^k}`) at `B(k) < σ`. The cause
is the layout of a unit's **init**: `lay (unit i l)` puts the pair `s <₂ t` first and the
init after `t`, still reached by `s`. For the iterated init of `repeated 0 j` this makes
`s₀` reach the limit target of a later pair, which saturates every sibling diagram.

**The modification** (`lay'`, `E' x := layCode' (lay' (N x))`; `N` unchanged): lay a unit
`unit i l` as `s, init, t, limit forest`, with `s <₂ t` and `s` reaching all of it. The init
now sits *inside* the pair. Nothing else changes:

* `lay'_conv`, `E'_value_eq`: on terms whose units all have empty init (`InitFree`) the new
  code has the same relations, hence the same value. This covers the normal forms of all of
  `Frag` and of the limit-row sources (`E'_frag_value`, `E'_limitRow_value`).
* `N (repeated 0 j)` now lays out as a root over a **depth-(j+1) `<₂`-nest**
  (`relN1`, `relN2`). Its value `v'(j)` satisfies `ε_j ≤ T(j) ≤ v'(j) < B(1)`
  (`eps_le_E'_repeated`, `E'_repeated_lt_B_one`: A-R1073/1076's nest top `T(j)`, and the
  nest lemma inside the `B(1)`-pair), strictly increasing in `j` (`E'_repeated_strictMono`).
* **`faithfulNest`** (`_le`, `_eq`): `E'` is rank-faithful on
  `Frag ∪ {repeated 0 j | j ≥ 1} ∪ {source k | k ≥ 1}`.
-/

namespace LogicUnity.CrossRepo.RnNodeFaithfulBNest

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnKruskalCover
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnNodeFaithful
open LogicUnity.CrossRepo.RnNodeFaithfulFragment
open LogicUnity.CrossRepo.RnNodeFaithfulOrder
open LogicUnity.CrossRepo.RnNodeFaithfulB
open LogicUnity.CrossRepo.RnLimitIterationSource (repeated enclose first_repeated_value
  repeated_strictMono repeated_lt_next_limitRow finite_root_lt_repeated)
open Proofs.N61

/-! ### The nested-init layout -/

/-- A layout point: its row-one span and its row-two target offset (`0`: no pair). -/
abbrev Lay' := List (ℕ × ℕ)

def sp' (L : Lay') (i : ℕ) : ℕ := (L.getD i (0, 0)).1
def tg' (L : Lay') (i : ℕ) : ℕ := (L.getD i (0, 0)).2

/-- **The modified layout**: a unit is `s, init, t, limit forest`, `s` reaching all of it and
`s <₂ t`; a child node is as before. -/
def lay' : U → Lay'
  | .nil => []
  | .child i c => lay' i ++ ((lay' c).length, 0) :: lay' c
  | .unit i l => ((lay' i).length + 1 + (lay' l).length, (lay' i).length + 1) ::
      (lay' i ++ (0, 0) :: lay' l)

def R1' (L : Lay') (i j : ℕ) : Prop := i ≤ j ∧ j ≤ i + sp' L i
def R2' (L : Lay') (i j : ℕ) : Prop := i = j ∨ (0 < tg' L i ∧ j = i + tg' L i)

instance (L : Lay') (i j : ℕ) : Decidable (R1' L i j) :=
  inferInstanceAs (Decidable (i ≤ j ∧ j ≤ i + sp' L i))
instance (L : Lay') (i j : ℕ) : Decidable (R2' L i j) :=
  inferInstanceAs (Decidable (i = j ∨ (0 < tg' L i ∧ j = i + tg' L i)))

def layCode' (L : Lay') : ℕ :=
  encodeMatrix 2 L.length (fun r i j =>
    if r = 1 then decide (R1' L i j) else decide (R2' L i j))

/-- The modified encoder: same normal form `N`, nested-init layout. -/
def E' (x : U) : ℕ := layCode' (lay' (N x))

theorem layCode'_size (L : Lay') : size (layCode' L) = L.length := size_encodeMatrix _ _ _

theorem layCode'_one {L : Lay'} {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    rel (layCode' L) 1 i j ↔ R1' L i j := by
  rw [layCode', rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]; simp

theorem layCode'_two {L : Lay'} {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    rel (layCode' L) 2 i j ↔ R2' L i j := by
  rw [layCode', rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]; simp

/-! ### On init-free terms nothing changes -/

def cv (p : ℕ × K) : ℕ × ℕ := (p.1, if p.2 = .src then 1 else 0)

def conv (L : Lay) : Lay' := L.map cv

/-- Every unit has an empty init. -/
def InitFree : U → Prop
  | .nil => True
  | .child i c => InitFree i ∧ InitFree c
  | .unit i l => i = .nil ∧ InitFree l

theorem lay'_conv : ∀ {x : U}, InitFree x → lay' x = conv (lay x)
  | .nil, _ => rfl
  | .child i c, ⟨hi, hc⟩ => by
    simp [lay', lay, conv, lay'_conv hi, lay'_conv hc, cv]
  | .unit i l, ⟨hi, hl⟩ => by
    subst hi
    simp [lay', lay, conv, lay'_conv hl, cv]
    omega

theorem getD_conv (L : Lay) (i : ℕ) : (conv L).getD i (0, 0) = cv (L.getD i (0, .node)) := by
  simp only [conv, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> simp [cv]

theorem rel_conv (L : Lay) {r i j : ℕ} (hr : r = 1 ∨ r = 2) (hi : i < L.length)
    (hj : j < L.length) : rel (layCode' (conv L)) r i j ↔ rel (layCode L) r i j := by
  have hl : (conv L).length = L.length := List.length_map _
  rcases hr with rfl | rfl
  · rw [layCode'_one (hl ▸ hi) (hl ▸ hj), layCode_one hi hj]
    unfold R1' R1 sp' sp
    rw [getD_conv]; rfl
  · rw [layCode'_two (hl ▸ hi) (hl ▸ hj), layCode_two hi hj]
    unfold R2' R2 tg' kd
    rw [getD_conv]
    dsimp only [cv]
    by_cases h : (L.getD i (0, K.node)).2 = K.src
    · rw [if_pos h]
      exact ⟨fun h' => h'.imp_right (fun h'' => ⟨h, h''.2⟩),
        fun h' => h'.imp_right (fun h'' => ⟨Nat.one_pos, h''.2⟩)⟩
    · rw [if_neg h]
      constructor
      · rintro (e | ⟨h0, -⟩)
        · exact Or.inl e
        · omega
      · rintro (e | ⟨h', -⟩)
        · exact Or.inl e
        · exact absurd h' h

theorem pattern_of_rel {c d : ℕ} (hc : pattern 2 c) (hs : size c = size d)
    (h : ∀ r, (r = 1 ∨ r = 2) → ∀ i < size c, ∀ j < size c, (rel c r i j ↔ rel d r i j)) :
    pattern 2 d := by
  have e : ∀ r ≤ 2, ∀ i < size c, ∀ j < size c, (rel c r i j ↔ rel d r i j) := by
    intro r hr i hi j hj
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | hr' | hr'
    · simp [rel]
    · exact h r (Or.inl hr') i hi j hj
    · exact h r (Or.inr hr') i hi j hj
  refine ⟨hs ▸ hc.1, ?_⟩
  intro k hk x hx y hy z hz
  rw [← hs] at hx hy hz
  obtain ⟨a1, a2, a3, a4⟩ := hc.2 k hk x hx y hy z hz
  refine ⟨(e _ (by omega) x hx x hx).1 a1, fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
  · exact (e _ (by omega) x hx y hy).1 (a2 ((e _ (by omega) x hx y hy).2 h1))
  · exact (e _ (by omega) x hx z hz).1
      (a3 ((e _ (by omega) x hx y hy).2 h1) ((e _ (by omega) y hy z hz).2 h2))
  · exact (e _ (by omega) x hx y hy).1
      (a4 ((e _ (by omega) x hx y hy).2 h1) ((e _ (by omega) y hy z hz).2 h2)
        ((e _ (by omega) x hx z hz).2 h3))

/-- **The modification is invisible on init-free normal forms.** -/
theorem E'_value_eq {x : U} (hx : x ≠ .nil) (h : InitFree (N x)) :
    canonicalValue 2 (E' x) = canonicalValue 2 (E x) := by
  have hc := E_pattern hx
  have hs : size (E x) = size (E' x) := by
    rw [E', E, nodeCode, layCode_size, layCode'_size, lay'_conv h, conv, List.length_map]
  have hrel : ∀ r, (r = 1 ∨ r = 2) → ∀ i < size (E x), ∀ j < size (E x),
      (rel (E x) r i j ↔ rel (E' x) r i j) := by
    intro r hr i hi j hj
    rw [E, nodeCode, layCode_size] at hi hj
    rw [E', lay'_conv h, rel_conv _ hr hi hj]; rfl
  have hd := pattern_of_rel hc hs hrel
  exact (value_eq_of_rel hc hd hs hrel).symm

theorem InitFree_rep {x c : U} (hx : InitFree x) (hc : InitFree c) :
    ∀ n, InitFree (U.rep n x c)
  | 0 => hx
  | n + 1 => ⟨InitFree_rep hx hc n, hc⟩

theorem InitFree_blocks : ∀ k, InitFree (blocks k)
  | 0 => trivial
  | k + 1 => ⟨InitFree_blocks k, rfl, trivial⟩

theorem rep_ne_nil {y : U} (hy : y ≠ .nil) (c : U) : ∀ n, U.rep n y c ≠ .nil
  | 0 => hy
  | _ + 1 => by simp [U.rep]

theorem frag_N_ne_nil {x : U} (hx : Frag x) : N x ≠ .nil := by
  rcases hx with ⟨ms, n, hms, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨ms, n, hms, rfl⟩
  · rw [N_source]
    obtain ⟨k, hk⟩ : ∃ k, ms.length = k + 1 :=
      ⟨ms.length - 1, by have := List.length_pos_iff.mpr hms; omega⟩
    rw [hk]; exact rep_ne_nil (by simp [blocks]) _ n
  · rw [N_aSource]; simp
  · rw [N_rootedSource hms]; exact rep_ne_nil (by simp) _ n

theorem frag_ne_nil {x : U} (hx : Frag x) : x ≠ .nil := by
  rintro rfl; exact frag_N_ne_nil hx rfl

theorem frag_initFree {x : U} (hx : Frag x) : InitFree (N x) := by
  rcases hx with ⟨ms, n, hms, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨ms, n, hms, rfl⟩
  · rw [N_source]; exact InitFree_rep (c := .nil) (InitFree_blocks _) trivial n
  · rw [N_aSource]
    exact ⟨trivial, InitFree_rep (x := .unit .nil .nil) (c := .nil) ⟨rfl, trivial⟩ trivial n⟩
  · rw [N_rootedSource hms]
    exact InitFree_rep (x := .child .nil (blocks _)) (c := .nil) ⟨trivial, InitFree_blocks _⟩
      trivial n

theorem E'_frag_value {x : U} (hx : Frag x) :
    canonicalValue 2 (E' x) = canonicalValue 2 (E x) :=
  E'_value_eq (frag_ne_nil hx) (frag_initFree hx)

theorem E'_limitRow_value (k : ℕ) :
    canonicalValue 2 (E' (RnLimitRowCode.source k)) = RnLimitRowCode.value k := by
  rw [E'_value_eq (by simp [RnLimitRowCode.source]) (by
    rw [N_limitRow]
    exact ⟨trivial, rfl, InitFree_rep (x := .nil) (c := .nil) trivial trivial k⟩),
    E_limitRow_value]

/-! ### The B(j) keys become `<₂`-nests -/

theorem lay'_pairs_length : ∀ m : ℕ, (lay' (pairs m)).length = 2 * m
  | 0 => rfl
  | m + 1 => by
    simp only [pairs, lay', List.length_cons, List.length_append, List.length_nil,
      lay'_pairs_length m]
    ring

theorem lay'_pairs_succ (m : ℕ) :
    lay' (pairs (m + 1)) =
      ((2 * m + 1 : ℕ), (2 * m + 1 : ℕ)) :: (lay' (pairs m) ++ [((0 : ℕ), (0 : ℕ))]) := by
  simp [pairs, lay', lay'_pairs_length]

/-- Closed form: the first `m` points are the nested sources, each reaching (and paired
with) its mirror point; the last `m` points are the targets. -/
theorem pairs'_pt : ∀ (m q : ℕ), q < 2 * m →
    (lay' (pairs m)).getD q (0, 0) =
      (if q < m then (2 * m - 1 - 2 * q, 2 * m - 1 - 2 * q) else (0, 0))
  | 0, _, h => by omega
  | m + 1, 0, _ => by
    rw [lay'_pairs_succ, List.getD_cons_zero, if_pos (by omega)]
    congr 1
  | m + 1, q + 1, h => by
    rw [lay'_pairs_succ, List.getD_cons_succ]
    rcases Nat.lt_or_ge q (2 * m) with hq | hq
    · rw [List.getD_append _ _ _ _ (by rw [lay'_pairs_length]; exact hq), pairs'_pt m q hq]
      by_cases hqm : q < m
      · rw [if_pos hqm, if_pos (by omega)]; congr 1 <;> omega
      · rw [if_neg hqm, if_neg (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by rw [lay'_pairs_length]; exact hq),
        lay'_pairs_length, show q - 2 * m = 0 by omega, if_neg (by omega)]
      rfl

theorem layN (j : ℕ) :
    lay' (N (repeated 0 j)) = ((2 * (j + 1) : ℕ), (0 : ℕ)) :: lay' (pairs (j + 1)) := by
  rw [N_repeated]; simp [lay', lay'_pairs_length]

theorem layN_length (j : ℕ) : (lay' (N (repeated 0 j))).length = 2 * j + 3 := by
  rw [layN, List.length_cons, lay'_pairs_length]; ring

theorem E'_repeated_size (j : ℕ) : size (E' (repeated 0 j)) = 2 * j + 3 := by
  rw [E', layCode'_size, layN_length]

theorem layN_pt (j q : ℕ) (hq : q < 2 * (j + 1)) :
    sp' (lay' (N (repeated 0 j))) (q + 1) = (if q < j + 1 then 2 * j + 1 - 2 * q else 0) ∧
      tg' (lay' (N (repeated 0 j))) (q + 1) = (if q < j + 1 then 2 * j + 1 - 2 * q else 0) := by
  unfold sp' tg'
  rw [layN, List.getD_cons_succ, pairs'_pt (j + 1) q hq]
  by_cases h : q < j + 1
  · simp only [if_pos h]; constructor <;> omega
  · simp [h]

/-- Row one of the nest code: the root reaches everything, source `i ∈ [1, j+1]` reaches up to
its target `2j+3-i`. -/
theorem relN1 (j : ℕ) {i k : ℕ} (hi : i < 2 * j + 3) (hk : k < 2 * j + 3) :
    rel (E' (repeated 0 j)) 1 i k ↔
      i ≤ k ∧ (i = k ∨ i = 0 ∨ (1 ≤ i ∧ i ≤ j + 1 ∧ k ≤ 2 * j + 3 - i)) := by
  have hl := layN_length j
  rw [E', layCode'_one (hl ▸ hi) (hl ▸ hk)]
  unfold R1'
  rcases i with _ | q
  · unfold sp'; rw [layN, List.getD_cons_zero]; dsimp only; omega
  · rw [(layN_pt j q (by omega)).1]
    by_cases h : q < j + 1
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

/-- Row two of the nest code: source `i` is paired with `2j+3-i`. -/
theorem relN2 (j : ℕ) {i k : ℕ} (hi : i < 2 * j + 3) (hk : k < 2 * j + 3) :
    rel (E' (repeated 0 j)) 2 i k ↔
      i = k ∨ (1 ≤ i ∧ i ≤ j + 1 ∧ k = 2 * j + 3 - i) := by
  have hl := layN_length j
  rw [E', layCode'_two (hl ▸ hi) (hl ▸ hk)]
  unfold R2'
  rcases i with _ | q
  · unfold tg'; rw [layN, List.getD_cons_zero]; dsimp only; omega
  · rw [(layN_pt j q (by omega)).2]
    by_cases h : q < j + 1
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

theorem E'_repeated_pattern (j : ℕ) : pattern 2 (E' (repeated 0 j)) := by
  refine ⟨by rw [E'_repeated_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_repeated_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (E' (repeated 0 j)) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, relN1 j hx hx, relN1 j hx hy, relN1 j hy hz, relN1 j hx hz, hz0,
      true_or, le_refl, and_true, true_and]
    omega
  · simp only [show 1 + 1 = 2 from rfl, relN2 j hx hx, relN2 j hx hy, relN2 j hy hz,
      relN2 j hx hz, relN1 j hx hy, relN1 j hy hz, true_or, true_and]
    omega

/-! ### Bounds: `ε_j ≤ T(j) ≤ v'(j) < B(1)` -/

/-- The nest read off a labelling of the nest code. -/
def nestPts (F : ℕ → Ord) (j : ℕ) (i : ℕ) : Ord :=
  if i % 2 = 0 then F (i / 2 + 1) else F (2 * j + 2 - i / 2)

theorem nestPts_even (F : ℕ → Ord) (j a : ℕ) : nestPts F j (2 * a) = F (a + 1) := by
  unfold nestPts; rw [if_pos (by omega)]; congr 1; omega

theorem nestPts_odd (F : ℕ → Ord) (j a : ℕ) :
    nestPts F j (2 * a + 1) = F (2 * j + 2 - a) := by
  unfold nestPts; rw [if_neg (by omega)]; congr 1; omega

/-- **Lower bound**: every realization of the nest code carries a depth-`(j+1)` nest, so
`v'(j) ≥ T(j) ≥ ε_j` (A-R1073 `nestTop`, A-R1076 `epsilon_le_nestTop`). -/
theorem eps_le_E'_repeated (j : ℕ) :
    ε_ (j : Ordinal) ≤ canonicalValue 2 (E' (repeated 0 j)) := by
  have hR := RnWilken313.presents_rows
  have hc := E'_repeated_pattern j
  obtain ⟨f, ⟨hmono, hrows⟩, ⟨-, hmax⟩⟩ := (valueIs_canonical hR hc).1
  have hsz := E'_repeated_size j
  let pt : ℕ → Fin (size (E' (repeated 0 j))) := fun i => ⟨min i (2 * j + 2), by omega⟩
  have hpt : ∀ i, i ≤ 2 * j + 2 → (pt i).val = i := fun i hi => by simp [pt]; omega
  let F : ℕ → Ord := fun i => f (pt i)
  have hlt : ∀ a b, a < b → b ≤ 2 * j + 2 → F a < F b := fun a b hab hb =>
    hmono (Fin.lt_def.2 (by rw [hpt a (by omega), hpt b hb]; exact hab))
  have hN : RnNest.NestOn RnWilken313.rows (j + 1) (F 0) (nestPts F j) := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [nestPts_even, nestPts_odd]
      refine ⟨hrows 2 le_rfl _ _ ?_, hlt _ _ (by omega) (by omega),
        hlt _ _ (by omega) (by omega)⟩
      rw [hpt _ (by omega), hpt _ (by omega), relN2 j (by omega) (by omega)]; omega
    · rw [show 2 * a + 2 = 2 * (a + 1) by ring, show 2 * a + 3 = 2 * (a + 1) + 1 by ring,
        nestPts_even, nestPts_even, nestPts_odd, nestPts_odd]
      exact ⟨hlt _ _ (by omega) (by omega), hlt _ _ (by omega) (by omega)⟩
  have h1 : RnNest.nestTop RnWilken313.rows j ≤ nestPts F j 1 := RnNest.nestTop_le hN
  have hx1 : nestPts F j 1 = F (2 * j + 2) := nestPts_odd F j 0
  have htop : F (2 * j + 2) ≤ canonicalValue 2 (E' (repeated 0 j)) := hmax ⟨pt _, rfl⟩
  exact (RnDepthTwo.epsilon_le_nestTop hR j).trans ((h1.trans_eq hx1).trans htop)

theorem eps_one_le_E'_repeated {j : ℕ} (hj : 1 ≤ j) :
    ε_ (1 : Ordinal) ≤ canonicalValue 2 (E' (repeated 0 j)) :=
  (eps_mono (by exact_mod_cast hj)).trans (eps_le_E'_repeated j)

/-- The labelling of the nest code by a nest `x` above `r`. -/
def nestLabel (r : Ord) (x : ℕ → Ord) (m i : ℕ) : Ord :=
  if i = 0 then r else if i ≤ m then x (2 * (i - 1)) else x (2 * (2 * m - i) + 1)

/-- **Upper bound**: the nest lemma inside the `B(1)`-pair realizes the nest code below the
pair's source, so `v'(j) < B(1)`. -/
theorem E'_repeated_lt_B_one (j : ℕ) :
    canonicalValue 2 (E' (repeated 0 j)) < RnLimitRowCode.value 1 := by
  have hR := RnWilken313.presents_rows
  obtain ⟨r, c, b, hrc, hcb, hr, hc1, hp, hv⟩ := RnWilkenLandmarksSibling.value_pair hR 1
  have h1 : RnWilken313.rows 1 c (b + 1) := by simpa using hc1
  have hr1 : RnWilken313.rows 1 r (b + 1) := by simpa using hr
  obtain ⟨x, hx, hN⟩ := (RnNest.nest_lemma hR hcb hp h1 (j + 1)).1 r hrc
  have step_s : ∀ a, a + 1 < j + 1 → x (2 * a) < x (2 * (a + 1)) := fun a ha => by
    have := (hN.2 a (by omega)).1; rwa [show 2 * (a + 1) = 2 * a + 2 by ring]
  have step_t : ∀ a, a + 1 < j + 1 → x (2 * (a + 1) + 1) < x (2 * a + 1) := fun a ha => by
    have := (hN.2 a (by omega)).2; rwa [show 2 * (a + 1) + 1 = 2 * a + 3 by ring]
  have hsrc : ∀ a b', a < b' → b' < j + 1 → x (2 * a) < x (2 * b') := by
    intro a b' hab hb
    induction b' with
    | zero => omega
    | succ b' ih =>
      rcases Nat.lt_or_ge a b' with h | h
      · exact (ih h (by omega)).trans (step_s b' hb)
      · rw [show a = b' by omega]; exact step_s b' hb
  have htgt : ∀ a b', a < b' → b' < j + 1 → x (2 * b' + 1) < x (2 * a + 1) := by
    intro a b' hab hb
    induction b' with
    | zero => omega
    | succ b' ih =>
      rcases Nat.lt_or_ge a b' with h | h
      · exact (step_t b' hb).trans (ih h (by omega))
      · rw [show a = b' by omega]; exact step_t b' hb
  have hsle : ∀ a b', a ≤ b' → b' < j + 1 → x (2 * a) ≤ x (2 * b') := fun a b' h hb => by
    rcases h.lt_or_eq with h | rfl
    · exact (hsrc a b' h hb).le
    · exact le_rfl
  have htle : ∀ a b', a ≤ b' → b' < j + 1 → x (2 * b' + 1) ≤ x (2 * a + 1) := fun a b' h hb => by
    rcases h.lt_or_eq with h | rfl
    · exact (htgt a b' h hb).le
    · exact le_rfl
  have hst : ∀ a b', a < j + 1 → b' < j + 1 → x (2 * a) < x (2 * b' + 1) := fun a b' ha hb =>
    ((hsle a j (by omega) (by omega)).trans_lt (hN.1 j (by omega)).2.1).trans_le
      (htle b' j (by omega) (by omega))
  have hu : ∀ a, a < j + 1 → r < x (2 * a) := fun a ha => (hN.1 a ha).2.2
  let G := nestLabel r x (j + 1)
  have G0 : G 0 = r := by simp [G, nestLabel]
  have Gs : ∀ i, 1 ≤ i → i ≤ j + 1 → G i = x (2 * (i - 1)) := fun i h1 h2 => by
    simp only [G, nestLabel]; rw [if_neg (by omega), if_pos h2]
  have Gt : ∀ i, j + 1 < i → G i = x (2 * (2 * (j + 1) - i) + 1) := fun i h1 => by
    simp only [G, nestLabel]; rw [if_neg (by omega), if_neg (by omega)]
  have GM : ∀ i i', i < i' → i' ≤ 2 * j + 2 → G i < G i' := by
    intro i i' hii hi'
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [G0]
      by_cases h : i' ≤ j + 1
      · rw [Gs i' (by omega) h]; exact hu _ (by omega)
      · rw [Gt i' (by omega)]
        exact (hu 0 (by omega)).trans (hst 0 _ (by omega) (by omega))
    · by_cases h : i ≤ j + 1
      · rw [Gs i hi0 h]
        by_cases h' : i' ≤ j + 1
        · rw [Gs i' (by omega) h']; exact hsrc _ _ (by omega) (by omega)
        · rw [Gt i' (by omega)]; exact hst _ _ (by omega) (by omega)
      · rw [Gt i (by omega), Gt i' (by omega)]
        exact htgt _ _ (by omega) (by omega)
  have Gle : ∀ i i', i ≤ i' → i' ≤ 2 * j + 2 → G i ≤ G i' := fun i i' h hi' => by
    rcases h.lt_or_eq with h | rfl
    · exact (GM i i' h hi').le
    · exact le_rfl
  have Gc : ∀ i, i ≤ 2 * j + 2 → G i < c := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [G0]; exact hrc
    · by_cases h : i ≤ j + 1
      · rw [Gs i hi0 h]; exact hx _ (by omega)
      · rw [Gt i (by omega)]; exact hx _ (by omega)
  have hb1 : c ≤ b + 1 := (hcb.trans_le le_self_add).le
  have hsz := E'_repeated_size j
  let g : Fin (size (E' (repeated 0 j))) → Ord := fun i => G i.val
  have hcov : covers RnWilken313.rows 2 (E' (repeated 0 j)) g := by
    refine ⟨fun a b' hab => GM _ _ hab (by have := b'.2; omega), ?_⟩
    intro k hk i i' hrel
    have hi : (i : ℕ) < 2 * j + 3 := by have := i.2; omega
    have hi' : (i' : ℕ) < 2 * j + 3 := by have := i'.2; omega
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · have hle : i.val ≤ i'.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
      exact (hR.1 _ _).2 (Gle _ _ hle (by omega))
    · rw [relN1 j hi hi'] at hrel
      obtain ⟨hle, h | h | ⟨h1', h2', h3'⟩⟩ := hrel
      · show RnWilken313.rows 1 (G i.val) (G i'.val)
        rw [h]
        exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
          (RnExtentGap.second_refl_of_presents hR (by decide) _)
      · show RnWilken313.rows 1 (G i.val) (G i'.val)
        rw [h, G0]
        exact Proofs.N61.rowOne_between hR (show (1 : ℕ) ≤ 2 by decide) (by rw [← G0]; exact Gle _ _ (Nat.zero_le _) (by omega))
          ((Gc _ (by omega)).le.trans hb1) hr1
      · show RnWilken313.rows 1 (G i.val) (G i'.val)
        have hpair := (hN.1 (i.val - 1) (by omega)).1
        have hp1 := RnUnitWrapping.first_of_second hR (by decide) (by decide) hpair
        rw [Gs _ h1' h2']
        refine Proofs.N61.rowOne_between hR (show (1 : ℕ) ≤ 2 by decide) (by rw [← Gs _ h1' h2']; exact Gle _ _ hle (by omega)) ?_ hp1
        have := Gle i'.val (2 * j + 3 - i.val) h3' (by omega)
        rwa [Gt (2 * j + 3 - i.val) (by omega),
          show 2 * (j + 1) - (2 * j + 3 - i.val) = i.val - 1 by omega] at this
    · rw [relN2 j hi hi'] at hrel
      show RnWilken313.rows 2 (G i.val) (G i'.val)
      rcases hrel with h | ⟨h1', h2', h3'⟩
      · rw [h]; exact RnExtentGap.second_refl_of_presents hR (by decide) _
      · rw [Gs _ h1' h2', h3', Gt _ (by omega),
          show 2 * (j + 1) - (2 * j + 3 - i.val) = i.val - 1 by omega]
        exact (hN.1 (i.val - 1) (by omega)).1
  let top : Fin (size (E' (repeated 0 j))) := ⟨2 * j + 2, by omega⟩
  have hgreat : IsGreatest (Set.range g) (G (2 * j + 2)) := ⟨⟨top, rfl⟩, by
    rintro _ ⟨i, rfl⟩
    show G i.val ≤ G (2 * j + 2)
    exact Gle _ _ (by have := i.2; omega) le_rfl⟩
  have hval := (valueIs_canonical hR (E'_repeated_pattern j)).2 ⟨g, hcov, hgreat⟩
  have htop : G (2 * j + 2) = x 1 := by
    rw [Gt _ (by omega), show 2 * (2 * (j + 1) - (2 * j + 2)) + 1 = 1 by omega]
  rw [hv]
  exact hval.trans_lt (htop ▸ (hx 1 (by omega)).trans (hcb.trans_le le_self_add))

theorem E'_repeated_lt_succ (j : ℕ) :
    canonicalValue 2 (E' (repeated 0 j)) < canonicalValue 2 (E' (repeated 0 (j + 1))) := by
  refine value_lt_of_map (E'_repeated_pattern j) (E'_repeated_pattern (j + 1))
    (fun i => if i = 0 then 0 else i + 1) ?_ ?_ ?_ ?_
  · intro i hi; rw [E'_repeated_size] at hi ⊢; split_ifs <;> omega
  · intro i k h _; split_ifs <;> omega
  · intro r hr i hi k hk h
    rw [E'_repeated_size] at hi hk
    have hgi : (if i = 0 then 0 else i + 1) < 2 * (j + 1) + 3 := by split_ifs <;> omega
    have hgk : (if k = 0 then 0 else k + 1) < 2 * (j + 1) + 3 := by split_ifs <;> omega
    rcases hr with rfl | rfl
    · rw [relN1 j hi hk] at h
      rw [relN1 (j + 1) hgi hgk]
      split_ifs <;> omega
    · rw [relN2 j hi hk] at h
      rw [relN2 (j + 1) hgi hgk]
      split_ifs <;> omega
  · rw [E'_repeated_size, E'_repeated_size]; split_ifs <;> omega

theorem E'_repeated_strictMono :
    StrictMono (fun j => canonicalValue 2 (E' (repeated 0 j))) :=
  strictMono_nat_of_lt_succ E'_repeated_lt_succ

/-! ### Faithfulness on `Frag ∪ {repeated 0 j} ∪ {source k}` -/

theorem lt_eps_one (k n : ℕ) :
    (ε₀ : Ordinal.{0}) ^ (k : Ordinal.{0}) + ε₀ * (ω * (k : Ordinal.{0}) + 1) + (n : Ordinal.{0}) <
      ε_ (1 : Ordinal.{0}) := by
  have hadd : IsPrincipal (· + ·) (ε_ (1 : Ordinal.{0})) := by
    have := isPrincipal_add_omega0_opow (ε_ (1 : Ordinal.{0}))
    rwa [omega0_opow_epsilon] at this
  have hmul : IsPrincipal (· * ·) (ε_ (1 : Ordinal.{0})) := by
    have := isPrincipal_mul_omega0_opow_opow (ε_ (1 : Ordinal.{0}))
    rwa [omega0_opow_epsilon, omega0_opow_epsilon] at this
  have hpow : (ε₀ : Ordinal.{0}) ^ (k : Ordinal.{0}) < ε_ (1 : Ordinal.{0}) := by
    simpa using RnLimitIterationSource.epsilon_nat_power_add_lt_succ 0 k 0
  have h0 : (ε₀ : Ordinal.{0}) < ε_ (1 : Ordinal.{0}) := by simp
  have hω : ω < ε_ (1 : Ordinal.{0}) := omega0_lt_epsilon 1
  have hk : ((k : ℕ) : Ordinal.{0}) < ε_ (1 : Ordinal.{0}) := natCast_lt_epsilon k 1
  have h1 : (1 : Ordinal.{0}) < ε_ (1 : Ordinal.{0}) := by
    exact_mod_cast natCast_lt_epsilon 1 (1 : Ordinal.{0})
  have A : ∀ a b : Ordinal.{0}, a < ε_ (1 : Ordinal) → b < ε_ (1 : Ordinal) →
      a + b < ε_ (1 : Ordinal) := fun a b ha hb => hadd ha hb
  have M : ∀ a b : Ordinal.{0}, a < ε_ (1 : Ordinal) → b < ε_ (1 : Ordinal) →
      a * b < ε_ (1 : Ordinal) := fun a b ha hb => hmul ha hb
  exact A _ _ (A _ _ hpow (M _ _ h0 (A _ _ (M _ _ hω hk) h1))) (natCast_lt_epsilon n 1)

theorem W_lt_eps_one {k : ℕ} (hk : 0 < k) (n : ℕ) :
    RnSharedRootCode.value k n < ε_ (1 : Ordinal) := by
  have hR := RnWilken313.presents_rows
  rw [RnSharedExact.value_eq_rootMin' hR hk n, RnRootPower.exact_root hR hk]
  exact lt_eps_one k n

theorem key_val_lt_eps_one {a : Key} (ha : a.ok) : a.val < ε_ (1 : Ordinal) := by
  have hR := RnWilken313.presents_rows
  have hA : ∀ m, RnAnFamily.val m < RnSharedRootCode.value 2 0 := fun m =>
    (RnAnFamily.val_lt_sup m).trans (RnAnFamily.sup_lt_shared hR le_rfl 0)
  cases a with
  | ser k n =>
    simp only [Key.ok] at ha
    exact ((RnAnFamily.serial_lt_val_one hR (by omega) n).trans (hA 1)).trans
      (W_lt_eps_one (by omega) 0)
  | an n => exact (hA n).trans (W_lt_eps_one (by omega) 0)
  | sh k n => simp only [Key.ok] at ha; exact W_lt_eps_one (by omega) n

theorem key_val_lt_B_one {a : Key} (ha : a.ok) : a.val < RnLimitRowCode.value 1 := by
  have hR := RnWilken313.presents_rows
  have hA : ∀ m, RnAnFamily.val m < RnSharedRootCode.value 2 0 := fun m =>
    (RnAnFamily.val_lt_sup m).trans (RnAnFamily.sup_lt_shared hR le_rfl 0)
  cases a with
  | ser k n =>
    simp only [Key.ok] at ha
    exact ((RnAnFamily.serial_lt_val_one hR (by omega) n).trans (hA 1)).trans
      (RnSharedCalibration.W_lt_B_one hR (by omega) 0)
  | an n => exact (hA n).trans (RnSharedCalibration.W_lt_B_one hR (by omega) 0)
  | sh k n => simp only [Key.ok] at ha; exact RnSharedCalibration.W_lt_B_one hR (by omega) n

/-- The fragment extended by the B(j) keys and the limit-row sources. -/
def FragN (x : U) : Prop :=
  Frag x ∨ (∃ j, 1 ≤ j ∧ x = repeated 0 j) ∨ (∃ k, 1 ≤ k ∧ x = RnLimitRowCode.source k)

/-- The three groups, in increasing order of both rank and value. -/
def grp : U → ℕ → Prop
  | x, 0 => Frag x
  | x, 1 => ∃ j, 1 ≤ j ∧ x = repeated 0 j
  | x, _ => ∃ k, 1 ≤ k ∧ x = RnLimitRowCode.source k

theorem B_one_le {k : ℕ} (hk : 1 ≤ k) : RnLimitRowCode.value 1 ≤ RnLimitRowCode.value k :=
  (RnLimitRowCode.value_strictMono RnWilken313.presents_rows).monotone hk

theorem source_rank_ge {k : ℕ} (hk : 1 ≤ k) :
    U.t (repeated 0 1) < U.t (RnLimitRowCode.source k) :=
  (repeated_lt_next_limitRow 0 1).trans_le
    (RnLimitRowCode.source_rank_strictMono.monotone (show 0 + 1 ≤ k by omega))

/-- Across groups both orders rise. -/
theorem crossN {x y : U} {a b : ℕ} (hx : grp x a) (hy : grp y b) (hab : a < b) (hb : b ≤ 2) :
    U.t x < U.t y ∧ canonicalValue 2 (E' x) < canonicalValue 2 (E' y) := by
  rcases (show (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) by omega)
    with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := hy
    obtain ⟨c, hc, hta, hva⟩ := frag_key hx
    rw [hta, E'_frag_value hx, hva]
    exact ⟨key_rank_lt_repeated hc hj,
      (key_val_lt_eps_one hc).trans_le (eps_one_le_E'_repeated hj)⟩
  · obtain ⟨k, hk, rfl⟩ := hy
    obtain ⟨c, hc, hta, hva⟩ := frag_key hx
    rw [hta, E'_frag_value hx, hva, E'_limitRow_value]
    exact ⟨(key_rank_lt_repeated hc le_rfl).trans (source_rank_ge hk),
      (key_val_lt_B_one hc).trans_le (B_one_le hk)⟩
  · obtain ⟨j, hj, rfl⟩ := hx
    obtain ⟨k, hk, rfl⟩ := hy
    rw [E'_limitRow_value]
    exact ⟨(not_faithful_limitRow hj hk).1, (E'_repeated_lt_B_one j).trans_le (B_one_le hk)⟩

/-- Within a group both orders agree. -/
theorem sameN {x y : U} {a : ℕ} (hx : grp x a) (hy : grp y a) (ha : a ≤ 2) :
    U.t x < U.t y ↔ canonicalValue 2 (E' x) < canonicalValue 2 (E' y) := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [E'_frag_value hx, E'_frag_value hy]; exact faithful hx hy
  · obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    rw [(repeated_strictMono 0).lt_iff_lt, E'_repeated_strictMono.lt_iff_lt]
  · obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    rw [E'_limitRow_value, E'_limitRow_value,
      RnLimitRowCode.source_rank_strictMono.lt_iff_lt,
      (RnLimitRowCode.value_strictMono RnWilken313.presents_rows).lt_iff_lt]

theorem fragN_grp {x : U} (hx : FragN x) : ∃ a ≤ 2, grp x a := by
  rcases hx with h | h | h
  · exact ⟨0, by omega, h⟩
  · exact ⟨1, by omega, h⟩
  · exact ⟨2, le_rfl, h⟩

/-- **The nested-init encoder is rank-faithful on `Frag ∪ {repeated 0 j} ∪ {source k}`.** -/
theorem faithfulNest {x y : U} (hx : FragN x) (hy : FragN y) :
    U.t x < U.t y ↔ canonicalValue 2 (E' x) < canonicalValue 2 (E' y) := by
  obtain ⟨a, ha, hxa⟩ := fragN_grp hx
  obtain ⟨b, hb, hyb⟩ := fragN_grp hy
  rcases lt_trichotomy a b with h | rfl | h
  · exact iff_of_true (crossN hxa hyb h hb).1 (crossN hxa hyb h hb).2
  · exact sameN hxa hyb ha
  · exact iff_of_false (not_lt_of_gt (crossN hyb hxa h ha).1)
      (not_lt_of_gt (crossN hyb hxa h ha).2)

theorem faithfulNest_le {x y : U} (hx : FragN x) (hy : FragN y) :
    U.t x ≤ U.t y ↔ canonicalValue 2 (E' x) ≤ canonicalValue 2 (E' y) := by
  rw [← not_lt, ← not_lt, faithfulNest hy hx]

theorem faithfulNest_eq {x y : U} (hx : FragN x) (hy : FragN y) :
    U.t x = U.t y ↔ canonicalValue 2 (E' x) = canonicalValue 2 (E' y) := by
  rw [le_antisymm_iff, le_antisymm_iff, faithfulNest_le hx hy, faithfulNest_le hy hx]

/-! ### The same modification removes A-R1096's finite-init obstruction -/

theorem lay'_initLeafUnit :
    lay' (N initLeafUnit) = [((2 : ℕ), (2 : ℕ)), ((0 : ℕ), (0 : ℕ)), ((0 : ℕ), (0 : ℕ))] := rfl

theorem relI1 {i k : ℕ} (hi : i < 3) (hk : k < 3) :
    rel (E' initLeafUnit) 1 i k ↔ i ≤ k ∧ (i = k ∨ i = 0) := by
  rw [E', layCode'_one (by rw [lay'_initLeafUnit]; simpa using hi)
    (by rw [lay'_initLeafUnit]; simpa using hk)]
  unfold R1' sp'
  rw [lay'_initLeafUnit]
  interval_cases i <;> simp <;> (try omega)

theorem relI2 {i k : ℕ} (hi : i < 3) (hk : k < 3) :
    rel (E' initLeafUnit) 2 i k ↔ i = k ∨ (i = 0 ∧ k = 2) := by
  rw [E', layCode'_two (by rw [lay'_initLeafUnit]; simpa using hi)
    (by rw [lay'_initLeafUnit]; simpa using hk)]
  unfold R2' tg'
  rw [lay'_initLeafUnit]
  interval_cases i <;> simp

theorem E'_initLeafUnit_size : size (E' initLeafUnit) = 3 := by
  rw [E', layCode'_size, lay'_initLeafUnit]; rfl

theorem E'_initLeafUnit_pattern : pattern 2 (E' initLeafUnit) := by
  refine ⟨by rw [E'_initLeafUnit_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [E'_initLeafUnit_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (E' initLeafUnit) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, relI1 hx hx, relI1 hx hy, relI1 hy hz, relI1 hx hz, hz0,
      true_or, le_refl, true_and]
    omega
  · simp only [show 1 + 1 = 2 from rfl, relI2 hx hx, relI2 hx hy, relI2 hy hz, relI2 hx hz,
      relI1 hx hy, relI1 hy hz, true_or, true_and]
    omega

/-- **`initLeafUnit` and `pEp` (both rank `ε₀`) now have the same value `ε₀·(ω+1)`.** Under
`E` the init leaf was a point after the pair target, reached by the source; under `E'` it lies
inside the first pair, where it costs nothing. -/
theorem E'_initLeafUnit_value :
    canonicalValue 2 (E' initLeafUnit) = canonicalValue 2 (E' pEp) := by
  have hR := RnWilken313.presents_rows
  have hc := E'_initLeafUnit_pattern
  have hpEp : canonicalValue 2 (E' pEp) = ε₀ * (ω + 1) := by
    have h := E'_frag_value (x := repeated 0 0) repeated_zero_frag
    have h2 := E_wrap_pEp_value 0
    exact h.trans h2
  rw [hpEp]
  apply le_antisymm
  · -- upper bound: the pair attaining `B(0) = ε₀·(ω+1)`, with one point inserted after its source
    obtain ⟨-, c, b, -, hcb, -, -, hp, hv⟩ := RnWilkenLandmarksSibling.value_pair hR 0
    have hB0 : RnLimitRowCode.value 0 = ε₀ * (ω + 1) := by
      rw [← E_repeated_zero_value]; exact E_wrap_pEp_value 0
    have hb : b = ε₀ * (ω + 1) := by rw [← hB0, hv]; simp
    have hlim := strict_higher_row_target_isLimit hR (by decide : 2 ≤ 2) (by decide : 2 ≤ 2)
      hcb hp
    have hc1 : c + 1 < b := by simpa using hlim.add_natCast_lt hcb 1
    have hcb1 := RnUnitWrapping.first_of_second hR (by decide) (by decide) hp
    let G : ℕ → Ord := fun i => if i = 0 then c else if i = 1 then c + 1 else b
    have GM : ∀ i k, i < k → k < 3 → G i < G k := by
      intro i k hik hk
      interval_cases k <;> interval_cases i <;> simp [G] <;>
        first | exact lt_add_one c | exact hcb | exact hc1
    have Gb : ∀ i, i < 3 → G i ≤ b := fun i hi => by
      rcases (show i < 2 ∨ i = 2 by omega) with h | rfl
      · exact (GM i 2 h (by omega)).le
      · simp [G]
    have hsz := E'_initLeafUnit_size
    let g : Fin (size (E' initLeafUnit)) → Ord := fun i => G i.val
    have hcov : covers RnWilken313.rows 2 (E' initLeafUnit) g := by
      refine ⟨fun a b' hab => GM _ _ hab (by have := b'.2; omega), ?_⟩
      intro k hk i i' hrel
      have hi : (i : ℕ) < 3 := by have := i.2; omega
      have hi' : (i' : ℕ) < 3 := by have := i'.2; omega
      show RnWilken313.rows k (G i.val) (G i'.val)
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have hle : i.val ≤ i'.val := by unfold rel at hrel; rwa [if_pos rfl] at hrel
        refine (hR.1 _ _).2 ?_
        rcases hle.lt_or_eq with h | h
        · exact (GM _ _ h hi').le
        · rw [h]
      · rw [relI1 hi hi'] at hrel
        obtain ⟨hle, h | h⟩ := hrel
        · rw [h]
          exact RnUnitWrapping.first_of_second hR (by decide) (by decide)
            (RnExtentGap.second_refl_of_presents hR (by decide) _)
        · have hG0 : G i.val = c := by simp [G, h]
          rw [hG0]
          refine Proofs.N61.rowOne_between hR (show (1 : ℕ) ≤ 2 by decide) ?_ ?_ hcb1
          · rw [← hG0]
            rcases hle.lt_or_eq with h' | h'
            · exact (GM _ _ h' hi').le
            · rw [h']
          · exact Gb _ hi'
      · rw [relI2 hi hi'] at hrel
        rcases hrel with h | ⟨h1, h2⟩
        · rw [h]; exact RnExtentGap.second_refl_of_presents hR (by decide) _
        · simpa [G, h1, h2] using hp
    let top : Fin (size (E' initLeafUnit)) := ⟨2, by omega⟩
    have hgreat : IsGreatest (Set.range g) (G 2) := ⟨⟨top, rfl⟩, by
      rintro _ ⟨i, rfl⟩
      show G i.val ≤ G 2
      have := i.2
      rcases (show i.val < 2 ∨ i.val = 2 by omega) with h | h
      · exact (GM _ _ h (by omega)).le
      · rw [h]⟩
    have hval := (valueIs_canonical hR hc).2 ⟨g, hcov, hgreat⟩
    exact hval.trans_eq (by simp [G, hb])
  · -- lower bound: a proper pair, so the first target
    obtain ⟨f, ⟨hmono, hrows⟩, ⟨-, hmax⟩⟩ := (valueIs_canonical hR hc).1
    have hsz := E'_initLeafUnit_size
    let i0 : Fin (size (E' initLeafUnit)) := ⟨0, by omega⟩
    let i2 : Fin (size (E' initLeafUnit)) := ⟨2, by omega⟩
    have hpair := hrows 2 le_rfl i0 i2 ((relI2 (by omega) (by omega)).2 (Or.inr ⟨rfl, rfl⟩))
    have h02 : f i0 < f i2 := hmono (show i0 < i2 from Fin.lt_def.2 (by simp [i0, i2]))
    have hP : ε₀ * (ω + 1) ≤ f i2 := by
      rw [← (RnFirstPairWitness.firstPair_eq_of_presents hR).2]
      exact RnFirstPairMinima.firstTarget_le h02 hpair
    exact hP.trans (hmax ⟨i2, rfl⟩)

theorem initLeafUnit_cured :
    U.t initLeafUnit = U.t pEp ∧
      canonicalValue 2 (E' initLeafUnit) = canonicalValue 2 (E' pEp) :=
  ⟨E_not_faithful_outside.1, E'_initLeafUnit_value⟩

end LogicUnity.CrossRepo.RnNodeFaithfulBNest

#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNest.E'_value_eq
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNest.eps_le_E'_repeated
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNest.E'_repeated_lt_B_one
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNest.faithfulNest
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNest.faithfulNest_eq
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulBNest.initLeafUnit_cured
