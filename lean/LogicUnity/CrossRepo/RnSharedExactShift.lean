import LogicUnity.CrossRepo.RnAnFamilyLaws
import LogicUnity.CrossRepo.RnSerialCalibration

/-!
# Relative walls: the shift theorem without a hard wall (B1 of A-R1050)

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-SHARED-EXACT-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

The hard-wall shift (`RnSerialCalibration.shift_iff`) and the open-wall shift
(`RnTopPointUnconditional.iso_of_zero`) both need the points below the moved interval to
have *false* atoms with it.  Here that is weakened to *constant* atoms:

* `ConstAbove X β`: every `u < X` has the same row-one and row-two atoms with every point
  of `[X, X + β)`.  A point that reaches across (a root) is allowed.
* `transferC`, `const_step`, **`iso_of_zeroC`**: the open-wall transfer, step and shift
  theorem hold verbatim for `ConstAbove` in place of `OpenWall`.  (The proofs are those of
  `RnTopPointUnconditionalShift`; only the atom lemma `sameType_const` changes.)
* `not_rows2_of_reach`: an open wall `X` that reaches every point of `[X, y)` is not a
  row-two source of `y` when `X + 1 < y` (a `Σ₂` sentence "some point reaches everything
  above it" holds below `y` and fails below `X`).
* **`relative_shift` (B1)**: let `X` be an open wall with `[X, X+P] ≅ [ε₀, P]` that reaches
  every point below `X + P + 1 + B`.  Then `[X+P+1, X+P+1+B] ≅ [1, 1+B]` for rows one and
  two.  `K = X + P` is not a hard wall (`X` reaches across it), but `K + 1` is a relative
  wall: the only point below it with true atoms above it is `X`, and those atoms are
  constant.
-/

namespace LogicUnity.CrossRepo.RnSharedExact

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnAnFamily
open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two)
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Constant atoms -/

/-- Every point below `X` has constant row-one and row-two atoms on `[X, X + β)`. -/
def ConstAbove (rows : Rows) (X β : Ord) : Prop :=
  ∀ u < X, ∀ y z, X ≤ y → y < X + β → X ≤ z → z < X + β →
    (rows 1 u y ↔ rows 1 u z) ∧ (rows 2 u y ↔ rows 2 u z)

theorem ConstAbove.mono {X β β' : Ord} (h : ConstAbove rows X β) (hβ : β' ≤ β) :
    ConstAbove rows X β' := fun u hu y z hy hy' hz hz' =>
  h u hu y z hy (hy'.trans_le ((add_le_add_iff_left X).2 hβ)) hz
    (hz'.trans_le ((add_le_add_iff_left X).2 hβ))

theorem OpenWall.constAbove (hR : presents (· ≤ 2) false rows) {X : Ord}
    (hX : OpenWall rows X) (β : Ord) : ConstAbove rows X β := fun u hu y z hy _ hz _ =>
  ⟨iff_of_false (hX u hu y hy) (hX u hu z hz),
    iff_of_false (hX.not_rows hR two_pos le_rfl hu hy) (hX.not_rows hR two_pos le_rfl hu hz)⟩

/-- Atoms across a constant-atom wall. -/
theorem sameType_const (hR : presents (· ≤ 2) false rows) {X Y β : Ord}
    (hC : ConstAbove rows X β) (hI : IsoBelow rows X Y β) {N : ℕ}
    {F F' E E' : ℕ → Ord} (M : ℕ → Prop)
    (hF : ∀ i < N, (M i → F i = F' i ∧ F i < X) ∧
      (¬ M i → F i = X + (E i - Y) ∧ F' i = X + (E' i - Y)))
    (hE : ∀ i < N, Y ≤ E i ∧ E i < Y + β) (hE' : ∀ i < N, Y ≤ E' i ∧ E' i < Y + β)
    (hT : SameType rows N E E') : SameType rows N F F' := by
  apply sameType_of_rows
  intro i hi j hj
  by_cases hMi : M i <;> by_cases hMj : M j
  · obtain ⟨ei, -⟩ := (hF i hi).1 hMi
    obtain ⟨ej, -⟩ := (hF j hj).1 hMj
    rw [ei, ej]
    exact ⟨Iff.rfl, fun _ _ => Iff.rfl⟩
  · obtain ⟨ei, hiX⟩ := (hF i hi).1 hMi
    obtain ⟨ej, ej'⟩ := (hF j hj).2 hMj
    have hiX' : F' i < X := by rw [← ei]; exact hiX
    have hXj : X ≤ F j := by rw [ej]; exact le_self_add
    have hXj' : X ≤ F' j := by rw [ej']; exact le_self_add
    have hj1 : F j < X + β := by
      rw [ej]; exact (add_lt_add_iff_left X).2 (sub_lt_of_lt_add' (hE j hj).1 (hE j hj).2)
    have hj1' : F' j < X + β := by
      rw [ej']; exact (add_lt_add_iff_left X).2 (sub_lt_of_lt_add' (hE' j hj).1 (hE' j hj).2)
    refine ⟨iff_of_true (hiX.le.trans hXj) (hiX'.le.trans hXj'), fun k hk => ?_⟩
    rw [← ei]
    rcases hk with rfl | rfl
    · exact (hC _ hiX _ _ hXj hj1 hXj' hj1').1
    · exact (hC _ hiX _ _ hXj hj1 hXj' hj1').2
  · obtain ⟨ei, ei'⟩ := (hF i hi).2 hMi
    obtain ⟨ej, hjX⟩ := (hF j hj).1 hMj
    have hjX' : F' j < X := by rw [← ej]; exact hjX
    have hlt : F j < F i := hjX.trans_le (by rw [ei]; exact le_self_add)
    have hlt' : F' j < F' i := hjX'.trans_le (by rw [ei']; exact le_self_add)
    refine ⟨iff_of_false (not_le.2 hlt) (not_le.2 hlt'), fun k hk => ?_⟩
    exact iff_of_false (fun h => not_le.2 hlt (rows_le hR (by omega) h))
      (fun h => not_le.2 hlt' (rows_le hR (by omega) h))
  · obtain ⟨ei, ei'⟩ := (hF i hi).2 hMi
    obtain ⟨ej, ej'⟩ := (hF j hj).2 hMj
    have hrec : ∀ {G : ℕ → Ord}, (∀ i < N, Y ≤ G i ∧ G i < Y + β) → ∀ i < N,
        Y + (G i - Y) = G i ∧ G i - Y < β := fun hG i hi =>
      ⟨Ordinal.add_sub_cancel_of_le (hG i hi).1, sub_lt_of_lt_add' (hG i hi).1 (hG i hi).2⟩
    obtain ⟨yi, bi⟩ := hrec hE i hi
    obtain ⟨yj, bj⟩ := hrec hE j hj
    obtain ⟨yi', bi'⟩ := hrec hE' i hi
    obtain ⟨yj', bj'⟩ := hrec hE' j hj
    have hle_iff : E i - Y ≤ E j - Y ↔ E' i - Y ≤ E' j - Y :=
      calc E i - Y ≤ E j - Y ↔ Y + (E i - Y) ≤ Y + (E j - Y) := (add_le_add_iff_left Y).symm
        _ ↔ E i ≤ E j := by rw [yi, yj]
        _ ↔ E' i ≤ E' j := (hT i hi j hj).1
        _ ↔ Y + (E' i - Y) ≤ Y + (E' j - Y) := by rw [yi', yj']
        _ ↔ E' i - Y ≤ E' j - Y := add_le_add_iff_left Y
    rw [ei, ei', ej, ej', add_le_add_iff_left, add_le_add_iff_left]
    refine ⟨hle_iff, fun k hk => ?_⟩
    by_cases hle : E i - Y ≤ E j - Y
    · rw [hI.row hk hle bj, hI.row hk (hle_iff.1 hle) bj', yi, yj, yi', yj']
      exact hT.row hi hj hk
    · exact iff_of_false (fun h => hle ((add_le_add_iff_left X).1 (rows_le hR (by omega) h)))
        (fun h => hle (hle_iff.2 ((add_le_add_iff_left X).1 (rows_le hR (by omega) h))))

/-! ### 2. Transfer, step and shift across a constant-atom wall -/

/-- **Transfer across a constant-atom wall.**  As `transfer2`, with `ConstAbove` in place
of `OpenWall`. -/
theorem transferC (hR : presents (· ≤ 2) false rows) {X Y β α γ1 γ2 : Ord}
    (hC : ConstAbove rows X β) (hI : IsoBelow rows X Y β)
    (hα : 0 < α) (hαβ : α ≤ β) (h1 : 0 < γ1) (h1β : γ1 ≤ β) (h2 : 0 < γ2) (h2β : γ2 ≤ β)
    {m1 m2 n : ℕ}
    (hT : ∀ q : Mx, q.inScope (m2 + (m1 + (n + 1))) → ∀ u : ℕ → Ord,
      (∀ i < n + 1, u i < Y + α) →
      sigma rows (· ≤ 2) false (Y + γ1) q [m1, m2] u →
        sigma rows (· ≤ 2) false (Y + γ2) q [m1, m2] u)
    (p : Mx) (hs : p.inScope (m2 + (m1 + n))) (v : ℕ → Ord) (hv : ∀ i < n, v i < X + α) :
    sigma rows (· ≤ 2) false (X + γ1) p [m1, m2] v →
      sigma rows (· ≤ 2) false (X + γ2) p [m1, m2] v := by
  rw [sigma_two, sigma_two]
  rintro ⟨x, hx, hall⟩
  set N := m2 + (m1 + (n + 1)) with hN
  let lift : Ord → Ord := fun z => if z < X then Y else Y + (z - X)
  have hlift_ge : ∀ z, Y ≤ lift z := by
    intro z
    by_cases h : z < X
    · simp only [lift, if_pos h, le_refl]
    · simp only [lift, if_neg h]
      exact le_self_add
  have hlift_lt : ∀ {z γ : Ord}, 0 < γ → z < X + γ → lift z < Y + γ := by
    intro z γ hγ hz
    by_cases h : z < X
    · simp only [lift, if_pos h]
      exact lt_add_pos Y hγ
    · simp only [lift, if_neg h]
      exact (add_lt_add_iff_left Y).2 (sub_lt_of_lt_add' (not_lt.1 h) hz)
  have hlift_back : ∀ z, ¬ z < X → X + (lift z - Y) = z := by
    intro z h
    simp only [lift, if_neg h, Ordinal.add_sub_cancel]
    exact Ordinal.add_sub_cancel_of_le (not_lt.1 h)
  let uY : ℕ → Ord := fun i => if i < n then lift (v i) else Y
  have huY : ∀ i < n + 1, uY i < Y + α := by
    intro i hi
    by_cases hin : i < n
    · simp only [uY, if_pos hin]
      exact hlift_lt hα (hv i hin)
    · simp only [uY, if_neg hin]
      exact lt_add_pos Y hα
  let E0 : ℕ → Ord := push m1 x v
  let env : (Fin m2 → Prop) → (Fin m2 → Ord) → (ℕ → Ord) → ℕ → Ord := fun Sy yl E =>
    push m2 (fun t => if Sy t then yl t else X + (E t.val - Y))
      (fun i => if E0 i < X then E0 i else X + (E (m2 + i) - Y))
  let Θ : (ℕ → Ord) → Prop := fun E => ∀ (Sy : Fin m2 → Prop) (yl : Fin m2 → Ord),
    (∀ t, Sy t → yl t < X) → ev rows p (env Sy yl E)
  let D : Set (ℕ → Ord) :=
    {E | (∀ i < N, Y ≤ E i ∧ E i < Y + β) ∧ E (m2 + (m1 + n)) = Y}
  have hinv : ∀ E ∈ D, ∀ E' ∈ D, SameType rows N E E' → (Θ E ↔ Θ E') := by
    intro E hE E' hE' hT'
    refine forall_congr' fun Sy => forall_congr' fun yl => imp_congr_right fun hyl => ?_
    apply eval_congr hR p _ _ _ hs
    refine (sameType_const hR hC hI (N := N)
      (fun i => if h : i < m2 then Sy ⟨i, h⟩ else E0 (i - m2) < X) ?_ hE.1 hE'.1 hT').mono
      (by omega)
    intro i _
    by_cases him : i < m2
    · simp only [him, dite_true, env, push_lt _ _ him]
      refine ⟨fun hSy => ?_, fun hSy => ?_⟩
      · simp [hSy, hyl _ hSy]
      · simp [hSy]
    · have hge : m2 ≤ i := by omega
      have e : m2 + (i - m2) = i := by omega
      simp only [him, dite_false, env, push_ge _ _ hge, e]
      refine ⟨fun hl => ?_, fun hl => ?_⟩
      · simp [hl]
      · simp [hl]
  obtain ⟨χ, hχs, hχ⟩ := definable (rows := rows) (show 0 < N by omega) D Θ hinv
  let q : Mx := .conj (guard (m2 + (m1 + n)) m2 m1)
    (.neg (.conj (guard (m2 + (m1 + n)) 0 m2) (.neg χ)))
  have hqs : q.inScope N :=
    ⟨guard_scope (by omega) (by omega) (by omega),
      guard_scope (by omega) (by omega) (by omega), hχs⟩
  have ev_q : ∀ E, ev rows q E ↔ (∀ t < m1, E (m2 + (m1 + n)) ≤ E (m2 + t)) ∧
      ((∀ t < m2, E (m2 + (m1 + n)) ≤ E t) → ev rows χ E) := by
    intro E
    change (ev rows (guard _ _ _) E ∧ ¬ (ev rows (guard _ _ _) E ∧ ¬ ev rows χ E)) ↔ _
    rw [ev_guard, ev_guard]
    simp only [zero_add]
    tauto
  have hslot : ∀ (y : Fin m2 → Ord) (x' : Fin m1 → Ord),
      push m2 y (push m1 x' uY) (m2 + (m1 + n)) = Y := by
    intro y x'
    rw [push_ge _ _ (by omega), show m2 + (m1 + n) - m2 = m1 + n by omega,
      push_ge _ _ (by omega), show m1 + n - m1 = n by omega]
    simp [uY]
  have hmemD : ∀ (y : Fin m2 → Ord) (x' : Fin m1 → Ord), (∀ t, Y ≤ y t ∧ y t < Y + β) →
      (∀ t, Y ≤ x' t ∧ x' t < Y + β) → push m2 y (push m1 x' uY) ∈ D := by
    intro y x' hy hx'
    refine ⟨fun i hi => ?_, hslot y x'⟩
    by_cases h2' : i < m2
    · rw [push_lt _ _ h2']
      exact hy _
    · rw [push_ge _ _ (by omega)]
      by_cases h1' : i - m2 < m1
      · rw [push_lt _ _ h1']
        exact hx' _
      · rw [push_ge _ _ (by omega)]
        refine ⟨?_, (huY _ (by omega)).trans_le ((add_le_add_iff_left Y).2 hαβ)⟩
        by_cases hin : i - m2 - m1 < n
        · simp only [uY, if_pos hin]
          exact hlift_ge _
        · simp only [uY, if_neg hin, le_refl]
  have hagree : ∀ (Sy : Fin m2 → Prop) (yl : Fin m2 → Ord) (y : Fin m2 → Ord)
      (x' : Fin m1 → Ord), ∀ i < m2 + (m1 + n),
      env Sy yl (push m2 y (push m1 x' uY)) i =
        push m2 (fun t => if Sy t then yl t else X + (y t - Y))
          (push m1 (fun t => if x t < X then x t else X + (x' t - Y)) v) i := by
    intro Sy yl y x' i hi
    by_cases h2' : i < m2
    · simp only [env, push_lt _ _ h2']
    · have hge : m2 ≤ i := by omega
      simp only [env, push_ge _ _ hge]
      have e : m2 + (i - m2) = i := by omega
      rw [e, push_ge _ _ hge]
      by_cases h1' : i - m2 < m1
      · simp only [E0, push_lt _ _ h1']
      · have hge1 : m1 ≤ i - m2 := by omega
        have hs' : i - m2 - m1 < n := by omega
        simp only [E0, push_ge _ _ hge1, uY, if_pos hs']
        by_cases hvl : v (i - m2 - m1) < X
        · simp only [if_pos hvl]
        · simp only [if_neg hvl]
          exact hlift_back _ hvl
  let xY : Fin m1 → Ord := fun t => lift (x t)
  have hxX : (fun t => if x t < X then x t else X + (xY t - Y)) = x := by
    funext t
    by_cases h : x t < X
    · simp only [if_pos h]
    · simp only [xY, if_neg h]
      exact hlift_back _ h
  have hstart : sigma rows (· ≤ 2) false (Y + γ1) q [m1, m2] uY := by
    rw [sigma_two]
    refine ⟨xY, fun t => hlift_lt h1 (hx t), fun y hy => ?_⟩
    refine (ev_q _).2 ⟨fun t ht => ?_, fun hyg => ?_⟩
    · rw [hslot, push_ge _ _ (by omega), show m2 + t - m2 = t by omega, push_lt _ _ ht]
      exact hlift_ge _
    · have hyg' : ∀ t, Y ≤ y t := fun t => by
        have := hyg t.val t.isLt
        rwa [hslot, push_lt _ _ t.isLt] at this
      refine (hχ _ (hmemD y xY (fun t => ⟨hyg' t, (hy t).trans_le
        ((add_le_add_iff_left Y).2 h1β)⟩) (fun t => ⟨hlift_ge _, (hlift_lt h1 (hx t)).trans_le
        ((add_le_add_iff_left Y).2 h1β)⟩))).2 ?_
      intro Sy yl hyl
      refine (eval_congr_eq hR p hs (hagree Sy yl y xY)).2 ?_
      rw [hxX]
      apply hall
      intro t
      by_cases hSy : Sy t
      · simp only [if_pos hSy]
        exact (hyl t hSy).trans_le le_self_add
      · simp only [if_neg hSy]
        exact (add_lt_add_iff_left X).2 (sub_lt_of_lt_add' (hyg' t) (hy t))
  obtain ⟨x', hx', hall'⟩ := (sigma_two _ _ _ _ _ _ _ _).1 (hT q hqs uY huY hstart)
  have hy0 : ∀ _t : Fin m2, Y < Y + γ2 := fun _ => lt_add_pos Y h2
  have hxg : ∀ t, Y ≤ x' t := by
    intro t
    have h := ((ev_q _).1 (hall' _ hy0)).1 t.val t.isLt
    rwa [hslot, push_ge _ _ (by omega), show m2 + t.val - m2 = t.val by omega,
      push_lt _ _ t.isLt] at h
  refine ⟨fun t => if x t < X then x t else X + (x' t - Y), ?_, ?_⟩
  · intro t
    by_cases h : x t < X
    · simp only [if_pos h]
      exact h.trans_le le_self_add
    · simp only [if_neg h]
      exact (add_lt_add_iff_left X).2 (sub_lt_of_lt_add' (hxg t) (hx' t))
  · intro y hy
    let yY : Fin m2 → Ord := fun t => lift (y t)
    have hyY_lt : ∀ t, yY t < Y + γ2 := fun t => hlift_lt h2 (hy t)
    have hq := (ev_q _).1 (hall' yY hyY_lt)
    have hgy : ∀ t < m2, push m2 yY (push m1 x' uY) (m2 + (m1 + n)) ≤
        push m2 yY (push m1 x' uY) t := by
      intro t ht
      rw [hslot, push_lt _ _ ht]
      exact hlift_ge _
    have hΘ := (hχ _ (hmemD yY x' (fun t => ⟨hlift_ge _, (hyY_lt t).trans_le
      ((add_le_add_iff_left Y).2 h2β)⟩) (fun t => ⟨hxg t, (hx' t).trans_le
      ((add_le_add_iff_left Y).2 h2β)⟩))).1 (hq.2 hgy)
    have hp := hΘ (fun t => y t < X) y (fun _ h => h)
    replace hp := (eval_congr_eq hR p hs (hagree _ y yY x')).1 hp
    convert hp using 2
    funext t
    split_ifs with h
    · rfl
    · exact (hlift_back _ h).symm

/-- **Constant-atom step.** -/
theorem const_step (hR : presents (· ≤ 2) false rows) {X Y β : Ord}
    (hX : ConstAbove rows X β) (hY : ConstAbove rows Y β) (hI : IsoBelow rows X Y β)
    {a : Ord} (ha : 0 < a) (haβ : a ≤ β) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    rows k (X + a) (X + β) ↔ rows k (Y + a) (Y + β) := by
  have hk0 : 0 < k := by omega
  have hk2 : k ≤ 2 := by omega
  rcases haβ.lt_or_eq with hlt | rfl
  · have hβ0 : 0 < β := ha.trans hlt
    have dir : ∀ {X' Y' : Ord}, ConstAbove rows X' β → IsoBelow rows X' Y' β →
        rows k (Y' + a) (Y' + β) → rows k (X' + a) (X' + β) := by
      intro X' Y' hX' hI' h
      rw [hR.2 k hk0 hk2] at h ⊢
      refine ⟨(add_le_add_iff_left X').2 haβ, ?_⟩
      have h2 := two_of_sigEq (rows := rows) hk0 h.2
      apply sigEq_of_two hk2
      intro m1 m2 n hm p hs v hv
      exact ⟨transferC hR hX' hI' ha haβ ha haβ hβ0 le_rfl
          (fun q hq u hu => (h2 m1 m2 (n + 1) hm q hq u hu).1) p hs v hv,
        transferC hR hX' hI' ha haβ hβ0 le_rfl ha haβ
          (fun q hq u hu => (h2 m1 m2 (n + 1) hm q hq u hu).2) p hs v hv⟩
    exact ⟨dir hY hI.symm, dir hX hI⟩
  · exact iff_of_true (rows_refl hR hk0 hk2 _) (rows_refl hR hk0 hk2 _)

/-- **Shift theorem across constant-atom walls.**  If the points below `X` and below `Y`
have constant atoms above them up to `B`, and the zero atoms agree, then
`[X, X + B] ≅ [Y, Y + B]`. -/
theorem iso_of_zeroC (hR : presents (· ≤ 2) false rows) {X Y B : Ord}
    (hX : ConstAbove rows X B) (hY : ConstAbove rows Y B)
    (hzero : ∀ c ≤ B, IsoBelow rows X Y c →
      (rows 1 X (X + c) ↔ rows 1 Y (Y + c)) ∧ (rows 2 X (X + c) ↔ rows 2 Y (Y + c))) :
    IsoBelow rows X Y (B + 1) := by
  have key : ∀ c, c ≤ B → ∀ a, a ≤ c →
      (rows 1 (X + a) (X + c) ↔ rows 1 (Y + a) (Y + c)) ∧
        (rows 2 (X + a) (X + c) ↔ rows 2 (Y + a) (Y + c)) := by
    intro c
    induction c using WellFoundedLT.induction with
    | _ c ih =>
    intro hcB a hac
    have hI : IsoBelow rows X Y c := fun a' c' hac' hc' => ih c' hc' (hc'.le.trans hcB) a' hac'
    rcases eq_zero_or_pos a with rfl | ha
    · simpa only [add_zero] using hzero c hcB hI
    · exact ⟨const_step hR (hX.mono hcB) (hY.mono hcB) hI ha hac (Or.inl rfl),
        const_step hR (hX.mono hcB) (hY.mono hcB) hI ha hac (Or.inr rfl)⟩
  intro a c hac hc
  exact key c (Order.lt_add_one_iff.1 hc) a hac

/-! ### 3. A reaching open wall is no row-two source -/

/-- `∃ x w ∀ z, x < w ∧ (x ≤ z → x ≤₁ z)`: some point with a larger point reaches
everything above it. -/
def reachAll : Mx := .conj (.neg (.le 2 1)) (.neg (.conj (.le 1 0) (.neg (.row 1 1 0))))

theorem sigma_reachAll (bound : Ord) (v : ℕ → Ord) :
    sigma rows (· ≤ 2) false bound reachAll [2, 1] v ↔
      ∃ x w, x < bound ∧ w < bound ∧ x < w ∧ ∀ z < bound, x ≤ z → rows 1 x z := by
  rw [sigma_two]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x 0, x 1, hx 0, hx 1, ?_, fun z hz hxz => ?_⟩
    · have := h ![x 0] (fun t => by fin_cases t; simpa using hx 0)
      simp [reachAll, OriginalProblems.Patterns.Matrix.eval, push] at this
      exact this.1
    · have := h ![z] (fun t => by fin_cases t; simpa using hz)
      simp [reachAll, OriginalProblems.Patterns.Matrix.eval, push] at this
      exact this.2 hxz
  · rintro ⟨x, w, hx, hw, hxw, h⟩
    refine ⟨![x, w], fun t => by fin_cases t <;> simpa, fun y hy => ?_⟩
    simp [reachAll, OriginalProblems.Patterns.Matrix.eval, push]
    exact ⟨hxw, fun hxy => h _ (hy 0) hxy⟩

theorem reachAll_inScope : reachAll.inScope ([2, 1].sum + 0) := by
  simp [reachAll, OriginalProblems.Patterns.Matrix.inScope]

/-- **No row-two edge from a reaching open wall.**  An open wall `X` that reaches every
point of `[X, y)` is not a row-two source of `y` once `X + 1 < y`. -/
theorem not_rows2_of_reach (hR : presents (· ≤ 2) false rows) {X y : Ord}
    (hX : OpenWall rows X) (hXy : X + 1 < y) (hreach : ∀ z, X ≤ z → z < y → rows 1 X z) :
    ¬ rows 2 X y := by
  intro h
  have key := ((hR.2 2 two_pos le_rfl X y).1 h).2 [2, 1] (by simp) 0 reachAll
    reachAll_inScope (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hy : sigma rows (· ≤ 2) false y reachAll [2, 1] (fun _ => 0) :=
    (sigma_reachAll y _).2 ⟨X, X + 1, (lt_add_one X).trans hXy, hXy, lt_add_one X,
      fun z hz hxz => hreach z hxz hz⟩
  obtain ⟨x, w, hx, hw, hxw, hall⟩ := (sigma_reachAll X _).1 (key.2 hy)
  -- `X` is a limit: it reaches `X + 1`, so it is no successor
  have hXX1 : rows 1 X (X + 1) := hreach _ le_self_add hXy
  have hlim : ∀ p < X, ∃ d < X, p < d := by
    intro p hp
    refine ⟨p + 1, ?_, lt_add_one p⟩
    rcases (Order.add_one_le_of_lt hp).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      rw [← h1] at hXX1
      exact not_rows1_succ hR (by rw [h1]; exact lt_add_one X) hXX1
  have hxX := Proofs.N61.rowOne_right_at_limit hR (show (1 : ℕ) ≤ 2 by decide) hx hlim
    (fun d hxd hd => hall d hd hxd)
  exact hX x hx X le_rfl hxX

/-! ### 4. The relative-wall shift (B1) -/

/-- **Relative-wall shift (B1).**  Let `X` be an open wall with `[X, X + P] ≅ [ε₀, P]`,
reaching every point below `X + P + 1 + B`.  Then `[X + P + 1, X + P + 1 + B] ≅ [1, 1 + B]`
for rows one and two. -/
theorem relative_shift (hR : presents (· ≤ 2) false rows) {X B : Ord}
    (hX : OpenWall rows X) (hI : IsoBelow rows X eT (wT + eT + 1))
    (hreach : ∀ z, X ≤ z → z < X + P + 1 + B → rows 1 X z) :
    IsoBelow rows (X + P + 1) 1 (B + 1) := by
  have hP : P = wT + eT := P_eq_we
  have hK : X + wT + eT + 1 = X + P + 1 := by rw [hP, add_assoc X]
  have h1P : (1 : Ord) < P + 1 := Order.lt_add_one_iff.2 (by simpa using Order.add_one_le_of_lt P_pos)
  have hX1 : ∀ w, X + P + 1 ≤ w → X + 1 < w := fun w hw =>
    ((add_lt_add_iff_left X).2 h1P).trans_le (by rw [← add_assoc]; exact hw)
  -- constant atoms above `X + P + 1`
  have hC : ConstAbove rows (X + P + 1) B := by
    intro u hu y z hy hy' hz hz'
    have hXy : X ≤ y := le_self_add.trans (le_self_add.trans hy)
    have hXz : X ≤ z := le_self_add.trans (le_self_add.trans hz)
    rcases lt_trichotomy u X with huX | rfl | hXu
    · exact ⟨iff_of_false (hX u huX y hXy) (hX u huX z hXz),
        iff_of_false (hX.not_rows hR two_pos le_rfl huX hXy)
          (hX.not_rows hR two_pos le_rfl huX hXz)⟩
    · refine ⟨iff_of_true (hreach y hXy hy') (hreach z hXz hz'), iff_of_false ?_ ?_⟩
      · exact not_rows2_of_reach hR hX (hX1 y hy) (fun w hw hwy => hreach w hw (hwy.trans hy'))
      · exact not_rows2_of_reach hR hX (hX1 z hz) (fun w hw hwz => hreach w hw (hwz.trans hz'))
    · have ha : X + (u - X) = u := Ordinal.add_sub_cancel_of_le hXu.le
      have ha0 : 0 < u - X := by
        rcases eq_zero_or_pos (u - X) with h0 | h0
        · rw [h0, add_zero] at ha; exact absurd ha hXu.ne
        · exact h0
      have haP : u - X ≤ wT + eT := by
        rw [← hP]
        exact Ordinal.sub_le.2 (Order.lt_add_one_iff.1 hu)
      have hno : ¬ rows 1 u (X + P + 1) := by
        have := interior_of_iso hR hX hI ha0 haP
        rwa [ha, hK] at this
      have hno' : ∀ w, X + P + 1 ≤ w → ¬ rows 1 u w := fun w hw h =>
        hno (rows1_between hR hu.le hw h)
      exact ⟨iff_of_false (hno' y hy) (hno' z hz),
        iff_of_false (fun h => hno' y hy (rows2_rows1 hR h))
          (fun h => hno' z hz (rows2_rows1 hR h))⟩
  -- constant atoms above `1`
  have hC1 : ConstAbove rows 1 B := by
    intro u hu y z hy _ hz _
    have hu0 : u = 0 := Order.lt_one_iff.1 hu
    subst hu0
    have h0 := hardWall_zero hR
    have hy0 : (0 : Ord) < y := zero_lt_one.trans_le hy
    have hz0 : (0 : Ord) < z := zero_lt_one.trans_le hz
    exact ⟨iff_of_false (h0 0 le_rfl y hy0) (h0 0 le_rfl z hz0),
      iff_of_false (h0.not_rows hR two_pos le_rfl le_rfl hy0)
        (h0.not_rows hR two_pos le_rfl le_rfl hz0)⟩
  -- zero atoms: both successors, neither reaches anything
  have hzero : ∀ c ≤ B, IsoBelow rows (X + P + 1) 1 c →
      (rows 1 (X + P + 1) (X + P + 1 + c) ↔ rows 1 1 (1 + c)) ∧
        (rows 2 (X + P + 1) (X + P + 1 + c) ↔ rows 2 1 (1 + c)) := by
    intro c _ _
    rcases eq_zero_or_pos c with rfl | hc
    · simp only [add_zero]
      exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
    · have n1 : ¬ rows 1 (X + P + 1) (X + P + 1 + c) := not_rows1_succ hR (lt_add_pos _ hc)
      have n1' : ¬ rows 1 1 (1 + c) := by
        have := not_rows1_succ hR (z := 0) (y := 1 + c) (by simpa using lt_add_pos 1 hc)
        simpa using this
      exact ⟨iff_of_false n1 n1', iff_of_false (fun h => n1 (rows2_rows1 hR h))
        (fun h => n1' (rows2_rows1 hR h))⟩
  exact iso_of_zeroC hR hC hC1 hzero

end LogicUnity.CrossRepo.RnSharedExact

#print axioms LogicUnity.CrossRepo.RnSharedExact.iso_of_zeroC
#print axioms LogicUnity.CrossRepo.RnSharedExact.not_rows2_of_reach
#print axioms LogicUnity.CrossRepo.RnSharedExact.relative_shift
