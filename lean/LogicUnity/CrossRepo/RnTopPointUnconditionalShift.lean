import LogicUnity.CrossRepo.RnSerialCalibrationShift

/-!
# Open walls: an exact shift between two reaching roots

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-HARDWALL-draft.md` §3.
Setting: `presents (· ≤ 2) false rows` and nothing else.

`OpenWall X`: no row-one edge enters `[X, ∞)` from below `X`.  Unlike a hard wall, `X`
itself may reach far.  The general laws here:

* `transfer2`: across an open wall `X`, a two-block statement at bound `X + γ₁` moves to
  `X + γ₂` as soon as the relativized statements over a second copy `[Y, Y + β)` move.
  Low existential witnesses are frozen; low universal witnesses are absorbed into a
  type-invariant predicate, hence a matrix (`RnSerialCalibration.definable`).
* `open_step`: two open walls with isomorphic intervals below `β` agree on every
  atom `(X + a, X + β)` with `0 < a`.
* **`iso_of_zero`** (open-wall shift theorem): two open walls `X`, `Y` whose own atoms
  `(X, X + c)`, `(Y, Y + c)` agree for every `c ≤ B` (given agreement below `c`) have
  `[X, X + B] ≅ [Y, Y + B]` under `X + a ↦ Y + a` for rows one and two.  The hard-wall
  shift `RnSerialCalibration.shift_iff` is the case where the zero atoms are trivial.
* `rows1_of_limit_walls`: a strict limit `X` of hard walls `H` with room `H + δ + c ≤ X`
  reaches `X + c` in row one once `[X, X + c) ≅ [δ, δ + c)`.
* `not_rows2_of_pairs_cofinal`: a limit of proper pairs is not a row-two source of a
  target `Z` with no proper pair strictly above it below `Z`.
-/

namespace LogicUnity.CrossRepo.RnTopPointUnconditional

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two)
open scoped Ordinal

variable {rows : Rows}

/-- No row-one edge enters `[X, ∞)` from strictly below `X`. -/
def OpenWall (rows : Rows) (X : Ord) : Prop := ∀ u < X, ∀ y, X ≤ y → ¬ rows 1 u y

/-- The offset map `X + a ↦ Y + a` is an isomorphism for rows one and two below `β`. -/
def IsoBelow (rows : Rows) (X Y β : Ord) : Prop :=
  ∀ a c, a ≤ c → c < β →
    (rows 1 (X + a) (X + c) ↔ rows 1 (Y + a) (Y + c)) ∧
      (rows 2 (X + a) (X + c) ↔ rows 2 (Y + a) (Y + c))

theorem IsoBelow.symm {X Y β : Ord} (h : IsoBelow rows X Y β) : IsoBelow rows Y X β :=
  fun a c hac hc => ⟨(h a c hac hc).1.symm, (h a c hac hc).2.symm⟩

theorem IsoBelow.row {X Y β : Ord} (h : IsoBelow rows X Y β) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {a c : Ord} (hac : a ≤ c) (hc : c < β) :
    rows k (X + a) (X + c) ↔ rows k (Y + a) (Y + c) := by
  rcases hk with rfl | rfl
  · exact (h a c hac hc).1
  · exact (h a c hac hc).2

theorem OpenWall.not_rows {X : Ord} (hX : OpenWall rows X) (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk0 : 0 < k) (hk2 : k ≤ 2) {u y : Ord} (hu : u < X) (hy : X ≤ y) :
    ¬ rows k u y := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact hX u hu y hy
  · exact fun h => hX u hu y hy (rows2_rows1 hR h)

/-! ### 1. Atoms across an open wall -/

/-- Slots frozen below `X` and slots placed at `X + (E i - Y)` have the same atomic type as
soon as the `Y`-side slots `E` do. -/
theorem sameType_open (hR : presents (· ≤ 2) false rows) {X Y β : Ord}
    (hX : OpenWall rows X) (hI : IsoBelow rows X Y β) {N : ℕ}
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
    refine ⟨iff_of_true (hiX.le.trans hXj) (hiX'.le.trans hXj'), fun k hk => ?_⟩
    exact iff_of_false (hX.not_rows hR (by omega) (by omega) hiX hXj)
      (hX.not_rows hR (by omega) (by omega) hiX' hXj')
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

/-! ### 2. Guards -/

theorem ev_conjL_map {α : Type*} (f : α → Mx) (l : List α) (v : ℕ → Ord) :
    ev rows (conjL (l.map f)) v ↔ ∀ t ∈ l, ev rows (f t) v := by
  rw [ev_conjL]
  simp

/-- The guard `∀ t < m, slot s ≤ slot (b + t)`. -/
def guard (s b m : ℕ) : Mx := conjL ((List.range m).map fun t => Matrix.le s (b + t))

theorem ev_guard (s b m : ℕ) (v : ℕ → Ord) :
    ev rows (guard s b m) v ↔ ∀ t < m, v s ≤ v (b + t) := by
  rw [guard, ev_conjL_map]
  simp [ev, OriginalProblems.Patterns.Matrix.eval]

theorem guard_scope {N s b m : ℕ} (hN : 0 < N) (hs : s < N) (hb : b + m ≤ N) :
    (guard s b m).inScope N := by
  apply conjL_scope hN
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 ht
  exact ⟨hs, by omega⟩

/-! ### 3. Transfer across an open wall -/

/-- **Transfer across an open wall.** A two-block statement at bound `X + γ₁`, with
parameters below `X + α`, holds at `X + γ₂` provided every relativized two-block statement
over `[Y, Y + β)` (one extra parameter `Y`) moves from `Y + γ₁` to `Y + γ₂`. -/
theorem transfer2 (hR : presents (· ≤ 2) false rows) {X Y β α γ1 γ2 : Ord}
    (hX : OpenWall rows X) (hI : IsoBelow rows X Y β)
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
  have hβ : 0 < β := hα.trans_le hαβ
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
    refine (sameType_open hR hX hI (N := N)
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

/-! ### 4. The open-wall step and the open-wall shift theorem -/

/-- **Open-wall step.** Two open walls with isomorphic intervals below `β` agree on every
atom `(X + a, X + β)` with `0 < a`. -/
theorem open_step (hR : presents (· ≤ 2) false rows) {X Y β : Ord}
    (hX : OpenWall rows X) (hY : OpenWall rows Y) (hI : IsoBelow rows X Y β)
    {a : Ord} (ha : 0 < a) (haβ : a ≤ β) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    rows k (X + a) (X + β) ↔ rows k (Y + a) (Y + β) := by
  have hk0 : 0 < k := by omega
  have hk2 : k ≤ 2 := by omega
  rcases haβ.lt_or_eq with hlt | rfl
  · have hβ0 : 0 < β := ha.trans hlt
    have dir : ∀ {X' Y' : Ord}, OpenWall rows X' → IsoBelow rows X' Y' β →
        rows k (Y' + a) (Y' + β) → rows k (X' + a) (X' + β) := by
      intro X' Y' hX' hI' h
      rw [hR.2 k hk0 hk2] at h ⊢
      refine ⟨(add_le_add_iff_left X').2 haβ, ?_⟩
      have h2 := two_of_sigEq (rows := rows) hk0 h.2
      apply sigEq_of_two hk2
      intro m1 m2 n hm p hs v hv
      exact ⟨transfer2 hR hX' hI' ha haβ ha haβ hβ0 le_rfl
          (fun q hq u hu => (h2 m1 m2 (n + 1) hm q hq u hu).1) p hs v hv,
        transfer2 hR hX' hI' ha haβ hβ0 le_rfl ha haβ
          (fun q hq u hu => (h2 m1 m2 (n + 1) hm q hq u hu).2) p hs v hv⟩
    exact ⟨dir hY hI.symm, dir hX hI⟩
  · exact iff_of_true (rows_refl hR hk0 hk2 _) (rows_refl hR hk0 hk2 _)

/-- **Open-wall shift theorem.** If `X`, `Y` are open walls and, for every `c ≤ B`, agreement
below `c` forces agreement of the zero atoms `(X, X + c)`, `(Y, Y + c)`, then
`[X, X + B] ≅ [Y, Y + B]` under `X + a ↦ Y + a`. -/
theorem iso_of_zero (hR : presents (· ≤ 2) false rows) {X Y B : Ord}
    (hX : OpenWall rows X) (hY : OpenWall rows Y)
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
    · exact ⟨open_step hR hX hY hI ha hac (Or.inl rfl), open_step hR hX hY hI ha hac (Or.inr rfl)⟩
  intro a c hac hc
  exact key c (Order.lt_add_one_iff.1 hc) a hac

/-! ### 5. Row-one reach of a limit of hard walls -/

theorem sameType_psi (hR : presents (· ≤ 2) false rows) {X δ c H : Ord}
    (hX : OpenWall rows X) (hH : HardWall rows H) (hδ : 0 < δ) (hI : IsoBelow rows X δ c)
    {N : ℕ} {u : ℕ → Ord}
    (hu : ∀ i < N, (u i < X ∧ u i ≤ H) ∨ (X ≤ u i ∧ u i < X + c)) :
    SameType rows N u (fun i => if u i < X then u i else H + δ + (u i - X)) := by
  have hHlt : ∀ z, H < H + δ + z := fun z => (lt_add_pos H hδ).trans_le le_self_add
  apply sameType_of_rows
  intro i hi j hj
  rcases hu i hi with ⟨hiX, hiH⟩ | ⟨hXi, hic⟩ <;> rcases hu j hj with ⟨hjX, hjH⟩ | ⟨hXj, hjc⟩
  · simp [hiX, hjX]
  · simp only [if_pos hiX, if_neg (not_lt.2 hXj)]
    refine ⟨iff_of_true (hiX.le.trans hXj) (hiH.trans (hHlt _).le), fun k hk => ?_⟩
    exact iff_of_false (hX.not_rows hR (by omega) (by omega) hiX hXj)
      (hH.not_rows hR (by omega) (by omega) hiH (hHlt _))
  · simp only [if_neg (not_lt.2 hXi), if_pos hjX]
    have hlt : u j < u i := hjX.trans_le hXi
    have hlt' : u j < H + δ + (u i - X) := hjH.trans_lt (hHlt _)
    refine ⟨iff_of_false (not_le.2 hlt) (not_le.2 hlt'), fun k hk => ?_⟩
    exact iff_of_false (fun h => not_le.2 hlt (rows_le hR (by omega) h))
      (fun h => not_le.2 hlt' (rows_le hR (by omega) h))
  · simp only [if_neg (not_lt.2 hXi), if_neg (not_lt.2 hXj)]
    have ei : X + (u i - X) = u i := Ordinal.add_sub_cancel_of_le hXi
    have ej : X + (u j - X) = u j := Ordinal.add_sub_cancel_of_le hXj
    have bj : u j - X < c := sub_lt_of_lt_add' hXj hjc
    have hle_iff : u i ≤ u j ↔ H + δ + (u i - X) ≤ H + δ + (u j - X) := by
      rw [add_le_add_iff_left (H + δ)]
      conv_lhs => rw [← ei, ← ej]
      exact add_le_add_iff_left X
    refine ⟨hle_iff, fun k hk => ?_⟩
    by_cases hle : u i - X ≤ u j - X
    · rw [add_assoc, add_assoc, shift_row hR hH hk ((add_le_add_iff_left δ).2 hle),
        ← hI.row hk hle bj, ei, ej]
    · have hle' : ¬ u i ≤ u j := fun h => hle (by
        rw [← add_le_add_iff_left X, ei, ej]; exact h)
      exact iff_of_false (fun h => hle' (rows_le hR (by omega) h))
        (fun h => hle' (hle_iff.2 (rows_le hR (by omega) h)))

/-- **Reach of a limit of walls.** If above every `γ < X` there is a hard wall `H` with
`H + δ + c ≤ X`, and `[X, X + c) ≅ [δ, δ + c)`, then `X` reaches `X + c` in row one. -/
theorem rows1_of_limit_walls (hR : presents (· ≤ 2) false rows) {X δ c : Ord}
    (hδ : 0 < δ) (hX0 : 0 < X)
    (hwalls : ∀ γ < X, ∃ H, γ < H ∧ HardWall rows H ∧ H + δ + c ≤ X)
    (hI : IsoBelow rows X δ c) : rows 1 X (X + c) := by
  have hHX : ∀ {H}, H + δ + c ≤ X → H < X := fun hH =>
    ((lt_add_pos _ hδ).trans_le le_self_add).trans_le hH
  have hOW : OpenWall rows X := by
    intro u hu y hy h
    obtain ⟨H, huH, hH, hroom⟩ := hwalls u hu
    exact hH u huH.le y ((hHX hroom).trans_le hy) h
  rw [hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide)]
  refine ⟨le_self_add, ?_⟩
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    constructor
    · rintro ⟨a, ha, hn⟩
      exact ⟨a, fun t => (ha t).trans_le le_self_add, hn⟩
    · rintro ⟨a, ha, hn⟩
      let S : Finset Ord := (Finset.univ.image a).filter (· < X) ∪ (Finset.range n).image v
      have hS : ∀ z ∈ S, z < X := by
        intro z hz
        rcases Finset.mem_union.1 hz with hz | hz
        · exact (Finset.mem_filter.1 hz).2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
          exact hv i (Finset.mem_range.1 hi)
      have hγ : S.sup id < X := (Finset.sup_lt_iff hX0).2 fun z hz => hS z hz
      obtain ⟨H, hγH, hH, hroom⟩ := hwalls _ hγ
      have hlowH : ∀ z ∈ S, z ≤ H := fun z hz => (Finset.le_sup (f := id) hz).trans hγH.le
      let Ψ : Ord → Ord := fun z => if z < X then z else H + δ + (z - X)
      refine ⟨fun t => Ψ (a t), fun t => ?_, ?_⟩
      · by_cases h : a t < X
        · simp only [Ψ, if_pos h]
          exact h
        · simp only [Ψ, if_neg h]
          exact ((add_lt_add_iff_left _).2 (sub_lt_of_lt_add' (not_lt.1 h) (ha t))).trans_le
            hroom
      · intro hp
        apply hn
        let u : ℕ → Ord := fun i => if h : i < m then a ⟨i, h⟩ else v (i - m)
        have hu : ∀ i < m + n, (u i < X ∧ u i ≤ H) ∨ (X ≤ u i ∧ u i < X + c) := by
          intro i hi
          by_cases him : i < m
          · simp only [u, dif_pos him]
            by_cases hlt : a ⟨i, him⟩ < X
            · exact Or.inl ⟨hlt, hlowH _ (Finset.mem_union_left _ (Finset.mem_filter.2
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hlt⟩))⟩
            · exact Or.inr ⟨not_lt.1 hlt, ha _⟩
          · simp only [u, dif_neg him]
            exact Or.inl ⟨hv _ (by omega), hlowH _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))⟩
        have hT := sameType_psi hR hOW hH hδ hI hu
        have hs' : p.inScope (m + n) := by simpa using hs
        refine (eval_congr hR p _ _ _ hs' hT).2 ?_
        refine (eval_congr_eq hR p hs' fun i hi => ?_).1 hp
        by_cases him : i < m
        · simp only [u, dif_pos him]
          rfl
        · simp only [u, dif_neg him]
          have : v (i - m) < X := hv _ (by omega)
          simp only [if_pos this]
  | _ :: _ :: _, hl => exact absurd hl (by simp)

/-! ### 6. A limit of pairs is not a row-two source -/

/-- `∃ x ∀ p q, ¬ (x < p ∧ p < q ∧ p <₂ q)`. -/
def noPairAbove : Mx := .neg (.conj (.conj (.neg (.le 0 2)) (.neg (.le 1 0))) (.row 2 0 1))

theorem sigma_noPairAbove (bound : Ord) (v : ℕ → Ord) :
    sigma rows (· ≤ 2) false bound noPairAbove [1, 2] v ↔
      ∃ x < bound, ∀ p q, p < bound → q < bound → x < p → p < q → ¬ rows 2 p q := by
  rw [sigma_two]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x 0, hx 0, fun p q hp hq hxp hpq h2 => ?_⟩
    have := h ![p, q] (fun t => by fin_cases t <;> simpa)
    simp [noPairAbove, OriginalProblems.Patterns.Matrix.eval, push] at this
    exact this hxp hpq h2
  · rintro ⟨x, hx, h⟩
    refine ⟨![x], fun t => by fin_cases t; simpa, fun y hy => ?_⟩
    simp only [noPairAbove, OriginalProblems.Patterns.Matrix.eval, push]
    simp only [show (0 : ℕ) < 2 from by decide, show (1 : ℕ) < 2 from by decide,
      show ¬ (2 : ℕ) < 2 from by decide, dite_true, dite_false, show (2 : ℕ) - 2 = 0 from rfl,
      show (0 : ℕ) < 1 from by decide, not_le]
    rintro ⟨⟨hxp, hpq⟩, -, h2⟩
    exact h _ _ (hy 0) (hy 1) (by simpa using hxp) hpq h2

/-- **A limit of pairs is not a row-two source** of any `Z` with no proper pair strictly
between `X` and `Z`. -/
theorem not_rows2_of_pairs_cofinal (hR : presents (· ≤ 2) false rows) {X Z : Ord}
    (hXZ : X < Z) (hcof : ∀ x < X, ∃ p q, x < p ∧ p < q ∧ q < X ∧ rows 2 p q)
    (hnone : ∀ p q, X < p → p < q → q < Z → ¬ rows 2 p q) : ¬ rows 2 X Z := by
  intro h
  have key := ((hR.2 2 two_pos le_rfl X Z).1 h).2 [1, 2] (by simp) 0 noPairAbove
    (by simp [noPairAbove, OriginalProblems.Patterns.Matrix.inScope]) (fun _ => 0)
    (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hZ : sigma rows (· ≤ 2) false Z noPairAbove [1, 2] (fun _ => 0) :=
    (sigma_noPairAbove Z _).2 ⟨X, hXZ, fun p q _ hq hxp hpq => hnone p q hxp hpq hq⟩
  obtain ⟨x, hx, hall⟩ := (sigma_noPairAbove X _).1 (key.2 hZ)
  obtain ⟨p, q, hxp, hpq, hqX, h2⟩ := hcof x hx
  exact hall p q (hpq.trans hqX) hqX hxp hpq h2

end LogicUnity.CrossRepo.RnTopPointUnconditional
