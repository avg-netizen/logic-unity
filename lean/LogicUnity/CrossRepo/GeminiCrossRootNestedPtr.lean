import LogicUnity.CrossRepo.RoadCrossRootPtrLaw

/-!
# CROSS-ROOT: nested interior pointers (`nestedPtrRows`)

`nestedPtrRows U S₁ A B S₂` places a nested closed row `closeAt (U ++ S₁) (A ++ B)` inside
a closing row over `U`, followed by a pointer row pointing strictly inside that nested closed
row to the cut `j₂ = slot (U ++ S₁ ++ A)` between `A` and `B`.

Main Lean-checked results (all exact via `Block` and `hasRankRaw_unique`):
1. `nestedBase_eq` & `nestedBase_block`:
   Copy 0 of `nestedPtrRows` is literally `closeAt U (S₁ ⬝ capStep (two A B) ⬝ S₂)`, with exact
   rank `limF g₀ r`, where `g₀ := f₂ ∘ limF (fB ∘ fA) ∘ f₁`.
2. `nestedTail_lift` & `nested_seq_step`:
   Every repeat of `nestedTail` at `j₂ = slot (U ++ S₁ ++ A)` fixes **both** `j₀ = slot U` and
   `j₁ = slot (U ++ S₁)`, producing an alternating crossing chain of `nodeRow j₁ _` and
   `nodeRow j₀ _` rows.
3. `nestedCopy1_mid_block`:
   The prefix of Copy 1 ending at the second `nodeRow j₁ _` row is a closing row over `U₁`
   whose exact rank is `innerF g₀ r := ⨆ n, (limF^[2^(n+1)] g₀) r` — matching the rank of
   the unnested `opRows .inn U (S₁ ⬝ capStep (two A B) ⬝ S₂)` and `ptrRows`.
4. `nestedCopy1_block` & `nestedCopy1_rank_eq`:
   Copy 1 itself is `closeAt U (Z₀ (slot U))` for a genuine `Moves` segment `Z₀` of move
   `f₂ ∘ innerF g₀`. Its exact rank is `limF (f₂ ∘ innerF g₀) r = limF (innerF g₀) r`.

So `nestedPtrRows` already jumps past the unnested `ptrRows` / `opRows .inn` rank `innerF g₀ r`
at **Copy 1 alone** (the first non-trivial repeat of the crossing pair).

Note (honest scope): this file does **not** yet close the outer `closeAt U₂ (nestedTail ...)`
over all `2^(n+1)` copies to obtain the full rank of `nestedPtrRows` itself; it proves the
exact recurrence for all copies, the exact rank of Copy 0, the exact rank of Copy 1's inner
closure (`innerF g₀ r`), and the exact rank of Copy 1 (`limF (innerF g₀) r`).
-/
namespace LogicUnity.CrossRepo.GeminiCrossRootNestedPtr
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {S₁ A B S₂ : ℕ → Pat} {f₁ fA fB f₂ : O → O} {U : Pat} {r y : O}

/-- The unnested interior-pointer rank operator (matching `opRows .inn` and `ptrRows`). -/
noncomputable def innerF (f : O → O) (r : O) : O :=
  ⨆ n : ℕ, (limF^[2^(n+1)] f) r

/-- The base word of `nestedPtrRows`: `closeAt U (S₁ ⬝ capStep (two A B) ⬝ S₂)`. -/
def nestedBase (U : Pat) (S₁ A B S₂ : ℕ → Pat) : Pat :=
  let j₀ := slot U
  let U₁ := U ++ S₁ j₀
  let P := capStep (RoadCrossRoot.Calc.two A B) (slot U₁)
  closeAt U (S₁ j₀ ++ P ++ S₂ (slot (U₁ ++ P)))

/-- The tail segment repeated by `nestedPtrRows` at `j₂ = slot (U ++ S₁ ++ A)`. -/
def nestedTail (U : Pat) (S₁ A B S₂ : ℕ → Pat) : Pat :=
  let j₀ := slot U
  let U₁ := U ++ S₁ j₀
  let j₁ := slot U₁
  let U₂ := U₁ ++ A j₁
  let j₂ := slot U₂
  let U₃ := U₂ ++ B j₂
  let j₃ := slot U₃
  let body := U₃ ++ [nodeRow j₁ j₃] ++ S₂ (j₃ + 1)
  B j₂ ++ [nodeRow j₁ j₃] ++ S₂ (j₃ + 1) ++ [nodeRow j₀ (slot body)]

/-- A closing row over `U ++ S₁ ++ closeAt (U ++ S₁) (A ++ B) ++ S₂`,
followed by a pointer row pointing strictly inside the nested closed row
to the cut `j₂ = slot (U ++ S₁ ++ A)` between `A` and `B`. -/
def nestedPtrRows (U : Pat) (S₁ A B S₂ : ℕ → Pat) : Pat :=
  let j₀ := slot U
  let U₁ := U ++ S₁ j₀
  let U₂ := U₁ ++ A (slot U₁)
  closeAt U₂ (nestedTail U S₁ A B S₂)

theorem nestedBase_eq (U : Pat) (S₁ A B S₂ : ℕ → Pat) :
    let j₀ := slot U
    let U₁ := U ++ S₁ j₀
    let U₂ := U₁ ++ A (slot U₁)
    U₂ ++ nestedTail U S₁ A B S₂ = nestedBase U S₁ A B S₂ := by
  intro j₀ U₁ U₂
  simp only [U₂, U₁, j₀, nestedTail, nestedBase, closeAt, capStep, RoadCrossRoot.Calc.two, slot_add,
    List.length_append, List.append_assoc, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.add_assoc]

/-- Exact rank of Copy 0 (`nestedBase`): `limF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r`. -/
theorem nestedBase_block (h1 : Moves S₁ f₁) (hA : Moves A fA) (hB : Moves B fB) (h2 : Moves S₂ f₂)
    (hU : Block U r) (l : 0 < U.length) (e : (ω:O)^r = r) :
    Block (nestedBase U S₁ A B S₂) (limF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r) ∧
    (ω:O)^(limF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r) = limF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r := by
  have hm := (h1.two ((hA.two hB).cap)).two h2
  have hc := hm.close hU l e
  simpa only [nestedBase, RoadCrossRoot.Calc.two, slot_add, List.length_append, List.append_assoc,
    Function.comp_assoc] using hc

theorem nested_seq_one (U : Pat) (S₁ A B S₂ : ℕ → Pat) :
    let j₀ := slot U
    let U₁ := U ++ S₁ j₀
    let U₂ := U₁ ++ A (slot U₁)
    Product.sequence U₂ (nestedTail U S₁ A B S₂) 1 = nestedBase U S₁ A B S₂ := by
  intro j₀ U₁ U₂
  rw [seq_one, nestedBase_eq]

/-- The shift of `nestedTail` under `liftAt j₂ d` fixes **both** `j₀` and `j₁`. -/
theorem nestedTail_lift (h1 : Segment S₁) (hA : Segment A) (hB : Segment B) (h2 : Segment S₂)
    (l : 0 < U.length) (d : ℕ) :
    let j₀ := slot U
    let U₁ := U ++ S₁ j₀
    let j₁ := slot U₁
    let U₂ := U₁ ++ A j₁
    let j₂ := slot U₂
    let j₃ := j₂ + (B j₂).length
    let j₄ := j₃ + 1 + (S₂ (j₃ + 1)).length
    liftAt j₂ d (nestedTail U S₁ A B S₂) =
      B (j₂ + d) ++ [nodeRow j₁ (j₃ + d)] ++ S₂ (j₃ + d + 1) ++ [nodeRow j₀ (j₄ + d)] := by
  intro j₀ U₁ j₁ U₂ j₂ j₃ j₄
  have h4 : 4 < j₀ := slot_gt l
  have p1 : 0 < (S₁ j₀).length := h1.pos h4
  have hj1 : j₁ = j₀ + (S₁ j₀).length := slot_add U (S₁ j₀)
  have pA : 0 < (A j₁).length := hA.pos (by omega)
  have hj2 : j₂ = j₁ + (A j₁).length := slot_add U₁ (A j₁)
  have hj3_eq : slot (U₂ ++ B j₂) = j₃ := slot_add U₂ (B j₂)
  have hj4_eq : slot (U₂ ++ B j₂ ++ [nodeRow j₁ j₃] ++ S₂ (j₃ + 1)) = j₄ := by
    rw [slot_add, slot_add, slot_add]
    simp only [List.length_cons, List.length_nil]
    dsimp only [j₄, j₃]
  simp only [nestedTail]
  rw [hj3_eq, hj4_eq]
  simp only [lift_append]
  rw [hB.shift j₂ (by omega) j₂ (by omega) le_rfl d]
  rw [lift_row (by omega : 3 ≤ j₂) (by omega : 3 ≤ j₁) (by omega : j₂ ≤ j₃)]
  rw [h2.shift (j₃ + 1) (by omega) j₂ (by omega) (by omega) d]
  rw [lift_row (by omega : 3 ≤ j₂) (by omega : 3 ≤ j₀) (by omega : j₂ ≤ j₄)]
  simp only [sh, if_pos (by omega : j₁ < j₂), if_pos (by omega : j₀ < j₂)]
  congr 1; congr 1; congr 1
  simp only [Nat.add_right_comm]

/-- Exact copy-step recurrence for `sequence U₂ (nestedTail U S₁ A B S₂) (n + 1)`:
each new copy appends `B`, a `nodeRow` back to `j₁ = slot U₁`, `S₂`, and a `nodeRow` back
to `j₀ = slot U`. -/
theorem nested_seq_step (h1 : Segment S₁) (hA : Segment A) (hB : Segment B) (h2 : Segment S₂)
    (l : 0 < U.length) (n : ℕ) :
    let j₀ := slot U
    let U₁ := U ++ S₁ j₀
    let j₁ := slot U₁
    let U₂ := U₁ ++ A j₁
    let Q := nestedTail U S₁ A B S₂
    let W := Product.sequence U₂ Q n
    let w := slot W
    let w₃ := w + (B w).length
    Product.sequence U₂ Q (n + 1) =
      W ++ B w ++ [nodeRow j₁ w₃] ++ S₂ (w₃ + 1) ++ [nodeRow j₀ (slot (W ++ B w ++ [nodeRow j₁ w₃] ++ S₂ (w₃ + 1)))] := by
  intro j₀ U₁ j₁ U₂ Q W w w₃
  set j₂ := slot U₂ with hj₂
  set j₃ := j₂ + (B j₂).length with hj₃
  set j₄ := j₃ + 1 + (S₂ (j₃ + 1)).length with hj₄
  set d := Q.length * n with hd
  have h4 : 4 < j₀ := slot_gt l
  have p1 : 0 < (S₁ j₀).length := h1.pos h4
  have hj1 : j₁ = j₀ + (S₁ j₀).length := slot_add U (S₁ j₀)
  have pA : 0 < (A j₁).length := hA.pos (by omega)
  have hj2_eq : j₂ = j₁ + (A j₁).length := slot_add U₁ (A j₁)
  have hw : w = j₂ + d := by
    simpa only [W, w, hj₂, hd] using sequence_slot U₂ Q n
  have blen : (B (j₂ + d)).length = (B j₂).length := by
    rw [← hB.shift j₂ (by omega) j₂ (by omega) le_rfl d, Above.lift_len]
  have slen : (S₂ (j₃ + d + 1)).length = (S₂ (j₃ + 1)).length := by
    rw [← show liftAt j₂ d (S₂ (j₃ + 1)) = S₂ (j₃ + d + 1) from by
      simpa only [Nat.add_right_comm] using h2.shift (j₃ + 1) (by omega) j₂ (by omega) (by omega) d,
      Above.lift_len]
  have hw3 : w₃ = j₃ + d := by
    dsimp only [w₃]; rw [hw, blen, hj₃]; omega
  have hslot_end : slot (W ++ B w ++ [nodeRow j₁ w₃] ++ S₂ (w₃ + 1)) = j₄ + d := by
    rw [slot_add, slot_add, slot_add]
    simp only [List.length_cons, List.length_nil]
    rw [hw, hw3, blen, slen, hj₄]; omega
  rw [sequence_step, nestedTail_lift h1 hA hB h2 l d]
  change W ++ (B (j₂ + d) ++ [nodeRow j₁ (j₃ + d)] ++ S₂ (j₃ + d + 1) ++ [nodeRow j₀ (j₄ + d)]) = _
  rw [← hw, ← hw3, ← hslot_end]
  simp only [List.append_assoc]

/-! ## Copy 1: exact rank of the inner closure and of Copy 1 itself -/

/-- Auxiliary sequence of moves for `closeAt U₁ T₀`:
`itN_S 0 = capStep L₀ ⬝ B`, `itN_S (m+1) = capStep (itN_S m ⬝ Q₁) ⬝ B`. -/
def itNW (S₁ P S₂ B : ℕ → Pat) : ℕ → ℕ → Pat
  | 0 => RoadCrossRoot.Calc.two (capStep (RoadCrossRoot.Calc.two (RoadCrossRoot.Calc.two S₁ P) S₂)) B
  | m + 1 =>
    RoadCrossRoot.Calc.two (capStep (RoadCrossRoot.Calc.two (itNW S₁ P S₂ B m) (RoadCrossRoot.Calc.two P S₂))) B

noncomputable def itNF (f₁ fP f₂ fB : O → O) : ℕ → O → O
  | 0 => fB ∘ limF (f₂ ∘ fP ∘ f₁)
  | m + 1 => fB ∘ limF ((f₂ ∘ fP) ∘ itNF f₁ fP f₂ fB m)

theorem moves_itNW {P : ℕ → Pat} {fP : O → O}
    (h1 : Moves S₁ f₁) (hP : Moves P fP) (h2 : Moves S₂ f₂) (hB : Moves B fB) :
    ∀ m, Moves (itNW S₁ P S₂ B m) (itNF f₁ fP f₂ fB m)
  | 0 => ((h1.two hP).two h2).cap.two hB
  | m + 1 => ((moves_itNW h1 hP h2 hB m).two (hP.two h2)).cap.two hB

/-- Exact comparison between `itNF` and iterates of `limF g₀` (for `g₀ = f₂ ∘ fP ∘ f₁`,
assuming `fB ≤ fP`). -/
theorem itNF_ge {P : ℕ → Pat} {fP : O → O}
    (h1 : Moves S₁ f₁) (hP : Moves P fP) (h2 : Moves S₂ f₂) (hB : Moves B fB) :
    ∀ m r, (limF^[m + 1] (f₂ ∘ fP ∘ f₁)) r ≤ itNF f₁ fP f₂ fB m r
  | 0, r => by
    simp only [itNF, Function.comp_apply]
    exact hB.le _
  | m + 1, r => by
    set g₀ := f₂ ∘ fP ∘ f₁
    have hM0 : Moves (RoadCrossRoot.Calc.two (RoadCrossRoot.Calc.two S₁ P) S₂) g₀ :=
      (h1.two hP).two h2
    rw [Function.iterate_succ_apply']
    have hle : ∀ x, (limF^[m + 1] g₀) x ≤ (f₂ ∘ fP) (itNF f₁ fP f₂ fB m x) := fun x =>
      (itNF_ge h1 hP h2 hB m x).trans ((hP.le _).trans (h2.le _))
    exact (limF_le (hM0.capN (m + 1)).mono hle r).trans (hB.le _)

theorem itNF_le {P : ℕ → Pat} {fP : O → O}
    (h1 : Moves S₁ f₁) (hP : Moves P fP) (h2 : Moves S₂ f₂) (hB : Moves B fB)
    (hBP : ∀ x, fB x ≤ fP x) :
    ∀ m r, itNF f₁ fP f₂ fB m r ≤ (limF^[2 * m + 2] (f₂ ∘ fP ∘ f₁)) r
  | 0, r => by
    set g₀ := f₂ ∘ fP ∘ f₁
    have hM0 : Moves (RoadCrossRoot.Calc.two (RoadCrossRoot.Calc.two S₁ P) S₂) g₀ :=
      (h1.two hP).two h2
    have hQ : Moves (RoadCrossRoot.Calc.two P S₂) (f₂ ∘ fP) := hP.two h2
    simp only [itNF, Function.comp_apply, Nat.mul_zero, Nat.zero_add]
    have hb : fB (limF g₀ r) ≤ limF g₀ (limF g₀ r) :=
      (hBP _).trans ((h2.le _).trans ((hQ.mono (h1.le _)).trans (hM0.lim_ge _ 1)))
    have hstep := (hM0.capN 1).lim_ge r 2
    rw [show (limF^[2] g₀) r = limF (limF^[1] g₀) r by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply']]
    simpa only [Function.iterate_succ_apply', Function.iterate_one] using hb.trans hstep
  | m + 1, r => by
    set g₀ := f₂ ∘ fP ∘ f₁
    have hM0 : Moves (RoadCrossRoot.Calc.two (RoadCrossRoot.Calc.two S₁ P) S₂) g₀ :=
      (h1.two hP).two h2
    have hM_it := moves_itNW h1 hP h2 hB m
    have hQ : Moves (RoadCrossRoot.Calc.two P S₂) (f₂ ∘ fP) := hP.two h2
    have ih : ∀ x, itNF f₁ fP f₂ fB m x ≤ (limF^[2 * m + 2] g₀) x := itNF_le h1 hP h2 hB hBP m
    have hc := hM0.capN (2 * m + 2)
    have h1' : ∀ x, (f₂ ∘ fP) (itNF f₁ fP f₂ fB m x) ≤ (limF^[2 * m + 2] g₀)^[2] x := fun x => by
      have hg : ∀ y, (f₂ ∘ fP) y ≤ g₀ y := fun y => hQ.mono (h1.le y)
      have hgl : ∀ y, g₀ y ≤ (limF^[2 * m + 2] g₀) y := fun y =>
        (hM0.lim_ge y 1).trans (hM0.level_le y (by omega : 1 ≤ 2 * m + 2))
      rw [Function.iterate_succ_apply', Function.iterate_one]
      exact (hQ.mono (ih x)).trans ((hg _).trans (hgl _))
    have hlim : limF ((f₂ ∘ fP) ∘ itNF f₁ fP f₂ fB m) r ≤ (limF^[2 * m + 3] g₀) r := by
      have hstep : limF ((f₂ ∘ fP) ∘ itNF f₁ fP f₂ fB m) r ≤ limF ((limF^[2 * m + 2] g₀)^[2]) r :=
        limF_le (hQ.mono.comp hM_it.mono) h1' r
      have heq : limF ((limF^[2 * m + 2] g₀)^[2]) r ≤ limF (limF^[2 * m + 2] g₀) r := by
        refine Ordinal.iSup_le fun n => ?_
        have hiter : ((limF^[2 * m + 2] g₀)^[2])^[2 ^ (n + 1)] r =
            (limF^[2 * m + 2] g₀)^[2 * 2 ^ (n + 1)] r := by
          rw [← Function.iterate_mul]
        rw [hiter]
        exact hc.lim_ge r _
      have hsucc : limF (limF^[2 * m + 2] g₀) r = (limF^[2 * m + 3] g₀) r := by
        rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega]
        exact (Function.iterate_succ_apply' limF (2 * m + 2) g₀ ▸ rfl)
      exact hstep.trans (heq.trans hsucc.le)
    have hB' : fB (limF ((f₂ ∘ fP) ∘ itNF f₁ fP f₂ fB m) r) ≤
        (limF^[2 * m + 3] g₀) (limF^[2 * m + 3] g₀ r) := by
      have hbg : ∀ y, fB y ≤ g₀ y := fun y => (hBP y).trans ((h2.le _).trans (hQ.mono (h1.le y)))
      have hgl : ∀ y, g₀ y ≤ (limF^[2 * m + 3] g₀) y := fun y =>
        (hM0.lim_ge y 1).trans (hM0.level_le y (by omega : 1 ≤ 2 * m + 3))
      exact (hB.mono hlim).trans ((hbg _).trans (hgl _))
    have hc3 := hM0.capN (2 * m + 3)
    have h3 : (limF^[2 * m + 3] g₀) ((limF^[2 * m + 3] g₀) r) ≤ (limF^[2 * m + 4] g₀) r := by
      have h2' : (limF^[2 * m + 3] g₀)^[2] r = (limF^[2 * m + 3] g₀) ((limF^[2 * m + 3] g₀) r) := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', Function.iterate_one]
      have hsucc : limF (limF^[2 * m + 3] g₀) r = (limF^[2 * m + 4] g₀) r := by
        rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega]
        exact (Function.iterate_succ_apply' limF (2 * m + 3) g₀ ▸ rfl)
      exact (h2' ▸ hc3.lim_ge r 2).trans hsucc.le
    change fB (limF ((f₂ ∘ fP) ∘ itNF f₁ fP f₂ fB m) r) ≤ (limF^[2 * m + 4] g₀) r
    exact hB'.trans h3

/-- The supremum of `itNF` over `2^(n+1)-1` is exactly `innerF (f₂ ∘ fP ∘ f₁) r`. -/
theorem itNF_iSup_eq {P : ℕ → Pat} {fP : O → O}
    (h1 : Moves S₁ f₁) (hP : Moves P fP) (h2 : Moves S₂ f₂) (hB : Moves B fB)
    (hBP : ∀ x, fB x ≤ fP x) (r : O) :
    (⨆ n : ℕ, itNF f₁ fP f₂ fB (2 ^ (n + 1) - 1) r) = innerF (f₂ ∘ fP ∘ f₁) r := by
  set g₀ := f₂ ∘ fP ∘ f₁
  have hM0 : Moves (RoadCrossRoot.Calc.two (RoadCrossRoot.Calc.two S₁ P) S₂) g₀ :=
    (h1.two hP).two h2
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) (Ordinal.iSup_le fun n => ?_)
  · refine (itNF_le h1 hP h2 hB hBP _ r).trans ?_
    refine le_trans ?_ (Ordinal.le_iSup (fun k : ℕ => (limF^[2 ^ (k + 1)] g₀) r) (n + 2))
    have p1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hle : 2 * (2 ^ (n + 1) - 1) + 2 ≤ 2 ^ (n + 3) := by
      have : 2 ^ (n + 3) = 4 * 2 ^ (n + 1) := by ring
      omega
    exact hM0.level_le r hle
  · refine le_trans ?_ (Ordinal.le_iSup (fun k : ℕ => itNF f₁ fP f₂ fB (2 ^ (k + 1) - 1) r) n)
    have hge := itNF_ge h1 hP h2 hB (2 ^ (n + 1) - 1) r
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at hge
    exact hge

/-- The closing body of Copy 1's inner closure:
`U₁ ++ T₀ = nestedBase U S₁ A B S₂ ++ B (slot (nestedBase U S₁ A B S₂))`. -/
def nestedCopy1Tail (U : Pat) (S₁ A B S₂ : ℕ → Pat) : Pat :=
  let j₀ := slot U
  let U₁ := U ++ S₁ j₀
  let j₁ := slot U₁
  let P := capStep (RoadCrossRoot.Calc.two A B) j₁
  let U₂ := U₁ ++ P
  let j₂ := slot U₂
  let U₃ := U₂ ++ S₂ j₂
  P ++ S₂ j₂ ++ [nodeRow j₀ (slot U₃)] ++ B (slot U₃ + 1)

theorem nestedCopy1_seq (h1 : Segment S₁) (hA : Segment A) (hB : Segment B) (h2 : Segment S₂)
    (l : 0 < U.length) :
    ∀ m : ℕ,
      let j₀ := slot U
      let U₁ := U ++ S₁ j₀
      let P := capStep (RoadCrossRoot.Calc.two A B)
      Product.sequence U₁ (nestedCopy1Tail U S₁ A B S₂) (m + 1) =
        U ++ itNW S₁ P S₂ B m j₀
  | 0 => by
    simp only [seq_one, nestedCopy1Tail, itNW, capStep, RoadCrossRoot.Calc.two, slot_add,
      List.length_append, List.append_assoc, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_assoc]
  | m + 1 => by
    intro j₀ U₁ P
    set j₁ := slot U₁ with hj₁
    set Q₁ := nestedCopy1Tail U S₁ A B S₂ with hQ₁
    set d := Q₁.length * (m + 1) with hd
    have h4 : 4 < j₀ := slot_gt l
    have p1 : 0 < (S₁ j₀).length := h1.pos h4
    have hj1_eq : j₁ = j₀ + (S₁ j₀).length := slot_add U (S₁ j₀)
    have hP : Segment P := (segment_two hA hB).cap
    set p_len := (P j₁).length with hp_len
    set s2_pos := j₁ + p_len with hs2_pos
    set s2_len := (S₂ s2_pos).length with hs2_len
    set n0_pos := s2_pos + s2_len with hn0_pos
    have hQ1_eq : Q₁ = P j₁ ++ S₂ s2_pos ++ [nodeRow j₀ n0_pos] ++ B (n0_pos + 1) := by
      simp only [Q₁, nestedCopy1Tail, P, j₁, U₁, j₀, slot_add, p_len, s2_pos, s2_len, n0_pos]
    have hP_shift : liftAt j₁ d (P j₁) = P (j₁ + d) :=
      hP.shift j₁ (by omega) j₁ (by omega) le_rfl d
    have hS2_shift : liftAt j₁ d (S₂ s2_pos) = S₂ (s2_pos + d) :=
      h2.shift s2_pos (by omega) j₁ (by omega) (by omega) d
    have hB_shift : liftAt j₁ d (B (n0_pos + 1)) = B (n0_pos + d + 1) := by
      simpa only [Nat.add_right_comm] using hB.shift (n0_pos + 1) (by omega) j₁ (by omega) (by omega) d
    have hrow_shift : liftAt j₁ d [nodeRow j₀ n0_pos] = [nodeRow j₀ (n0_pos + d)] := by
      rw [lift_row (by omega : 3 ≤ j₁) (by omega : 3 ≤ j₀) (by omega : j₁ ≤ n0_pos)]
      simp only [sh, if_pos (by omega : j₀ < j₁)]
    have hPlen : (P (j₁ + d)).length = p_len := by
      rw [← hP_shift, Above.lift_len]
    have hS2len : (S₂ (s2_pos + d)).length = s2_len := by
      rw [← hS2_shift, Above.lift_len]
    have ih := nestedCopy1_seq h1 hA hB h2 l m
    have hq : slot (U ++ itNW S₁ P S₂ B m j₀) = j₁ + d := by
      have q := sequence_slot U₁ Q₁ (m + 1)
      rw [ih] at q
      exact q
    rw [sequence_step, ih]
    change U ++ itNW S₁ P S₂ B m j₀ ++ liftAt j₁ d Q₁ = _
    rw [hQ1_eq]
    simp only [lift_append]
    rw [hP_shift, hS2_shift, hrow_shift, hB_shift]
    simp only [itNW, RoadCrossRoot.Calc.two, capStep, List.length_append,
      List.append_assoc, List.length_cons, List.length_nil]
    have hj_step : j₀ + (itNW S₁ P S₂ B m j₀).length = j₁ + d := by
      rw [← slot_add U (itNW S₁ P S₂ B m j₀)]; exact hq
    rw [← Nat.add_assoc j₀ (itNW S₁ P S₂ B m j₀).length _, hj_step]
    have hs2_eq : j₁ + d + p_len = s2_pos + d := by dsimp only [s2_pos]; omega
    have hn0_eq : j₁ + d + (p_len + s2_len) = n0_pos + d := by dsimp only [n0_pos, s2_pos]; omega
    rw [hPlen, hs2_eq, hS2len, hn0_eq]
    congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
    dsimp only [n0_pos, s2_pos]; omega

/-- The inner closure of Copy 1 has exact rank `innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r` —
matching the unnested `opRows .inn U (S₁ ⬝ capStep (two A B) ⬝ S₂)` and `ptrRows`. -/
theorem nestedCopy1_mid_block (h1 : Moves S₁ f₁) (hA : Moves A fA) (hB : Moves B fB) (h2 : Moves S₂ f₂)
    (hU : Block U r) (l : 0 < U.length) (e : (ω:O)^r = r) :
    let j₀ := slot U
    let U₁ := U ++ S₁ j₀
    Block (closeAt U₁ (nestedCopy1Tail U S₁ A B S₂)) (innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r) ∧
    (ω:O)^(innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r) = innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r := by
  intro j₀ U₁
  set P := capStep (RoadCrossRoot.Calc.two A B)
  have hP : Moves P (limF (fB ∘ fA)) := (hA.two hB).cap
  have hBP : ∀ x, fB x ≤ limF (fB ∘ fA) x := fun x =>
    (hA.le x |> hB.mono).trans ((hA.two hB).lim_ge x 1)
  have step : ∀ n : ℕ,
      Block (Product.sequence U₁ (nestedCopy1Tail U S₁ A B S₂) (2 ^ (n + 1)))
        (itNF f₁ (limF (fB ∘ fA)) f₂ fB (2 ^ (n + 1) - 1) r) := fun n => by
    have q := nestedCopy1_seq h1.seg hA.seg hB.seg h2.seg l (2 ^ (n + 1) - 1)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at q
    rw [q]
    exact ((moves_itNW h1 hP h2 hB _).run hU l e).1
  have one : Block (U₁ ++ nestedCopy1Tail U S₁ A B S₂) (itNF f₁ (limF (fB ∘ fA)) f₂ fB 0 r) := by
    have q := ((moves_itNW h1 hP h2 hB 0).run hU l e).1
    rwa [← nestedCopy1_seq h1.seg hA.seg hB.seg h2.seg l 0, seq_one] at q
  have htail_pos : 0 < (nestedCopy1Tail U S₁ A B S₂).length := by
    simp only [nestedCopy1Tail, List.length_append, List.length_cons, List.length_nil]
    omega
  have c := Block.close one htail_pos step
  have hs := itNF_iSup_eq h1 hP h2 hB hBP r
  have hM0 : Moves (RoadCrossRoot.Calc.two (RoadCrossRoot.Calc.two S₁ P) S₂)
      (f₂ ∘ limF (fB ∘ fA) ∘ f₁) := (h1.two hP).two h2
  have heps : (ω:O)^(innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r) =
      innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) r := by
    refine eps_sup fun n => ?_
    obtain ⟨t, ht⟩ : ∃ t, 2 ^ (n + 1) = t + 1 :=
      ⟨2 ^ (n + 1) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
    rw [ht, Function.iterate_succ_apply']
    exact ((hM0.capN t).close hU l e).2
  exact ⟨by rwa [hs] at c, heps⟩

/-- The segment representing the interior of Copy 1 (`Z₀` such that `Copy 1 = closeAt U (Z₀ (slot U))`). -/
def nestedCopy1Seg (S₁ A B S₂ : ℕ → Pat) (j₀ : ℕ) : Pat :=
  let j₁ := j₀ + (S₁ j₀).length
  let P := capStep (RoadCrossRoot.Calc.two A B)
  let p := P j₁
  let j₂ := j₁ + p.length
  let s2 := S₂ j₂
  let j₃ := j₂ + s2.length
  let b := B (j₃ + 1)
  let j₄ := j₃ + 1 + b.length
  S₁ j₀ ++ p ++ s2 ++ [nodeRow j₀ j₃] ++ b ++ [nodeRow j₁ j₄] ++ S₂ (j₄ + 1)

theorem nestedCopy1Seg_isSeg (h1 : Segment S₁) (hA : Segment A) (hB : Segment B) (h2 : Segment S₂) :
    Segment (nestedCopy1Seg S₁ A B S₂) := by
  have hP : Segment (capStep (RoadCrossRoot.Calc.two A B)) := (segment_two hA hB).cap
  refine ⟨fun {j} hj => ?_, fun {j} hj {k} hk hjk d => ?_⟩
  · obtain ⟨R, hR⟩ := h1.head j hj
    simp only [nestedCopy1Seg, hR, List.cons_append]
    exact ⟨_, rfl⟩
  · have p1 := h1.pos hj
    set j₁ := j + (S₁ j).length with hj₁
    have hj1 : 4 < j₁ := by omega
    set P := capStep (RoadCrossRoot.Calc.two A B) with hPdef
    have pp := hP.pos hj1
    set j₂ := j₁ + (P j₁).length with hj₂
    have hj2 : 4 < j₂ := by omega
    have ps2 := h2.pos hj2
    set j₃ := j₂ + (S₂ j₂).length with hj₃
    have hj3 : 4 < j₃ + 1 := by omega
    have pb := hB.pos hj3
    set j₄ := j₃ + 1 + (B (j₃ + 1)).length with hj₄
    change liftAt k d (S₁ j ++ P j₁ ++ S₂ j₂ ++ [nodeRow j j₃] ++ B (j₃ + 1) ++ [nodeRow j₁ j₄] ++ S₂ (j₄ + 1)) = _
    simp only [lift_append]
    have s1 := h1.shift j hj k hk hjk d
    have l1 : (S₁ (j + d)).length = (S₁ j).length := by
      rw [← h1.shift j hj j hj le_rfl d, Above.lift_len]
    have sP := hP.shift j₁ hj1 k hk (by omega) d
    have lP : (P (j₁ + d)).length = (P j₁).length := by
      rw [← hP.shift j₁ hj1 j₁ hj1 le_rfl d, Above.lift_len]
    have s2 := h2.shift j₂ hj2 k hk (by omega) d
    have l2 : (S₂ (j₂ + d)).length = (S₂ j₂).length := by
      rw [← h2.shift j₂ hj2 j₂ hj2 le_rfl d, Above.lift_len]
    have sB := hB.shift (j₃ + 1) hj3 k hk (by omega) d
    have lB : (B (j₃ + 1 + d)).length = (B (j₃ + 1)).length := by
      rw [← hB.shift (j₃ + 1) hj3 (j₃ + 1) hj3 le_rfl d, Above.lift_len]
    have s2' := h2.shift (j₄ + 1) (by omega) k hk (by omega) d
    have r1 : liftAt k d [nodeRow j j₃] = [nodeRow (j + d) (j₃ + d)] := by
      rw [lift_row (by omega) (by omega) (by omega)]; simp only [sh, if_neg (by omega : ¬ j < k)]
    have r2 : liftAt k d [nodeRow j₁ j₄] = [nodeRow (j₁ + d) (j₄ + d)] := by
      rw [lift_row (by omega) (by omega) (by omega)]; simp only [sh, if_neg (by omega : ¬ j₁ < k)]
    rw [s1, sP, s2, r1, sB, r2, s2']
    dsimp only [nestedCopy1Seg]
    rw [show j + d + (S₁ (j + d)).length = j₁ + d by rw [l1, hj₁]; omega]
    rw [← hPdef, show j₁ + d + (P (j₁ + d)).length = j₂ + d by rw [lP, hj₂]; omega]
    rw [show j₂ + d + (S₂ (j₂ + d)).length = j₃ + d by rw [l2, hj₃]; omega]
    rw [show j₃ + d + 1 = j₃ + 1 + d by omega]
    rw [show j₃ + 1 + d + (B (j₃ + 1 + d)).length = j₄ + d by rw [lB, hj₄]; omega]
    rw [show j₄ + d + 1 = j₄ + 1 + d by omega]

theorem nestedCopy1Seg_moves (h1 : Moves S₁ f₁) (hA : Moves A fA) (hB : Moves B fB) (h2 : Moves S₂ f₂) :
    Moves (nestedCopy1Seg S₁ A B S₂) (f₂ ∘ innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁)) := by
  have hP : Moves (capStep (RoadCrossRoot.Calc.two A B)) (limF (fB ∘ fA)) := (hA.two hB).cap
  have hM0 : Moves (RoadCrossRoot.Calc.two (RoadCrossRoot.Calc.two S₁ (capStep (RoadCrossRoot.Calc.two A B))) S₂)
      (f₂ ∘ limF (fB ∘ fA) ∘ f₁) := (h1.two hP).two h2
  have hmono : Monotone (innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁)) := fun _ _ h =>
    Ordinal.iSup_le fun n => ((hM0.capN (2 ^ (n + 1))).mono h).trans
      (Ordinal.le_iSup (fun k : ℕ => (limF^[2 ^ (k + 1)] (f₂ ∘ limF (fB ∘ fA) ∘ f₁)) _) n)
  have hle : ∀ x, x ≤ innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁) x := fun x =>
    ((hM0.capN 2).le x).trans (Ordinal.le_iSup (fun k : ℕ => (limF^[2 ^ (k + 1)] _) x) 0)
  refine ⟨nestedCopy1Seg_isSeg h1.seg hA.seg hB.seg h2.seg,
    h2.mono.comp hmono, fun x => (hle x).trans (h2.le _), fun V r hV l e => ?_⟩
  obtain ⟨hmid, heps⟩ := nestedCopy1_mid_block h1 hA hB h2 hV l e
  have hmid_eq : V ++ nestedCopy1Seg S₁ A B S₂ (slot V) =
      closeAt (V ++ S₁ (slot V)) (nestedCopy1Tail V S₁ A B S₂) ++
        S₂ (slot (closeAt (V ++ S₁ (slot V)) (nestedCopy1Tail V S₁ A B S₂))) := by
    simp only [nestedCopy1Seg, nestedCopy1Tail, closeAt, slot_add, List.length_append,
      List.append_assoc, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc]
  rw [hmid_eq]
  exact h2.run hmid (by simp only [closeAt, List.length_append, List.length_cons, List.length_nil]; omega) heps

/-- Copy 1 of `nestedPtrRows` is literally `closeAt U (nestedCopy1Seg S₁ A B S₂ (slot U))`. -/
theorem nestedCopy1_eq (h1 : Segment S₁) (hA : Segment A) (hB : Segment B) (h2 : Segment S₂)
    (l : 0 < U.length) :
    let j₀ := slot U
    let U₁ := U ++ S₁ j₀
    let U₂ := U₁ ++ A (slot U₁)
    Product.sequence U₂ (nestedTail U S₁ A B S₂) 2 =
      closeAt U (nestedCopy1Seg S₁ A B S₂ j₀) := by
  intro j₀ U₁ U₂
  rw [nested_seq_step h1 hA hB h2 l 1, nested_seq_one]
  simp only [j₀, nestedBase, nestedCopy1Seg, closeAt, slot_add, List.length_append,
    List.append_assoc, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_assoc]

/-- Exact rank of Copy 1: `limF (f₂ ∘ innerF g₀) r`. -/
theorem nestedCopy1_block (h1 : Moves S₁ f₁) (hA : Moves A fA) (hB : Moves B fB) (h2 : Moves S₂ f₂)
    (hU : Block U r) (l : 0 < U.length) (e : (ω:O)^r = r) :
    let j₀ := slot U
    let U₁ := U ++ S₁ j₀
    let U₂ := U₁ ++ A (slot U₁)
    Block (Product.sequence U₂ (nestedTail U S₁ A B S₂) 2)
      (limF (f₂ ∘ innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁)) r) ∧
    (ω:O)^(limF (f₂ ∘ innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁)) r) =
      limF (f₂ ∘ innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁)) r := by
  intro j₀ U₁ U₂
  rw [nestedCopy1_eq h1.seg hA.seg hB.seg h2.seg l]
  exact (nestedCopy1Seg_moves h1 hA hB h2).close hU l e

/-- Because `f₂ ≤ g₀ ≤ limF g₀ ≤ innerF g₀`, Copy 1's rank simplifies to `limF (innerF g₀) r`. -/
theorem nestedCopy1_rank_eq (h1 : Moves S₁ f₁) (hA : Moves A fA) (hB : Moves B fB) (h2 : Moves S₂ f₂)
    (r : O) :
    limF (f₂ ∘ innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁)) r =
      limF (innerF (f₂ ∘ limF (fB ∘ fA) ∘ f₁)) r := by
  set g₀ := f₂ ∘ limF (fB ∘ fA) ∘ f₁
  have hP : Moves (capStep (RoadCrossRoot.Calc.two A B)) (limF (fB ∘ fA)) := (hA.two hB).cap
  have hM0 : Moves (RoadCrossRoot.Calc.two (RoadCrossRoot.Calc.two S₁ (capStep (RoadCrossRoot.Calc.two A B))) S₂) g₀ :=
    (h1.two hP).two h2
  have hmono : Monotone (innerF g₀) := fun _ _ h =>
    Ordinal.iSup_le fun n => ((hM0.capN (2 ^ (n + 1))).mono h).trans
      (Ordinal.le_iSup (fun k : ℕ => (limF^[2 ^ (k + 1)] g₀) _) n)
  have hle_in : ∀ x, x ≤ innerF g₀ x := fun x =>
    ((hM0.capN 2).le x).trans (Ordinal.le_iSup (fun k : ℕ => (limF^[2 ^ (k + 1)] g₀) x) 0)
  have h2_in : ∀ x, f₂ x ≤ innerF g₀ x := fun x =>
    (h2.mono ((h1.le x).trans (hP.le _))).trans
      ((hM0.lim_ge x 1).trans (hM0.level_le x (by omega : 1 ≤ 2) |>.trans
        (Ordinal.le_iSup (fun k : ℕ => (limF^[2 ^ (k + 1)] g₀) x) 0)))
  refine le_antisymm ?_ (limF_le hmono (fun x => h2.le _) r)
  have hstep : limF (f₂ ∘ innerF g₀) r ≤ limF ((innerF g₀)^[2]) r :=
    limF_le (h2.mono.comp hmono) (fun x => by
      rw [Function.iterate_succ_apply', Function.iterate_one]; exact h2_in _) r
  refine hstep.trans (Ordinal.iSup_le fun n => ?_)
  rw [← Function.iterate_mul]
  have hge := (hmono.iterate_le_of_le (fun _ => le_rfl) (2 * 2 ^ (n + 1)) r)
  have hle_pow : 2 * 2 ^ (n + 1) ≤ 2 ^ (n + 2) := by ring_nf; omega
  have hiter_le : (innerF g₀)^[2 * 2 ^ (n + 1)] r ≤ (innerF g₀)^[2 ^ (n + 2)] r :=
    monotone_nat_of_le_succ (f := fun k => (innerF g₀)^[k] r)
      (fun k => by rw [Function.iterate_succ_apply']; exact hle_in _) hle_pow
  exact hiter_le.trans (Ordinal.le_iSup (fun k : ℕ => (innerF g₀)^[2 ^ (k + 1)] r) (n + 1))

end LogicUnity.CrossRepo.GeminiCrossRootNestedPtr

#print axioms LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedBase_eq
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedBase_block
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedTail_lift
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nested_seq_step
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedCopy1_mid_block
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedCopy1_block
#print axioms LogicUnity.CrossRepo.GeminiCrossRootNestedPtr.nestedCopy1_rank_eq
