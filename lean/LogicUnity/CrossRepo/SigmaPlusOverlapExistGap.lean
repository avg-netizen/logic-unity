import LogicUnity.CrossRepo.SigmaPlusOverlapExist

/-! # Equal pinned positive types do not give a Σ₁⁺ map

An explicit pair of capped views (one data relation `E` on `ℕ ×ₗ ℕ`, low
views, caps `eS = (2,1)` and `cT = (4,0)`, parameters the points `(0,n)`
below `aS = (1,0)`) in which

* every finite configuration of the target, with its parameters and cap,
  pulls back to the source with the parameters fixed and `cT ↦ eS`
  (`gap_back`), and
* every finite configuration of the source pushes forward with the
  parameters fixed and `eS ↦ cT` (`gap_forth`),

so the pinned positive types of the parameters together with the cap are
**equal** on the two sides, yet **no** Σ₁⁺ map fixes the parameters and
sends `eS ↦ cT` (`gap_no_map`). The source point `(2,0)` carries the
infinite positive type `{E((0,n), ·) : n ∈ ℕ}`; in the target only `(2,0)`
realizes it, and that choice is refuted by the back condition, since the
target has points strictly between `(2,0)` and its cap and the source has
none. Finitely many atoms at a time are always realized lower down.

The missing ingredient is the realization of an infinitary positive type
by a point whose own positive type is not larger: a saturation/omission
property, not a property of theories. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist

open ReflectionCompletion

namespace Gap

abbrev L2 := Lex (ℕ × ℕ)

def pt (i k : ℕ) : L2 := toLex (i, k)

theorem pt_lt {i k i' k' : ℕ} : pt i k < pt i' k' ↔ i < i' ∨ i = i' ∧ k < k' :=
  Prod.Lex.toLex_lt_toLex

theorem pt_le {i k i' k' : ℕ} : pt i k ≤ pt i' k' ↔ i < i' ∨ i = i' ∧ k ≤ k' :=
  Prod.Lex.toLex_le_toLex

theorem pt_inj {i k i' k' : ℕ} (h : pt i k = pt i' k') : i = i' ∧ k = k' := by
  have := congrArg ofLex h
  simpa [pt] using this

theorem pt_eta (y : L2) : pt (ofLex y).1 (ofLex y).2 = y := rfl

def Good (n : ℕ) (x : L2) : Prop :=
  (∃ k, x = pt 1 k ∧ n ≤ k) ∨ x = pt 2 0 ∨ (∃ k, x = pt 3 k ∧ n ≤ k)

/-- The data: binary rows `[(0,n), x]/1` for `Good n x`. -/
def E : Data L2 := fun xs l => l = 1 ∧ ∃ n x, xs = [pt 0 n, x] ∧ Good n x

def eS : L2 := pt 2 1
def cT : L2 := pt 4 0
def aS : L2 := pt 1 0

theorem E_pair {n : ℕ} {y : L2} {m : ℕ} (h : E [pt 0 n, y] m) : m = 1 ∧ Good n y := by
  obtain ⟨m1, n', x, eq, g⟩ := h
  simp only [List.cons.injEq, and_true] at eq
  obtain ⟨e1, rfl⟩ := eq
  obtain ⟨-, hn⟩ := pt_inj e1
  subst hn
  exact ⟨m1, g⟩

/-- Only `(2,0)` is good for every `n`. -/
theorem good_all {y : L2} (h : ∀ n, Good n y) : y = pt 2 0 := by
  rcases h 0 with ⟨k, rfl, -⟩ | eq | ⟨k, rfl, -⟩
  · rcases h (k+1) with ⟨k', e', le⟩ | eq | ⟨k', e', -⟩
    · obtain ⟨-, rfl⟩ := pt_inj e'; omega
    · exact absurd (pt_inj eq).1 (by decide)
    · exact absurd (pt_inj e').1 (by decide)
  · exact eq
  · rcases h (k+1) with ⟨k', e', -⟩ | eq | ⟨k', e', le⟩
    · exact absurd (pt_inj e').1 (by decide)
    · exact absurd (pt_inj eq).1 (by decide)
    · obtain ⟨-, rfl⟩ := pt_inj e'; omega

/-- **No Σ₁⁺ map** fixes the parameters below `aS` and sends `eS ↦ cT`. -/
theorem gap_no_map : ¬ ∃ f : Map E eS cT false,
    (∀ x : Point eS, x.val < aS → (f.fn x).val = x.val) ∧ (f.fn ⟨eS, show eS ≤ eS from le_rfl⟩).val = cT := by
  classical
  rintro ⟨f, fix, cap⟩
  have s0le : pt 2 0 ≤ eS := pt_le.mpr (Or.inr ⟨rfl, by decide⟩)
  let y := (f.fn ⟨pt 2 0, s0le⟩).val
  have good : ∀ n, Good n y := by
    intro n
    have p0 : pt 0 n ≤ eS := pt_le.mpr (Or.inl (by decide))
    have vis : Vis E eS false [pt 0 n, pt 2 0] 1 := by
      refine ⟨⟨rfl, n, pt 2 0, rfl, Or.inr (Or.inl rfl)⟩, Or.inl ?_⟩
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact pt_lt.mpr (Or.inl (by decide))
      · exact pt_lt.mpr (Or.inr ⟨rfl, by decide⟩)
    have out := fwd_ambient f [pt 0 n, pt 2 0] 1
      (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact p0
          · exact s0le) vis
    have e0 : ext f (pt 0 n) = pt 0 n := by
      rw [ext_apply f ⟨pt 0 n, p0⟩]
      exact fix _ (pt_lt.mpr (Or.inl (by decide)))
    have e2 : ext f (pt 2 0) = y := ext_apply f ⟨pt 2 0, s0le⟩
    simp only [List.map_cons, List.map_nil, e0, e2] at out
    exact (E_pair out.1).2
  have hy : y = pt 2 0 := good_all good
  let F : Finset L2 := {pt 2 0, pt 3 0, pt 4 0}
  have bounded : ∀ z ∈ F, z ≤ cT := by
    intro z hz
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact pt_le.mpr (Or.inl (by decide))
    · exact pt_le.mpr (Or.inl (by decide))
    · exact le_rfl
  obtain ⟨h, _, hm, hp, -⟩ := back_ambient f F bounded
  have h2 : h (pt 2 0) = pt 2 0 := hp _ (by simp [F]) ⟨pt 2 0, s0le⟩ hy
  have h4 : h (pt 4 0) = pt 2 1 := hp _ (by simp [F]) ⟨eS, show eS ≤ eS from le_rfl⟩ cap
  have l1 := hm (pt 2 0) (by simp [F]) (pt 3 0) (by simp [F]) (pt_lt.mpr (Or.inl (by decide)))
  have l2 := hm (pt 3 0) (by simp [F]) (pt 4 0) (by simp [F]) (pt_lt.mpr (Or.inl (by decide)))
  rw [h2] at l1
  rw [h4] at l2
  rw [← pt_eta (h (pt 3 0))] at l1 l2
  rw [pt_lt] at l1 l2
  omega

/-- A bound for all coordinates of a finite set. -/
theorem coord_bound (F : Finset L2) : ∃ B : ℕ, 0 < B ∧ ∀ z ∈ F, (ofLex z).1 < B ∧ (ofLex z).2 < B := by
  refine ⟨F.sup (fun z => (ofLex z).1 + (ofLex z).2) + 1, by omega, ?_⟩
  intro z hz
  have := Finset.le_sup (f := fun z => (ofLex z).1 + (ofLex z).2) hz
  omega

theorem blk {B i i' k k' : ℕ} (ii : i < i') (kB : k < B) : i * B + k < i' * B + k' := by
  have : (i + 1) * B ≤ i' * B := Nat.mul_le_mul_right B ii
  rw [Nat.succ_mul] at this
  omega

/-- The pullback used by `gap_back`. -/
def backN (B i k : ℕ) : L2 :=
  if i = 0 then pt 0 k else if i ≤ 3 then pt 1 (i * B + k) else pt 2 1

theorem backN_lt {B i k i' k' : ℕ} (kB : k < B) (lt : i < i' ∨ i = i' ∧ k < k')
    (top : i' < 4 ∨ i' = 4 ∧ k' = 0) : backN B i k < backN B i' k' := by
  unfold backN
  rcases lt with lt | ⟨rfl, lt⟩
  · split_ifs <;> rw [pt_lt] <;> first | omega | (right; exact ⟨rfl, blk lt kB⟩)
  · split_ifs <;> rw [pt_lt] <;> omega

theorem backN_le (B i k : ℕ) : backN B i k ≤ eS := by
  unfold backN eS
  split_ifs <;> rw [pt_le] <;> omega

/-- **Back half of the type equality.** Every finite configuration of the
target view pulls back, parameters fixed, `cT ↦ eS`. -/
theorem gap_back (F : Finset L2) (bounded : ∀ z ∈ F, z ≤ cT) :
    ∃ h : L2 → L2, (∀ z ∈ F, h z ≤ eS) ∧ (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ z ∈ F, z < aS → h z = z) ∧ (cT ∈ F → h cT = eS) ∧
      ∀ ys m, (∀ y ∈ ys, y ∈ F) → Vis E cT false ys m → Vis E eS false (ys.map h) m := by
  obtain ⟨B, Bpos, hB⟩ := coord_bound F
  let h : L2 → L2 := fun z => backN B (ofLex z).1 (ofLex z).2
  have hpt (i k : ℕ) : h (pt i k) = backN B i k := rfl
  refine ⟨h, fun z _ => backN_le _ _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy xy
    have top := bounded y hy
    rw [← pt_eta y, cT, pt_le] at top
    rw [← pt_eta x, ← pt_eta y, pt_lt] at xy
    exact backN_lt (hB x hx).2 xy (by omega)
  · intro z _ za
    rw [← pt_eta z, aS, pt_lt] at za
    change backN B (ofLex z).1 (ofLex z).2 = z
    unfold backN
    have z0 : (ofLex z).1 = 0 := by omega
    rw [if_pos z0]
    calc pt 0 (ofLex z).2 = pt (ofLex z).1 (ofLex z).2 := by rw [z0]
      _ = z := pt_eta z
  · intro _
    rfl
  · intro ys m sub vis
    obtain ⟨⟨m1, n, x, rfl, g⟩, mask⟩ := vis
    rcases mask with _ | ⟨hf, _⟩
    · have nB : n < B := (hB (pt 0 n) (sub _ (by simp))).2
      have img : Good n (h x) ∧ h x < eS := by
        rcases g with ⟨k, rfl, le⟩ | rfl | ⟨k, rfl, le⟩
        · rw [hpt]; unfold backN
          refine ⟨Or.inl ⟨1 * B + k, by simp, by omega⟩, ?_⟩
          simp only [one_ne_zero, if_false, show (1 : ℕ) ≤ 3 by decide, if_true]
          exact pt_lt.mpr (Or.inl (by decide))
        · rw [hpt]; unfold backN
          simp only [two_ne_zero, if_false, show (2 : ℕ) ≤ 3 by decide, if_true]
          exact ⟨Or.inl ⟨2 * B + 0, rfl, by omega⟩, pt_lt.mpr (Or.inl (by decide))⟩
        · rw [hpt]; unfold backN
          simp only [show (3 : ℕ) ≠ 0 by decide, if_false, le_refl, if_true]
          exact ⟨Or.inl ⟨3 * B + k, rfl, by omega⟩, pt_lt.mpr (Or.inl (by decide))⟩
      have h0 : h (pt 0 n) = pt 0 n := rfl
      refine ⟨⟨m1, n, h x, by simp [h0], img.1⟩, Or.inl ?_⟩
      intro z hz
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rw [h0]; exact pt_lt.mpr (Or.inl (by decide))
      · exact img.2
    · exact absurd hf (by decide)

/-- The push-forward used by `gap_forth`. -/
def forthN (B i k : ℕ) : L2 :=
  if i = 0 then pt 0 k else if i = 1 then pt 1 k else if k = 0 then pt 3 B else pt 4 0

/-- **Forth half of the type equality.** Every finite configuration of the
source view pushes forward, parameters fixed, `eS ↦ cT`. -/
theorem gap_forth (F : Finset L2) (bounded : ∀ z ∈ F, z ≤ eS) :
    ∃ h : L2 → L2, (∀ z ∈ F, h z ≤ cT) ∧ (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ z ∈ F, z < aS → h z = z) ∧ (eS ∈ F → h eS = cT) ∧
      ∀ ys m, (∀ y ∈ ys, y ∈ F) → Vis E eS false ys m → Vis E cT false (ys.map h) m := by
  obtain ⟨B, Bpos, hB⟩ := coord_bound F
  let h : L2 → L2 := fun z => forthN B (ofLex z).1 (ofLex z).2
  have hpt (i k : ℕ) : h (pt i k) = forthN B i k := rfl
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    change forthN B _ _ ≤ cT
    unfold forthN cT
    split_ifs <;> rw [pt_le] <;> omega
  · intro x hx y hy xy
    have tx := bounded x hx
    have ty := bounded y hy
    have kB := (hB y hy).2
    rw [← pt_eta x, eS, pt_le] at tx
    rw [← pt_eta y, eS, pt_le] at ty
    rw [← pt_eta x, ← pt_eta y, pt_lt] at xy
    change forthN B _ _ < forthN B _ _
    unfold forthN
    split_ifs <;> rw [pt_lt] <;> omega
  · intro z _ za
    rw [← pt_eta z, aS, pt_lt] at za
    change forthN B (ofLex z).1 (ofLex z).2 = z
    unfold forthN
    have z0 : (ofLex z).1 = 0 := by omega
    rw [if_pos z0]
    calc pt 0 (ofLex z).2 = pt (ofLex z).1 (ofLex z).2 := by rw [z0]
      _ = z := pt_eta z
  · intro _
    rfl
  · intro ys m sub vis
    obtain ⟨⟨m1, n, x, rfl, g⟩, mask⟩ := vis
    rcases mask with small | ⟨hf, _⟩
    · have nB : n < B := (hB (pt 0 n) (sub _ (by simp))).2
      have xs : x < eS := small x (by simp)
      have img : Good n (h x) ∧ h x < cT := by
        rcases g with ⟨k, rfl, le⟩ | rfl | ⟨k, rfl, le⟩
        · rw [hpt]; unfold forthN
          simp only [one_ne_zero, if_false, if_true]
          exact ⟨Or.inl ⟨k, rfl, le⟩, pt_lt.mpr (Or.inl (by decide))⟩
        · rw [hpt]; unfold forthN
          simp only [two_ne_zero, if_false, show (2 : ℕ) ≠ 1 by decide, if_true]
          exact ⟨Or.inr (Or.inr ⟨B, rfl, nB.le⟩), pt_lt.mpr (Or.inl (by decide))⟩
        · exfalso
          rw [eS, pt_lt] at xs
          omega
      have h0 : h (pt 0 n) = pt 0 n := rfl
      refine ⟨⟨m1, n, h x, by simp [h0], img.1⟩, Or.inl ?_⟩
      intro z hz
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · rw [h0]; exact pt_lt.mpr (Or.inl (by decide))
      · exact img.2
    · exact absurd hf (by decide)

end Gap

end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist.Gap.gap_no_map
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist.Gap.gap_back
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Exist.Gap.gap_forth
