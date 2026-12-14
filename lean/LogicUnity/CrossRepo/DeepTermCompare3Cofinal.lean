import LogicUnity.CrossRepo.DeepTermCompare3
import LogicUnity.CrossRepo.DeepTermCompareCofinal

/-! # Lower bound at Γ₀: ranked marker patterns give a well-founded binary Veblen notation

The template of `RankLowerBounds` / `DeepTermCompareCofinal`, run on the fragment
`InF3` of `DeepTermCompare3`:

* (R1) the notation: `FiniteArityVeblenCode.Code`, normal forms, executable `less`
  (`CodeLT3`);
* (R2) the map: `nf3 : Roots → Code`, computable;
* (R3) cofinality (`cofinal3`): every normal form below `nf3 x` is dominated by `nf3 y`
  for a fragment root `y` called from `x` by a nonempty chain of literal calls.

(R3) needs the fragment to be closed under the term moves and limits (`move_inF3`,
`lim_inF3`). `InF2` is not: the leaf limit of a marker body produces markers after
markers. `InF3` is.

**The family.** `pend 0 = nil`, `pend (j+1) = unit (pend j) (mark nil (node nil (pend j)))`
has values `pendSeq j` = `0, φ(ω,0), φ(φ(ω,0),0), …`, cofinal in Γ₀ (`pend_sup`).

**Result.** `wo_L2_of_pend_ranked`: if the literal call trees of the patterns
`(root (pend j)).rows` are well-founded, the code order is well-founded on every
normal form all of whose atoms are binary `φ(a, x)` (`L2`), i.e. on the binary Veblen
notation for the ordinals below Γ₀.

Caveat (as in `RankLowerBounds`): `less` is proved correct through ordinal values, so the
conclusion is also provable directly in Lean. The content is the route. -/
namespace LogicUnity.CrossRepo.DeepTermCompare3

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.RawCallOrder
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepTermCompare (TermCall leaf_call move_call lim_call roots_plain root
  root_val)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code less less_spec eq_spec eval_zero good_atom
  good_node eval_node eval_single)

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

/-! ## 1. Closure of the fragment under the term steps -/

theorem rep_inF3 {h : Term z → Term z} (hh : ∀ j, InF3 j = true → InF3 (h j) = true) :
    ∀ (n : ℕ) {i : Term z}, InF3 i = true → InF3 (Term.rep h n i) = true := by
  intro n
  induction n with
  | zero => intro i hi; exact hi
  | succ n ih => intro i hi; rw [Term.rep_succ]; exact hh _ (ih hi)

theorem move_inF3 {s : Items} {t u : Term z} (h : Term.Move s t u) (hs : InF3 s = true)
    (ht : InF3 t = true) : InF3 u = true := by
  induction h with
  | node h ih =>
    simp only [InF3, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ih rfl ht.2⟩
  | unit h ih =>
    simp only [InF3, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ih ht.1 ht.2⟩
  | mark h ih =>
    simp only [InF3, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ih hs ht.2⟩
  | unit0 =>
    simp only [InF3, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ht.1⟩
  | mark0 =>
    simp only [InF3, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, hs⟩
  | copy | deep | om | kf => simp [InF3] at ht

theorem lim_inF3 {t : Term z} {f : ℕ → Term z} (h : Term.Lim t f) (ht : InF3 t = true) :
    ∀ m, InF3 (f m) = true := by
  induction h with
  | node h ih =>
    intro m; simp only [InF3, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ih ht.2 m⟩
  | unit h ih =>
    intro m; simp only [InF3, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ih ht.2 m⟩
  | mark h ih =>
    intro m; simp only [InF3, Bool.and_eq_true] at ht ⊢; exact ⟨ht.1, ih ht.2 m⟩
  | nodeLeaf i k =>
    intro m
    simp only [InF3, Bool.and_eq_true] at ht
    exact rep_inF3 (fun j hj => by simp only [InF3, Bool.and_eq_true]; exact ⟨hj, ht.2.1⟩) _ ht.1
  | unitLeaf i l =>
    intro m
    simp only [InF3, Bool.and_eq_true] at ht
    exact rep_inF3 (fun j hj => by simp only [InF3, Bool.and_eq_true]; exact ⟨hj, ht.2.1⟩) _ ht.1
  | markLeaf l b =>
    intro m
    simp only [InF3, Bool.and_eq_true] at ht
    exact rep_inF3 (fun j hj => by simp only [InF3, Bool.and_eq_true]; exact ⟨hj, ht.2.1⟩) _ ht.1
  | deep | copyLeaf | omega => simp [InF3] at ht

/-! ## 2. Cofinality (R3) -/

/-- **Notation-level cofinality** on `InF3`. -/
theorem cofinal3 (x : Roots) (hx : InF3 x = true) (a : Code) (ha : a.Good)
    (lt : less a (nf3 x) = true) :
    ∃ y : Roots, InF3 y = true ∧ TermCall x y ∧ cv a ≤ cv (nf3 y) := by
  have alt : cv a < x.eval.val := by
    rw [← nf3_val hx]; exact (less_spec ha (nf3_good hx)).1 lt
  rcases Term.classify .nil x with rfl | ⟨i, rfl⟩ | ⟨u, hm⟩ | ⟨f, hl⟩
  · exact absurd alt (by simp [Term.eval])
  · have hi : InF3 i = true := by simp only [InF3, Bool.and_eq_true] at hx; exact hx.1
    refine ⟨i, hi, leaf_call i, ?_⟩
    rw [nf3_val hi]
    rw [Term.node_leaf_val] at alt
    exact Order.lt_add_one_iff.mp alt
  · have hu := move_inF3 hm rfl hx
    refine ⟨u, hu, move_call hm, ?_⟩
    rw [nf3_val hu, ← (hm.agree.1 roots_plain)]
    exact alt.le
  · have conv := hl.converges.1 roots_plain
    rw [← conv.2] at alt
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp alt
    have hf := lim_inF3 hl hx (m + 1)
    exact ⟨f (m + 1), hf, lim_call hl m, by rw [nf3_val hf]; exact hm.le⟩

/-! ## 3. Transfer -/

/-- The executable order on normal forms. -/
def CodeLT3 (a b : Code) : Prop := a.Good ∧ b.Good ∧ less a b = true

theorem acc_of_le3 {a b : Code} (ha : a.Good) (hb : b.Good) (le : cv a ≤ cv b)
    (h : Acc CodeLT3 b) : Acc CodeLT3 a := by
  rcases le.lt_or_eq with lt | eq
  · exact h.inv ⟨ha, hb, (less_spec ha hb).2 lt⟩
  · rwa [(eq_spec ha hb).1 eq]

/-- **Transfer.** If the literal call tree of `x.rows` is well-founded, the code order
below `nf3 x` is well-founded. -/
theorem acc_code_of_acc_rows3 (x : Roots) (hx : InF3 x = true)
    (h : Acc (StepR rawStep) x.rows) : Acc CodeLT3 (nf3 x) := by
  have H := h.transGen
  suffices ∀ p, Acc (Relation.TransGen (StepR rawStep)) p →
      ∀ x : Roots, InF3 x = true → x.rows = p → Acc CodeLT3 (nf3 x) from this _ H x hx rfl
  intro p hp
  induction hp with
  | intro p _ ih =>
    intro x hx e
    refine .intro _ ?_
    rintro a ⟨ha, _, lt⟩
    obtain ⟨y, hy, call, le⟩ := cofinal3 x hx a ha lt
    exact acc_of_le3 ha (nf3_good hy) le (ih y.rows (e ▸ call) y hy rfl)

/-! ## 4. The family cofinal in Γ₀ -/

/-- `unit u (mark nil (node nil u))`, iterated from `nil`. -/
def pend : ℕ → Items
  | 0 => .nil
  | j + 1 => .unit (pend j) (.mark .nil (.node .nil (pend j)))

theorem pend_inF3 : ∀ j, InF3 (pend j) = true
  | 0 => rfl
  | j + 1 => by simp only [pend, InF3, Bool.and_eq_true, Bool.true_and]; exact ⟨pend_inF3 j, pend_inF3 j⟩

theorem pend_val : ∀ j, (pend j).eval.val = pendSeq j
  | 0 => rfl
  | j + 1 => by
    change LogicUnity.Lanes.AstraA2.Operators.it Delta (ω ^ (0 + ω ^ (pend j).eval.val)) (action 0)
      (pend j).eval.val = _
    rw [pend_val j, zero_add]
    rfl

/-- The values of the family are cofinal in Γ₀. -/
theorem pend_sup : ⨆ j : ℕ, (pend (j + 1)).eval.val = Γ₀ := by
  simp only [pend_val]; exact iSup_pendSeq

theorem root_inF3 {i : Items} (h : InF3 i = true) : InF3 (root i) = true := by
  simp only [root, InF3, Bool.true_and]; exact h

/-! ## 5. Binary Veblen codes lie below the family -/

/-- Codes whose atoms are binary `φ(a, x)`. -/
def L2 : Code → Prop
  | .zero => True
  | .node e _ r => L2 e ∧ L2 r
  | .atom [o] x => L2 o ∧ L2 x
  | .atom _ _ => False

/-- Nesting depth of atoms. -/
def height2 : Code → ℕ
  | .zero => 0
  | .node e _ r => max (height2 e) (height2 r)
  | .atom [o] x => max (height2 o) (height2 x) + 1
  | .atom _ _ => 0

theorem gamSeq_le_succ (n : ℕ) : gamSeq n ≤ gamSeq (n + 1) := left_le_veblen _ _

theorem gamSeq_mono : Monotone gamSeq := monotone_nat_of_le_succ gamSeq_le_succ

theorem lt_gamSeq : ∀ a : Code, a.Good → L2 a → cv a < gamSeq (height2 a)
  | .zero, _, _ => by rw [eval_zero]; exact veblen_pos
  | .node e n r, h, l => by
    obtain ⟨he, hr, _, hlt, _⟩ := good_node.1 h
    have ie := (lt_gamSeq e he l.1).trans_le (gamSeq_mono (le_max_left (height2 e) (height2 r)))
    have ir := (lt_gamSeq r hr l.2).trans_le (gamSeq_mono (le_max_right (height2 e) (height2 r)))
    set g := gamSeq (max (height2 e) (height2 r))
    have fix : ω ^ g = g := gamSeq_eps _
    have hprin : IsPrincipal (· + ·) g := by rw [← fix]; exact isPrincipal_add_omega0_opow _
    have h1 : (1 : O) < g := by
      have := (opow_lt_opow_iff_right one_lt_omega0).2 (lt_of_le_of_lt zero_le ie)
      rwa [opow_zero, fix] at this
    have hpow : ω ^ cv e * n < g :=
      calc ω ^ cv e * n < ω ^ cv e * ω :=
            (mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).2 (natCast_lt_omega0 _)
        _ = ω ^ (cv e + 1) := (opow_add_one _ _).symm
        _ < ω ^ g := (opow_lt_opow_iff_right one_lt_omega0).2 (hprin ie h1)
        _ = g := fix
    change cv (Code.node e n r) < g
    rw [eval_node]
    exact hprin hpow ir
  | .atom [o] x, h, l => by
    obtain ⟨hc, hx, _, _, _⟩ := good_atom.1 h
    have ho : o.Good := hc o (by simp)
    set m := max (height2 o) (height2 x)
    have io := (lt_gamSeq o ho l.1).trans_le (gamSeq_mono (le_max_left (height2 o) (height2 x)))
    have ix := ((lt_gamSeq x hx l.2).trans_le
      (gamSeq_mono (le_max_right (height2 o) (height2 x)))).trans_le (gamSeq_le_succ m)
    change cv (Code.atom [o] x) < gamSeq (m + 1)
    rw [eval_single]
    have fix : veblen (cv o) (gamSeq (m + 1)) = gamSeq (m + 1) :=
      veblen_veblen_of_lt io 0
    exact lt_of_lt_of_eq ((veblen_right_strictMono (cv o)) ix) fix
  | .atom [] _, _, l => l.elim
  | .atom (_ :: _ :: _) _, _, l => l.elim

/-- **WO of the binary Veblen notation below Γ₀ from ranked marker patterns.** -/
theorem wo_L2_of_pend_ranked (h : ∀ j, Acc (StepR rawStep) (root (pend j)).rows)
    (a : Code) (ha : a.Good) (l : L2 a) : Acc CodeLT3 a := by
  let k := height2 a
  have hx := root_inF3 (pend_inF3 (k + 1))
  have acc := acc_code_of_acc_rows3 _ hx (h (k + 1))
  apply acc_of_le3 ha (nf3_good hx) _ acc
  rw [nf3_val hx, root_val, pend_val, pendSeq_succ, gamSeq_eps, gamSeq_eps]
  exact (lt_gamSeq a ha l).le

/-- The family is ranked (`Term.rank`), so the route closes unconditionally. -/
theorem wo_L2 (a : Code) (ha : a.Good) (l : L2 a) : Acc CodeLT3 a :=
  wo_L2_of_pend_ranked (fun _ => raw_calls_accessible (Term.rank _)) a ha l

end LogicUnity.CrossRepo.DeepTermCompare3

#print axioms LogicUnity.CrossRepo.DeepTermCompare3.move_inF3
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.lim_inF3
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.cofinal3
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.acc_code_of_acc_rows3
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.pend_sup
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.wo_L2_of_pend_ranked
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.wo_L2
