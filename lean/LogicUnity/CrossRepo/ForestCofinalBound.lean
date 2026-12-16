import LogicUnity.CrossRepo.RankLowerBounds

/-! A uniform natural index for literal forest expansions, without extracting
    a witness from the supremum of the fundamental sequence. -/
namespace LogicUnity.CrossRepo.ForestCofinalBound

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RankLowerBounds
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- Number of nodes in an ordered (possibly non-normal) forest. -/
def nodes : F → ℕ
  | .nil => 0
  | .snoc i c => nodes i + nodes c + 1

/-- Every top-level tree in this suffix has a child forest satisfying P. -/
def AllKids (P : F → Prop) : F → Prop
  | .nil => True
  | .snoc i c => AllKids P i ∧ P c

theorem last_large_cannot_straddle {i y e t : O}
    (he : t ≤ e) (hy : y + ω^e < i + ω^t) : y + ω^e ≤ i := by
  by_contra! h
  have h0 : (ω : O) ^ t ≤ ω^e := opow_le_opow_right omega0_pos he
  have habs : i + ω^e ≤ y + ω^e := by
    by_cases hi : i ≤ y
    · exact add_le_add hi le_rfl
    · have ey := Ordinal.add_sub_cancel_of_le (le_of_lt (not_le.1 hi))
      have hi' : i-y < ω^e := by
        apply (add_lt_add_iff_left y).1
        rwa [ey]
      calc
        i + ω^e = (y + (i-y)) + ω^e := by rw [ey]
        _ = y + ω^e := by
          rw [add_assoc, add_omega0_opow hi']
        _ ≤ y + ω^e := le_rfl
  exact hy.not_ge ((add_le_add le_rfl h0).trans habs)

/-- Cut off the suffix with exponents below the cut. Its unnormalized
    witness still has no more nodes than the original. -/
theorem split_below (i t : O) : ∀ y : F, y.o < i + ω^t →
    ∃ (p v : F), p.o ≤ i ∧ y.o = p.o + v.o ∧
      nodes v ≤ nodes y ∧ AllKids (fun c => c.o < t) v
  | .nil, _ => ⟨.nil,.nil,zero_le,by simp [F.o],le_rfl,trivial⟩
  | .snoc y c, hy => by
    by_cases low : c.o < t
    · have hy' : y.o < i + ω^t := le_self_add.trans_lt hy
      obtain ⟨p,v,hp,hyv,hv,hk⟩ := split_below i t y hy'
      refine ⟨p,.snoc v c,hp,?_ ,?_ ,⟨hk,low⟩⟩
      · simp only [F.o,hyv,add_assoc]
      · simp only [nodes]; omega
    · exact ⟨.snoc y c,.nil,last_large_cannot_straddle (not_lt.1 low) hy,
        by simp [F.o],zero_le,trivial⟩

theorem bounded_sum (β : O) : ∀ v : F, AllKids (fun c => c.o ≤ β) v →
    v.o ≤ ω^β * (nodes v : O)
  | .nil, _ => by simp [nodes,F.o]
  | .snoc i c, h => by
    have htail := opow_le_opow_right omega0_pos h.2
    calc (F.snoc i c).o ≤ ω^β * (nodes i : O) + ω^β :=
      add_le_add (bounded_sum β i h.1) htail
    _ = ω^β * ((nodes i : O) + 1) := by rw [mul_add,mul_one]
    _ ≤ ω^β * (nodes (.snoc i c) : O) := by
      apply mul_le_mul_right _ _
      have hN : nodes i + 1 ≤ nodes (.snoc i c) := by simp [nodes]
      exact_mod_cast hN

theorem suffix_lt_opow (θ : O) : ∀ v : F, AllKids (fun c => c.o < θ) v →
    v.o < ω^θ
  | .nil, _ => by exact opow_pos _ omega0_pos
  | .snoc i c, h => by
    exact isPrincipal_add_omega0_opow θ (suffix_lt_opow θ i h.1)
      ((opow_lt_opow_iff_right one_lt_omega0).2 h.2)

/-- Deep case: translate a condition on every child to a condition on
    every child of the same finite suffix, keeping the common node budget. -/
theorem allKids_bound_mono {P Q : F → Prop} : ∀ v : F, AllKids P v →
    (∀ c, nodes c ≤ nodes v → P c → Q c) → AllKids Q v
  | .nil, _, _ => trivial
  | .snoc i c, h, move => by
    have hi : nodes i ≤ nodes (.snoc i c) := by simp [nodes]; omega
    have hc : nodes c ≤ nodes (.snoc i c) := by simp [nodes]; omega
    exact ⟨allKids_bound_mono i h.1 (fun q hq hp => move q (hq.trans hi) hp),move c hc h.2⟩

/-- *Strict* cofinality with a uniform index: once m is at least the
    witness node count, the literal E(m+1)-child is above the witness.
    The bound is independent of the depth of the source's last branch. -/
theorem E_strict_cofinal_bounded : ∀ c : F, c ≠ .nil → ∀ i y : F, ∀ m : ℕ,
    nodes y ≤ m → y.o < (F.snoc i c).o →
    y.o < (F.E (m+1) (F.snoc i c)).o
  | .nil, hn, _, _, _, _, _ => False.elim (hn rfl)
  | .snoc c' .nil, _, i, y, m, hN, hy => by
    have hy' : y.o < i.o + ω^(c'.o+1) := by simpa [F.o] using hy
    obtain ⟨p,v,hp,hyv,hvy,hk⟩ := split_below i.o (c'.o+1) y hy'
    have hTail := allKids_bound_mono v hk
      (fun _ _ h => Order.lt_add_one_iff.mp h)
    have hpower : (nodes v : O) < ((2^(m+1) : ℕ) : O) := by
      exact_mod_cast (hvy.trans hN).trans_lt ((Nat.lt_succ_self m).trans (Nat.lt_two_pow_self (n := m+1)))
    calc
      y.o = p.o + v.o := hyv
      _ ≤ i.o + ω^c'.o * (nodes v : O) := add_le_add hp (bounded_sum c'.o v hTail)
      _ < i.o + ω^c'.o * ((2^(m+1) : ℕ) : O) :=
        (add_lt_add_iff_left _).2 (mul_lt_mul_of_pos_left hpower (opow_pos _ omega0_pos))
      _ = (F.E (m+1) (F.snoc i (F.snoc c' .nil))).o := by rw [F.E_leaf,F.o_rep]
  | .snoc c' (.snoc d z), _, i, y, m, hN, hy => by
    obtain ⟨p,v,hp,hyv,hvy,hk⟩ := split_below i.o (F.snoc c' (.snoc d z)).o y hy
    have hTail := allKids_bound_mono v hk
      (fun q hq h => E_strict_cofinal_bounded (.snoc d z) (by simp) c' q m (hq.trans (hvy.trans hN)) h)
    have hv := suffix_lt_opow (F.E (m+1) (F.snoc c' (.snoc d z))).o v hTail
    rw [F.E_deep]
    change y.o < i.o + ω^(F.E (m+1) (F.snoc c' (.snoc d z))).o
    exact hyv ▸ ((add_le_add hp le_rfl).trans_lt ((add_lt_add_iff_left _).2 hv))
termination_by structural c => c

/-- A pure finite-tree operation on the written CNF. -/
def bound (a : ONote) : ℕ := nodes (toF a)

/-- Use exactly this raw call index, rather than search or choice.
    The successor case may meet the requested term, rather than exceed it. -/
theorem literal_index (x : F) (a : ONote) (ha : a < ofF x) :
    ∃ j ≤ bound a, ∃ y, rawStep (pat x) j = some (pat y) ∧ a ≤ ofF y := by
  cases x with
  | nil =>
    rw [ONote.lt_def, repr_ofF] at ha
    exact (not_lt_zero ha).elim
  | snoc i c =>
    by_cases hc : c = .nil
    · subst c
      refine ⟨0,zero_le, i,by simp [rawStep_pat_leaf],?_⟩
      rw [ONote.lt_def, repr_ofF] at ha
      rw [ONote.le_def,repr_ofF]
      exact Order.lt_add_one_iff.mp (by simpa [F.o] using ha)
    · let j := bound a
      refine ⟨j,le_rfl,F.E (j+1) (.snoc i c),rawStep_pat_limit i c hc j,?_⟩
      have ho := E_strict_cofinal_bounded c hc i (toF a) j le_rfl (by
        rw [o_toF]
        rwa [ONote.lt_def,repr_ofF] at ha)
      apply le_of_lt
      rw [ONote.lt_def,repr_ofF,←o_toF]
      exact ho


theorem nodes_fapp (x : F) : ∀ y : F, nodes (fapp x y) = nodes x + nodes y
  | .nil => by simp [fapp,nodes]
  | .snoc i c => by simp only [fapp,nodes,nodes_fapp x i]; omega

theorem nodes_rep (n : ℕ) (i c : F) :
    nodes (F.rep n i c) = nodes i + n * (nodes c + 1) := by
  induction n with
  | zero => simp [F.rep]
  | succ n ih => simp only [F.rep,nodes,ih,Nat.succ_mul]; omega

/-- Direct primitive recursion on CNF; no expanded witness forest is built. -/
def codeCost : ONote → ℕ
  | .zero => 0
  | .oadd e n a => (n : ℕ) * (codeCost e + 1) + codeCost a

theorem bound_eq_codeCost : ∀ a : ONote, bound a = codeCost a
  | .zero => rfl
  | .oadd e n a => by
    simp only [bound,toF,codeCost,nodes_fapp,nodes_rep,nodes,zero_add]
    rw [←bound_eq_codeCost e,←bound_eq_codeCost a]
    rfl

/-- Successors take the unique index 0; literal limits use the written
    CNF cost. The raw call uses E(index + 1), not E(index). -/
def chooseIndex (x : F) (a : ONote) : ℕ :=
  match x with
  | .nil | .snoc _ .nil => 0
  | .snoc _ (.snoc _ _) => codeCost a

/-- Chosen forest outcome, with no witness extraction or search. -/
def chooseForest (x : F) (a : ONote) : F :=
  match x with
  | .nil => .nil
  | .snoc i .nil => i
  | .snoc i (.snoc c d) => F.E (codeCost a + 1) (.snoc i (.snoc c d))

theorem compare_lt_normal {a b : ONote} [ONote.NF a] [ONote.NF b] :
    ONote.cmp a b = .lt ↔ a < b := by
  have h := ONote.cmp_compares a b
  cases e : ONote.cmp a b <;> rw [e] at h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨(fun e => by cases e), fun lt => (lt.ne h).elim⟩
  · exact ⟨(fun e => by cases e), fun lt => (lt_asymm lt h).elim⟩

/-- A comparison-only interface for the weak-base replay. The displayed
    functions do not call ordinal representation or a supremum. -/
theorem executable_cofinal (x : F) (a : ONote) [ONote.NF a]
    (h : ONote.cmp a (ofF x) = .lt) :
    chooseIndex x a ≤ codeCost a ∧
    rawStep (pat x) (chooseIndex x a) = some (pat (chooseForest x a)) ∧
    ONote.cmp (ofF (chooseForest x a)) a ≠ .lt := by
  haveI := ofF_nf x
  have ha := compare_lt_normal.1 h
  have le₁ : ∀ v : F, a ≤ ofF v → ONote.cmp (ofF v) a ≠ .lt := by
    intro v ov neg
    haveI := ofF_nf v
    exact (compare_lt_normal.1 neg).not_ge ov
  cases x with
  | nil =>
    rw [ONote.lt_def,repr_ofF] at ha
    exact False.elim (not_lt_zero ha)
  | snoc i c =>
    cases c with
    | nil =>
      rw [ONote.lt_def, repr_ofF] at ha
      refine ⟨zero_le, by simp [chooseIndex,chooseForest,rawStep_pat_leaf], le₁ i ?_⟩
      rw [ONote.le_def,repr_ofF]
      exact Order.lt_add_one_iff.mp (by simpa [F.o] using ha)
    | snoc j d =>
      rw [ONote.lt_def,repr_ofF,←o_toF] at ha
      have hm : nodes (toF a) ≤ codeCost a := (bound_eq_codeCost a).le
      have hv := (E_strict_cofinal_bounded (.snoc j d) (by simp) i (toF a)
        (codeCost a) hm ha).le
      refine ⟨le_rfl,?_,le₁ (chooseForest (.snoc i (.snoc j d)) a) ?_⟩
      · exact rawStep_pat_limit i (.snoc j d) (by simp) (codeCost a)
      · rw [ONote.le_def,repr_ofF,←o_toF]
        exact hv


theorem executable_descends {x : F} {j : ℕ} {q : Pat}
    (h : rawStep (pat x) j = some q) :
    ∃ y : F, q = pat y ∧ ONote.cmp (ofF y) (ofF x) = .lt := by
  obtain ⟨y,r,lt⟩ := forest_down x j q h
  haveI := ofF_nf y
  haveI := ofF_nf x
  exact ⟨y,r,compare_lt_normal.2 lt⟩

/-- Literal syntactic surjectivity on normalized CNFs. -/
theorem ofF_toF_eq (a : ONote) [ONote.NF a] : ofF (toF a) = a := by
  haveI := ofF_nf (toF a)
  apply ONote.repr_inj.1
  rw [repr_ofF, o_toF]

#print axioms ofF_toF_eq
#print axioms executable_descends

#print axioms bound_eq_codeCost
#print axioms executable_cofinal

#print axioms E_strict_cofinal_bounded
#print axioms literal_index

end LogicUnity.CrossRepo.ForestCofinalBound
