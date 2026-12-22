import LogicUnity.CrossRepo.PointerCoverParseWqo

/-!
# FINITE PROOF (Part 1): Purely syntactic, `Ordinal`-free order core

This module builds a 100% `Ordinal`- and `Cardinal`-free syntactic mirror of the
`Mixed` / `Expr` / `Cnf` / `cmpExpr` order used by `PointerCoverExactCompare`
and `PointerCoverNormalOrder`:

1. Purely syntactic `< ε₀` normal forms and arithmetic on `ONote` (`snoteNF`,
   `ONote.cmp`, `ONote.add`, `ONote.mul`, `scnf : Script → ONote`), proved by
   structural induction on `ONote` with **zero** `Ordinal` constants.
2. Purely syntactic moving-section expressions `SExpr`, flat Cantor normal forms
   `SCnf := List (Option SExpr × ONote)`, and exact comparator `scmpExpr` /
   `scmpCnfExpr` / `scmpCnf`.
3. Purely syntactic fuel-independence, reflexivity, skew-symmetry, subterm bounds,
   full transitivity, and monotonicity/congruence of `scmpExpr` and `scmpCnf`
   proved by simultaneous strong induction on expression weights — with **zero**
   `Ordinal` or `Cardinal` constants anywhere in the Lean kernel transitive closure.
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof

open LogicUnity.CrossRepo.PointerCover.Stack
open Script

set_option maxHeartbeats 1600000

/-! ## Part 1: Purely syntactic `< ε₀` comparison and arithmetic on `ONote` -/

/-- Syntactic comparison on `ONote` (alias for `ONote.cmp`, which has 0 `Ordinal` constants). -/
abbrev scmpNote (a b : ONote) : Ordering := ONote.cmp a b

/- Syntactic `< ε₀` CNF normal-form predicates (0 `Ordinal` constants). -/
mutual
  def snoteNF : ONote → Bool
    | .zero => true
    | .oadd e _ b => snoteNF e && snoteNFBelow b e

  def snoteNFBelow : ONote → ONote → Bool
    | .zero, _ => true
    | .oadd e _ b, u => (scmpNote e u == .lt) && snoteNF e && snoteNFBelow b e
end

theorem nat_cmp_refl (n : ℕ) : _root_.cmp n n = .eq := by
  simp [_root_.cmp, cmpUsing]

theorem nat_cmp_swap (m n : ℕ) : _root_.cmp m n = (_root_.cmp n m).swap := by
  simp only [_root_.cmp, cmpUsing]
  by_cases h1 : m < n
  · have h2 : ¬ n < m := Nat.not_lt.mpr (Nat.le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : n < m
    · simp [h1, h2]
    · simp [h1, h2]

theorem nat_cmp_trans_lt {a b c : ℕ}
    (h1 : _root_.cmp a b = .lt) (h2 : _root_.cmp b c = .lt) :
    _root_.cmp a c = .lt := by
  simp only [_root_.cmp, cmpUsing] at h1 h2 ⊢
  split at h1
  · split at h2
    · rename_i hab hbc
      rw [if_pos (Nat.lt_trans hab hbc)]
    · split at h2 <;> cases h2
  · split at h1 <;> cases h1

theorem nat_cmp_eq_iff {a b : ℕ} : _root_.cmp a b = .eq ↔ a = b := by
  simp only [_root_.cmp, cmpUsing]
  by_cases h1 : a < b
  · simp [h1, Nat.ne_of_lt h1]
  · by_cases h2 : b < a
    · simp [h1, h2, Nat.ne_of_gt h2]
    · have : a = b := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
      simp [this]

theorem nat_cmp_lt_iff {a b : ℕ} : _root_.cmp a b = .lt ↔ a < b := by
  simp only [_root_.cmp, cmpUsing]
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a <;> simp [h1, h2]

theorem scmpNote_refl (a : ONote) : scmpNote a a = .eq := by
  induction a with
  | zero => rfl
  | oadd e n b ihe ihb =>
    change (scmpNote e e).then ((_root_.cmp (n : ℕ) (n : ℕ)).then (scmpNote b b)) = .eq
    rw [ihe, nat_cmp_refl, ihb]; rfl

theorem scmpNote_swap (a b : ONote) : scmpNote a b = (scmpNote b a).swap := by
  induction a generalizing b with
  | zero => cases b <;> rfl
  | oadd e₁ n₁ a₁ ihe iha =>
    cases b with
    | zero => rfl
    | oadd e₂ n₂ a₂ =>
      change (scmpNote e₁ e₂).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then (scmpNote a₁ a₂)) =
        ((scmpNote e₂ e₁).then ((_root_.cmp (n₂ : ℕ) (n₁ : ℕ)).then (scmpNote a₂ a₁))).swap
      rw [ihe e₂, nat_cmp_swap (n₁ : ℕ) (n₂ : ℕ), iha a₂]
      cases scmpNote e₂ e₁ <;> cases _root_.cmp (n₂ : ℕ) (n₁ : ℕ) <;>
        cases scmpNote a₂ a₁ <;> rfl

theorem scmpNote_eq_iff {a b : ONote} : scmpNote a b = .eq ↔ a = b :=
  ⟨ONote.eq_of_cmp_eq, fun h => h ▸ scmpNote_refl a⟩

theorem scmpNote_trans_lt {a b c : ONote}
    (h1 : scmpNote a b = .lt) (h2 : scmpNote b c = .lt) :
    scmpNote a c = .lt := by
  induction a generalizing b c with
  | zero =>
    cases b with
    | zero => cases h1
    | oadd _ _ _ =>
      cases c with
      | zero => cases h2
      | oadd _ _ _ => rfl
  | oadd e₁ n₁ a₁ ihe iha =>
    cases b with
    | zero => cases h1
    | oadd e₂ n₂ a₂ =>
      cases c with
      | zero => cases h2
      | oadd e₃ n₃ a₃ =>
        change (scmpNote e₁ e₂).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then (scmpNote a₁ a₂)) = .lt at h1
        change (scmpNote e₂ e₃).then ((_root_.cmp (n₂ : ℕ) (n₃ : ℕ)).then (scmpNote a₂ a₃)) = .lt at h2
        change (scmpNote e₁ e₃).then ((_root_.cmp (n₁ : ℕ) (n₃ : ℕ)).then (scmpNote a₁ a₃)) = .lt
        cases he1 : scmpNote e₁ e₂ <;> rw [he1] at h1
        · cases he2 : scmpNote e₂ e₃ <;> rw [he2] at h2
          · rw [ihe he1 he2]; rfl
          · have rfl_e := ONote.eq_of_cmp_eq he2; subst rfl_e; rw [he1]; rfl
          · cases h2
        · have rfl_e1 := ONote.eq_of_cmp_eq he1; subst rfl_e1
          cases he2 : scmpNote e₁ e₃ <;> rw [he2] at h2
          · rfl
          · have rfl_e2 := ONote.eq_of_cmp_eq he2; subst rfl_e2
            simp only [Ordering.eq_then] at h1 h2 ⊢
            cases hn1 : _root_.cmp (n₁ : ℕ) (n₂ : ℕ) <;> rw [hn1] at h1
            · cases hn2 : _root_.cmp (n₂ : ℕ) (n₃ : ℕ) <;> rw [hn2] at h2
              · rw [nat_cmp_trans_lt hn1 hn2]; rfl
              · have rfl_n := nat_cmp_eq_iff.mp hn2
                have hn13 : _root_.cmp (n₁ : ℕ) (n₃ : ℕ) = .lt := rfl_n ▸ hn1
                rw [hn13]; rfl
              · cases h2
            · have rfl_n1 := nat_cmp_eq_iff.mp hn1
              cases hn2 : _root_.cmp (n₂ : ℕ) (n₃ : ℕ) <;> rw [hn2] at h2
              · have hn13 : _root_.cmp (n₁ : ℕ) (n₃ : ℕ) = .lt := rfl_n1.symm ▸ hn2
                rw [hn13]; rfl
              · have rfl_n2 := nat_cmp_eq_iff.mp hn2
                have hn13 : _root_.cmp (n₁ : ℕ) (n₃ : ℕ) = .eq :=
                  nat_cmp_eq_iff.mpr (rfl_n1.trans rfl_n2)
                rw [hn13]
                exact iha h1 h2
              · cases h2
            · cases h1
          · cases h2
        · cases h1

theorem scmpNote_trans_le {a b c : ONote}
    (h1 : scmpNote a b ≠ .gt) (h2 : scmpNote b c ≠ .gt) :
    scmpNote a c ≠ .gt := by
  cases hab : scmpNote a b with
  | gt => exact (h1 hab).elim
  | eq => have r := scmpNote_eq_iff.mp hab; subst r; exact h2
  | lt =>
    cases hbc : scmpNote b c with
    | gt => exact (h2 hbc).elim
    | eq => have r := scmpNote_eq_iff.mp hbc; subst r; rw [hab]; decide
    | lt => rw [scmpNote_trans_lt hab hbc]; decide

theorem scmpNote_lt_of_lt_le {a b c : ONote}
    (h1 : scmpNote a b = .lt) (h2 : scmpNote b c ≠ .gt) :
    scmpNote a c = .lt := by
  cases hbc : scmpNote b c with
  | gt => exact (h2 hbc).elim
  | eq => have r := scmpNote_eq_iff.mp hbc; subst r; exact h1
  | lt => exact scmpNote_trans_lt h1 hbc

theorem scmpNote_lt_of_le_lt {a b c : ONote}
    (h1 : scmpNote a b ≠ .gt) (h2 : scmpNote b c = .lt) :
    scmpNote a c = .lt := by
  cases hab : scmpNote a b with
  | gt => exact (h1 hab).elim
  | eq => have r := scmpNote_eq_iff.mp hab; subst r; exact h2
  | lt => exact scmpNote_trans_lt hab h2

theorem scmpNote_gt_iff {a b : ONote} : scmpNote a b = .gt ↔ scmpNote b a = .lt := by
  rw [scmpNote_swap a b]
  cases scmpNote b a <;> decide

theorem scmpNote_zero_le (a : ONote) : scmpNote .zero a ≠ .gt := by
  cases a <;> simp [scmpNote, ONote.cmp]

theorem scmpNote_zero_lt_iff (a : ONote) : scmpNote .zero a = .lt ↔ a ≠ .zero := by
  cases a <;> simp [scmpNote, ONote.cmp]

theorem snoteNFBelow_mono {a u v : ONote}
    (h : snoteNFBelow a u = true) (huv : scmpNote u v ≠ .gt) :
    snoteNFBelow a v = true := by
  cases a with
  | zero => rfl
  | oadd e n b =>
    simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨⟨scmpNote_lt_of_lt_le h.1.1 huv, h.1.2⟩, h.2⟩

theorem snoteNF_of_nfBelow {a u : ONote} (h : snoteNFBelow a u = true) :
    snoteNF a = true := by
  cases a with
  | zero => rfl
  | oadd e n b =>
    simp only [snoteNFBelow, Bool.and_eq_true] at h
    simp only [snoteNF, Bool.and_eq_true]
    exact ⟨h.1.2, h.2⟩

theorem snoteNF_oadd_iff {e : ONote} {n : ℕ+} {b : ONote} :
    snoteNF (.oadd e n b) = true ↔ snoteNF e = true ∧ snoteNFBelow b e = true := by
  simp [snoteNF]

theorem snoteNFBelow_oadd_iff {e u : ONote} {n : ℕ+} {b : ONote} :
    snoteNFBelow (.oadd e n b) u = true ↔
      scmpNote e u = .lt ∧ snoteNF e = true ∧ snoteNFBelow b e = true := by
  simp [snoteNFBelow, and_assoc]

theorem snoteNF_addAux {e : ONote} {n : ℕ+} {o : ONote}
    (he : snoteNF e = true) (ho : snoteNF o = true) :
    snoteNF (ONote.addAux e n o) = true := by
  cases o with
  | zero =>
    simp only [ONote.addAux, snoteNF, Bool.and_eq_true]
    exact ⟨he, rfl⟩
  | oadd e' n' a' =>
    simp only [ONote.addAux]
    simp only [snoteNF, Bool.and_eq_true] at ho
    cases hcmp : ONote.cmp e e' with
    | lt =>
      simp only [snoteNF, Bool.and_eq_true]
      exact ho
    | eq =>
      have rfl_e := ONote.eq_of_cmp_eq hcmp; subst rfl_e
      simp only [snoteNF, Bool.and_eq_true]
      exact ⟨he, ho.2⟩
    | gt =>
      simp only [snoteNF, snoteNFBelow, Bool.and_eq_true, beq_iff_eq]
      exact ⟨he, ⟨scmpNote_gt_iff.mp hcmp, ho.1⟩, ho.2⟩

theorem snoteNFBelow_addAux {e u : ONote} {n : ℕ+} {o : ONote}
    (heu : scmpNote e u = .lt) (he : snoteNF e = true) (ho : snoteNFBelow o u = true) :
    snoteNFBelow (ONote.addAux e n o) u = true := by
  cases o with
  | zero =>
    simp only [ONote.addAux, snoteNFBelow, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨heu, he⟩, trivial⟩
  | oadd e' n' a' =>
    simp only [ONote.addAux]
    simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq] at ho
    cases hcmp : ONote.cmp e e' with
    | lt =>
      simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq]
      exact ho
    | eq =>
      have rfl_e := ONote.eq_of_cmp_eq hcmp; subst rfl_e
      simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨heu, he⟩, ho.2⟩
    | gt =>
      simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨heu, he⟩, ⟨scmpNote_gt_iff.mp hcmp, ho.1.2⟩, ho.2⟩

theorem snoteNF_add {a b : ONote} (ha : snoteNF a = true) (hb : snoteNF b = true) :
    snoteNF (ONote.add a b) = true := by
  induction a with
  | zero => exact hb
  | oadd e n a' _ iha =>
    simp only [snoteNF, Bool.and_eq_true] at ha
    exact snoteNF_addAux ha.1 (iha (snoteNF_of_nfBelow ha.2))

theorem snoteNFBelow_add {a b u : ONote}
    (ha : snoteNFBelow a u = true) (hb : snoteNFBelow b u = true) :
    snoteNFBelow (ONote.add a b) u = true := by
  induction a with
  | zero => exact hb
  | oadd e n a' _ iha =>
    simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq] at ha
    have ha'u : snoteNFBelow a' u = true :=
      snoteNFBelow_mono ha.2 (by rw [ha.1.1]; decide)
    exact snoteNFBelow_addAux ha.1.1 ha.1.2 (iha ha'u)

theorem snoteAdd_zero_right {a : ONote} (ha : snoteNF a = true) :
    ONote.add a .zero = a := by
  induction a with
  | zero => rfl
  | oadd e n a' _ iha =>
    simp only [snoteNF, Bool.and_eq_true] at ha
    simp only [ONote.add, iha (snoteNF_of_nfBelow ha.2)]
    cases a' with
    | zero => rfl
    | oadd e' n' b' =>
      simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq] at ha
      simp only [ONote.addAux, scmpNote_gt_iff.mpr ha.2.1.1]

theorem snoteAdd_absorb {a e : ONote} {n : ℕ+} {r : ONote}
    (ha : snoteNFBelow a e = true) :
    ONote.add a (.oadd e n r) = .oadd e n r := by
  induction a with
  | zero => rfl
  | oadd e' n' a' _ iha =>
    simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq] at ha
    have ha' : snoteNFBelow a' e = true :=
      snoteNFBelow_mono ha.2 (by rw [ha.1.1]; decide)
    simp only [ONote.add, iha ha', ONote.addAux, ha.1.1]

theorem snoteAddAux_of_nfBelow {e : ONote} {n : ℕ+} {o : ONote}
    (ho : snoteNFBelow o e = true) :
    ONote.addAux e n o = .oadd e n o := by
  cases o with
  | zero => rfl
  | oadd e' n' a' =>
    simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq] at ho
    simp only [ONote.addAux, scmpNote_gt_iff.mpr ho.1.1]

theorem snoteAddAux_add {e : ONote} {n : ℕ+} {o c : ONote} :
    ONote.add (ONote.addAux e n o) c = ONote.addAux e n (ONote.add o c) := by
  cases o with
  | zero => rfl
  | oadd e' n' a' =>
    simp only [ONote.addAux]
    cases hcmp : ONote.cmp e e' with
    | lt =>
      simp only [ONote.add]
      cases ONote.add a' c with
      | zero => simp only [ONote.addAux, hcmp]
      | oadd e'' n'' a'' =>
        simp only [ONote.addAux]
        cases hcmp2 : ONote.cmp e' e'' with
        | lt =>
          have h13 : ONote.cmp e e'' = .lt := scmpNote_trans_lt hcmp hcmp2
          simp only [h13]
        | eq =>
          have rfl_e := ONote.eq_of_cmp_eq hcmp2; subst rfl_e
          simp only [hcmp]
        | gt => simp only [hcmp]
    | eq =>
      have rfl_e := ONote.eq_of_cmp_eq hcmp; subst rfl_e
      simp only [ONote.add]
      cases ONote.add a' c with
      | zero =>
        have hr : ONote.cmp e e = .eq := scmpNote_refl e
        simp only [ONote.addAux, hr]
      | oadd e'' n'' a'' =>
        simp only [ONote.addAux]
        cases hcmp2 : ONote.cmp e e'' with
        | lt => simp only [hcmp2]
        | eq =>
          have rfl_e := ONote.eq_of_cmp_eq hcmp2; subst rfl_e
          have hr : ONote.cmp e e = .eq := scmpNote_refl e
          simp only [hr, add_assoc]
        | gt =>
          have hr : ONote.cmp e e = .eq := scmpNote_refl e
          simp only [hr]
    | gt => rfl

theorem snoteAdd_assoc (a b c : ONote) :
    ONote.add (ONote.add a b) c = ONote.add a (ONote.add b c) := by
  induction a with
  | zero => rfl
  | oadd e n a' _ iha =>
    simp only [ONote.add, snoteAddAux_add, iha]

theorem scmpNote_addAux_left {e : ONote} {n : ℕ+} {o : ONote} :
    scmpNote (.oadd e n .zero) (ONote.addAux e n o) ≠ .gt := by
  cases o with
  | zero =>
    change scmpNote (.oadd e n .zero) (.oadd e n .zero) ≠ .gt
    rw [scmpNote_refl]; decide
  | oadd e' n' a' =>
    simp only [ONote.addAux]
    cases hcmp : ONote.cmp e e' with
    | lt =>
      change (ONote.cmp e e').then _ ≠ .gt
      rw [hcmp]; simp
    | eq =>
      have rfl_e := ONote.eq_of_cmp_eq hcmp; subst rfl_e
      have hlt : _root_.cmp (n : ℕ) ((n + n' : ℕ+) : ℕ) = .lt :=
        nat_cmp_lt_iff.mpr (Nat.lt_add_of_pos_right n'.pos)
      have hr : ONote.cmp e e = .eq := scmpNote_refl e
      change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) ((n + n' : ℕ+) : ℕ)).then _) ≠ .gt
      rw [hr, hlt]; simp
    | gt =>
      have hr : ONote.cmp e e = .eq := scmpNote_refl e
      change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) (n : ℕ)).then (ONote.cmp .zero _)) ≠ .gt
      rw [hr, nat_cmp_refl]; simp [ONote.cmp]

theorem scmpNote_le_addAux_right (e : ONote) (n : ℕ+) (o : ONote) :
    scmpNote o (ONote.addAux e n o) ≠ .gt := by
  cases o with
  | zero => exact scmpNote_zero_le _
  | oadd e' n' a' =>
    simp only [ONote.addAux]
    cases hcmp : ONote.cmp e e' with
    | lt => rw [scmpNote_refl]; decide
    | eq =>
      have rfl_e := ONote.eq_of_cmp_eq hcmp; subst rfl_e
      have hlt : _root_.cmp (n' : ℕ) ((n + n' : ℕ+) : ℕ) = .lt :=
        nat_cmp_lt_iff.mpr (Nat.lt_add_of_pos_left n.pos)
      have hr : ONote.cmp e e = .eq := scmpNote_refl e
      change (ONote.cmp e e).then ((_root_.cmp (n' : ℕ) ((n + n' : ℕ+) : ℕ)).then _) ≠ .gt
      rw [hr, hlt]; simp
    | gt =>
      have hlt : ONote.cmp e' e = .lt := scmpNote_gt_iff.mp hcmp
      change (ONote.cmp e' e).then _ ≠ .gt
      rw [hlt]; simp

theorem scmpNote_addAux_mono_right {e : ONote} {n : ℕ+} {o₁ o₂ : ONote}
    (h : scmpNote o₁ o₂ ≠ .gt) :
    scmpNote (ONote.addAux e n o₁) (ONote.addAux e n o₂) ≠ .gt := by
  cases o₁ with
  | zero => exact scmpNote_addAux_left
  | oadd e₁ n₁ a₁ =>
    cases o₂ with
    | zero => cases h rfl
    | oadd e₂ n₂ a₂ =>
      simp only [ONote.addAux]
      change (ONote.cmp e₁ e₂).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then (ONote.cmp a₁ a₂)) ≠ .gt at h
      cases he12 : ONote.cmp e₁ e₂ <;> rw [he12] at h
      · cases h1 : ONote.cmp e e₁ with
        | lt =>
          have h2 : ONote.cmp e e₂ = .lt := scmpNote_trans_lt h1 he12
          rw [h2]; change (ONote.cmp e₁ e₂).then _ ≠ .gt; rw [he12]; simp
        | eq =>
          have rfl_e := ONote.eq_of_cmp_eq h1; subst rfl_e
          rw [he12]; change (ONote.cmp e e₂).then _ ≠ .gt; rw [he12]; simp
        | gt =>
          cases h2 : ONote.cmp e e₂ with
          | lt => change (ONote.cmp e e₂).then _ ≠ .gt; rw [h2]; simp
          | eq =>
            have rfl_e := ONote.eq_of_cmp_eq h2; subst rfl_e
            have hlt : _root_.cmp (n : ℕ) ((n + n₂ : ℕ+) : ℕ) = .lt :=
              nat_cmp_lt_iff.mpr (Nat.lt_add_of_pos_right n₂.pos)
            have hr : ONote.cmp e e = .eq := scmpNote_refl e
            change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) ((n + n₂ : ℕ+) : ℕ)).then _) ≠ .gt
            rw [hr, hlt]; simp
          | gt =>
            have hr : ONote.cmp e e = .eq := scmpNote_refl e
            change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) (n : ℕ)).then ((ONote.cmp e₁ e₂).then _)) ≠ .gt
            rw [hr, nat_cmp_refl, he12]; simp
      · have rfl_e12 := ONote.eq_of_cmp_eq he12; subst rfl_e12
        simp only [Ordering.eq_then] at h
        cases h1 : ONote.cmp e e₁ with
        | lt =>
          have hr : ONote.cmp e₁ e₁ = .eq := scmpNote_refl e₁
          change (ONote.cmp e₁ e₁).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then (ONote.cmp a₁ a₂)) ≠ .gt
          rw [hr]; exact h
        | eq =>
          have rfl_e := ONote.eq_of_cmp_eq h1; subst rfl_e
          have hr : ONote.cmp e e = .eq := scmpNote_refl e
          change (ONote.cmp e e).then ((_root_.cmp ((n + n₁ : ℕ+) : ℕ) ((n + n₂ : ℕ+) : ℕ)).then (ONote.cmp a₁ a₂)) ≠ .gt
          rw [hr]; simp only [Ordering.eq_then]
          cases hn : _root_.cmp (n₁ : ℕ) (n₂ : ℕ) <;> rw [hn] at h
          · have hlt : _root_.cmp ((n + n₁ : ℕ+) : ℕ) ((n + n₂ : ℕ+) : ℕ) = .lt :=
              nat_cmp_lt_iff.mpr (Nat.add_lt_add_left (nat_cmp_lt_iff.mp hn) n)
            rw [hlt]; simp
          · have rfl_n := nat_cmp_eq_iff.mp hn
            have hn' : _root_.cmp ((n + n₁ : ℕ+) : ℕ) ((n + n₂ : ℕ+) : ℕ) = .eq :=
              nat_cmp_eq_iff.mpr (by change (n : ℕ) + n₁ = (n : ℕ) + n₂; omega)
            rw [hn']; exact h
          · exact (h rfl).elim
        | gt =>
          have hr : ONote.cmp e e = .eq := scmpNote_refl e
          have hr1 : ONote.cmp e₁ e₁ = .eq := scmpNote_refl e₁
          change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) (n : ℕ)).then
            ((ONote.cmp e₁ e₁).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then (ONote.cmp a₁ a₂)))) ≠ .gt
          rw [hr, nat_cmp_refl, hr1]; exact h
      · exact (h rfl).elim

theorem scmpNote_addAux_strictMono_right {e : ONote} {n : ℕ+} {o₁ o₂ : ONote}
    (h : scmpNote o₁ o₂ = .lt) :
    scmpNote (ONote.addAux e n o₁) (ONote.addAux e n o₂) = .lt := by
  cases o₁ with
  | zero =>
    cases o₂ with
    | zero => cases h
    | oadd e₂ n₂ a₂ =>
      simp only [ONote.addAux]
      cases h2 : ONote.cmp e e₂ with
      | lt => change (ONote.cmp e e₂).then _ = .lt; rw [h2]; rfl
      | eq =>
        have rfl_e := ONote.eq_of_cmp_eq h2; subst rfl_e
        have hlt : _root_.cmp (n : ℕ) ((n + n₂ : ℕ+) : ℕ) = .lt :=
          nat_cmp_lt_iff.mpr (Nat.lt_add_of_pos_right n₂.pos)
        have hr : ONote.cmp e e = .eq := scmpNote_refl e
        change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) ((n + n₂ : ℕ+) : ℕ)).then _) = .lt
        rw [hr, hlt]; rfl
      | gt =>
        have hr : ONote.cmp e e = .eq := scmpNote_refl e
        change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) (n : ℕ)).then (ONote.cmp .zero _)) = .lt
        rw [hr, nat_cmp_refl]; rfl
  | oadd e₁ n₁ a₁ =>
    cases o₂ with
    | zero => cases h
    | oadd e₂ n₂ a₂ =>
      simp only [ONote.addAux]
      change (ONote.cmp e₁ e₂).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then (ONote.cmp a₁ a₂)) = .lt at h
      cases he12 : ONote.cmp e₁ e₂ <;> rw [he12] at h
      · cases h1 : ONote.cmp e e₁ with
        | lt =>
          have h2 : ONote.cmp e e₂ = .lt := scmpNote_trans_lt h1 he12
          rw [h2]; change (ONote.cmp e₁ e₂).then _ = .lt; rw [he12]; rfl
        | eq =>
          have rfl_e := ONote.eq_of_cmp_eq h1; subst rfl_e
          rw [he12]; change (ONote.cmp e e₂).then _ = .lt; rw [he12]; rfl
        | gt =>
          cases h2 : ONote.cmp e e₂ with
          | lt => change (ONote.cmp e e₂).then _ = .lt; rw [h2]; rfl
          | eq =>
            have rfl_e := ONote.eq_of_cmp_eq h2; subst rfl_e
            have hlt : _root_.cmp (n : ℕ) ((n + n₂ : ℕ+) : ℕ) = .lt :=
              nat_cmp_lt_iff.mpr (Nat.lt_add_of_pos_right n₂.pos)
            have hr : ONote.cmp e e = .eq := scmpNote_refl e
            change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) ((n + n₂ : ℕ+) : ℕ)).then _) = .lt
            rw [hr, hlt]; rfl
          | gt =>
            have hr : ONote.cmp e e = .eq := scmpNote_refl e
            change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) (n : ℕ)).then ((ONote.cmp e₁ e₂).then _)) = .lt
            rw [hr, nat_cmp_refl, he12]; rfl
      · have rfl_e12 := ONote.eq_of_cmp_eq he12; subst rfl_e12
        simp only [Ordering.eq_then] at h
        cases h1 : ONote.cmp e e₁ with
        | lt =>
          have hr : ONote.cmp e₁ e₁ = .eq := scmpNote_refl e₁
          change (ONote.cmp e₁ e₁).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then (ONote.cmp a₁ a₂)) = .lt
          rw [hr]; exact h
        | eq =>
          have rfl_e := ONote.eq_of_cmp_eq h1; subst rfl_e
          have hr : ONote.cmp e e = .eq := scmpNote_refl e
          change (ONote.cmp e e).then ((_root_.cmp ((n + n₁ : ℕ+) : ℕ) ((n + n₂ : ℕ+) : ℕ)).then (ONote.cmp a₁ a₂)) = .lt
          rw [hr]; simp only [Ordering.eq_then]
          cases hn : _root_.cmp (n₁ : ℕ) (n₂ : ℕ) <;> rw [hn] at h
          · have hlt : _root_.cmp ((n + n₁ : ℕ+) : ℕ) ((n + n₂ : ℕ+) : ℕ) = .lt :=
              nat_cmp_lt_iff.mpr (Nat.add_lt_add_left (nat_cmp_lt_iff.mp hn) n)
            rw [hlt]; rfl
          · have rfl_n := nat_cmp_eq_iff.mp hn
            have hn' : _root_.cmp ((n + n₁ : ℕ+) : ℕ) ((n + n₂ : ℕ+) : ℕ) = .eq :=
              nat_cmp_eq_iff.mpr (by change (n : ℕ) + n₁ = (n : ℕ) + n₂; omega)
            rw [hn']; exact h
          · cases h
        | gt =>
          have hr : ONote.cmp e e = .eq := scmpNote_refl e
          have hr1 : ONote.cmp e₁ e₁ = .eq := scmpNote_refl e₁
          change (ONote.cmp e e).then ((_root_.cmp (n : ℕ) (n : ℕ)).then
            ((ONote.cmp e₁ e₁).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then (ONote.cmp a₁ a₂)))) = .lt
          rw [hr, nat_cmp_refl, hr1]; exact h
      · cases h

theorem scmpNote_add_strictMono_right {a b c : ONote}
    (h : scmpNote b c = .lt) :
    scmpNote (ONote.add a b) (ONote.add a c) = .lt := by
  induction a with
  | zero => exact h
  | oadd e n a' _ iha => exact scmpNote_addAux_strictMono_right iha

theorem scmpNote_add_mono_right {a b c : ONote}
    (h : scmpNote b c ≠ .gt) :
    scmpNote (ONote.add a b) (ONote.add a c) ≠ .gt := by
  cases hbc : scmpNote b c with
  | gt => exact (h hbc).elim
  | eq => have r := scmpNote_eq_iff.mp hbc; subst r; rw [scmpNote_refl]; decide
  | lt => rw [scmpNote_add_strictMono_right hbc]; decide

theorem scmpNote_le_add_left {a b : ONote} (ha : snoteNF a = true) :
    scmpNote a (ONote.add a b) ≠ .gt := by
  rw [← snoteAdd_zero_right ha]
  nth_rw 2 [snoteAdd_zero_right ha]
  exact scmpNote_add_mono_right (scmpNote_zero_le b)

theorem scmpNote_lt_add_of_pos {a b : ONote} (ha : snoteNF a = true) (hb : b ≠ .zero) :
    scmpNote a (ONote.add a b) = .lt := by
  have h1 : ONote.add a .zero = a := snoteAdd_zero_right ha
  nth_rw 1 [← h1]
  exact scmpNote_add_strictMono_right ((scmpNote_zero_lt_iff b).mpr hb)

theorem scmpNote_le_add_right (a b : ONote) :
    scmpNote b (ONote.add a b) ≠ .gt := by
  induction a with
  | zero => rw [ONote.add, scmpNote_refl]; decide
  | oadd e n a' _ iha =>
    exact scmpNote_trans_le iha (scmpNote_le_addAux_right e n _)

theorem scmpNote_lt_oadd_of_nfBelow {a u : ONote} {n : ℕ+} {r : ONote}
    (ha : snoteNFBelow a u = true) :
    scmpNote a (.oadd u n r) = .lt := by
  cases a with
  | zero => rfl
  | oadd e' n' b' =>
    simp only [snoteNFBelow, Bool.and_eq_true, beq_iff_eq] at ha
    simp [scmpNote, ONote.cmp, ha.1.1]

theorem scmpNote_add_mono_left {a b c : ONote}
    (ha : snoteNF a = true) (hb : snoteNF b = true) (hc : snoteNF c = true)
    (h : scmpNote a b ≠ .gt) :
    scmpNote (ONote.add a c) (ONote.add b c) ≠ .gt := by
  induction a generalizing b with
  | zero => exact scmpNote_le_add_right b c
  | oadd e₁ n₁ a₁ _ iha =>
    cases b with
    | zero => exact (h rfl).elim
    | oadd e₂ n₂ a₂ =>
      simp only [snoteNF, Bool.and_eq_true] at ha hb
      simp only [scmpNote, ONote.cmp] at h
      cases he : ONote.cmp e₁ e₂ <;> rw [he] at h
      · cases c with
        | zero =>
          rw [snoteAdd_zero_right (snoteNF_oadd_iff.mpr ha),
              snoteAdd_zero_right (snoteNF_oadd_iff.mpr hb)]
          simp [scmpNote, ONote.cmp, he]
        | oadd ec nc rc =>
          simp only [snoteNF, Bool.and_eq_true] at hc
          cases hce : ONote.cmp ec e₂ with
          | lt =>
            have ha1 : snoteNFBelow (.oadd e₁ n₁ a₁) e₂ = true :=
              snoteNFBelow_oadd_iff.mpr ⟨he, ha.1, ha.2⟩
            have hc2 : snoteNFBelow (.oadd ec nc rc) e₂ = true :=
              snoteNFBelow_oadd_iff.mpr ⟨hce, hc.1, hc.2⟩
            have hlt1 : scmpNote (ONote.add (.oadd e₁ n₁ a₁) (.oadd ec nc rc))
                (.oadd e₂ n₂ .zero) = .lt :=
              scmpNote_lt_oadd_of_nfBelow (snoteNFBelow_add ha1 hc2)
            exact scmpNote_trans_le (by rw [hlt1]; decide) scmpNote_addAux_left
          | eq =>
            have rfl_e := ONote.eq_of_cmp_eq hce; subst rfl_e
            have ha1 : snoteNFBelow (.oadd e₁ n₁ a₁) ec = true :=
              snoteNFBelow_oadd_iff.mpr ⟨he, ha.1, ha.2⟩
            rw [snoteAdd_absorb ha1]
            exact scmpNote_le_add_right _ _
          | gt =>
            have ha1 : snoteNFBelow (.oadd e₁ n₁ a₁) ec = true :=
              snoteNFBelow_oadd_iff.mpr ⟨scmpNote_trans_lt he (scmpNote_gt_iff.mp hce), ha.1, ha.2⟩
            rw [snoteAdd_absorb ha1]
            exact scmpNote_le_add_right _ _
      · have rfl_e := ONote.eq_of_cmp_eq he; subst rfl_e
        simp only [Ordering.eq_then] at h
        cases hn : _root_.cmp (n₁ : ℕ) (n₂ : ℕ) <;> rw [hn] at h
        · cases c with
          | zero =>
            rw [snoteAdd_zero_right (snoteNF_oadd_iff.mpr ha),
                snoteAdd_zero_right (snoteNF_oadd_iff.mpr hb)]
            simp [scmpNote, ONote.cmp, scmpNote_refl, hn]
          | oadd ec nc rc =>
            simp only [snoteNF, Bool.and_eq_true] at hc
            cases hce : ONote.cmp ec e₁ with
            | lt =>
              have hc1 : snoteNFBelow (.oadd ec nc rc) e₁ = true :=
                snoteNFBelow_oadd_iff.mpr ⟨hce, hc.1, hc.2⟩
              have h1 := snoteAddAux_of_nfBelow (n := n₁) (snoteNFBelow_add ha.2 hc1)
              have h2 := snoteAddAux_of_nfBelow (n := n₂) (snoteNFBelow_add hb.2 hc1)
              have hr : ONote.cmp e₁ e₁ = .eq := scmpNote_refl e₁
              simp only [ONote.add, h1, h2]
              change (ONote.cmp e₁ e₁).then ((_root_.cmp (n₁ : ℕ) (n₂ : ℕ)).then _) ≠ .gt
              rw [hr, hn]; simp
            | eq =>
              have rfl_ec := ONote.eq_of_cmp_eq hce; subst rfl_ec
              have hr : ONote.cmp ec ec = .eq := scmpNote_refl ec
              simp only [ONote.add, snoteAdd_absorb ha.2, snoteAdd_absorb hb.2, ONote.addAux, hr]
              have hlt : _root_.cmp ((n₁ + nc : ℕ+) : ℕ) ((n₂ + nc : ℕ+) : ℕ) = .lt :=
                nat_cmp_lt_iff.mpr (Nat.add_lt_add_right (nat_cmp_lt_iff.mp hn) nc)
              change (ONote.cmp ec ec).then ((_root_.cmp ((n₁ + nc : ℕ+) : ℕ) ((n₂ + nc : ℕ+) : ℕ)).then _) ≠ .gt
              rw [hr, hlt]; simp
            | gt =>
              have hec : scmpNote e₁ ec = .lt := scmpNote_gt_iff.mp hce
              have ha1 : snoteNFBelow (.oadd e₁ n₁ a₁) ec = true :=
                snoteNFBelow_oadd_iff.mpr ⟨hec, ha.1, ha.2⟩
              have hb1 : snoteNFBelow (.oadd e₁ n₂ a₂) ec = true :=
                snoteNFBelow_oadd_iff.mpr ⟨hec, hb.1, hb.2⟩
              rw [snoteAdd_absorb ha1, snoteAdd_absorb hb1, scmpNote_refl]
              decide
        · have rfl_n : n₁ = n₂ := Subtype.ext (nat_cmp_eq_iff.mp hn)
          subst rfl_n
          exact scmpNote_addAux_mono_right
            (iha (snoteNF_of_nfBelow ha.2) (snoteNF_of_nfBelow hb.2) h)
        · exact (h rfl).elim
      · exact (h rfl).elim

theorem scmpNote_add_mono {a₁ a₂ b₁ b₂ : ONote}
    (ha₁ : snoteNF a₁ = true) (ha₂ : snoteNF a₂ = true) (hb₁ : snoteNF b₁ = true)
    (ha : scmpNote a₁ a₂ ≠ .gt) (hb : scmpNote b₁ b₂ ≠ .gt) :
    scmpNote (ONote.add a₁ b₁) (ONote.add a₂ b₂) ≠ .gt :=
  scmpNote_trans_le (scmpNote_add_mono_left ha₁ ha₂ hb₁ ha) (scmpNote_add_mono_right hb)

/-- Right-multiplication of an `ONote` by `ω ^ f` (mirrors `a * pow f`). -/
def snoteMulPow (a f : ONote) : ONote :=
  ONote.mul a (.oadd f 1 .zero)

theorem snoteNF_mulPow {a f : ONote} (ha : snoteNF a = true) (hf : snoteNF f = true) :
    snoteNF (snoteMulPow a f) = true := by
  cases a with
  | zero => rfl
  | oadd e n r =>
    simp only [snoteMulPow, ONote.mul]
    split
    · simpa only [mul_one] using ha
    · simp only [snoteNF, Bool.and_eq_true] at ha ⊢
      exact ⟨snoteNF_add ha.1 hf, rfl⟩

theorem snoteMulPow_zero_right (a : ONote) : snoteMulPow a .zero = a := by
  cases a with
  | zero => rfl
  | oadd e n r =>
    simp [snoteMulPow, ONote.mul]

theorem snoteMulPow_zero_left (f : ONote) : snoteMulPow .zero f = .zero := rfl

theorem snoteMulPow_ne_zero_iff {a f : ONote} :
    snoteMulPow a f ≠ .zero ↔ a ≠ .zero := by
  cases a with
  | zero => simp [snoteMulPow, ONote.mul]
  | oadd e n r =>
    simp only [snoteMulPow, ONote.mul]
    split <;> simp

theorem snoteMulPow_mulPow {a f g : ONote}
    (ha : snoteNF a = true) (hf : snoteNF f = true) (hg : snoteNF g = true) :
    snoteMulPow (snoteMulPow a f) g = snoteMulPow a (ONote.add f g) := by
  cases a with
  | zero => rfl
  | oadd e n r =>
    simp only [snoteNF, Bool.and_eq_true] at ha
    by_cases hf0 : f = .zero
    · subst hf0
      rw [snoteMulPow_zero_right]
      rfl
    · by_cases hg0 : g = .zero
      · subst hg0
        rw [snoteMulPow_zero_right, snoteAdd_zero_right hf]
      · have hfg0 : ONote.add f g ≠ .zero := by
          intro h
          have hlt := scmpNote_lt_add_of_pos hf hg0
          rw [h] at hlt
          have hle := scmpNote_zero_le f
          rw [scmpNote_swap] at hlt
          cases hcmp : scmpNote .zero f <;> rw [hcmp] at hlt hle
          · cases hlt
          · exact hf0 (scmpNote_eq_iff.mp hcmp).symm
          · exact hle rfl
        have hf0' : f ≠ 0 := hf0
        have hg0' : g ≠ 0 := hg0
        have hfg0' : ONote.add f g ≠ 0 := hfg0
        change ONote.mul (if f = 0 then _ else ONote.oadd (ONote.add e f) 1 0) (.oadd g 1 0) =
          if ONote.add f g = 0 then _ else ONote.oadd (ONote.add e (ONote.add f g)) 1 0
        rw [if_neg hf0', if_neg hfg0']
        change (if g = 0 then _ else ONote.oadd (ONote.add (ONote.add e f) g) 1 0) = _
        rw [if_neg hg0', snoteAdd_assoc]

/-- Purely syntactic `< ε₀` CNF compilation of a `Script` (0 `Ordinal` constants). -/
def scnf : Script → ONote
  | .nil => .zero
  | .say _ => ONote.ofNat 1
  | .seq s t => ONote.add (scnf s) (scnf t)
  | .loop s a => snoteMulPow (scnf s) (scnf a)

theorem snoteNF_scnf (s : Script) : snoteNF (scnf s) = true := by
  induction s with
  | nil => rfl
  | say _ => rfl
  | seq s t ihs iht => exact snoteNF_add ihs iht
  | loop s a ihs iha => exact snoteNF_mulPow ihs iha

theorem scnf_eq_zero_iff_dead (s : Script) : scnf s = .zero ↔ s.live = false := by
  induction s with
  | nil => simp [scnf, Script.live]
  | say _ => simp [scnf, Script.live, ONote.ofNat]
  | seq s t ihs iht =>
    simp only [scnf, Script.live, Bool.or_eq_false_iff, ← ihs, ← iht]
    constructor
    · intro h
      have hs : scnf s = .zero := by
        by_contra hne
        have h1 : scmpNote .zero (scnf s) = .lt := (scmpNote_zero_lt_iff _).mpr hne
        have h2 : scmpNote (scnf s) (ONote.add (scnf s) (scnf t)) ≠ .gt :=
          scmpNote_le_add_left (snoteNF_scnf s)
        have h3 := scmpNote_lt_of_lt_le h1 h2
        rw [h] at h3; cases h3
      rw [hs] at h
      exact ⟨hs, h⟩
    · rintro ⟨hs, ht⟩
      rw [hs, ht]; rfl
  | loop s a ihs _ =>
    simp only [scnf, Script.live, ← ihs]
    constructor
    · intro h
      by_contra hne
      exact (snoteMulPow_ne_zero_iff.mpr hne) h
    · intro h; rw [h]; rfl

/-! ## Part 2: Purely syntactic `SExpr`, `SCnf`, and exact comparator `scmpExpr` -/

/-- Purely syntactic moving-section expression (mirrors `Expr` using `ONote` instead of `NONote`). -/
inductive SExpr where
  | seed
  | move (stage : ℕ) (p q : SExpr) (c : List (Option SExpr × ONote))

/-- Purely syntactic flat Cantor normal form (mirrors `Cnf` using `ONote`). -/
abbrev SCnf := List (Option SExpr × ONote)

mutual
  def SExpr.wt : SExpr → ℕ
    | .seed => 1
    | .move _ p q c => 1 + p.wt + q.wt + scnfWt c

  def scnfWt : SCnf → ℕ
    | [] => 0
    | (none, _) :: t => 1 + scnfWt t
    | (some e, _) :: t => 1 + e.wt + scnfWt t
end

theorem SExpr.wt_pos (u : SExpr) : 0 < u.wt := by
  cases u <;> simp [SExpr.wt]

/-- Compare two syntactic CNF head exponents given a comparator on `SExpr`. -/
def scmpHead (cmpE : SExpr → SExpr → Ordering)
    (o₁ : Option SExpr) (e₁ : ONote) (o₂ : Option SExpr) (e₂ : ONote) : Ordering :=
  match o₁, o₂ with
  | none, none => scmpNote e₁ e₂
  | none, some _ => .lt
  | some _, none => .gt
  | some a₁, some a₂ =>
    match cmpE a₁ a₂ with
    | .eq => scmpNote e₁ e₂
    | r => r

/-- Ordering for `c = 0` vs `c > 0` when the coefficient equals the target. -/
def scnfIsNilOrd : SCnf → Ordering
  | [] => .eq
  | _ :: _ => .gt

mutual
  def scmpExprFuel : ℕ → SExpr → SExpr → Ordering
    | 0, _, _ => .eq
    | _ + 1, .seed, .seed => .eq
    | _ + 1, .seed, .move _ _ _ _ => .lt
    | _ + 1, .move _ _ _ _, .seed => .gt
    | k + 1, .move n₁ p₁ q₁ c₁, .move n₂ p₂ q₂ c₂ =>
      let u := SExpr.move n₁ p₁ q₁ c₁
      let v := SExpr.move n₂ p₂ q₂ c₂
      if n₁ < n₂ then
        match scmpExprFuel k p₁ v with
        | .lt =>
          match scmpExprFuel k q₁ v with
          | .gt => Ordering.gt
          | .eq => scnfIsNilOrd c₁
          | .lt => scmpCnfExprFuel k c₁ v
        | .eq => Ordering.gt
        | .gt => Ordering.gt
      else if n₂ < n₁ then
        (match scmpExprFuel k p₂ u with
        | .lt =>
          match scmpExprFuel k q₂ u with
          | .gt => Ordering.gt
          | .eq => scnfIsNilOrd c₂
          | .lt => scmpCnfExprFuel k c₂ u
        | .eq => Ordering.gt
        | .gt => Ordering.gt).swap
      else
        match scmpExprFuel k p₁ p₂ with
        | .lt =>
          match scmpExprFuel k q₁ v with
          | .gt => Ordering.gt
          | .eq => scnfIsNilOrd c₁
          | .lt => scmpCnfExprFuel k c₁ v
        | .gt =>
          (match scmpExprFuel k q₂ u with
          | .gt => Ordering.gt
          | .eq => scnfIsNilOrd c₂
          | .lt => scmpCnfExprFuel k c₂ u).swap
        | .eq =>
          match scmpExprFuel k q₁ q₂ with
          | .lt => scmpCnfExprFuel k c₁ v
          | .gt => (scmpCnfExprFuel k c₂ u).swap
          | .eq => scmpCnfFuel k c₁ c₂

  def scmpCnfExprFuel : ℕ → SCnf → SExpr → Ordering
    | 0, _, _ => .eq
    | _ + 1, [], _ => .lt
    | _ + 1, (none, _) :: _, _ => .lt
    | k + 1, (some a, e) :: rest, v =>
      match scmpExprFuel k a v with
      | .lt => .lt
      | .gt => .gt
      | .eq =>
        if scmpNote .zero e == .lt then .gt
        else
          match rest with
          | [] => .eq
          | _ :: _ => .gt

  def scmpCnfFuel : ℕ → SCnf → SCnf → Ordering
    | 0, _, _ => .eq
    | _ + 1, [], [] => .eq
    | _ + 1, [], _ :: _ => .lt
    | _ + 1, _ :: _, [] => .gt
    | k + 1, (o₁, e₁) :: t₁, (o₂, e₂) :: t₂ =>
      match scmpHead (scmpExprFuel k) o₁ e₁ o₂ e₂ with
      | .eq => scmpCnfFuel k t₁ t₂
      | r => r
end

def scmpExpr (u v : SExpr) : Ordering := scmpExprFuel (u.wt + v.wt + 1) u v
def scmpCnfExpr (c : SCnf) (v : SExpr) : Ordering := scmpCnfExprFuel (scnfWt c + v.wt + 1) c v
def scmpCnf (c₁ c₂ : SCnf) : Ordering := scmpCnfFuel (scnfWt c₁ + scnfWt c₂ + 1) c₁ c₂

def scmpOptExp (o₁ : Option SExpr) (e₁ : ONote) (o₂ : Option SExpr) (e₂ : ONote) : Ordering :=
  scmpHead scmpExpr o₁ e₁ o₂ e₂

def scnfAddOnto (o₂ : Option SExpr) (e₂ : ONote) (ys : SCnf) : SCnf → SCnf
  | [] => ys
  | (o₁, e₁) :: t₁ =>
    match scmpOptExp o₁ e₁ o₂ e₂ with
    | .lt => ys
    | _ => (o₁, e₁) :: scnfAddOnto o₂ e₂ ys t₁

def scnfAdd (xs ys : SCnf) : SCnf :=
  match ys with
  | [] => xs
  | (o₂, e₂) :: _ => scnfAddOnto o₂ e₂ ys xs

def scnfMulPow (xs : SCnf) (f : ONote) : SCnf :=
  match xs with
  | [] => []
  | (o, e) :: _ => if scmpNote .zero f == .lt then [(o, ONote.add e f)] else xs

def scriptToSCnf (d : ℕ) (kids : Fin d → SExpr) : Script → SCnf
  | .nil => []
  | .say p => if h : p < d then [(some (kids ⟨p, h⟩), .zero)] else [(none, .zero)]
  | .seq s t => scnfAdd (scriptToSCnf d kids s) (scriptToSCnf d kids t)
  | .loop s t => scnfMulPow (scriptToSCnf d kids s) (scnf t)

def mixedToSExpr (n : ℕ) : Mixed → SExpr
  | .seed => .seed
  | .raise t => mixedToSExpr (n + 1) t
  | .move p q d kids w =>
    .move n (mixedToSExpr n p) (mixedToSExpr n q)
      (scriptToSCnf d (fun i => mixedToSExpr n (kids i)) (read d w))

def mixedSCmp (u v : Mixed) : Ordering := scmpExpr (mixedToSExpr 0 u) (mixedToSExpr 0 v)

/-! ## Part 3: Fuel independence, reflexivity, skew-symmetry, and `scmpCnfExpr` reduction -/

theorem scmpFuel_indep (M : ℕ) :
    (∀ k₁ k₂ u v, u.wt + v.wt + 1 ≤ k₁ → u.wt + v.wt + 1 ≤ k₂ → u.wt + v.wt < M →
      scmpExprFuel k₁ u v = scmpExprFuel k₂ u v) ∧
    (∀ k₁ k₂ c v, scnfWt c + v.wt + 1 ≤ k₁ → scnfWt c + v.wt + 1 ≤ k₂ → scnfWt c + v.wt < M →
      scmpCnfExprFuel k₁ c v = scmpCnfExprFuel k₂ c v) ∧
    (∀ k₁ k₂ c₁ c₂, scnfWt c₁ + scnfWt c₂ + 1 ≤ k₁ → scnfWt c₁ + scnfWt c₂ + 1 ≤ k₂ →
      scnfWt c₁ + scnfWt c₂ < M → scmpCnfFuel k₁ c₁ c₂ = scmpCnfFuel k₂ c₁ c₂) := by
  induction M with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim,
           fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim,
           fun _ _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ M ih =>
    obtain ⟨ihE, ihCE, ihC⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro k₁ k₂ u v hk1 hk2 hlt
      cases k₁ with
      | zero => omega
      | succ k₁ =>
        cases k₂ with
        | zero => omega
        | succ k₂ =>
          cases u with
          | seed => cases v <;> rfl
          | move n₁ p₁ q₁ c₁ =>
            cases v with
            | seed => rfl
            | move n₂ p₂ q₂ c₂ =>
              simp only [SExpr.wt] at hk1 hk2 hlt
              simp only [scmpExprFuel]
              split
              · rw [ihE k₁ k₂ p₁ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                  (by simp [SExpr.wt]; omega)]
                cases scmpExprFuel k₂ p₁ (.move n₂ p₂ q₂ c₂)
                · rw [ihE k₁ k₂ q₁ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                    (by simp [SExpr.wt]; omega)]
                  cases scmpExprFuel k₂ q₁ (.move n₂ p₂ q₂ c₂)
                  · exact ihCE k₁ k₂ c₁ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                      (by simp [SExpr.wt]; omega)
                  · rfl
                  · rfl
                · rfl
                · rfl
              · split
                · rw [ihE k₁ k₂ p₂ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                    (by simp [SExpr.wt]; omega)]
                  cases scmpExprFuel k₂ p₂ (.move n₁ p₁ q₁ c₁)
                  · rw [ihE k₁ k₂ q₂ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                      (by simp [SExpr.wt]; omega)]
                    cases scmpExprFuel k₂ q₂ (.move n₁ p₁ q₁ c₁)
                    · rw [ihCE k₁ k₂ c₂ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                        (by simp [SExpr.wt]; omega)]
                    · rfl
                    · rfl
                  · rfl
                  · rfl
                · rw [ihE k₁ k₂ p₁ p₂ (by omega) (by omega) (by omega)]
                  cases scmpExprFuel k₂ p₁ p₂
                  · rw [ihE k₁ k₂ q₁ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                      (by simp [SExpr.wt]; omega)]
                    cases scmpExprFuel k₂ q₁ (.move n₂ p₂ q₂ c₂)
                    · exact ihCE k₁ k₂ c₁ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                        (by simp [SExpr.wt]; omega)
                    · rfl
                    · rfl
                  · rw [ihE k₁ k₂ q₁ q₂ (by omega) (by omega) (by omega)]
                    cases scmpExprFuel k₂ q₁ q₂
                    · exact ihCE k₁ k₂ c₁ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                        (by simp [SExpr.wt]; omega)
                    · exact ihC k₁ k₂ c₁ c₂ (by omega) (by omega) (by omega)
                    · rw [ihCE k₁ k₂ c₂ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                        (by simp [SExpr.wt]; omega)]
                  · rw [ihE k₁ k₂ q₂ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                      (by simp [SExpr.wt]; omega)]
                    cases scmpExprFuel k₂ q₂ (.move n₁ p₁ q₁ c₁)
                    · rw [ihCE k₁ k₂ c₂ _ (by simp [SExpr.wt]; omega) (by simp [SExpr.wt]; omega)
                        (by simp [SExpr.wt]; omega)]
                    · rfl
                    · rfl
    · intro k₁ k₂ c v hk1 hk2 hlt
      cases k₁ with
      | zero => omega
      | succ k₁ =>
        cases k₂ with
        | zero => omega
        | succ k₂ =>
          cases c with
          | nil => rfl
          | cons hd rest =>
            obtain ⟨o, e⟩ := hd
            cases o with
            | none => rfl
            | some a =>
              simp only [scnfWt] at hk1 hk2 hlt
              simp only [scmpCnfExprFuel]
              rw [ihE k₁ k₂ a v (by omega) (by omega) (by omega)]
    · intro k₁ k₂ c₁ c₂ hk1 hk2 hlt
      cases k₁ with
      | zero => omega
      | succ k₁ =>
        cases k₂ with
        | zero => omega
        | succ k₂ =>
          cases c₁ with
          | nil => cases c₂ <;> rfl
          | cons hd₁ t₁ =>
            cases c₂ with
            | nil => rfl
            | cons hd₂ t₂ =>
              obtain ⟨o₁, e₁⟩ := hd₁
              obtain ⟨o₂, e₂⟩ := hd₂
              simp only [scmpCnfFuel, scmpHead]
              have ht_wt : scnfWt t₁ + scnfWt t₂ < scnfWt ((o₁, e₁) :: t₁) + scnfWt ((o₂, e₂) :: t₂) := by
                cases o₁ <;> cases o₂ <;> simp [scnfWt] <;> omega
              cases o₁ with
              | none =>
                cases o₂ with
                | none =>
                  cases scmpNote e₁ e₂ <;> try rfl
                  exact ihC k₁ k₂ t₁ t₂ (by omega) (by omega) (by omega)
                | some _ => rfl
              | some a₁ =>
                cases o₂ with
                | none => rfl
                | some a₂ =>
                  simp only [scnfWt] at hk1 hk2 hlt
                  change (match match scmpExprFuel k₁ a₁ a₂ with | .eq => scmpNote e₁ e₂ | r => r with
                    | .eq => scmpCnfFuel k₁ t₁ t₂ | r => r) =
                    (match match scmpExprFuel k₂ a₁ a₂ with | .eq => scmpNote e₁ e₂ | r => r with
                    | .eq => scmpCnfFuel k₂ t₁ t₂ | r => r)
                  rw [ihE k₁ k₂ a₁ a₂ (by omega) (by omega) (by omega)]
                  cases scmpExprFuel k₂ a₁ a₂ <;> try rfl
                  cases scmpNote e₁ e₂ <;> try rfl
                  exact ihC k₁ k₂ t₁ t₂ (by omega) (by omega) (by omega)

theorem scmpExprFuel_eq {k : ℕ} {u v : SExpr} (hk : u.wt + v.wt + 1 ≤ k) :
    scmpExprFuel k u v = scmpExpr u v :=
  (scmpFuel_indep (u.wt + v.wt + 1)).1 k (u.wt + v.wt + 1) u v hk le_rfl (Nat.lt_succ_self _)

theorem scmpCnfExprFuel_eq {k : ℕ} {c : SCnf} {v : SExpr} (hk : scnfWt c + v.wt + 1 ≤ k) :
    scmpCnfExprFuel k c v = scmpCnfExpr c v :=
  (scmpFuel_indep (scnfWt c + v.wt + 1)).2.1 k (scnfWt c + v.wt + 1) c v hk le_rfl
    (Nat.lt_succ_self _)

theorem scmpCnfFuel_eq {k : ℕ} {c₁ c₂ : SCnf} (hk : scnfWt c₁ + scnfWt c₂ + 1 ≤ k) :
    scmpCnfFuel k c₁ c₂ = scmpCnf c₁ c₂ :=
  (scmpFuel_indep (scnfWt c₁ + scnfWt c₂ + 1)).2.2 k (scnfWt c₁ + scnfWt c₂ + 1) c₁ c₂ hk le_rfl
    (Nat.lt_succ_self _)

theorem scmpExpr_move (n₁ : ℕ) (p₁ q₁ : SExpr) (c₁ : SCnf)
    (n₂ : ℕ) (p₂ q₂ : SExpr) (c₂ : SCnf) :
    scmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂) =
      let u := SExpr.move n₁ p₁ q₁ c₁
      let v := SExpr.move n₂ p₂ q₂ c₂
      if n₁ < n₂ then
        match scmpExpr p₁ v with
        | .lt =>
          match scmpExpr q₁ v with
          | .gt => Ordering.gt
          | .eq => scnfIsNilOrd c₁
          | .lt => scmpCnfExpr c₁ v
        | .eq => Ordering.gt
        | .gt => Ordering.gt
      else if n₂ < n₁ then
        (match scmpExpr p₂ u with
        | .lt =>
          match scmpExpr q₂ u with
          | .gt => Ordering.gt
          | .eq => scnfIsNilOrd c₂
          | .lt => scmpCnfExpr c₂ u
        | .eq => Ordering.gt
        | .gt => Ordering.gt).swap
      else
        match scmpExpr p₁ p₂ with
        | .lt =>
          match scmpExpr q₁ v with
          | .gt => Ordering.gt
          | .eq => scnfIsNilOrd c₁
          | .lt => scmpCnfExpr c₁ v
        | .gt =>
          (match scmpExpr q₂ u with
          | .gt => Ordering.gt
          | .eq => scnfIsNilOrd c₂
          | .lt => scmpCnfExpr c₂ u).swap
        | .eq =>
          match scmpExpr q₁ q₂ with
          | .lt => scmpCnfExpr c₁ v
          | .gt => (scmpCnfExpr c₂ u).swap
          | .eq => scmpCnf c₁ c₂ := by
  conv_lhs => unfold scmpExpr; rw [scmpExprFuel.eq_5]
  dsimp only
  have hp1v : p₁.wt + (SExpr.move n₂ p₂ q₂ c₂).wt + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  have hq1v : q₁.wt + (SExpr.move n₂ p₂ q₂ c₂).wt + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  have hc1v : scnfWt c₁ + (SExpr.move n₂ p₂ q₂ c₂).wt + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  have hp2u : p₂.wt + (SExpr.move n₁ p₁ q₁ c₁).wt + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  have hq2u : q₂.wt + (SExpr.move n₁ p₁ q₁ c₁).wt + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  have hc2u : scnfWt c₂ + (SExpr.move n₁ p₁ q₁ c₁).wt + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  have hp12 : p₁.wt + p₂.wt + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  have hq12 : q₁.wt + q₂.wt + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  have hc12 : scnfWt c₁ + scnfWt c₂ + 1 ≤
      (SExpr.move n₁ p₁ q₁ c₁).wt + (SExpr.move n₂ p₂ q₂ c₂).wt := by simp only [SExpr.wt]; omega
  simp only [scmpExprFuel_eq hp1v, scmpExprFuel_eq hq1v, scmpCnfExprFuel_eq hc1v,
      scmpExprFuel_eq hp2u, scmpExprFuel_eq hq2u, scmpCnfExprFuel_eq hc2u,
      scmpExprFuel_eq hp12, scmpExprFuel_eq hq12, scmpCnfFuel_eq hc12]

@[simp] theorem scmpExpr_seed_seed : scmpExpr .seed .seed = .eq := rfl
@[simp] theorem scmpExpr_seed_move (n p q c) : scmpExpr .seed (.move n p q c) = .lt := rfl
@[simp] theorem scmpExpr_move_seed (n p q c) : scmpExpr (.move n p q c) .seed = .gt := rfl

@[simp] theorem scmpCnfExpr_nil (v : SExpr) : scmpCnfExpr [] v = .lt := rfl
@[simp] theorem scmpCnfExpr_none (e : ONote) (rest : SCnf) (v : SExpr) :
    scmpCnfExpr ((none, e) :: rest) v = .lt := rfl

theorem scmpCnfExpr_some (a : SExpr) (e : ONote) (rest : SCnf) (v : SExpr) :
    scmpCnfExpr ((some a, e) :: rest) v =
      match scmpExpr a v with
      | .lt => .lt
      | .gt => .gt
      | .eq =>
        if scmpNote .zero e == .lt then .gt
        else
          match rest with
          | [] => .eq
          | _ :: _ => .gt := by
  change (match scmpExprFuel (scnfWt ((some a, e) :: rest) + v.wt) a v with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      if scmpNote .zero e == .lt then .gt
      else match rest with | [] => .eq | _ :: _ => .gt) = _
  rw [scmpExprFuel_eq (by simp only [scnfWt]; omega)]

@[simp] theorem scmpCnf_nil_nil : scmpCnf [] [] = .eq := rfl
@[simp] theorem scmpCnf_nil_cons (hd : Option SExpr × ONote) (t : SCnf) :
    scmpCnf [] (hd :: t) = .lt := rfl
@[simp] theorem scmpCnf_cons_nil (hd : Option SExpr × ONote) (t : SCnf) :
    scmpCnf (hd :: t) [] = .gt := rfl

theorem scmpCnf_cons_cons (o₁ : Option SExpr) (e₁ : ONote) (t₁ : SCnf)
    (o₂ : Option SExpr) (e₂ : ONote) (t₂ : SCnf) :
    scmpCnf ((o₁, e₁) :: t₁) ((o₂, e₂) :: t₂) =
      match scmpOptExp o₁ e₁ o₂ e₂ with
      | .eq => scmpCnf t₁ t₂
      | r => r := by
  conv_lhs => unfold scmpCnf; rw [scmpCnfFuel.eq_5]
  have ht : scnfWt t₁ + scnfWt t₂ + 1 ≤
      scnfWt ((o₁, e₁) :: t₁) + scnfWt ((o₂, e₂) :: t₂) := by
    cases o₁ <;> cases o₂ <;> simp [scnfWt] <;> omega
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      simp only [scmpHead, scmpOptExp]
      rw [scmpCnfFuel_eq ht]
    | some _ => rfl
  | some a₁ =>
    cases o₂ with
    | none => rfl
    | some a₂ =>
      simp only [scmpHead, scmpOptExp]
      rw [scmpExprFuel_eq (by simp [scnfWt]; omega), scmpCnfFuel_eq ht]

/-- `scmpCnfExpr c v` is identically equal to comparing `c` with `[(some v, 0)]`! -/
theorem scmpCnfExpr_eq_scmpCnf (c : SCnf) (v : SExpr) :
    scmpCnfExpr c v = scmpCnf c [(some v, .zero)] := by
  cases c with
  | nil => rfl
  | cons hd rest =>
    obtain ⟨o, e⟩ := hd
    cases o with
    | none =>
      rw [scmpCnfExpr_none, scmpCnf_cons_cons]
      rfl
    | some a =>
      rw [scmpCnfExpr_some, scmpCnf_cons_cons]
      simp only [scmpOptExp, scmpHead]
      cases scmpExpr a v with
      | lt => rfl
      | gt => rfl
      | eq =>
        cases e with
        | zero =>
          change (if (Ordering.eq == Ordering.lt) = true then Ordering.gt
            else match rest with | [] => Ordering.eq | _ :: _ => Ordering.gt) =
            match Ordering.eq with | .eq => scmpCnf rest [] | r => r
          cases rest <;> rfl
        | oadd e' n' r' =>
          change (if (Ordering.lt == Ordering.lt) = true then Ordering.gt
            else match rest with | [] => Ordering.eq | _ :: _ => Ordering.gt) =
            match Ordering.gt with | .eq => scmpCnf rest [] | r => r
          rfl

theorem scmp_refl_aux (M : ℕ) :
    (∀ u : SExpr, u.wt < M → scmpExpr u u = .eq) ∧
    (∀ c : SCnf, scnfWt c < M → scmpCnf c c = .eq) := by
  induction M with
  | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ M ih =>
    obtain ⟨ihE, ihC⟩ := ih
    constructor
    · intro u hu
      cases u with
      | seed => rfl
      | move n p q c =>
        simp only [SExpr.wt] at hu
        rw [scmpExpr_move, if_neg (Nat.lt_irrefl n), if_neg (Nat.lt_irrefl n),
            ihE p (by omega), ihE q (by omega), ihC c (by omega)]
    · intro c hc
      cases c with
      | nil => rfl
      | cons hd t =>
        obtain ⟨o, e⟩ := hd
        rw [scmpCnf_cons_cons]
        cases o with
        | none =>
          simp only [scnfWt] at hc
          simp [scmpOptExp, scmpHead, scmpNote_refl, ihC t (by omega)]
        | some a =>
          simp only [scnfWt] at hc
          simp [scmpOptExp, scmpHead, ihE a (by omega), scmpNote_refl, ihC t (by omega)]

theorem scmpExpr_refl (u : SExpr) : scmpExpr u u = .eq :=
  (scmp_refl_aux (u.wt + 1)).1 u (Nat.lt_succ_self _)

theorem scmpCnf_refl (c : SCnf) : scmpCnf c c = .eq :=
  (scmp_refl_aux (scnfWt c + 1)).2 c (Nat.lt_succ_self _)

theorem scmp_swap_aux (M : ℕ) :
    (∀ u v : SExpr, u.wt + v.wt < M → scmpExpr u v = (scmpExpr v u).swap) ∧
    (∀ c₁ c₂ : SCnf, scnfWt c₁ + scnfWt c₂ < M → scmpCnf c₁ c₂ = (scmpCnf c₂ c₁).swap) := by
  induction M with
  | zero =>
    exact ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ M ih =>
    obtain ⟨ihE, ihC⟩ := ih
    constructor
    · intro u v huv
      cases u with
      | seed => cases v <;> rfl
      | move n₁ p₁ q₁ c₁ =>
        cases v with
        | seed => rfl
        | move n₂ p₂ q₂ c₂ =>
          simp only [SExpr.wt] at huv
          rw [scmpExpr_move, scmpExpr_move]
          by_cases h12 : n₁ < n₂
          · have h21 : ¬ n₂ < n₁ := Nat.not_lt.mpr (Nat.le_of_lt h12)
            simp only [h12, h21, ↓reduceIte, Ordering.swap_swap]
          · by_cases h21 : n₂ < n₁
            · simp only [h12, h21, ↓reduceIte]
            · simp only [h12, h21, ↓reduceIte]
              rw [ihE p₁ p₂ (by omega)]
              cases scmpExpr p₂ p₁ with
              | lt => rfl
              | gt => dsimp only [Ordering.swap]; exact (Ordering.swap_swap _).symm
              | eq =>
                dsimp only [Ordering.swap]
                rw [ihE q₁ q₂ (by omega)]
                cases scmpExpr q₂ q₁ with
                | lt => rfl
                | gt => dsimp only [Ordering.swap]; exact (Ordering.swap_swap _).symm
                | eq =>
                  dsimp only [Ordering.swap]
                  exact ihC c₁ c₂ (by omega)
    · intro c₁ c₂ hc
      cases c₁ with
      | nil => cases c₂ <;> rfl
      | cons hd₁ t₁ =>
        cases c₂ with
        | nil => rfl
        | cons hd₂ t₂ =>
          obtain ⟨o₁, e₁⟩ := hd₁
          obtain ⟨o₂, e₂⟩ := hd₂
          rw [scmpCnf_cons_cons, scmpCnf_cons_cons]
          simp only [scmpOptExp, scmpHead]
          cases o₁ with
          | none =>
            cases o₂ with
            | none =>
              simp only [scnfWt] at hc
              rw [scmpNote_swap e₁ e₂]
              cases scmpNote e₂ e₁ with
              | lt => rfl
              | gt => rfl
              | eq => exact ihC t₁ t₂ (by omega)
            | some _ => rfl
          | some a₁ =>
            cases o₂ with
            | none => rfl
            | some a₂ =>
              simp only [scnfWt] at hc
              dsimp only [scmpOptExp, scmpHead]
              rw [ihE a₁ a₂ (by omega)]
              cases scmpExpr a₂ a₁ with
              | lt => rfl
              | gt => rfl
              | eq =>
                simp only [Ordering.swap]
                rw [scmpNote_swap e₁ e₂]
                cases scmpNote e₂ e₁ with
                | lt => rfl
                | gt => rfl
                | eq => exact ihC t₁ t₂ (by omega)

theorem scmpExpr_swap (u v : SExpr) : scmpExpr u v = (scmpExpr v u).swap :=
  (scmp_swap_aux (u.wt + v.wt + 1)).1 u v (Nat.lt_succ_self _)

theorem scmpCnf_swap (c₁ c₂ : SCnf) : scmpCnf c₁ c₂ = (scmpCnf c₂ c₁).swap :=
  (scmp_swap_aux (scnfWt c₁ + scnfWt c₂ + 1)).2 c₁ c₂ (Nat.lt_succ_self _)

theorem scmpExpr_gt_iff {u v : SExpr} : scmpExpr u v = .gt ↔ scmpExpr v u = .lt := by
  rw [scmpExpr_swap u v]; cases scmpExpr v u <;> decide

theorem scmpExpr_eq_symm {u v : SExpr} (h : scmpExpr u v = .eq) : scmpExpr v u = .eq := by
  rw [scmpExpr_swap v u, h]; rfl

theorem scmpCnf_gt_iff {c₁ c₂ : SCnf} : scmpCnf c₁ c₂ = .gt ↔ scmpCnf c₂ c₁ = .lt := by
  rw [scmpCnf_swap c₁ c₂]; cases scmpCnf c₂ c₁ <;> decide

theorem scmpCnf_eq_symm {c₁ c₂ : SCnf} (h : scmpCnf c₁ c₂ = .eq) : scmpCnf c₂ c₁ = .eq := by
  rw [scmpCnf_swap c₂ c₁, h]; rfl

/-! ## Part 4: Purely syntactic transitivity, subterm bounds, and monotonicity -/

/-- Helper predicate encoding transitivity of an `Ordering` comparison:
`r₁ ≤ ·` and `r₂ ≤ ·` implies `r₃ ≤ ·`, strictly whenever either `r₁ = .lt` or `r₂ = .lt`. -/
def OrdTrans (r₁ r₂ r₃ : Ordering) : Prop :=
  (r₁ ≠ .gt → r₂ ≠ .gt → r₃ ≠ .gt) ∧
  (r₁ = .lt → r₂ ≠ .gt → r₃ = .lt) ∧
  (r₁ ≠ .gt → r₂ = .lt → r₃ = .lt)

theorem ordTrans_of_lt {r₁ r₂ : Ordering} : OrdTrans r₁ r₂ .lt :=
  ⟨fun _ _ => by decide, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ordTrans_of_eq {r₁ r₂ : Ordering}
    (h1 : r₁ = .lt → r₂ ≠ .gt → False) (h2 : r₁ ≠ .gt → r₂ = .lt → False) :
    OrdTrans r₁ r₂ .eq :=
  ⟨fun _ _ => by decide, fun a b => (h1 a b).elim, fun a b => (h2 a b).elim⟩

private theorem scmpCnf_trans_aux {M : ℕ}
    (ihT : ∀ u v w : SExpr, u.wt + v.wt + w.wt < M →
      OrdTrans (scmpExpr u v) (scmpExpr v w) (scmpExpr u w))
    (c₁ c₂ c₃ : SCnf) (hwt : scnfWt c₁ + scnfWt c₂ + scnfWt c₃ < M) :
    OrdTrans (scmpCnf c₁ c₂) (scmpCnf c₂ c₃) (scmpCnf c₁ c₃) := by
  induction c₁ generalizing c₂ c₃ with
  | nil =>
    cases c₂ with
    | nil =>
      cases c₃ with
      | nil => exact ⟨fun _ _ => by decide, fun h _ => (by cases h), fun _ h => (by cases h)⟩
      | cons _ _ => exact ordTrans_of_lt
    | cons _ _ =>
      cases c₃ with
      | nil => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      | cons _ _ => exact ordTrans_of_lt
  | cons hd₁ t₁ ih =>
    cases c₂ with
    | nil => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
    | cons hd₂ t₂ =>
      cases c₃ with
      | nil => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      | cons hd₃ t₃ =>
        obtain ⟨o₁, e₁⟩ := hd₁
        obtain ⟨o₂, e₂⟩ := hd₂
        obtain ⟨o₃, e₃⟩ := hd₃
        rw [scmpCnf_cons_cons, scmpCnf_cons_cons, scmpCnf_cons_cons]
        have hwt_t : scnfWt t₁ + scnfWt t₂ + scnfWt t₃ < M := by
          cases o₁ <;> cases o₂ <;> cases o₃ <;> simp [scnfWt] at hwt ⊢ <;> omega
        have ih_t := ih t₂ t₃ hwt_t
        have hhead : OrdTrans (scmpOptExp o₁ e₁ o₂ e₂) (scmpOptExp o₂ e₂ o₃ e₃)
            (scmpOptExp o₁ e₁ o₃ e₃) := by
          cases o₁ with
          | none =>
            cases o₂ with
            | none =>
              cases o₃ with
              | none =>
                exact ⟨scmpNote_trans_le, scmpNote_lt_of_lt_le, scmpNote_lt_of_le_lt⟩
              | some _ => exact ordTrans_of_lt
            | some _ =>
              cases o₃ with
              | none => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
              | some _ => exact ordTrans_of_lt
          | some a₁ =>
            cases o₂ with
            | none => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
            | some a₂ =>
              cases o₃ with
              | none => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
              | some a₃ =>
                simp only [scnfWt] at hwt
                have hTa := ihT a₁ a₂ a₃ (by omega)
                simp only [scmpOptExp, scmpHead]
                cases h12 : scmpExpr a₁ a₂ <;> cases h23 : scmpExpr a₂ a₃
                · rw [hTa.2.1 h12 (by rw [h23]; decide)]; exact ordTrans_of_lt
                · rw [hTa.2.1 h12 (by rw [h23]; decide)]; exact ordTrans_of_lt
                · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                · rw [hTa.2.2 (by rw [h12]; decide) h23]; exact ordTrans_of_lt
                · have h13 : scmpExpr a₁ a₃ = .eq := by
                    have x1 := hTa.1 (by rw [h12]; decide) (by rw [h23]; decide)
                    have x2 := (ihT a₃ a₂ a₁ (by omega)).1
                      (by rw [scmpExpr_eq_symm h23]; decide)
                      (by rw [scmpExpr_eq_symm h12]; decide)
                    rw [scmpExpr_swap a₃ a₁] at x2
                    cases hx : scmpExpr a₁ a₃ <;> simp_all
                  rw [h13]
                  exact ⟨scmpNote_trans_le, scmpNote_lt_of_lt_le, scmpNote_lt_of_le_lt⟩
                · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
        cases h1 : scmpOptExp o₁ e₁ o₂ e₂ <;> cases h2 : scmpOptExp o₂ e₂ o₃ e₃
        · rw [hhead.2.1 h1 (by rw [h2]; decide)]; exact ordTrans_of_lt
        · rw [hhead.2.1 h1 (by rw [h2]; decide)]; exact ordTrans_of_lt
        · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
        · rw [hhead.2.2 (by rw [h1]; decide) h2]; exact ordTrans_of_lt
        · have h3 : scmpOptExp o₁ e₁ o₃ e₃ = .eq := by
            have x1 := hhead.1 (by rw [h1]; decide) (by rw [h2]; decide)
            have hhead_rev : OrdTrans (scmpOptExp o₃ e₃ o₂ e₂) (scmpOptExp o₂ e₂ o₁ e₁)
                (scmpOptExp o₃ e₃ o₁ e₁) := by
              -- Direct symmetry of `scmpOptExp`
              have sw : ∀ o a o' b, scmpOptExp o a o' b = (scmpOptExp o' b o a).swap := by
                intro o a o' b
                cases o <;> cases o' <;> simp only [scmpOptExp, scmpHead]
                · exact scmpNote_swap a b
                · rfl
                · rfl
                · rename_i u v
                  rw [scmpExpr_swap u v]
                  cases scmpExpr v u with
                  | lt => rfl
                  | gt => rfl
                  | eq => exact scmpNote_swap a b
              have h1s : scmpOptExp o₂ e₂ o₁ e₁ = .eq := by rw [sw, h1]; rfl
              have h2s : scmpOptExp o₃ e₃ o₂ e₂ = .eq := by rw [sw, h2]; rfl
              -- Just deduce `o₁ e₁ = o₃ e₃` directly from `h1, h2`
              cases o₁ <;> cases o₂ <;> cases o₃ <;> simp [scmpOptExp, scmpHead] at h1 h2 ⊢
              · exact ⟨scmpNote_trans_le, scmpNote_lt_of_lt_le, scmpNote_lt_of_le_lt⟩
              · rename_i a₁ a₂ a₃
                cases ha12 : scmpExpr a₁ a₂ <;> rw [ha12] at h1 <;> try cases h1
                cases ha23 : scmpExpr a₂ a₃ <;> rw [ha23] at h2 <;> try cases h2
                have ha32 := scmpExpr_eq_symm ha23
                have ha21 := scmpExpr_eq_symm ha12
                have ha31 : scmpExpr a₃ a₁ = .eq := by
                  simp only [scnfWt] at hwt
                  have y1 := (ihT a₃ a₂ a₁ (by omega)).1 (by rw [ha32]; decide) (by rw [ha21]; decide)
                  have y2 := (ihT a₁ a₂ a₃ (by omega)).1 (by rw [ha12]; decide) (by rw [ha23]; decide)
                  rw [scmpExpr_swap a₁ a₃] at y2
                  cases hy : scmpExpr a₃ a₁ with
                  | eq => rfl
                  | gt => exact (y1 hy).elim
                  | lt => rw [hy] at y2; exact (y2 rfl).elim
                rw [ha32, ha21, ha31]
                exact ⟨scmpNote_trans_le, scmpNote_lt_of_lt_le, scmpNote_lt_of_le_lt⟩
            have sw : ∀ o a o' b, scmpOptExp o a o' b = (scmpOptExp o' b o a).swap := by
              intro o a o' b
              cases o <;> cases o' <;> simp only [scmpOptExp, scmpHead]
              · exact scmpNote_swap a b
              · rfl
              · rfl
              · rename_i u v
                rw [scmpExpr_swap u v]
                cases scmpExpr v u with
                | lt => rfl
                | gt => rfl
                | eq => exact scmpNote_swap a b
            have x2 := hhead_rev.1 (by rw [sw, h2]; decide) (by rw [sw, h1]; decide)
            rw [sw o₃ e₃ o₁ e₁] at x2
            cases hx : scmpOptExp o₁ e₁ o₃ e₃ with
            | eq => rfl
            | gt => exact (x1 hx).elim
            | lt => rw [hx] at x2; exact (x2 rfl).elim
          rw [h3]
          exact ih_t
        · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
        · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
        · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
        · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩

/-- Right-subterm absorption predicate for `x` into `u = .move n p q c`. -/
def RightAbsorb (x : SExpr) (n : ℕ) (p q : SExpr) (c : SCnf) : Prop :=
  (scmpExpr x p ≠ .gt → scmpExpr x (.move n p q c) = .lt) ∧
  (scmpExpr x q ≠ .gt → scmpExpr x (.move n p q c) ≠ .gt) ∧
  (scmpExpr x q = .lt → scmpExpr x (.move n p q c) = .lt) ∧
  (scmpExpr x q = .eq → c ≠ [] → scmpExpr x (.move n p q c) = .lt) ∧
  (scmpCnfExpr c x ≠ .lt → scmpExpr x (.move n p q c) ≠ .gt) ∧
  (scmpCnfExpr c x = .gt → scmpExpr x (.move n p q c) = .lt)

/-- Direct subterm bounds for `u = .move n p q c`. -/
def SubBounds (n : ℕ) (p q : SExpr) (c : SCnf) : Prop :=
  scmpExpr p (.move n p q c) = .lt ∧
  scmpExpr q (.move n p q c) ≠ .gt ∧
  (c ≠ [] → scmpExpr q (.move n p q c) = .lt) ∧
  scmpCnfExpr c (.move n p q c) ≠ .gt

/-- Helper: `OrdTrans` for `(c₁, c₂, v)` from `OrdTrans` on `SExpr` head terms. -/
private theorem cnf_cnfExpr_trans {c₁ c₂ : SCnf} {v : SExpr}
    (hT : ∀ a₁ a₂ : SExpr, a₁.wt < scnfWt c₁ → a₂.wt < scnfWt c₂ →
      OrdTrans (scmpExpr a₁ a₂) (scmpExpr a₂ v) (scmpExpr a₁ v))
    (hTrev : ∀ a₁ a₂ : SExpr, a₁.wt < scnfWt c₁ → a₂.wt < scnfWt c₂ →
      OrdTrans (scmpExpr v a₂) (scmpExpr a₂ a₁) (scmpExpr v a₁)) :
    OrdTrans (scmpCnf c₁ c₂) (scmpCnfExpr c₂ v) (scmpCnfExpr c₁ v) := by
  cases c₁ with
  | nil => exact ordTrans_of_lt
  | cons hd₁ t₁ =>
    cases c₂ with
    | nil => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
    | cons hd₂ t₂ =>
      obtain ⟨o₁, e₁⟩ := hd₁
      obtain ⟨o₂, e₂⟩ := hd₂
      cases o₁ with
      | none => exact ordTrans_of_lt
      | some a₁ =>
        cases o₂ with
        | none =>
          rw [scmpCnf_cons_cons]
          exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
        | some a₂ =>
          have h1 := hT a₁ a₂ (by simp [scnfWt]; omega) (by simp [scnfWt]; omega)
          have h1r := hTrev a₁ a₂ (by simp [scnfWt]; omega) (by simp [scnfWt]; omega)
          rw [scmpCnf_cons_cons, scmpCnfExpr_some, scmpCnfExpr_some]
          simp only [scmpOptExp, scmpHead]
          cases h12 : scmpExpr a₁ a₂ <;> cases h2v : scmpExpr a₂ v
          · rw [h1.2.1 h12 (by rw [h2v]; decide)]; exact ordTrans_of_lt
          · rw [h1.2.1 h12 (by rw [h2v]; decide)]; exact ordTrans_of_lt
          · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
          · rw [h1.2.2 (by rw [h12]; decide) h2v]; exact ordTrans_of_lt
          · have h1v : scmpExpr a₁ v = .eq := by
              have x1 := h1.1 (by rw [h12]; decide) (by rw [h2v]; decide)
              have x2 := h1r.1 (by rw [scmpExpr_eq_symm h2v]; decide)
                (by rw [scmpExpr_eq_symm h12]; decide)
              rw [scmpExpr_swap v a₁] at x2
              cases hx : scmpExpr a₁ v <;> simp_all
            rw [h1v]
            cases e₂ with
            | zero =>
              have h0 : scmpNote .zero .zero = .eq := rfl
              simp only [h0, reduceCtorEq, beq_false, ↓reduceIte]
              cases e₁ with
              | zero =>
                simp only [h0, beq_false, ↓reduceIte]
                cases t₁ <;> cases t₂ <;> simp
                · exact ⟨fun _ _ => by decide, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
              | oadd e' n' r' =>
                have hgt : scmpNote (.oadd e' n' r') .zero = .gt := rfl
                rw [hgt]
                exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
            | oadd e' n' r' =>
              have hlt : scmpNote .zero (.oadd e' n' r') = .lt := rfl
              simp only [hlt, beq_self_eq_true, ↓reduceIte]
              exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
          · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩

/-- Helper: `OrdTrans` for `(c, v, w)` from `OrdTrans` on the head of `c`. -/
private theorem cnfExpr_right_trans {c : SCnf} {v w : SExpr}
    (hT : ∀ a : SExpr, a.wt < scnfWt c →
      OrdTrans (scmpExpr a v) (scmpExpr v w) (scmpExpr a w))
    (hTrev : ∀ a : SExpr, a.wt < scnfWt c →
      OrdTrans (scmpExpr w v) (scmpExpr v a) (scmpExpr w a)) :
    OrdTrans (scmpCnfExpr c v) (scmpExpr v w) (scmpCnfExpr c w) := by
  cases c with
  | nil => exact ordTrans_of_lt
  | cons hd rest =>
    obtain ⟨o, e⟩ := hd
    cases o with
    | none => exact ordTrans_of_lt
    | some a =>
      have h1 := hT a (by simp [scnfWt]; omega)
      have h1r := hTrev a (by simp [scnfWt]; omega)
      rw [scmpCnfExpr_some, scmpCnfExpr_some]
      cases hav : scmpExpr a v <;> cases hvw : scmpExpr v w
      · rw [h1.2.1 hav (by rw [hvw]; decide)]; exact ordTrans_of_lt
      · rw [h1.2.1 hav (by rw [hvw]; decide)]; exact ordTrans_of_lt
      · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      · rw [h1.2.2 (by rw [hav]; decide) hvw]; exact ordTrans_of_lt
      · have haw : scmpExpr a w = .eq := by
          have x1 := h1.1 (by rw [hav]; decide) (by rw [hvw]; decide)
          have x2 := h1r.1 (by rw [scmpExpr_eq_symm hvw]; decide)
            (by rw [scmpExpr_eq_symm hav]; decide)
          rw [scmpExpr_swap w a] at x2
          cases hx : scmpExpr a w <;> simp_all
        rw [haw]
        by_cases hpos : scmpNote .zero e = .lt
        · simp only [hpos, beq_self_eq_true, ↓reduceIte]
          exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
        · have hbf : (scmpNote .zero e == .lt) = false := by
            cases he : scmpNote .zero e <;> simp_all
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          cases rest
          · exact ⟨fun _ _ => by decide, fun h _ => (by cases h), fun _ h => (by cases h)⟩
          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
      · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
      · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
      · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩

/-- Helper: `u ≤ c ∧ c ≤ v → u ≤ v` (with strictness) from `OrdTrans` on `(u, a, v)`. -/
private theorem expr_cnf_expr_trans {u : SExpr} {c : SCnf} {v : SExpr}
    (hT : ∀ a : SExpr, a.wt < scnfWt c →
      OrdTrans (scmpExpr u a) (scmpExpr a v) (scmpExpr u v))
    (hTrev : ∀ a : SExpr, a.wt < scnfWt c →
      OrdTrans (scmpExpr v a) (scmpExpr a u) (scmpExpr v u)) :
    (scmpCnfExpr c u ≠ .lt → scmpCnfExpr c v ≠ .gt → scmpExpr u v ≠ .gt) ∧
    (scmpCnfExpr c u = .gt → scmpCnfExpr c v ≠ .gt → scmpExpr u v = .lt) ∧
    (scmpCnfExpr c u ≠ .lt → scmpCnfExpr c v = .lt → scmpExpr u v = .lt) := by
  cases c with
  | nil => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
  | cons hd rest =>
    obtain ⟨o, e⟩ := hd
    cases o with
    | none => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
    | some a =>
      have h1 := hT a (by simp [scnfWt]; omega)
      have h1r := hTrev a (by simp [scnfWt]; omega)
      rw [scmpCnfExpr_some, scmpCnfExpr_some]
      cases hau : scmpExpr a u <;> cases hav : scmpExpr a v
      · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
      · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
      · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
      · have hua := scmpExpr_eq_symm hau
        exact ⟨fun _ _ => by rw [h1.2.2 (by rw [hua]; decide) hav]; decide,
               fun _ _ => h1.2.2 (by rw [hua]; decide) hav,
               fun _ _ => h1.2.2 (by rw [hua]; decide) hav⟩
      · have hua := scmpExpr_eq_symm hau
        have huv : scmpExpr u v = .eq := by
          have x1 := h1.1 (by rw [hua]; decide) (by rw [hav]; decide)
          have x2 := h1r.1 (by rw [scmpExpr_eq_symm hav]; decide) (by rw [hau]; decide)
          rw [scmpExpr_swap v u] at x2
          cases hx : scmpExpr u v <;> simp_all
        rw [huv]
        by_cases hpos : scmpNote .zero e = .lt
        · simp only [hpos, beq_self_eq_true, ↓reduceIte]
          exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
        · have hbf : (scmpNote .zero e == .lt) = false := by
            cases he : scmpNote .zero e <;> simp_all
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          cases rest
          · exact ⟨fun _ _ => by decide, fun h _ => (by cases h), fun _ h => (by cases h)⟩
          · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      · have hua : scmpExpr u a = .lt := scmpExpr_gt_iff.mp hau
        rw [h1.2.1 hua (by rw [hav]; decide)]
        exact ⟨fun _ _ => by decide, fun _ _ => rfl, fun _ _ => rfl⟩
      · have hua : scmpExpr u a = .lt := scmpExpr_gt_iff.mp hau
        rw [h1.2.1 hua (by rw [hav]; decide)]
        exact ⟨fun _ _ => by decide, fun _ _ => rfl, fun _ _ => rfl⟩
      · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩

/-- Helper: `u ≤ c₁ ∧ c₁ ≤ c₂ → u ≤ c₂` (with strictness) from `OrdTrans` on `(u, a₁, a₂)`. -/
private theorem expr_cnf_cnf_trans {u : SExpr} {c₁ c₂ : SCnf}
    (hT : ∀ a₁ a₂ : SExpr, a₁.wt < scnfWt c₁ → a₂.wt < scnfWt c₂ →
      OrdTrans (scmpExpr u a₁) (scmpExpr a₁ a₂) (scmpExpr u a₂))
    (hTrev : ∀ a₁ a₂ : SExpr, a₁.wt < scnfWt c₁ → a₂.wt < scnfWt c₂ →
      OrdTrans (scmpExpr a₂ a₁) (scmpExpr a₁ u) (scmpExpr a₂ u)) :
    (scmpCnfExpr c₁ u ≠ .lt → scmpCnf c₁ c₂ ≠ .gt → scmpCnfExpr c₂ u ≠ .lt) ∧
    (scmpCnfExpr c₁ u = .gt → scmpCnf c₁ c₂ ≠ .gt → scmpCnfExpr c₂ u = .gt) ∧
    (scmpCnfExpr c₁ u ≠ .lt → scmpCnf c₁ c₂ = .lt → scmpCnfExpr c₂ u = .gt) := by
  cases c₁ with
  | nil => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
  | cons hd₁ t₁ =>
    obtain ⟨o₁, e₁⟩ := hd₁
    cases o₁ with
    | none => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
    | some a₁ =>
      cases c₂ with
      | nil => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      | cons hd₂ t₂ =>
        obtain ⟨o₂, e₂⟩ := hd₂
        cases o₂ with
        | none =>
          rw [scmpCnf_cons_cons]
          exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
        | some a₂ =>
          have h1 := hT a₁ a₂ (by simp [scnfWt]; omega) (by simp [scnfWt]; omega)
          have h1r := hTrev a₁ a₂ (by simp [scnfWt]; omega) (by simp [scnfWt]; omega)
          rw [scmpCnfExpr_some, scmpCnfExpr_some, scmpCnf_cons_cons]
          simp only [scmpOptExp, scmpHead]
          cases ha1u : scmpExpr a₁ u <;> cases h12 : scmpExpr a₁ a₂
          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
          · have hua1 := scmpExpr_eq_symm ha1u
            have ha2u : scmpExpr a₂ u = .gt := scmpExpr_gt_iff.mpr (h1.2.2 (by rw [hua1]; decide) h12)
            rw [ha2u]; exact ⟨fun _ _ => by decide, fun _ _ => rfl, fun _ _ => rfl⟩
          · have hua1 := scmpExpr_eq_symm ha1u
            have ha2u : scmpExpr a₂ u = .eq := by
              have x1 := h1.1 (by rw [hua1]; decide) (by rw [h12]; decide)
              have x2 := h1r.1 (by rw [scmpExpr_eq_symm h12]; decide) (by rw [ha1u]; decide)
              rw [scmpExpr_swap u a₂] at x1
              cases hx : scmpExpr a₂ u <;> simp_all
            rw [ha2u]
            cases e₂ with
            | oadd e' n' r' =>
              have hlt : scmpNote .zero (.oadd e' n' r') = .lt := rfl
              simp only [hlt, beq_self_eq_true, ↓reduceIte]
              exact ⟨fun _ _ => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
            | zero =>
              have h0 : scmpNote .zero .zero = .eq := rfl
              simp only [h0, beq_false, ↓reduceIte]
              cases e₁ with
              | oadd e' n' r' =>
                have hgt : scmpNote (.oadd e' n' r') .zero = .gt := rfl
                rw [hgt]
                exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
              | zero =>
                rw [h0]
                cases t₁ <;> cases t₂ <;> simp
                · exact ⟨fun _ _ => by decide, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                · exact ⟨fun _ _ => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
                · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                · exact ⟨fun _ _ => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
          · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
          · have hua1 : scmpExpr u a₁ = .lt := scmpExpr_gt_iff.mp ha1u
            have ha2u : scmpExpr a₂ u = .gt := scmpExpr_gt_iff.mpr (h1.2.1 hua1 (by rw [h12]; decide))
            rw [ha2u]; exact ⟨fun _ _ => by decide, fun _ _ => rfl, fun _ _ => rfl⟩
          · have hua1 : scmpExpr u a₁ = .lt := scmpExpr_gt_iff.mp ha1u
            have ha2u : scmpExpr a₂ u = .gt := scmpExpr_gt_iff.mpr (h1.2.1 hua1 (by rw [h12]; decide))
            rw [ha2u]; exact ⟨fun _ _ => by decide, fun _ _ => rfl, fun _ _ => rfl⟩
          · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩

/-- One-step proof of `RightAbsorb x n p q c` given:
- `subX`: `SubBounds` if `x` is a `.move`,
- `ihAbs`: `RightAbsorb` for all proper subterms `x'` of `x` into `(n, p, q, c)`,
- `ihT`: `OrdTrans` for any triple `(a, x, b)` with `a.wt < x.wt` and `b.wt < (move n p q c).wt`
  (plus its reverse `(b, x, a)`). -/
private theorem rightAbsorb_step {x : SExpr} {n : ℕ} {p q : SExpr} {c : SCnf}
    (subX : ∀ n' p' q' c', x = .move n' p' q' c' → SubBounds n' p' q' c')
    (ihAbs : ∀ x' : SExpr, x'.wt < x.wt → RightAbsorb x' n p q c)
    (ihT : ∀ a b : SExpr, a.wt < x.wt → b.wt < (SExpr.move n p q c).wt →
      OrdTrans (scmpExpr a x) (scmpExpr x b) (scmpExpr a b) ∧
      OrdTrans (scmpExpr b x) (scmpExpr x a) (scmpExpr b a)) :
    RightAbsorb x n p q c := by
  let u := SExpr.move n p q c
  have hp_wt : p.wt < u.wt := by simp [u, SExpr.wt]; omega
  have hq_wt : q.wt < u.wt := by simp [u, SExpr.wt]; omega
  have hc_wt : ∀ a : SExpr, a.wt < scnfWt c → a.wt < u.wt := by
    intro a ha; simp [u, SExpr.wt]; omega
  -- Helper: given `x' < x` (proper subterm of `x`) and `x ≤ p` (resp. `q`, `c`), deduce `x' < u`!
  have liftLt : ∀ {x' : SExpr}, x'.wt < x.wt → scmpExpr x' x = .lt →
      (scmpExpr x p ≠ .gt → scmpExpr x' u = .lt) ∧
      (scmpExpr x q ≠ .gt → scmpExpr x' u = .lt) ∧
      (scmpCnfExpr c x ≠ .lt → scmpExpr x' u = .lt) := by
    intro x' hx' hlt
    have habs := ihAbs x' hx'
    refine ⟨?_, ?_, ?_⟩
    · intro hxp
      have h1 := (ihT x' p hx' hp_wt).1.2.1 hlt hxp
      exact habs.1 (by rw [h1]; decide)
    · intro hxq
      have h1 := (ihT x' q hx' hq_wt).1.2.1 hlt hxq
      exact habs.2.2.1 h1
    · intro hcx
      cases c with
      | nil => exact (hcx rfl).elim
      | cons hd rest =>
        obtain ⟨o, e⟩ := hd
        cases o with
        | none => exact (hcx rfl).elim
        | some a =>
          have ha_wt : a.wt < u.wt := hc_wt a (by simp [scnfWt]; omega)
          rw [scmpCnfExpr_some] at hcx
          have hxa : scmpExpr x a ≠ .gt := by
            rw [scmpExpr_swap x a]
            cases hax : scmpExpr a x <;> rw [hax] at hcx
            · exact (hcx rfl).elim
            · decide
            · decide
          have h1 := (ihT x' a hx' ha_wt).1.2.1 hlt hxa
          have hca : scmpCnfExpr ((some a, e) :: rest) x' = .gt := by
            rw [scmpCnfExpr_some, scmpExpr_gt_iff.mpr h1]
          exact habs.2.2.2.2.2 hca
  have liftLe : ∀ {x' : SExpr}, x'.wt < x.wt → scmpExpr x' x ≠ .gt →
      (scmpExpr x p ≠ .gt → scmpExpr x' u = .lt) ∧
      (scmpExpr x q = .lt → scmpExpr x' u = .lt) ∧
      (scmpExpr x q = .eq → c ≠ [] → scmpExpr x' u = .lt) ∧
      (scmpExpr x q ≠ .gt → scmpExpr x' u ≠ .gt) ∧
      (scmpCnfExpr c x = .gt → scmpExpr x' u = .lt) ∧
      (scmpCnfExpr c x ≠ .lt → scmpExpr x' u ≠ .gt) := by
    intro x' hx' hle
    have habs := ihAbs x' hx'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hxp
      exact habs.1 ((ihT x' p hx' hp_wt).1.1 hle hxp)
    · intro hxq
      exact habs.2.2.1 ((ihT x' q hx' hq_wt).1.2.2 hle hxq)
    · intro hxq hcne
      cases h1 : scmpExpr x' q with
      | lt => exact habs.2.2.1 h1
      | eq => exact habs.2.2.2.1 h1 hcne
      | gt => exact ((ihT x' q hx' hq_wt).1.1 hle (by rw [hxq]; decide) h1).elim
    · intro hxq
      exact habs.2.1 ((ihT x' q hx' hq_wt).1.1 hle hxq)
    · intro hcx
      cases c with
      | nil => cases hcx
      | cons hd rest =>
        obtain ⟨o, e⟩ := hd
        cases o with
        | none => cases hcx
        | some a =>
          have ha_wt : a.wt < u.wt := hc_wt a (by simp [scnfWt]; omega)
          rw [scmpCnfExpr_some] at hcx
          cases hax : scmpExpr a x <;> rw [hax] at hcx
          · cases hcx
          · have hxa := scmpExpr_eq_symm hax
            have h1 := (ihT x' a hx' ha_wt).1.1 hle (by rw [hxa]; decide)
            have hcx' : scmpCnfExpr ((some a, e) :: rest) x' = .gt := by
              rw [scmpCnfExpr_some]
              cases hax' : scmpExpr a x' with
              | gt => rfl
              | lt => exact (h1 (scmpExpr_gt_iff.mpr hax')).elim
              | eq => exact hcx
            exact habs.2.2.2.2.2 hcx'
          · have hxa : scmpExpr x a = .lt := scmpExpr_gt_iff.mp hax
            have h1 := (ihT x' a hx' ha_wt).1.2.2 hle hxa
            have hcx' : scmpCnfExpr ((some a, e) :: rest) x' = .gt := by
              rw [scmpCnfExpr_some, scmpExpr_gt_iff.mpr h1]
            exact habs.2.2.2.2.2 hcx'
    · intro hcx
      cases c with
      | nil => exact (hcx rfl).elim
      | cons hd rest =>
        obtain ⟨o, e⟩ := hd
        cases o with
        | none => exact (hcx rfl).elim
        | some a =>
          have ha_wt : a.wt < u.wt := hc_wt a (by simp [scnfWt]; omega)
          rw [scmpCnfExpr_some] at hcx
          have hxa : scmpExpr x a ≠ .gt := by
            rw [scmpExpr_swap x a]
            cases hax : scmpExpr a x <;> rw [hax] at hcx
            · exact (hcx rfl).elim
            · decide
            · decide
          have h1 := (ihT x' a hx' ha_wt).1.1 hle hxa
          have hcx' : scmpCnfExpr ((some a, e) :: rest) x' ≠ .lt := by
            rw [scmpCnfExpr_some]
            cases hax' : scmpExpr a x' with
            | gt => simp
            | lt => exact (h1 (scmpExpr_gt_iff.mpr hax')).elim
            | eq =>
              dsimp only
              split
              · decide
              · cases rest <;> simp
          exact habs.2.2.2.2.1 hcx'
  -- Now split on `x`
  cases x with
  | seed =>
    refine ⟨fun _ => rfl, fun _ => by simp, fun _ => rfl, fun _ _ => rfl,
            fun _ => by simp, fun _ => rfl⟩
  | move n' p' q' c' =>
    have sub := subX n' p' q' c' rfl
    have hp'_wt : p'.wt < (SExpr.move n' p' q' c').wt := by simp [SExpr.wt]; omega
    have hq'_wt : q'.wt < (SExpr.move n' p' q' c').wt := by simp [SExpr.wt]; omega
    have hc'_head_lt : ∀ (a' : SExpr) (e' : ONote) (r' : SCnf), c' = (some a', e') :: r' →
        scmpExpr a' (.move n' p' q' c') ≠ .gt ∧
        ((scmpNote .zero e' = .lt ∨ r' ≠ []) → scmpExpr a' (.move n' p' q' c') = .lt) := by
      intro a' e' r' hc'
      have hsc := sub.2.2.2
      rw [hc', scmpCnfExpr_some] at hsc
      constructor
      · cases ha : scmpExpr a' (.move n' p' q' c')
        · decide
        · decide
        · rw [hc'] at ha; rw [ha] at hsc; exact (hsc rfl).elim
      · intro hgt
        cases ha : scmpExpr a' (.move n' p' q' c')
        · rfl
        · rw [hc'] at ha; rw [ha] at hsc
          rcases hgt with hpos | hrne
          · have hbt : (scmpNote .zero e' == .lt) = true := by simp [hpos]
            simp [hbt] at hsc
          · split at hsc
            · exact (hsc rfl).elim
            · cases r' with
              | nil => exact (hrne rfl).elim
              | cons _ _ => exact (hsc rfl).elim
        · rw [hc'] at ha; rw [ha] at hsc; exact (hsc rfl).elim
    -- Helper: if `x ≤ p` (or `x < q`, or `x = q ∧ c ≠ []`, or `c > x`), then `scmpCnfExpr c' u = .lt`!
    have c'_lt_of_strict :
        (scmpExpr (.move n' p' q' c') p ≠ .gt → scmpCnfExpr c' u = .lt) ∧
        (scmpExpr (.move n' p' q' c') q = .lt → scmpCnfExpr c' u = .lt) ∧
        (scmpExpr (.move n' p' q' c') q = .eq → c ≠ [] → scmpCnfExpr c' u = .lt) ∧
        (scmpCnfExpr c (.move n' p' q' c') = .gt → scmpCnfExpr c' u = .lt) := by
      cases hc' : c' with
      | nil => exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      | cons hd rest =>
        obtain ⟨o, e⟩ := hd
        cases o with
        | none => exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
        | some a' =>
          have ha'_wt : a'.wt < (SExpr.move n' p' q' c').wt := by
            rw [hc']; simp only [SExpr.wt, scnfWt]; omega
          have ha'_le := (hc'_head_lt a' e rest hc').1
          have hL := liftLe (x' := a') ha'_wt ha'_le
          refine ⟨fun h => by rw [scmpCnfExpr_some, hL.1 (by rw [← hc']; exact h)],
                  fun h => by rw [scmpCnfExpr_some, hL.2.1 (by rw [← hc']; exact h)],
                  fun h1 h2 => by rw [scmpCnfExpr_some, hL.2.2.1 (by rw [← hc']; exact h1) h2],
                  fun h => by rw [scmpCnfExpr_some, hL.2.2.2.2.1 (by rw [← hc']; exact h)]⟩
    -- Helper: if `x ≤ q` or `c ≥ x`, then `scmpCnfExpr c' u ≠ .gt`!
    have c'_le_of_non :
        (scmpExpr (.move n' p' q' c') q ≠ .gt → scmpCnfExpr c' u ≠ .gt) ∧
        (scmpCnfExpr c (.move n' p' q' c') ≠ .lt → scmpCnfExpr c' u ≠ .gt) := by
      cases hc' : c' with
      | nil => exact ⟨fun _ => by simp, fun _ => by simp⟩
      | cons hd rest =>
        obtain ⟨o, e⟩ := hd
        cases o with
        | none => exact ⟨fun _ => by simp, fun _ => by simp⟩
        | some a' =>
          have ha'_wt : a'.wt < (SExpr.move n' p' q' c').wt := by
            rw [hc']; simp only [SExpr.wt, scnfWt]; omega
          have ⟨ha'_le, ha'_lt⟩ := hc'_head_lt a' e rest hc'
          have hL := liftLe (x' := a') ha'_wt ha'_le
          constructor
          · intro hxq
            have hxq' : scmpExpr (.move n' p' q' c') q ≠ .gt := by rw [hc']; exact hxq
            rw [scmpCnfExpr_some]
            cases h1 : scmpExpr a' u with
            | lt => simp
            | gt => exact (hL.2.2.2.1 hxq' h1).elim
            | eq =>
              by_cases hpos : scmpNote .zero e = .lt
              · have hlt := (liftLt ha'_wt (ha'_lt (Or.inl hpos))).2.1 hxq'
                rw [hlt] at h1; cases h1
              · cases rest with
                | nil =>
                  have hbf : (scmpNote .zero e == .lt) = false := by
                    cases he : scmpNote .zero e <;> simp_all
                  simp [hbf]
                | cons _ _ =>
                  have hlt := (liftLt ha'_wt (ha'_lt (Or.inr (List.cons_ne_nil _ _)))).2.1 hxq'
                  rw [hlt] at h1; cases h1
          · intro hcx
            have hcx' : scmpCnfExpr c (.move n' p' q' c') ≠ .lt := by rw [hc']; exact hcx
            rw [scmpCnfExpr_some]
            cases h1 : scmpExpr a' u with
            | lt => simp
            | gt => exact (hL.2.2.2.2.2 hcx' h1).elim
            | eq =>
              by_cases hpos : scmpNote .zero e = .lt
              · have hlt := (liftLt ha'_wt (ha'_lt (Or.inl hpos))).2.2 hcx'
                rw [hlt] at h1; cases h1
              · cases rest with
                | nil =>
                  have hbf : (scmpNote .zero e == .lt) = false := by
                    cases he : scmpNote .zero e <;> simp_all
                  simp [hbf]
                | cons _ _ =>
                  have hlt := (liftLt ha'_wt (ha'_lt (Or.inr (List.cons_ne_nil _ _)))).2.2 hcx'
                  rw [hlt] at h1; cases h1
    -- Helper: given `p' < u`, `q' < u`, `c' < u`, deduce `x < u` when `n' < n`, or when `n' = n ∧ p' < p`!
    -- Actually split on `n' < n`, `n < n'`, `n' = n` right inside each of the 6 goals!
    -- Wait: notice that for `q' ≤ x` and `x ≤ q`: if `c' ≠ []`, then `q' < x` by `sub.2.2.1`, so `q' < u`!
    have q'_lt_of_c' : c' ≠ [] →
        (scmpExpr (.move n' p' q' c') q ≠ .gt → scmpExpr q' u = .lt) ∧
        (scmpCnfExpr c (.move n' p' q' c') ≠ .lt → scmpExpr q' u = .lt) := by
      intro hc'ne
      have hq'lt := sub.2.2.1 hc'ne
      exact ⟨(liftLt hq'_wt hq'lt).2.1, (liftLt hq'_wt hq'lt).2.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Goal 1: `x ≤ p → x < u`
      intro hxp
      have hp'u : scmpExpr p' u = .lt := (liftLt hp'_wt sub.1).1 hxp
      have hq'u : scmpExpr q' u = .lt := (liftLe hq'_wt sub.2.1).1 hxp
      have hc'u : scmpCnfExpr c' u = .lt := c'_lt_of_strict.1 hxp
      dsimp only [u] at hp'u hq'u hc'u
      rw [scmpExpr_move]
      by_cases hlt : n' < n
      · simp [hlt, hp'u, hq'u, hc'u]
      · by_cases hgt : n < n'
        · simp only [hlt, hgt, ↓reduceIte]
          have hpx : scmpExpr p (.move n' p' q' c') ≠ .lt := by
            rw [scmpExpr_swap p]; cases h : scmpExpr (.move n' p' q' c') p <;> simp_all
          cases hp : scmpExpr p (.move n' p' q' c') <;> simp_all
        · simp only [hlt, hgt, ↓reduceIte]
          have hp'p : scmpExpr p' p = .lt := (ihT p' p hp'_wt hp_wt).1.2.1 sub.1 hxp
          simp [hp'p, hq'u, hc'u]
    · -- Goal 2: `x ≤ q → x ≤ u`
      intro hxq
      have hp'u : scmpExpr p' u = .lt := (liftLt hp'_wt sub.1).2.1 hxq
      have hq'u : scmpExpr q' u ≠ .gt := (liftLe hq'_wt sub.2.1).2.2.2.1 hxq
      have hc'u : scmpCnfExpr c' u ≠ .gt := c'_le_of_non.1 hxq
      dsimp only [u] at hp'u hq'u hc'u
      rw [scmpExpr_move]
      by_cases hlt : n' < n
      · simp only [hlt, ↓reduceIte, hp'u]
        cases hq : scmpExpr q' u with
        | gt => exact (hq'u hq).elim
        | lt => exact hc'u
        | eq =>
          cases c' with
          | nil => simp [scnfIsNilOrd]
          | cons _ _ =>
            have := (q'_lt_of_c' (List.cons_ne_nil _ _)).1 hxq
            rw [this] at hq; cases hq
      · by_cases hgt : n < n'
        · simp only [hlt, hgt, ↓reduceIte]
          have hqx : scmpExpr q (.move n' p' q' c') ≠ .lt := by
            rw [scmpExpr_swap q]; cases h : scmpExpr (.move n' p' q' c') q <;> simp_all
          cases scmpExpr p (.move n' p' q' c') with
          | gt => simp
          | eq => simp
          | lt =>
            cases hq : scmpExpr q (.move n' p' q' c') with
            | lt => exact (hqx hq).elim
            | gt => simp
            | eq => cases c <;> simp [scnfIsNilOrd]
        · simp only [hlt, hgt, ↓reduceIte]
          cases hp : scmpExpr p' p with
          | lt =>
            cases hq : scmpExpr q' u with
            | gt => exact (hq'u hq).elim
            | lt => exact hc'u
            | eq =>
              cases c' with
              | nil => simp [scnfIsNilOrd]
              | cons _ _ =>
                have := (q'_lt_of_c' (List.cons_ne_nil _ _)).1 hxq
                rw [this] at hq; cases hq
          | gt =>
            have hqx : scmpExpr q (.move n' p' q' c') ≠ .lt := by
              rw [scmpExpr_swap q]; cases h : scmpExpr (.move n' p' q' c') q <;> simp_all
            cases hq : scmpExpr q (.move n' p' q' c') with
            | lt => exact (hqx hq).elim
            | gt => simp
            | eq => cases c <;> simp [scnfIsNilOrd]
          | eq =>
            -- `p' = p`, `q' ≤ x ≤ q` → `q' ≤ q`!
            have hq'q : scmpExpr q' q ≠ .gt := (ihT q' q hq'_wt hq_wt).1.1 sub.2.1 hxq
            cases hqq : scmpExpr q' q with
            | gt => exact (hq'q hqq).elim
            | lt => exact hc'u
            | eq =>
              -- `p' = p`, `q' = q`: if `c' = []`, `scmpCnf [] c ≠ .gt`!
              -- If `c' ≠ []`, then `q' < x ≤ q`, contradicting `q' = q`!
              cases c' with
              | nil => cases c <;> simp
              | cons _ _ =>
                have hq'lt : scmpExpr q' q = .lt :=
                  (ihT q' q hq'_wt hq_wt).1.2.1 (sub.2.2.1 (List.cons_ne_nil _ _)) hxq
                rw [hq'lt] at hqq; cases hqq
    · -- Goal 3: `x < q → x < u`
      intro hxq
      have hxq_le : scmpExpr (.move n' p' q' c') q ≠ .gt := by rw [hxq]; decide
      have hp'u : scmpExpr p' u = .lt := (liftLt hp'_wt sub.1).2.1 hxq_le
      have hq'u : scmpExpr q' u = .lt := (liftLe hq'_wt sub.2.1).2.1 hxq
      have hc'u : scmpCnfExpr c' u = .lt := c'_lt_of_strict.2.1 hxq
      dsimp only [u] at hp'u hq'u hc'u
      rw [scmpExpr_move]
      by_cases hlt : n' < n
      · simp [hlt, hp'u, hq'u, hc'u]
      · by_cases hgt : n < n'
        · simp only [hlt, hgt, ↓reduceIte]
          have hqx : scmpExpr q (.move n' p' q' c') = .gt := scmpExpr_gt_iff.mpr hxq
          cases scmpExpr p (.move n' p' q' c') <;> simp [hqx]
        · simp only [hlt, hgt, ↓reduceIte]
          cases hp : scmpExpr p' p with
          | lt => simp [hq'u, hc'u]
          | gt =>
            have hqx : scmpExpr q (.move n' p' q' c') = .gt := scmpExpr_gt_iff.mpr hxq
            simp [hqx]
          | eq =>
            have hq'q : scmpExpr q' q = .lt := (ihT q' q hq'_wt hq_wt).1.2.2 sub.2.1 hxq
            simp [hq'q, hc'u]
    · -- Goal 4: `x = q → c ≠ [] → x < u`
      intro hxq hcne
      have hxq_le : scmpExpr (.move n' p' q' c') q ≠ .gt := by rw [hxq]; decide
      have hp'u : scmpExpr p' u = .lt := (liftLt hp'_wt sub.1).2.1 hxq_le
      have hq'u : scmpExpr q' u = .lt := (liftLe hq'_wt sub.2.1).2.2.1 hxq hcne
      have hc'u : scmpCnfExpr c' u = .lt := c'_lt_of_strict.2.2.1 hxq hcne
      dsimp only [u] at hp'u hq'u hc'u
      rw [scmpExpr_move]
      by_cases hlt : n' < n
      · simp [hlt, hp'u, hq'u, hc'u]
      · by_cases hgt : n < n'
        · simp only [hlt, hgt, ↓reduceIte]
          have hqx : scmpExpr q (.move n' p' q' c') = .eq := scmpExpr_eq_symm hxq
          cases scmpExpr p (.move n' p' q' c') <;> try rfl
          simp only [hqx]
          cases c with
          | nil => exact (hcne rfl).elim
          | cons _ _ => rfl
        · simp only [hlt, hgt, ↓reduceIte]
          cases hp : scmpExpr p' p with
          | lt => simp [hq'u, hc'u]
          | gt =>
            have hqx : scmpExpr q (.move n' p' q' c') = .eq := scmpExpr_eq_symm hxq
            simp only [hqx]
            cases c with
            | nil => exact (hcne rfl).elim
            | cons _ _ => rfl
          | eq =>
            have hq'q : scmpExpr q' q ≠ .gt := (ihT q' q hq'_wt hq_wt).1.1 sub.2.1 hxq_le
            cases hqq : scmpExpr q' q with
            | gt => exact (hq'q hqq).elim
            | lt => exact hc'u
            | eq =>
              cases c' with
              | nil =>
                cases c with
                | nil => exact (hcne rfl).elim
                | cons _ _ => rfl
              | cons _ _ =>
                have hq'lt : scmpExpr q' q = .lt :=
                  (ihT q' q hq'_wt hq_wt).1.2.1 (sub.2.2.1 (List.cons_ne_nil _ _)) hxq_le
                rw [hq'lt] at hqq; cases hqq
    · -- Goal 5: `c ≥ x → x ≤ u`
      intro hcx
      have hp'u : scmpExpr p' u = .lt := (liftLt hp'_wt sub.1).2.2 hcx
      have hq'u : scmpExpr q' u ≠ .gt := (liftLe hq'_wt sub.2.1).2.2.2.2.2 hcx
      have hc'u : scmpCnfExpr c' u ≠ .gt := c'_le_of_non.2 hcx
      dsimp only [u] at hp'u hq'u hc'u
      rw [scmpExpr_move]
      by_cases hlt : n' < n
      · simp only [hlt, ↓reduceIte, hp'u]
        cases hq : scmpExpr q' u with
        | gt => exact (hq'u hq).elim
        | lt => exact hc'u
        | eq =>
          cases c' with
          | nil => simp [scnfIsNilOrd]
          | cons _ _ =>
            have := (q'_lt_of_c' (List.cons_ne_nil _ _)).2 hcx
            rw [this] at hq; cases hq
      · by_cases hgt : n < n'
        · simp only [hlt, hgt, ↓reduceIte]
          cases scmpExpr p (.move n' p' q' c') with
          | gt => simp
          | eq => simp
          | lt =>
            cases scmpExpr q (.move n' p' q' c') with
            | gt => simp
            | eq => cases c <;> simp [scnfIsNilOrd]
            | lt =>
              cases hc : scmpCnfExpr c (.move n' p' q' c') <;> simp_all
        · simp only [hlt, hgt, ↓reduceIte]
          cases hp : scmpExpr p' p with
          | lt =>
            cases hq : scmpExpr q' u with
            | gt => exact (hq'u hq).elim
            | lt => exact hc'u
            | eq =>
              cases c' with
              | nil => simp [scnfIsNilOrd]
              | cons _ _ =>
                have := (q'_lt_of_c' (List.cons_ne_nil _ _)).2 hcx
                rw [this] at hq; cases hq
          | gt =>
            cases scmpExpr q (.move n' p' q' c') with
            | gt => simp
            | eq => cases c <;> simp [scnfIsNilOrd]
            | lt =>
              cases hc : scmpCnfExpr c (.move n' p' q' c') <;> simp_all
          | eq =>
            cases hqq : scmpExpr q' q with
            | lt => exact hc'u
            | gt =>
              cases hc : scmpCnfExpr c (.move n' p' q' c') <;> simp_all
            | eq =>
              -- `p' = p`, `q' = q`, `c' ≤ x ≤ c`: show `scmpCnf c' c ≠ .gt`!
              cases c' with
              | nil => cases c <;> simp
              | cons hd₁ t₁ =>
                cases c with
                | nil => exact (hcx rfl).elim
                | cons hd₂ t₂ =>
                  obtain ⟨o₁, e₁⟩ := hd₁
                  obtain ⟨o₂, e₂⟩ := hd₂
                  cases o₂ with
                  | none => exact (hcx rfl).elim
                  | some a₂ =>
                    cases o₁ with
                    | none => rw [scmpCnf_cons_cons]; simp [scmpOptExp, scmpHead]
                    | some a₁ =>
                      have ha₁_wt : a₁.wt < (SExpr.move n' p' q' ((some a₁, e₁) :: t₁)).wt := by
                        simp [SExpr.wt, scnfWt]; omega
                      have ha₂_wt : a₂.wt < u.wt := hc_wt a₂ (by simp [scnfWt]; omega)
                      have ⟨ha₁_le, ha₁_lt⟩ := hc'_head_lt a₁ e₁ t₁ rfl
                      rw [scmpCnfExpr_some] at hcx
                      have hxa₂ : scmpExpr (.move n' p' q' ((some a₁, e₁) :: t₁)) a₂ ≠ .gt := by
                        rw [scmpExpr_swap]; cases ha₂ : scmpExpr a₂ _ <;> simp_all
                      have h12 := (ihT a₁ a₂ ha₁_wt ha₂_wt).1.1 ha₁_le hxa₂
                      rw [scmpCnf_cons_cons]; simp only [scmpOptExp, scmpHead]
                      cases ha12 : scmpExpr a₁ a₂ with
                      | lt => simp
                      | gt => exact (h12 ha12).elim
                      | eq =>
                        -- `a₁ = a₂`: then `a₁ = x = a₂`!
                        -- First check `e₁ = 0` and `t₁ = []`; otherwise `a₁ < x ≤ a₂`, contradicting `a₁ = a₂`!
                        cases e₁ with
                        | oadd _ _ _ =>
                          have hlt := (ihT a₁ a₂ ha₁_wt ha₂_wt).1.2.1
                            (ha₁_lt (Or.inl rfl)) hxa₂
                          rw [hlt] at ha12; cases ha12
                        | zero =>
                          cases t₁ with
                          | cons _ _ =>
                            have hlt := (ihT a₁ a₂ ha₁_wt ha₂_wt).1.2.1
                              (ha₁_lt (Or.inr (List.cons_ne_nil _ _))) hxa₂
                            rw [hlt] at ha12; cases ha12
                          | nil =>
                            cases e₂ with
                            | oadd _ _ _ => simp [scmpNote, ONote.cmp]
                            | zero =>
                              have h0 : scmpNote .zero .zero = .eq := rfl
                              dsimp only; rw [h0]
                              cases t₂ <;> simp
    · -- Goal 6: `c > x → x < u`
      intro hcx
      have hcx_ge : scmpCnfExpr c (.move n' p' q' c') ≠ .lt := by rw [hcx]; decide
      have hp'u : scmpExpr p' u = .lt := (liftLt hp'_wt sub.1).2.2 hcx_ge
      have hq'u : scmpExpr q' u = .lt := (liftLe hq'_wt sub.2.1).2.2.2.2.1 hcx
      have hc'u : scmpCnfExpr c' u = .lt := c'_lt_of_strict.2.2.2 hcx
      dsimp only [u] at hp'u hq'u hc'u
      rw [scmpExpr_move]
      by_cases hlt : n' < n
      · simp [hlt, hp'u, hq'u, hc'u]
      · by_cases hgt : n < n'
        · simp only [hlt, hgt, ↓reduceIte]
          cases scmpExpr p (.move n' p' q' c') <;> try rfl
          cases scmpExpr q (.move n' p' q' c') with
          | gt => rfl
          | eq =>
            cases c with
            | nil => cases hcx
            | cons _ _ => rfl
          | lt => simp [hcx]
        · simp only [hlt, hgt, ↓reduceIte]
          cases hp : scmpExpr p' p with
          | lt => simp [hq'u, hc'u]
          | gt =>
            cases scmpExpr q (.move n' p' q' c') with
            | gt => rfl
            | eq =>
              cases c with
              | nil => cases hcx
              | cons _ _ => rfl
            | lt => simp [hcx]
          | eq =>
            cases hqq : scmpExpr q' q with
            | lt => exact hc'u
            | gt => simp [hcx]
            | eq =>
              cases c' with
              | nil =>
                cases c with
                | nil => cases hcx
                | cons _ _ => rfl
              | cons hd₁ t₁ =>
                cases c with
                | nil => cases hcx
                | cons hd₂ t₂ =>
                  obtain ⟨o₁, e₁⟩ := hd₁
                  obtain ⟨o₂, e₂⟩ := hd₂
                  cases o₂ with
                  | none => cases hcx
                  | some a₂ =>
                    cases o₁ with
                    | none => rw [scmpCnf_cons_cons]; rfl
                    | some a₁ =>
                      have ha₁_wt : a₁.wt < (SExpr.move n' p' q' ((some a₁, e₁) :: t₁)).wt := by
                        simp [SExpr.wt, scnfWt]; omega
                      have ha₂_wt : a₂.wt < u.wt := hc_wt a₂ (by simp [scnfWt]; omega)
                      have ⟨ha₁_le, ha₁_lt⟩ := hc'_head_lt a₁ e₁ t₁ rfl
                      rw [scmpCnfExpr_some] at hcx
                      cases ha₂x : scmpExpr a₂ (.move n' p' q' ((some a₁, e₁) :: t₁)) <;>
                        rw [ha₂x] at hcx
                      · cases hcx
                      · have hxa₂ := scmpExpr_eq_symm ha₂x
                        have h12 := (ihT a₁ a₂ ha₁_wt ha₂_wt).1.1 ha₁_le (by rw [hxa₂]; decide)
                        rw [scmpCnf_cons_cons]; simp only [scmpOptExp, scmpHead]
                        cases ha12 : scmpExpr a₁ a₂ with
                        | lt => rfl
                        | gt => exact (h12 ha12).elim
                        | eq =>
                          cases e₁ with
                          | oadd _ _ _ =>
                            have hlt := (ihT a₁ a₂ ha₁_wt ha₂_wt).1.2.1
                              (ha₁_lt (Or.inl rfl)) (by rw [hxa₂]; decide)
                            rw [hlt] at ha12; cases ha12
                          | zero =>
                            cases t₁ with
                            | cons _ _ =>
                              have hlt := (ihT a₁ a₂ ha₁_wt ha₂_wt).1.2.1
                                (ha₁_lt (Or.inr (List.cons_ne_nil _ _))) (by rw [hxa₂]; decide)
                              rw [hlt] at ha12; cases ha12
                            | nil =>
                              cases e₂ with
                              | oadd _ _ _ => rfl
                              | zero =>
                                have h0 : scmpNote .zero .zero = .eq := rfl
                                rw [h0]
                                cases t₂ with
                                | nil =>
                                  simp [h0] at hcx
                                | cons _ _ => rfl
                      · have hxa₂ : scmpExpr (.move n' p' q' ((some a₁, e₁) :: t₁)) a₂ = .lt :=
                          scmpExpr_gt_iff.mp ha₂x
                        have h12 := (ihT a₁ a₂ ha₁_wt ha₂_wt).1.2.2 ha₁_le hxa₂
                        rw [scmpCnf_cons_cons]; simp [scmpOptExp, scmpHead, h12]

/-- Core one-step transitivity proof for `u = move n₁ p₁ q₁ c₁`, `v = move n₂ p₂ q₂ c₂`,
`w = move n₃ p₃ q₃ c₃`, parameterized by all strictly-smaller-weight IH calls. -/
private theorem ordTrans_move_step
    {n₁ n₂ n₃ : ℕ} {p₁ q₁ p₂ q₂ p₃ q₃ : SExpr} {c₁ c₂ c₃ : SCnf}
    (absUW : RightAbsorb (.move n₁ p₁ q₁ c₁) n₃ p₃ q₃ c₃)
    (absWU : RightAbsorb (.move n₃ p₃ q₃ c₃) n₁ p₁ q₁ c₁)
    (ihU : ∀ a : SExpr, a.wt < (SExpr.move n₁ p₁ q₁ c₁).wt →
      OrdTrans (scmpExpr a (.move n₂ p₂ q₂ c₂)) (scmpExpr (.move n₂ p₂ q₂ c₂) (.move n₃ p₃ q₃ c₃))
        (scmpExpr a (.move n₃ p₃ q₃ c₃)) ∧
      OrdTrans (scmpExpr (.move n₃ p₃ q₃ c₃) (.move n₂ p₂ q₂ c₂)) (scmpExpr (.move n₂ p₂ q₂ c₂) a)
        (scmpExpr (.move n₃ p₃ q₃ c₃) a))
    (ihW : ∀ c : SExpr, c.wt < (SExpr.move n₃ p₃ q₃ c₃).wt →
      OrdTrans (scmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂)) (scmpExpr (.move n₂ p₂ q₂ c₂) c)
        (scmpExpr (.move n₁ p₁ q₁ c₁) c) ∧
      OrdTrans (scmpExpr c (.move n₂ p₂ q₂ c₂)) (scmpExpr (.move n₂ p₂ q₂ c₂) (.move n₁ p₁ q₁ c₁))
        (scmpExpr c (.move n₁ p₁ q₁ c₁)))
    (ihV : ∀ a b c : SExpr,
      a.wt ≤ (SExpr.move n₁ p₁ q₁ c₁).wt →
      b.wt < (SExpr.move n₂ p₂ q₂ c₂).wt →
      c.wt ≤ (SExpr.move n₃ p₃ q₃ c₃).wt →
      OrdTrans (scmpExpr a b) (scmpExpr b c) (scmpExpr a c) ∧
      OrdTrans (scmpExpr c b) (scmpExpr b a) (scmpExpr c a)) :
    OrdTrans (scmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂))
      (scmpExpr (.move n₂ p₂ q₂ c₂) (.move n₃ p₃ q₃ c₃))
      (scmpExpr (.move n₁ p₁ q₁ c₁) (.move n₃ p₃ q₃ c₃)) := by
  let u := SExpr.move n₁ p₁ q₁ c₁
  let v := SExpr.move n₂ p₂ q₂ c₂
  let w := SExpr.move n₃ p₃ q₃ c₃
  have hp1_wt : p₁.wt < u.wt := by simp [u, SExpr.wt]; omega
  have hq1_wt : q₁.wt < u.wt := by simp [u, SExpr.wt]; omega
  have hp2_wt : p₂.wt < v.wt := by simp [v, SExpr.wt]; omega
  have hq2_wt : q₂.wt < v.wt := by simp [v, SExpr.wt]; omega
  have hp3_wt : p₃.wt < w.wt := by simp [w, SExpr.wt]; omega
  have hq3_wt : q₃.wt < w.wt := by simp [w, SExpr.wt]; omega
  have hc1_wt : ∀ a : SExpr, a.wt < scnfWt c₁ → a.wt < u.wt := fun a h => by simp [u, SExpr.wt]; omega
  have hc2_wt : ∀ a : SExpr, a.wt < scnfWt c₂ → a.wt < v.wt := fun a h => by simp [v, SExpr.wt]; omega
  have hc3_wt : ∀ a : SExpr, a.wt < scnfWt c₃ → a.wt < w.wt := fun a h => by simp [w, SExpr.wt]; omega
  -- Derived `SCnf` transitivity helpers
  have hC1VW : OrdTrans (scmpCnfExpr c₁ v) (scmpExpr v w) (scmpCnfExpr c₁ w) :=
    cnfExpr_right_trans (fun a ha => (ihU a (hc1_wt a ha)).1) (fun a ha => (ihU a (hc1_wt a ha)).2)
  have hC1C2W : OrdTrans (scmpCnf c₁ c₂) (scmpCnfExpr c₂ w) (scmpCnfExpr c₁ w) :=
    cnf_cnfExpr_trans
      (fun a₁ a₂ h1 h2 => (ihV a₁ a₂ w (Nat.le_of_lt (hc1_wt a₁ h1)) (hc2_wt a₂ h2) le_rfl).1)
      (fun a₁ a₂ h1 h2 => (ihV a₁ a₂ w (Nat.le_of_lt (hc1_wt a₁ h1)) (hc2_wt a₂ h2) le_rfl).2)
  have hUC2W := expr_cnf_expr_trans (u := u) (c := c₂) (v := w)
    (fun a h => (ihV u a w le_rfl (hc2_wt a h) le_rfl).1)
    (fun a h => (ihV u a w le_rfl (hc2_wt a h) le_rfl).2)
  have hUC2C3 := expr_cnf_cnf_trans (u := u) (c₁ := c₂) (c₂ := c₃)
    (fun a₁ a₂ h1 h2 => (ihV u a₁ a₂ le_rfl (hc2_wt a₁ h1) (Nat.le_of_lt (hc3_wt a₂ h2))).1)
    (fun a₁ a₂ h1 h2 => (ihV u a₁ a₂ le_rfl (hc2_wt a₁ h1) (Nat.le_of_lt (hc3_wt a₂ h2))).2)
  have hUVC3 : (scmpExpr u v ≠ .gt → scmpCnfExpr c₃ v ≠ .lt → scmpCnfExpr c₃ u ≠ .lt) ∧
      (scmpExpr u v = .lt → scmpCnfExpr c₃ v ≠ .lt → scmpCnfExpr c₃ u = .gt) ∧
      (scmpExpr u v ≠ .gt → scmpCnfExpr c₃ v = .gt → scmpCnfExpr c₃ u = .gt) := by
    cases c₃ with
    | nil =>
      exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
    | cons hd rest =>
      obtain ⟨o, e⟩ := hd
      cases o with
      | none =>
        exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      | some a₃ =>
        have hT := (ihW a₃ (hc3_wt a₃ (by simp [scnfWt]; omega))).1
        have hTr := (ihW a₃ (hc3_wt a₃ (by simp [scnfWt]; omega))).2
        rw [scmpCnfExpr_some, scmpCnfExpr_some]
        refine ⟨?_, ?_, ?_⟩
        · intro huv hc3v
          have hva₃ : scmpExpr v a₃ ≠ .gt := by
            rw [scmpExpr_swap v a₃]
            cases ha : scmpExpr a₃ v <;> rw [ha] at hc3v
            · exact (hc3v rfl).elim
            · decide
            · decide
          have hua₃ := hT.1 huv hva₃
          cases ha : scmpExpr a₃ u with
          | gt => simp
          | lt => exact (hua₃ (scmpExpr_gt_iff.mpr ha)).elim
          | eq =>
            dsimp only
            split
            · decide
            · cases rest <;> decide
        · intro huv hc3v
          have hva₃ : scmpExpr v a₃ ≠ .gt := by
            rw [scmpExpr_swap v a₃]
            cases ha : scmpExpr a₃ v <;> rw [ha] at hc3v
            · exact (hc3v rfl).elim
            · decide
            · decide
          have hua₃ := hT.2.1 huv hva₃
          rw [scmpExpr_gt_iff.mpr hua₃]
        · intro huv hc3v
          cases ha : scmpExpr a₃ v <;> rw [ha] at hc3v
          · cases hc3v
          · have hva₃ : scmpExpr v a₃ = .eq := scmpExpr_eq_symm ha
            have hua₃ := hT.1 huv (by rw [hva₃]; decide)
            cases ha' : scmpExpr a₃ u with
            | gt => rfl
            | lt => exact (hua₃ (scmpExpr_gt_iff.mpr ha')).elim
            | eq => exact hc3v
          · have hva₃ : scmpExpr v a₃ = .lt := scmpExpr_gt_iff.mp ha
            have hua₃ := hT.2.2 huv hva₃
            rw [scmpExpr_gt_iff.mpr hua₃]
  -- Helper: given a `match` expression on `(q₃, c₃)` yielding `(scmpExpr v w)` as `r.swap`,
  -- deduce `OrdTrans (scmpExpr u v) r.swap (scmpExpr u w)` via `absUW`!
  have ofSwapQC : ∀ (r : Ordering),
      r = (match scmpExpr q₃ v with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₃ | .lt => scmpCnfExpr c₃ v) →
      OrdTrans (scmpExpr u v) r.swap (scmpExpr u w) := by
    intro r hr
    rw [hr]
    cases hq3 : scmpExpr q₃ v with
    | gt =>
      have hvq3 : scmpExpr v q₃ = .lt := scmpExpr_gt_iff.mp hq3
      refine ⟨fun huv _ => by rw [absUW.2.2.1 ((ihW q₃ hq3_wt).1.2.2 huv hvq3)]; decide,
              fun huv _ => absUW.2.2.1 ((ihW q₃ hq3_wt).1.2.2 (by rw [huv]; decide) hvq3),
              fun huv _ => absUW.2.2.1 ((ihW q₃ hq3_wt).1.2.2 huv hvq3)⟩
    | eq =>
      have hvq3 : scmpExpr v q₃ = .eq := scmpExpr_eq_symm hq3
      cases hc3 : c₃ with
      | nil =>
        refine ⟨fun huv _ => absUW.2.1 ((ihW q₃ hq3_wt).1.1 huv (by rw [hvq3]; decide)),
                fun huv _ => absUW.2.2.1 ((ihW q₃ hq3_wt).1.2.1 huv (by rw [hvq3]; decide)),
                fun _ h => (by cases h)⟩
      | cons hd rest =>
        have hc3ne : c₃ ≠ [] := by rw [hc3]; exact List.cons_ne_nil _ _
        refine ⟨fun huv _ => ?_, fun huv _ => ?_, fun huv _ => ?_⟩
        · have huq3 := (ihW q₃ hq3_wt).1.1 huv (by rw [hvq3]; decide)
          cases h1 : scmpExpr u q₃ with
          | lt => rw [absUW.2.2.1 h1]; decide
          | eq => rw [absUW.2.2.2.1 h1 hc3ne]; decide
          | gt => exact (huq3 h1).elim
        · exact absUW.2.2.1 ((ihW q₃ hq3_wt).1.2.1 huv (by rw [hvq3]; decide))
        · have huq3 := (ihW q₃ hq3_wt).1.1 huv (by rw [hvq3]; decide)
          cases h1 : scmpExpr u q₃ with
          | lt => exact absUW.2.2.1 h1
          | eq => exact absUW.2.2.2.1 h1 hc3ne
          | gt => exact (huq3 h1).elim
    | lt =>
      refine ⟨fun huv hvw => absUW.2.2.2.2.1 (hUVC3.1 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all)),
              fun huv hvw => absUW.2.2.2.2.2 (hUVC3.2.1 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all)),
              fun huv hvw => absUW.2.2.2.2.2 (hUVC3.2.2 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all))⟩
  -- Helper: from `q₁ ≤ v ∧ c₁ ≤ v` (with `q₁ < v` or `c₁ = []`), deduce `OrdTrans` for the `(q₁, c₁)` match!
  have ofLeftQC : ∀ (r₁ r₃ : Ordering),
      r₁ = (match scmpExpr q₁ v with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₁ | .lt => scmpCnfExpr c₁ v) →
      r₃ = (match scmpExpr q₁ w with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₁ | .lt => scmpCnfExpr c₁ w) →
      OrdTrans r₁ (scmpExpr v w) r₃ := by
    intro r₁ r₃ hr₁ hr₃
    rw [hr₁, hr₃]
    cases hq1v : scmpExpr q₁ v with
    | gt =>
      exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
    | eq =>
      cases c₁ with
      | nil =>
        refine ⟨?_, fun h _ => (by cases h), ?_⟩
        · intro _ hvw
          have hq1w := (ihU q₁ hq1_wt).1.1 (by rw [hq1v]; decide) hvw
          cases hq : scmpExpr q₁ w <;> simp_all [scnfIsNilOrd]
        · intro _ hvw
          have hq1w := (ihU q₁ hq1_wt).1.2.2 (by rw [hq1v]; decide) hvw
          simp [hq1w]
      | cons _ _ =>
        exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
    | lt =>
      refine ⟨?_, ?_, ?_⟩
      · intro hc1v hvw
        have hq1w := (ihU q₁ hq1_wt).1.2.1 hq1v hvw
        rw [hq1w]; exact hC1VW.1 hc1v hvw
      · intro hc1v hvw
        have hq1w := (ihU q₁ hq1_wt).1.2.1 hq1v hvw
        rw [hq1w]; exact hC1VW.2.1 hc1v hvw
      · intro hc1v hvw
        have hq1w := (ihU q₁ hq1_wt).1.2.1 hq1v hvw
        rw [hq1w]; exact hC1VW.2.2 hc1v hvw
  -- Split directly on `(n₁ vs n₂, n₂ vs n₃)`:
  -- First handle `n₃ < n₂` (all 3 cases of `n₁ vs n₂` at once!)
  by_cases h32 : n₃ < n₂
  · -- `n₃ < n₂`: `scmpExpr v w` unfolds via `p₃, q₃, c₃`!
    have h23 : ¬ n₂ < n₃ := Nat.not_lt.mpr (Nat.le_of_lt h32)
    have hvw_def : scmpExpr v w =
      (match scmpExpr p₃ v with
      | .lt => match scmpExpr q₃ v with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₃ | .lt => scmpCnfExpr c₃ v
      | .eq => .gt
      | .gt => .gt).swap := by
      rw [scmpExpr_move, if_neg h23, if_pos h32]
    rw [hvw_def]
    cases hp3 : scmpExpr p₃ v with
    | gt =>
      have hvp3 : scmpExpr v p₃ = .lt := scmpExpr_gt_iff.mp hp3
      refine ⟨fun huv _ => by rw [absUW.1 (by rw [(ihW p₃ hp3_wt).1.2.2 huv hvp3]; decide)]; decide,
              fun huv _ => absUW.1 (by rw [(ihW p₃ hp3_wt).1.2.2 (by rw [huv]; decide) hvp3]; decide),
              fun huv _ => absUW.1 (by rw [(ihW p₃ hp3_wt).1.2.2 huv hvp3]; decide)⟩
    | eq =>
      have hvp3 : scmpExpr v p₃ = .eq := scmpExpr_eq_symm hp3
      refine ⟨fun huv _ => by rw [absUW.1 ((ihW p₃ hp3_wt).1.1 huv (by rw [hvp3]; decide))]; decide,
              fun huv _ => absUW.1 ((ihW p₃ hp3_wt).1.1 (by rw [huv]; decide) (by rw [hvp3]; decide)),
              fun huv _ => absUW.1 ((ihW p₃ hp3_wt).1.1 huv (by rw [hvp3]; decide))⟩
    | lt => exact ofSwapQC _ rfl
  · -- Now `n₂ ≤ n₃`!
    by_cases h12 : n₁ < n₂
    · -- `n₁ < n₂ ≤ n₃`, so `n₁ < n₃`!
      have h13 : n₁ < n₃ := Nat.lt_of_lt_of_le h12 (Nat.not_lt.mp h32)
      have huv_def : scmpExpr u v =
        match scmpExpr p₁ v with
        | .lt => match scmpExpr q₁ v with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₁ | .lt => scmpCnfExpr c₁ v
        | .eq => .gt
        | .gt => .gt := by rw [scmpExpr_move, if_pos h12]
      have huw_def : scmpExpr u w =
        match scmpExpr p₁ w with
        | .lt => match scmpExpr q₁ w with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₁ | .lt => scmpCnfExpr c₁ w
        | .eq => .gt
        | .gt => .gt := by rw [scmpExpr_move, if_pos h13]
      rw [huv_def, huw_def]
      cases hp1 : scmpExpr p₁ v with
      | gt => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
      | eq => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
      | lt =>
        refine ⟨?_, ?_, ?_⟩
        · intro huv hvw
          rw [(ihU p₁ hp1_wt).1.2.1 hp1 hvw]
          exact (ofLeftQC _ _ rfl rfl).1 huv hvw
        · intro huv hvw
          rw [(ihU p₁ hp1_wt).1.2.1 hp1 hvw]
          exact (ofLeftQC _ _ rfl rfl).2.1 huv hvw
        · intro huv hvw
          rw [(ihU p₁ hp1_wt).1.2.1 hp1 hvw]
          exact (ofLeftQC _ _ rfl rfl).2.2 huv hvw
    · -- Now `n₂ ≤ n₁` and `n₂ ≤ n₃`!
      by_cases h21 : n₂ < n₁
      · -- `n₂ < n₁` and `n₂ ≤ n₃`!
        by_cases h23 : n₂ < n₃
        · -- Valley case: `n₂ < n₁` and `n₂ < n₃`!
          have huv_def : scmpExpr u v =
            (match scmpExpr p₂ u with
            | .lt => match scmpExpr q₂ u with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₂ | .lt => scmpCnfExpr c₂ u
            | .eq => .gt
            | .gt => .gt).swap := by rw [scmpExpr_move, if_neg h12, if_pos h21]
          have hvw_def : scmpExpr v w =
            match scmpExpr p₂ w with
            | .lt => match scmpExpr q₂ w with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₂ | .lt => scmpCnfExpr c₂ w
            | .eq => .gt
            | .gt => .gt := by rw [scmpExpr_move, if_pos h23]
          rw [huv_def, hvw_def]
          cases hp2w : scmpExpr p₂ w with
          | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
          | eq => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
          | lt =>
            cases hp2u : scmpExpr p₂ u with
            | gt =>
              have hup2 : scmpExpr u p₂ = .lt := scmpExpr_gt_iff.mp hp2u
              have huw := (ihV u p₂ w le_rfl hp2_wt le_rfl).1.2.1 hup2 (by rw [hp2w]; decide)
              rw [huw]; exact ordTrans_of_lt
            | eq =>
              have hup2 : scmpExpr u p₂ = .eq := scmpExpr_eq_symm hp2u
              have huw := (ihV u p₂ w le_rfl hp2_wt le_rfl).1.2.2 (by rw [hup2]; decide) hp2w
              rw [huw]; exact ordTrans_of_lt
            | lt =>
              cases hq2w : scmpExpr q₂ w with
              | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
              | eq =>
                cases hc2 : c₂ with
                | cons _ _ =>
                  exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | nil =>
                  cases hq2u : scmpExpr q₂ u with
                  | gt =>
                    have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                    have huw := (ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.1 huq2 (by rw [hq2w]; decide)
                    rw [huw]; exact ordTrans_of_lt
                  | eq =>
                    have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                    have huw := (ihV u q₂ w le_rfl hq2_wt le_rfl).1.1 (by rw [huq2]; decide)
                      (by rw [hq2w]; decide)
                    exact ⟨fun _ _ => huw, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                  | lt =>
                    exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
              | lt =>
                cases hq2u : scmpExpr q₂ u with
                | gt =>
                  have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                  have huw := (ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.1 huq2 (by rw [hq2w]; decide)
                  rw [huw]; exact ordTrans_of_lt
                | eq =>
                  have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                  have huw := (ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.2 (by rw [huq2]; decide) hq2w
                  rw [huw]; exact ordTrans_of_lt
                | lt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
        · -- `n₂ < n₁` and `n₂ = n₃`!
          -- Note `scmpExpr v w` has `n₂ = n₃`, `scmpExpr u v` has `n₂ < n₁`!
          -- By `ordTrans_swap`, this is dual to `n₁ = n₂` and `n₂ < n₃` (using `absWU` and `ihU/ihW/ihV` swapped)!
          -- Even simpler: prove it directly in ~25 lines using `absWU`!
          have hn23 : n₂ = n₃ := Nat.le_antisymm (Nat.not_lt.mp h32) (Nat.not_lt.mp h23)
          have hvw_def : scmpExpr v w =
            match scmpExpr p₂ p₃ with
            | .lt => match scmpExpr q₂ w with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₂ | .lt => scmpCnfExpr c₂ w
            | .gt => (match scmpExpr q₃ v with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₃ | .lt => scmpCnfExpr c₃ v).swap
            | .eq => match scmpExpr q₂ q₃ with | .lt => scmpCnfExpr c₂ w | .gt => (scmpCnfExpr c₃ v).swap | .eq => scmpCnf c₂ c₃ := by
            rw [scmpExpr_move, if_neg h23, if_neg h32]
          have huv_def : scmpExpr u v =
            (match scmpExpr p₂ u with
            | .lt => match scmpExpr q₂ u with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₂ | .lt => scmpCnfExpr c₂ u
            | .eq => .gt
            | .gt => .gt).swap := by rw [scmpExpr_move, if_neg h12, if_pos h21]
          have h31 : n₃ < n₁ := hn23 ▸ h21
          have h13 : ¬ n₁ < n₃ := Nat.not_lt.mpr (Nat.le_of_lt h31)
          have huw_def : scmpExpr u w =
            (match scmpExpr p₃ u with
            | .lt => match scmpExpr q₃ u with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₃ | .lt => scmpCnfExpr c₃ u
            | .eq => .gt
            | .gt => .gt).swap := by rw [scmpExpr_move, if_neg h13, if_pos h31]
          rw [hvw_def]
          cases hp23 : scmpExpr p₂ p₃ with
          | gt => exact ofSwapQC _ rfl
          | lt =>
            rw [huv_def]
            cases hp2u : scmpExpr p₂ u with
            | gt =>
              have hup2 : scmpExpr u p₂ = .lt := scmpExpr_gt_iff.mp hp2u
              have hup3 := (ihV u p₂ p₃ le_rfl hp2_wt (Nat.le_of_lt hp3_wt)).1.2.1 hup2 (by rw [hp23]; decide)
              have huw := absUW.1 (by rw [hup3]; decide)
              rw [huw]; exact ordTrans_of_lt
            | eq =>
              have hup2 : scmpExpr u p₂ = .eq := scmpExpr_eq_symm hp2u
              have hup3 := (ihV u p₂ p₃ le_rfl hp2_wt (Nat.le_of_lt hp3_wt)).1.2.2 (by rw [hup2]; decide) hp23
              have huw := absUW.1 (by rw [hup3]; decide)
              rw [huw]; exact ordTrans_of_lt
            | lt =>
              cases hq2w : scmpExpr q₂ w with
              | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
              | eq =>
                cases hc2 : c₂ with
                | cons _ _ => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | nil =>
                  cases hq2u : scmpExpr q₂ u with
                  | gt =>
                    have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                    rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.1 huq2 (by rw [hq2w]; decide)]
                    exact ordTrans_of_lt
                  | eq =>
                    have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                    have huw := (ihV u q₂ w le_rfl hq2_wt le_rfl).1.1 (by rw [huq2]; decide) (by rw [hq2w]; decide)
                    exact ⟨fun _ _ => huw, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                  | lt => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
              | lt =>
                cases hq2u : scmpExpr q₂ u with
                | gt =>
                  have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                  rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.1 huq2 (by rw [hq2w]; decide)]
                  exact ordTrans_of_lt
                | eq =>
                  have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                  rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.2 (by rw [huq2]; decide) hq2w]
                  exact ordTrans_of_lt
                | lt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
          | eq =>
            cases hq23 : scmpExpr q₂ q₃ with
            | gt =>
              refine ⟨fun huv hvw => absUW.2.2.2.2.1 (hUVC3.1 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all)),
                      fun huv hvw => absUW.2.2.2.2.2 (hUVC3.2.1 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all)),
                      fun huv hvw => absUW.2.2.2.2.2 (hUVC3.2.2 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all))⟩
            | lt =>
              rw [huv_def]
              cases hp2u : scmpExpr p₂ u with
              | gt =>
                have hup2 : scmpExpr u p₂ = .lt := scmpExpr_gt_iff.mp hp2u
                have hup3 := (ihV u p₂ p₃ le_rfl hp2_wt (Nat.le_of_lt hp3_wt)).1.2.1 hup2 (by rw [hp23]; decide)
                rw [absUW.1 (by rw [hup3]; decide)]; exact ordTrans_of_lt
              | eq =>
                have hup2 : scmpExpr u p₂ = .eq := scmpExpr_eq_symm hp2u
                have hup3 := (ihV u p₂ p₃ le_rfl hp2_wt (Nat.le_of_lt hp3_wt)).1.1 (by rw [hup2]; decide) (by rw [hp23]; decide)
                rw [absUW.1 hup3]; exact ordTrans_of_lt
              | lt =>
                cases hq2u : scmpExpr q₂ u with
                | gt =>
                  have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                  have huq3 := (ihV u q₂ q₃ le_rfl hq2_wt (Nat.le_of_lt hq3_wt)).1.2.1 huq2 (by rw [hq23]; decide)
                  rw [absUW.2.2.1 huq3]; exact ordTrans_of_lt
                | eq =>
                  have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                  have huq3 := (ihV u q₂ q₃ le_rfl hq2_wt (Nat.le_of_lt hq3_wt)).1.2.2 (by rw [huq2]; decide) hq23
                  rw [absUW.2.2.1 huq3]; exact ordTrans_of_lt
                | lt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
            | eq =>
              rw [huv_def]
              cases hp2u : scmpExpr p₂ u with
              | gt =>
                have hup2 : scmpExpr u p₂ = .lt := scmpExpr_gt_iff.mp hp2u
                have hup3 := (ihV u p₂ p₃ le_rfl hp2_wt (Nat.le_of_lt hp3_wt)).1.2.1 hup2 (by rw [hp23]; decide)
                rw [absUW.1 (by rw [hup3]; decide)]; exact ordTrans_of_lt
              | eq =>
                have hup2 : scmpExpr u p₂ = .eq := scmpExpr_eq_symm hp2u
                have hup3 := (ihV u p₂ p₃ le_rfl hp2_wt (Nat.le_of_lt hp3_wt)).1.1 (by rw [hup2]; decide) (by rw [hp23]; decide)
                rw [absUW.1 hup3]; exact ordTrans_of_lt
              | lt =>
                cases hq2u : scmpExpr q₂ u with
                | gt =>
                  have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                  have huq3 := (ihV u q₂ q₃ le_rfl hq2_wt (Nat.le_of_lt hq3_wt)).1.2.1 huq2 (by rw [hq23]; decide)
                  rw [absUW.2.2.1 huq3]; exact ordTrans_of_lt
                | eq =>
                  have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                  have huq3 := (ihV u q₂ q₃ le_rfl hq2_wt (Nat.le_of_lt hq3_wt)).1.1 (by rw [huq2]; decide) (by rw [hq23]; decide)
                  cases hc2 : c₂ with
                  | nil =>
                    cases c₃ with
                    | nil =>
                      exact ⟨fun _ _ => absUW.2.1 huq3, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                    | cons hd3 t3 =>
                      have huw : scmpExpr u (.move n₃ p₃ q₃ (hd3 :: t3)) = .lt := by
                        cases h1 : scmpExpr u q₃ with
                        | lt => exact absUW.2.2.1 h1
                        | eq => exact absUW.2.2.2.1 h1 (List.cons_ne_nil _ _)
                        | gt => exact (huq3 h1).elim
                      rw [huw]; exact ordTrans_of_lt
                  | cons _ _ =>
                    -- `c₂ ≠ []` and `c₂ ≤ c₃` → `c₃ ≠ []`!
                    refine ⟨fun _ h23 => ?_, fun _ h23 => ?_, fun _ h23 => ?_⟩
                    · have hc3ne : c₃ ≠ [] := by intro h; rw [h] at h23; exact h23 rfl
                      cases h1 : scmpExpr u q₃ with
                      | lt => rw [absUW.2.2.1 h1]; decide
                      | eq => rw [absUW.2.2.2.1 h1 hc3ne]; decide
                      | gt => exact (huq3 h1).elim
                    · have hc3ne : c₃ ≠ [] := by intro h; rw [h] at h23; exact h23 rfl
                      cases h1 : scmpExpr u q₃ with
                      | lt => exact absUW.2.2.1 h1
                      | eq => exact absUW.2.2.2.1 h1 hc3ne
                      | gt => exact (huq3 h1).elim
                    · have hc3ne : c₃ ≠ [] := by intro h; rw [h] at h23; cases h23
                      cases h1 : scmpExpr u q₃ with
                      | lt => exact absUW.2.2.1 h1
                      | eq => exact absUW.2.2.2.1 h1 hc3ne
                      | gt => exact (huq3 h1).elim
                | lt =>
                  refine ⟨fun huv h23 => absUW.2.2.2.2.1 (hUC2C3.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23),
                          fun huv h23 => absUW.2.2.2.2.2 (hUC2C3.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23),
                          fun huv h23 => absUW.2.2.2.2.2 (hUC2C3.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23)⟩
      · -- Now `n₁ = n₂` and `n₂ ≤ n₃`!
        have hn12 : n₁ = n₂ := Nat.le_antisymm (Nat.not_lt.mp h21) (Nat.not_lt.mp h12)
        have huv_def : scmpExpr u v =
          match scmpExpr p₁ p₂ with
          | .lt => match scmpExpr q₁ v with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₁ | .lt => scmpCnfExpr c₁ v
          | .gt => (match scmpExpr q₂ u with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₂ | .lt => scmpCnfExpr c₂ u).swap
          | .eq => match scmpExpr q₁ q₂ with | .lt => scmpCnfExpr c₁ v | .gt => (scmpCnfExpr c₂ u).swap | .eq => scmpCnf c₁ c₂ := by
          rw [scmpExpr_move, if_neg h12, if_neg h21]
        by_cases h23 : n₂ < n₃
        · -- `n₁ = n₂ < n₃`!
          have h13 : n₁ < n₃ := hn12 ▸ h23
          have hvw_def : scmpExpr v w =
            match scmpExpr p₂ w with
            | .lt => match scmpExpr q₂ w with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₂ | .lt => scmpCnfExpr c₂ w
            | .eq => .gt
            | .gt => .gt := by rw [scmpExpr_move, if_pos h23]
          have huw_def : scmpExpr u w =
            match scmpExpr p₁ w with
            | .lt => match scmpExpr q₁ w with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₁ | .lt => scmpCnfExpr c₁ w
            | .eq => .gt
            | .gt => .gt := by rw [scmpExpr_move, if_pos h13]
          rw [huv_def, hvw_def]
          cases hp2w : scmpExpr p₂ w with
          | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
          | eq => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
          | lt =>
            cases hp12 : scmpExpr p₁ p₂ with
            | lt =>
              have hp1w := (ihV p₁ p₂ w (Nat.le_of_lt hp1_wt) hp2_wt le_rfl).1.2.1 hp12 (by rw [hp2w]; decide)
              rw [huw_def, hp1w]
              have hq := ofLeftQC _ _ rfl rfl
              rw [hvw_def, hp2w] at hq
              exact hq
            | gt =>
              cases hq2w : scmpExpr q₂ w with
              | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
              | eq =>
                cases hc2 : c₂ with
                | cons _ _ => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | nil =>
                  cases hq2u : scmpExpr q₂ u with
                  | gt =>
                    have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                    rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.1 huq2 (by rw [hq2w]; decide)]
                    exact ordTrans_of_lt
                  | eq =>
                    have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                    have huw := (ihV u q₂ w le_rfl hq2_wt le_rfl).1.1 (by rw [huq2]; decide) (by rw [hq2w]; decide)
                    exact ⟨fun _ _ => huw, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                  | lt => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
              | lt =>
                cases hq2u : scmpExpr q₂ u with
                | gt =>
                  have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                  rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.1 huq2 (by rw [hq2w]; decide)]
                  exact ordTrans_of_lt
                | eq =>
                  have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                  rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.2 (by rw [huq2]; decide) hq2w]
                  exact ordTrans_of_lt
                | lt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
            | eq =>
              have hp1w := (ihV p₁ p₂ w (Nat.le_of_lt hp1_wt) hp2_wt le_rfl).1.2.2 (by rw [hp12]; decide) hp2w
              cases hq12 : scmpExpr q₁ q₂ with
              | lt =>
                rw [huw_def, hp1w]
                cases hq2w : scmpExpr q₂ w with
                | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | eq =>
                  have hq1w := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).1.2.1 hq12 (by rw [hq2w]; decide)
                  rw [hq1w]
                  have hv_eq : scmpExpr v w = scnfIsNilOrd c₂ := by rw [hvw_def, hp2w, hq2w]
                  rw [← hv_eq]; exact hC1VW
                | lt =>
                  have hq1w := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).1.2.1 hq12 (by rw [hq2w]; decide)
                  rw [hq1w]
                  have hv_eq : scmpExpr v w = scmpCnfExpr c₂ w := by rw [hvw_def, hp2w, hq2w]
                  rw [← hv_eq]; exact hC1VW
              | gt =>
                cases hq2w : scmpExpr q₂ w with
                | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | eq =>
                  cases hc2 : c₂ with
                  | nil =>
                    exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                  | cons _ _ =>
                    exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | lt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
              | eq =>
                rw [huw_def, hp1w]
                cases hq2w : scmpExpr q₂ w with
                | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | eq =>
                  have hq1w : scmpExpr q₁ w = .eq := by
                    have x1 := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).1.1
                      (by rw [hq12]; decide) (by rw [hq2w]; decide)
                    have x2 := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).2.1
                      (by rw [scmpExpr_eq_symm hq2w]; decide) (by rw [scmpExpr_eq_symm hq12]; decide)
                    rw [scmpExpr_swap w q₁] at x2
                    cases hx : scmpExpr q₁ w <;> simp_all
                  rw [hq1w]
                  cases c₂ with
                  | cons _ _ => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                  | nil =>
                    cases c₁ with
                    | nil => exact ⟨fun _ _ => by simp [scnfIsNilOrd], fun h _ => (by cases h), fun _ h => (by cases h)⟩
                    | cons _ _ => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                | lt =>
                  have hq1w := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).1.2.2 (by rw [hq12]; decide) hq2w
                  rw [hq1w]
                  exact hC1C2W
        · -- `n₁ = n₂ = n₃`!
          have hn23 : n₂ = n₃ := Nat.le_antisymm (Nat.not_lt.mp h32) (Nat.not_lt.mp h23)
          have h13 : ¬ n₁ < n₃ := by omega
          have h31 : ¬ n₃ < n₁ := by omega
          have hvw_def : scmpExpr v w =
            match scmpExpr p₂ p₃ with
            | .lt => match scmpExpr q₂ w with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₂ | .lt => scmpCnfExpr c₂ w
            | .gt => (match scmpExpr q₃ v with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₃ | .lt => scmpCnfExpr c₃ v).swap
            | .eq => match scmpExpr q₂ q₃ with | .lt => scmpCnfExpr c₂ w | .gt => (scmpCnfExpr c₃ v).swap | .eq => scmpCnf c₂ c₃ := by
            rw [scmpExpr_move, if_neg h23, if_neg h32]
          have huw_def : scmpExpr u w =
            match scmpExpr p₁ p₃ with
            | .lt => match scmpExpr q₁ w with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₁ | .lt => scmpCnfExpr c₁ w
            | .gt => (match scmpExpr q₃ u with | .gt => Ordering.gt | .eq => scnfIsNilOrd c₃ | .lt => scmpCnfExpr c₃ u).swap
            | .eq => match scmpExpr q₁ q₃ with | .lt => scmpCnfExpr c₁ w | .gt => (scmpCnfExpr c₃ u).swap | .eq => scmpCnf c₁ c₃ := by
            rw [scmpExpr_move, if_neg h13, if_neg h31]
          rw [hvw_def]
          cases hp23 : scmpExpr p₂ p₃ with
          | gt => exact ofSwapQC _ rfl
          | lt =>
            rw [huv_def]
            cases hp12 : scmpExpr p₁ p₂ with
            | lt =>
              have hp13 := (ihV p₁ p₂ p₃ (Nat.le_of_lt hp1_wt) hp2_wt (Nat.le_of_lt hp3_wt)).1.2.1 hp12 (by rw [hp23]; decide)
              rw [huw_def, hp13]
              have hq := ofLeftQC _ _ rfl rfl
              rw [hvw_def, hp23] at hq
              exact hq
            | gt =>
              cases hq2w : scmpExpr q₂ w with
              | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
              | eq =>
                cases hc2 : c₂ with
                | cons _ _ => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | nil =>
                  cases hq2u : scmpExpr q₂ u with
                  | gt =>
                    have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                    rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.1 huq2 (by rw [hq2w]; decide)]
                    exact ordTrans_of_lt
                  | eq =>
                    have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                    have huw := (ihV u q₂ w le_rfl hq2_wt le_rfl).1.1 (by rw [huq2]; decide) (by rw [hq2w]; decide)
                    exact ⟨fun _ _ => huw, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                  | lt => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
              | lt =>
                cases hq2u : scmpExpr q₂ u with
                | gt =>
                  have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                  rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.1 huq2 (by rw [hq2w]; decide)]
                  exact ordTrans_of_lt
                | eq =>
                  have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                  rw [(ihV u q₂ w le_rfl hq2_wt le_rfl).1.2.2 (by rw [huq2]; decide) hq2w]
                  exact ordTrans_of_lt
                | lt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
            | eq =>
              have hp13 := (ihV p₁ p₂ p₃ (Nat.le_of_lt hp1_wt) hp2_wt (Nat.le_of_lt hp3_wt)).1.2.2 (by rw [hp12]; decide) hp23
              cases hq12 : scmpExpr q₁ q₂ with
              | lt =>
                rw [huw_def, hp13]
                cases hq2w : scmpExpr q₂ w with
                | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | eq =>
                  have hq1w := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).1.2.1 hq12 (by rw [hq2w]; decide)
                  rw [hq1w]
                  have hv_eq : scmpExpr v w = scnfIsNilOrd c₂ := by rw [hvw_def, hp23, hq2w]
                  rw [← hv_eq]; exact hC1VW
                | lt =>
                  have hq1w := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).1.2.1 hq12 (by rw [hq2w]; decide)
                  rw [hq1w]
                  have hv_eq : scmpExpr v w = scmpCnfExpr c₂ w := by rw [hvw_def, hp23, hq2w]
                  rw [← hv_eq]; exact hC1VW
              | gt =>
                cases hq2w : scmpExpr q₂ w with
                | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | eq =>
                  cases hc2 : c₂ with
                  | nil => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                  | cons _ _ => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | lt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
              | eq =>
                rw [huw_def, hp13]
                cases hq2w : scmpExpr q₂ w with
                | gt => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                | eq =>
                  have hq1w : scmpExpr q₁ w = .eq := by
                    have x1 := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).1.1
                      (by rw [hq12]; decide) (by rw [hq2w]; decide)
                    have x2 := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).2.1
                      (by rw [scmpExpr_eq_symm hq2w]; decide) (by rw [scmpExpr_eq_symm hq12]; decide)
                    rw [scmpExpr_swap w q₁] at x2
                    cases hx : scmpExpr q₁ w <;> simp_all
                  rw [hq1w]
                  cases c₂ with
                  | cons _ _ => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                  | nil =>
                    cases c₁ with
                    | nil => exact ⟨fun _ _ => by simp [scnfIsNilOrd], fun h _ => (by cases h), fun _ h => (by cases h)⟩
                    | cons _ _ => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                | lt =>
                  have hq1w := (ihV q₁ q₂ w (Nat.le_of_lt hq1_wt) hq2_wt le_rfl).1.2.2 (by rw [hq12]; decide) hq2w
                  rw [hq1w]
                  exact hC1C2W
          | eq =>
            -- `p₂ = p₃`!
            cases hq23 : scmpExpr q₂ q₃ with
            | gt =>
              refine ⟨fun huv hvw => absUW.2.2.2.2.1 (hUVC3.1 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all)),
                      fun huv hvw => absUW.2.2.2.2.2 (hUVC3.2.1 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all)),
                      fun huv hvw => absUW.2.2.2.2.2 (hUVC3.2.2 huv (by cases h : scmpCnfExpr c₃ v <;> simp_all))⟩
            | lt =>
              rw [huv_def]
              cases hp12 : scmpExpr p₁ p₂ with
              | lt =>
                have hp13 := (ihV p₁ p₂ p₃ (Nat.le_of_lt hp1_wt) hp2_wt (Nat.le_of_lt hp3_wt)).1.2.1 hp12 (by rw [hp23]; decide)
                rw [huw_def, hp13]
                have hq := ofLeftQC _ _ rfl rfl
                rw [hvw_def, hp23, hq23] at hq
                exact hq
              | gt =>
                cases hq2u : scmpExpr q₂ u with
                | gt =>
                  have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                  have huq3 := (ihV u q₂ q₃ le_rfl hq2_wt (Nat.le_of_lt hq3_wt)).1.2.1 huq2 (by rw [hq23]; decide)
                  rw [absUW.2.2.1 huq3]; exact ordTrans_of_lt
                | eq =>
                  have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                  have huq3 := (ihV u q₂ q₃ le_rfl hq2_wt (Nat.le_of_lt hq3_wt)).1.2.2 (by rw [huq2]; decide) hq23
                  rw [absUW.2.2.1 huq3]; exact ordTrans_of_lt
                | lt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
              | eq =>
                have hp13 : scmpExpr p₁ p₃ = .eq := by
                  have x1 := (ihV p₁ p₂ p₃ (Nat.le_of_lt hp1_wt) hp2_wt (Nat.le_of_lt hp3_wt)).1.1
                    (by rw [hp12]; decide) (by rw [hp23]; decide)
                  have x2 := (ihV p₁ p₂ p₃ (Nat.le_of_lt hp1_wt) hp2_wt (Nat.le_of_lt hp3_wt)).2.1
                    (by rw [scmpExpr_eq_symm hp23]; decide) (by rw [scmpExpr_eq_symm hp12]; decide)
                  rw [scmpExpr_swap p₃ p₁] at x2
                  cases hx : scmpExpr p₁ p₃ <;> simp_all
                cases hq12 : scmpExpr q₁ q₂ with
                | lt =>
                  have hq13 := (ihV q₁ q₂ q₃ (Nat.le_of_lt hq1_wt) hq2_wt (Nat.le_of_lt hq3_wt)).1.2.1 hq12 (by rw [hq23]; decide)
                  rw [huw_def, hp13, hq13]
                  have hv_eq : scmpExpr v w = scmpCnfExpr c₂ w := by rw [hvw_def, hp23, hq23]
                  rw [← hv_eq]; exact hC1VW
                | eq =>
                  have hq13 := (ihV q₁ q₂ q₃ (Nat.le_of_lt hq1_wt) hq2_wt (Nat.le_of_lt hq3_wt)).1.2.2 (by rw [hq12]; decide) hq23
                  rw [huw_def, hp13, hq13]
                  exact hC1C2W
                | gt =>
                  refine ⟨fun huv hvw => hUC2W.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw,
                          fun huv hvw => hUC2W.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) hvw⟩
            | eq =>
              -- `p₂ = p₃` and `q₂ = q₃`!
              rw [huv_def]
              cases hp12 : scmpExpr p₁ p₂ with
              | lt =>
                have hp13 := (ihV p₁ p₂ p₃ (Nat.le_of_lt hp1_wt) hp2_wt (Nat.le_of_lt hp3_wt)).1.2.1 hp12 (by rw [hp23]; decide)
                rw [huw_def, hp13]
                have hq := ofLeftQC _ _ rfl rfl
                rw [hvw_def, hp23, hq23] at hq
                exact hq
              | gt =>
                cases hq2u : scmpExpr q₂ u with
                | gt =>
                  have huq2 : scmpExpr u q₂ = .lt := scmpExpr_gt_iff.mp hq2u
                  have huq3 := (ihV u q₂ q₃ le_rfl hq2_wt (Nat.le_of_lt hq3_wt)).1.2.1 huq2 (by rw [hq23]; decide)
                  rw [absUW.2.2.1 huq3]; exact ordTrans_of_lt
                | eq =>
                  have huq2 : scmpExpr u q₂ = .eq := scmpExpr_eq_symm hq2u
                  have huq3 := (ihV u q₂ q₃ le_rfl hq2_wt (Nat.le_of_lt hq3_wt)).1.1 (by rw [huq2]; decide) (by rw [hq23]; decide)
                  cases hc2 : c₂ with
                  | nil =>
                    cases c₃ with
                    | nil =>
                      exact ⟨fun _ _ => absUW.2.1 huq3, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                    | cons hd3 t3 =>
                      have huw : scmpExpr u (.move n₃ p₃ q₃ (hd3 :: t3)) = .lt := by
                        cases h1 : scmpExpr u q₃ with
                        | lt => exact absUW.2.2.1 h1
                        | eq => exact absUW.2.2.2.1 h1 (List.cons_ne_nil _ _)
                        | gt => exact (huq3 h1).elim
                      rw [huw]; exact ordTrans_of_lt
                  | cons _ _ =>
                    refine ⟨fun _ h23 => ?_, fun _ h23 => ?_, fun _ h23 => ?_⟩
                    · have hc3ne : c₃ ≠ [] := by intro h; rw [h] at h23; exact h23 rfl
                      cases h1 : scmpExpr u q₃ with
                      | lt => rw [absUW.2.2.1 h1]; decide
                      | eq => rw [absUW.2.2.2.1 h1 hc3ne]; decide
                      | gt => exact (huq3 h1).elim
                    · have hc3ne : c₃ ≠ [] := by intro h; rw [h] at h23; exact h23 rfl
                      cases h1 : scmpExpr u q₃ with
                      | lt => exact absUW.2.2.1 h1
                      | eq => exact absUW.2.2.2.1 h1 hc3ne
                      | gt => exact (huq3 h1).elim
                    · have hc3ne : c₃ ≠ [] := by intro h; rw [h] at h23; cases h23
                      cases h1 : scmpExpr u q₃ with
                      | lt => exact absUW.2.2.1 h1
                      | eq => exact absUW.2.2.2.1 h1 hc3ne
                      | gt => exact (huq3 h1).elim
                | lt =>
                  refine ⟨fun huv h23 => absUW.2.2.2.2.1 (hUC2C3.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23),
                          fun huv h23 => absUW.2.2.2.2.2 (hUC2C3.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23),
                          fun huv h23 => absUW.2.2.2.2.2 (hUC2C3.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23)⟩
              | eq =>
                have hp13 : scmpExpr p₁ p₃ = .eq := by
                  have x1 := (ihV p₁ p₂ p₃ (Nat.le_of_lt hp1_wt) hp2_wt (Nat.le_of_lt hp3_wt)).1.1
                    (by rw [hp12]; decide) (by rw [hp23]; decide)
                  have x2 := (ihV p₁ p₂ p₃ (Nat.le_of_lt hp1_wt) hp2_wt (Nat.le_of_lt hp3_wt)).2.1
                    (by rw [scmpExpr_eq_symm hp23]; decide) (by rw [scmpExpr_eq_symm hp12]; decide)
                  rw [scmpExpr_swap p₃ p₁] at x2
                  cases hx : scmpExpr p₁ p₃ <;> simp_all
                cases hq12 : scmpExpr q₁ q₂ with
                | lt =>
                  have hq13 := (ihV q₁ q₂ q₃ (Nat.le_of_lt hq1_wt) hq2_wt (Nat.le_of_lt hq3_wt)).1.2.1 hq12 (by rw [hq23]; decide)
                  rw [huw_def, hp13, hq13]
                  have hv_eq : scmpExpr v w = scmpCnf c₂ c₃ := by rw [hvw_def, hp23, hq23]
                  rw [← hv_eq]; exact hC1VW
                | gt =>
                  refine ⟨fun huv h23 => absUW.2.2.2.2.1 (hUC2C3.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23),
                          fun huv h23 => absUW.2.2.2.2.2 (hUC2C3.2.1 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23),
                          fun huv h23 => absUW.2.2.2.2.2 (hUC2C3.2.2 (by cases h : scmpCnfExpr c₂ u <;> rw [h] at huv <;> first | exact (huv rfl).elim | cases huv | decide | rfl) h23)⟩
                | eq =>
                  have hq13 : scmpExpr q₁ q₃ = .eq := by
                    have x1 := (ihV q₁ q₂ q₃ (Nat.le_of_lt hq1_wt) hq2_wt (Nat.le_of_lt hq3_wt)).1.1
                      (by rw [hq12]; decide) (by rw [hq23]; decide)
                    have x2 := (ihV q₁ q₂ q₃ (Nat.le_of_lt hq1_wt) hq2_wt (Nat.le_of_lt hq3_wt)).2.1
                      (by rw [scmpExpr_eq_symm hq23]; decide) (by rw [scmpExpr_eq_symm hq12]; decide)
                    rw [scmpExpr_swap q₃ q₁] at x2
                    cases hx : scmpExpr q₁ q₃ <;> simp_all
                  rw [huw_def, hp13, hq13]
                  -- `scmpCnf c₁ c₂`, `scmpCnf c₂ c₃` → `scmpCnf c₁ c₃`!
                  have hCnf : ∀ d₁ d₂ d₃ : SCnf,
                      scnfWt d₁ ≤ scnfWt c₁ → scnfWt d₂ ≤ scnfWt c₂ → scnfWt d₃ ≤ scnfWt c₃ →
                      OrdTrans (scmpCnf d₁ d₂) (scmpCnf d₂ d₃) (scmpCnf d₁ d₃) := by
                    intro d₁
                    induction d₁ with
                    | nil =>
                      intro d₂ d₃ _ _ _
                      cases d₂ with
                      | nil =>
                        cases d₃ with
                        | nil => exact ⟨fun _ _ => by decide, fun h _ => (by cases h), fun _ h => (by cases h)⟩
                        | cons _ _ => exact ordTrans_of_lt
                      | cons _ _ =>
                        cases d₃ with
                        | nil => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                        | cons _ _ => exact ordTrans_of_lt
                    | cons hd₁ t₁ ihd =>
                      intro d₂ d₃ hd1 hd2 hd3
                      cases d₂ with
                      | nil => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                      | cons hd₂ t₂ =>
                        cases d₃ with
                        | nil => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                        | cons hd₃ t₃ =>
                          obtain ⟨o₁, e₁⟩ := hd₁
                          obtain ⟨o₂, e₂⟩ := hd₂
                          obtain ⟨o₃, e₃⟩ := hd₃
                          rw [scmpCnf_cons_cons, scmpCnf_cons_cons, scmpCnf_cons_cons]
                          have ht1 : scnfWt t₁ ≤ scnfWt c₁ := by cases o₁ <;> simp [scnfWt] at hd1 <;> omega
                          have ht2 : scnfWt t₂ ≤ scnfWt c₂ := by cases o₂ <;> simp [scnfWt] at hd2 <;> omega
                          have ht3 : scnfWt t₃ ≤ scnfWt c₃ := by cases o₃ <;> simp [scnfWt] at hd3 <;> omega
                          have ih_t := ihd t₂ t₃ ht1 ht2 ht3
                          have hhead : OrdTrans (scmpOptExp o₁ e₁ o₂ e₂) (scmpOptExp o₂ e₂ o₃ e₃)
                              (scmpOptExp o₁ e₁ o₃ e₃) := by
                            cases o₁ with
                            | none =>
                              cases o₂ with
                              | none =>
                                cases o₃ with
                                | none => exact ⟨scmpNote_trans_le, scmpNote_lt_of_lt_le, scmpNote_lt_of_le_lt⟩
                                | some _ => exact ordTrans_of_lt
                              | some _ =>
                                cases o₃ with
                                | none => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                                | some _ => exact ordTrans_of_lt
                            | some a₁ =>
                              cases o₂ with
                              | none => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                              | some a₂ =>
                                cases o₃ with
                                | none => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                                | some a₃ =>
                                  have ha1 : a₁.wt ≤ u.wt := Nat.le_of_lt (hc1_wt a₁ (by simp [scnfWt] at hd1; omega))
                                  have ha2 : a₂.wt < v.wt := hc2_wt a₂ (by simp [scnfWt] at hd2; omega)
                                  have ha3 : a₃.wt ≤ w.wt := Nat.le_of_lt (hc3_wt a₃ (by simp [scnfWt] at hd3; omega))
                                  have hTa := (ihV a₁ a₂ a₃ ha1 ha2 ha3).1
                                  have hTr := (ihV a₁ a₂ a₃ ha1 ha2 ha3).2
                                  simp only [scmpOptExp, scmpHead]
                                  cases h12' : scmpExpr a₁ a₂ <;> cases h23' : scmpExpr a₂ a₃
                                  · rw [hTa.2.1 h12' (by rw [h23']; decide)]; exact ordTrans_of_lt
                                  · rw [hTa.2.1 h12' (by rw [h23']; decide)]; exact ordTrans_of_lt
                                  · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                                  · rw [hTa.2.2 (by rw [h12']; decide) h23']; exact ordTrans_of_lt
                                  · have h13' : scmpExpr a₁ a₃ = .eq := by
                                      have x1 := hTa.1 (by rw [h12']; decide) (by rw [h23']; decide)
                                      have x2 := hTr.1 (by rw [scmpExpr_eq_symm h23']; decide) (by rw [scmpExpr_eq_symm h12']; decide)
                                      rw [scmpExpr_swap a₃ a₁] at x2
                                      cases hx : scmpExpr a₁ a₃ <;> simp_all
                                    rw [h13']
                                    exact ⟨scmpNote_trans_le, scmpNote_lt_of_lt_le, scmpNote_lt_of_le_lt⟩
                                  · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                                  · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                                  · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                                  · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                          cases h1 : scmpOptExp o₁ e₁ o₂ e₂ <;> cases h2 : scmpOptExp o₂ e₂ o₃ e₃
                          · rw [hhead.2.1 h1 (by rw [h2]; decide)]; exact ordTrans_of_lt
                          · rw [hhead.2.1 h1 (by rw [h2]; decide)]; exact ordTrans_of_lt
                          · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                          · rw [hhead.2.2 (by rw [h1]; decide) h2]; exact ordTrans_of_lt
                          · have h3 : scmpOptExp o₁ e₁ o₃ e₃ = .eq := by
                              have x1 := hhead.1 (by rw [h1]; decide) (by rw [h2]; decide)
                              cases o₁ <;> cases o₂ <;> cases o₃ <;> simp [scmpOptExp, scmpHead] at h1 h2 x1 ⊢
                              · have := scmpNote_eq_iff.mp h1
                                have := scmpNote_eq_iff.mp h2
                                subst_vars; exact scmpNote_refl _
                              · rename_i a₁ a₂ a₃
                                cases ha12 : scmpExpr a₁ a₂ <;> rw [ha12] at h1 <;> try cases h1
                                cases ha23 : scmpExpr a₂ a₃ <;> rw [ha23] at h2 <;> try cases h2
                                have ha1 : a₁.wt ≤ u.wt := Nat.le_of_lt (hc1_wt a₁ (by simp [scnfWt] at hd1; omega))
                                have ha2 : a₂.wt < v.wt := hc2_wt a₂ (by simp [scnfWt] at hd2; omega)
                                have ha3 : a₃.wt ≤ w.wt := Nat.le_of_lt (hc3_wt a₃ (by simp [scnfWt] at hd3; omega))
                                have ha13 : scmpExpr a₁ a₃ = .eq := by
                                  have y1 := (ihV a₁ a₂ a₃ ha1 ha2 ha3).1.1 (by rw [ha12]; decide) (by rw [ha23]; decide)
                                  have y2 := (ihV a₁ a₂ a₃ ha1 ha2 ha3).2.1 (by rw [scmpExpr_eq_symm ha23]; decide) (by rw [scmpExpr_eq_symm ha12]; decide)
                                  rw [scmpExpr_swap a₃ a₁] at y2
                                  cases hy : scmpExpr a₁ a₃ <;> simp_all
                                have := scmpNote_eq_iff.mp h1
                                have := scmpNote_eq_iff.mp h2
                                subst_vars; simp [ha13, scmpNote_refl]
                            rw [h3]; exact ih_t
                          · exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
                          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                          · exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
                  exact hCnf c₁ c₂ c₃ le_rfl le_rfl le_rfl

/-- Trivial seed cases for `OrdTrans`. -/
private theorem ordTrans_seed_cases (u v w : SExpr)
    (hmove : ∀ n₁ p₁ q₁ c₁ n₂ p₂ q₂ c₂ n₃ p₃ q₃ c₃,
      u = .move n₁ p₁ q₁ c₁ → v = .move n₂ p₂ q₂ c₂ → w = .move n₃ p₃ q₃ c₃ →
      OrdTrans (scmpExpr u v) (scmpExpr v w) (scmpExpr u w)) :
    OrdTrans (scmpExpr u v) (scmpExpr v w) (scmpExpr u w) := by
  cases u with
  | seed =>
    cases v with
    | seed =>
      cases w with
      | seed => exact ⟨fun _ _ => by decide, fun h _ => (by cases h), fun _ h => (by cases h)⟩
      | move _ _ _ _ => exact ordTrans_of_lt
    | move _ _ _ _ =>
      cases w with
      | seed => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      | move _ _ _ _ => exact ordTrans_of_lt
  | move n₁ p₁ q₁ c₁ =>
    cases v with
    | seed => exact ⟨fun h _ => (h rfl).elim, fun h _ => (by cases h), fun h _ => (h rfl).elim⟩
    | move n₂ p₂ q₂ c₂ =>
      cases w with
      | seed => exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim, fun _ h => (by cases h)⟩
      | move n₃ p₃ q₃ c₃ => exact hmove n₁ p₁ q₁ c₁ n₂ p₂ q₂ c₂ n₃ p₃ q₃ c₃ rfl rfl rfl

/-- Stratified strong induction on maximum term weight `K` proving `OrdTrans`, `RightAbsorb`,
and `SubBounds` simultaneously for all `SExpr`s — with **zero** `Ordinal` or `Cardinal` constants! -/
theorem scmpExpr_order_all (K : ℕ) :
    (∀ u v w : SExpr, u.wt < K → v.wt < K → w.wt < K →
      OrdTrans (scmpExpr u v) (scmpExpr v w) (scmpExpr u w)) ∧
    (∀ (x : SExpr) (n : ℕ) (p q : SExpr) (c : SCnf),
      x.wt < K → (SExpr.move n p q c).wt < K → RightAbsorb x n p q c) ∧
    (∀ (n : ℕ) (p q : SExpr) (c : SCnf),
      (SExpr.move n p q c).wt < K → SubBounds n p q c) := by
  induction K with
  | zero =>
    exact ⟨fun _ _ _ h _ _ => (Nat.not_lt_zero _ h).elim,
           fun _ _ _ _ _ h _ => (Nat.not_lt_zero _ h).elim,
           fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ K ih =>
    obtain ⟨ihT, ihAbs, ihSub⟩ := ih
    -- Stage 1: `RightAbsorb x n p q c` for `x.wt < K` and `(move n p q c).wt < K + 1`
    have stage1 : ∀ M, ∀ (x : SExpr) (n : ℕ) (p q : SExpr) (c : SCnf),
        x.wt < M → x.wt < K → (SExpr.move n p q c).wt < K + 1 → RightAbsorb x n p q c := by
      intro M
      induction M with
      | zero => intro _ _ _ _ _ h; exact (Nat.not_lt_zero _ h).elim
      | succ M ihM =>
        intro x n p q c hxM hxK huK
        exact rightAbsorb_step
          (fun n' p' q' c' heq => ihSub n' p' q' c' (heq ▸ hxK))
          (fun x' hx' => ihM x' n p q c (by omega) (by omega) huK)
          (fun a b ha hb => ⟨ihT a x b (by omega) hxK (by omega),
                             ihT b x a (by omega) hxK (by omega)⟩)
    -- Stage 2: `SubBounds n p q c` for `(move n p q c).wt < K + 1`
    have stage2 : ∀ (n : ℕ) (p q : SExpr) (c : SCnf),
        (SExpr.move n p q c).wt < K + 1 → SubBounds n p q c := by
      intro n p q c huK
      have hpK : p.wt < K := by simp [SExpr.wt] at huK; omega
      have hqK : q.wt < K := by simp [SExpr.wt] at huK; omega
      have hP := stage1 K p n p q c hpK hpK huK
      have hQ := stage1 K q n p q c hqK hqK huK
      refine ⟨hP.1 (by rw [scmpExpr_refl]; decide),
              hQ.2.1 (by rw [scmpExpr_refl]; decide),
              fun hcne => hQ.2.2.2.1 (scmpExpr_refl q) hcne, ?_⟩
      cases c with
      | nil => simp
      | cons hd rest =>
        obtain ⟨o, e⟩ := hd
        cases o with
        | none => simp
        | some a =>
          have haK : a.wt < K := by simp [SExpr.wt, scnfWt] at huK; omega
          have hA := stage1 K a n p q ((some a, e) :: rest) haK haK huK
          rw [scmpCnfExpr_some]
          by_cases hpos : scmpNote .zero e = .lt
          · have hbt : (scmpNote .zero e == .lt) = true := by simp [hpos]
            have hlt : scmpExpr a (.move n p q ((some a, e) :: rest)) = .lt :=
              hA.2.2.2.2.2 (by rw [scmpCnfExpr_some, scmpExpr_refl]; simp [hbt])
            rw [hlt]; simp
          · cases rest with
            | nil =>
              have hle : scmpExpr a (.move n p q [(some a, e)]) ≠ .gt :=
                hA.2.2.2.2.1 (by
                  rw [scmpCnfExpr_some, scmpExpr_refl]
                  have hbf : (scmpNote .zero e == .lt) = false := by
                    cases he : scmpNote .zero e <;> simp_all
                  simp [hbf])
              cases ha : scmpExpr a (.move n p q [(some a, e)]) with
              | lt => simp
              | gt => exact (hle ha).elim
              | eq =>
                have hbf : (scmpNote .zero e == .lt) = false := by
                  cases he : scmpNote .zero e <;> simp_all
                simp [hbf]
            | cons hd2 rest2 =>
              have hlt : scmpExpr a (.move n p q ((some a, e) :: hd2 :: rest2)) = .lt :=
                hA.2.2.2.2.2 (by
                  rw [scmpCnfExpr_some, scmpExpr_refl]
                  dsimp only; split <;> rfl)
              rw [hlt]; simp
    -- Stage 3: `OrdTrans u v w` for `u.wt < K`, `v.wt < K + 1`, `w.wt < K`
    have stage3 : ∀ S, ∀ u v w : SExpr,
        u.wt + w.wt < S → u.wt < K → v.wt < K + 1 → w.wt < K →
        OrdTrans (scmpExpr u v) (scmpExpr v w) (scmpExpr u w) := by
      intro S
      induction S with
      | zero => intro _ _ _ h; exact (Nat.not_lt_zero _ h).elim
      | succ S ihS =>
        intro u v w hS huK hvK hwK
        apply ordTrans_seed_cases u v w
        intro n₁ p₁ q₁ c₁ n₂ p₂ q₂ c₂ n₃ p₃ q₃ c₃ hequ heqv heqw
        subst hequ; subst heqv; subst heqw
        exact ordTrans_move_step
          (ihAbs _ n₃ p₃ q₃ c₃ huK hwK)
          (ihAbs _ n₁ p₁ q₁ c₁ hwK huK)
          (fun a ha => ⟨ihS a _ _ (by omega) (by omega) hvK hwK,
                        ihS _ _ a (by omega) hwK hvK (by omega)⟩)
          (fun c hc => ⟨ihS _ _ c (by omega) huK hvK (by omega),
                        ihS c _ _ (by omega) (by omega) hvK huK⟩)
          (fun a b c ha hb hc => ⟨ihT a b c (by omega) (by omega) (by omega),
                                  ihT c b a (by omega) (by omega) (by omega)⟩)
    -- Stage 4: `RightAbsorb x n p q c` for `x.wt < K + 1` and `(move n p q c).wt < K + 1`
    have stage4 : ∀ (x : SExpr) (n : ℕ) (p q : SExpr) (c : SCnf),
        x.wt < K + 1 → (SExpr.move n p q c).wt < K + 1 → RightAbsorb x n p q c := by
      intro x n p q c hxK huK
      exact rightAbsorb_step
        (fun n' p' q' c' heq => stage2 n' p' q' c' (heq ▸ hxK))
        (fun x' hx' => stage1 K x' n p q c (by omega) (by omega) huK)
        (fun a b ha hb => ⟨stage3 (a.wt + b.wt + 1) a x b (Nat.lt_succ_self _) (by omega) hxK (by omega),
                           stage3 (b.wt + a.wt + 1) b x a (Nat.lt_succ_self _) (by omega) hxK (by omega)⟩)
    -- Stage 5: `OrdTrans u v w` for ALL `u.wt < K + 1`, `v.wt < K + 1`, `w.wt < K + 1`
    have stage5 : ∀ S, ∀ u v w : SExpr,
        u.wt + v.wt + w.wt < S → u.wt < K + 1 → v.wt < K + 1 → w.wt < K + 1 →
        OrdTrans (scmpExpr u v) (scmpExpr v w) (scmpExpr u w) := by
      intro S
      induction S with
      | zero => intro _ _ _ h; exact (Nat.not_lt_zero _ h).elim
      | succ S ihS =>
        intro u v w hS huK hvK hwK
        apply ordTrans_seed_cases u v w
        intro n₁ p₁ q₁ c₁ n₂ p₂ q₂ c₂ n₃ p₃ q₃ c₃ hequ heqv heqw
        subst hequ; subst heqv; subst heqw
        exact ordTrans_move_step
          (stage4 _ n₃ p₃ q₃ c₃ huK hwK)
          (stage4 _ n₁ p₁ q₁ c₁ hwK huK)
          (fun a ha => ⟨ihS a _ _ (by omega) (by omega) hvK hwK,
                        ihS _ _ a (by omega) hwK hvK (by omega)⟩)
          (fun c hc => ⟨ihS _ _ c (by omega) huK hvK (by omega),
                        ihS c _ _ (by omega) (by omega) hvK huK⟩)
          (fun a b c ha hb hc => ⟨ihS a b c (by omega) (by omega) (by omega) (by omega),
                                  ihS c b a (by omega) (by omega) (by omega) (by omega)⟩)
    exact ⟨fun u v w hu hv hw => stage5 (u.wt + v.wt + w.wt + 1) u v w (Nat.lt_succ_self _) hu hv hw,
           stage4, stage2⟩

/-! ## Part 5: Public syntactic order API (`scmpExpr`, `scmpCnf`, monotonicity, congruence) -/

theorem scmpExpr_ordTrans (u v w : SExpr) :
    OrdTrans (scmpExpr u v) (scmpExpr v w) (scmpExpr u w) :=
  (scmpExpr_order_all (u.wt + v.wt + w.wt + 1)).1 u v w (by omega) (by omega) (by omega)

theorem scmpExpr_trans_le {u v w : SExpr}
    (h1 : scmpExpr u v ≠ .gt) (h2 : scmpExpr v w ≠ .gt) : scmpExpr u w ≠ .gt :=
  (scmpExpr_ordTrans u v w).1 h1 h2

theorem scmpExpr_lt_of_lt_le {u v w : SExpr}
    (h1 : scmpExpr u v = .lt) (h2 : scmpExpr v w ≠ .gt) : scmpExpr u w = .lt :=
  (scmpExpr_ordTrans u v w).2.1 h1 h2

theorem scmpExpr_lt_of_le_lt {u v w : SExpr}
    (h1 : scmpExpr u v ≠ .gt) (h2 : scmpExpr v w = .lt) : scmpExpr u w = .lt :=
  (scmpExpr_ordTrans u v w).2.2 h1 h2

theorem scmpExpr_trans_lt {u v w : SExpr}
    (h1 : scmpExpr u v = .lt) (h2 : scmpExpr v w = .lt) : scmpExpr u w = .lt :=
  scmpExpr_lt_of_lt_le h1 (by rw [h2]; decide)

theorem scmpExpr_trans_eq {u v w : SExpr}
    (h1 : scmpExpr u v = .eq) (h2 : scmpExpr v w = .eq) : scmpExpr u w = .eq := by
  have x1 := scmpExpr_trans_le (by rw [h1]; decide) (by rw [h2]; decide)
  have x2 := scmpExpr_trans_le (by rw [scmpExpr_eq_symm h2]; decide)
    (by rw [scmpExpr_eq_symm h1]; decide)
  rw [scmpExpr_swap w u] at x2
  cases hx : scmpExpr u w <;> simp_all

theorem scmpExpr_congr {u u' v v' : SExpr}
    (hu : scmpExpr u u' = .eq) (hv : scmpExpr v v' = .eq) :
    scmpExpr u v = scmpExpr u' v' := by
  cases h : scmpExpr u v with
  | lt =>
    exact (scmpExpr_lt_of_le_lt (by rw [scmpExpr_eq_symm hu]; decide)
      (scmpExpr_lt_of_lt_le h (by rw [hv]; decide))).symm
  | eq =>
    exact (scmpExpr_trans_eq (scmpExpr_eq_symm hu) (scmpExpr_trans_eq h hv)).symm
  | gt =>
    have hlt : scmpExpr v u = .lt := scmpExpr_gt_iff.mp h
    have hlt' : scmpExpr v' u' = .lt :=
      scmpExpr_lt_of_le_lt (by rw [scmpExpr_eq_symm hv]; decide)
        (scmpExpr_lt_of_lt_le hlt (by rw [hu]; decide))
    exact (scmpExpr_gt_iff.mpr hlt').symm

theorem scmpExpr_rightAbsorb (x : SExpr) (n : ℕ) (p q : SExpr) (c : SCnf) :
    RightAbsorb x n p q c :=
  (scmpExpr_order_all (x.wt + (SExpr.move n p q c).wt + 1)).2.1 x n p q c (by omega) (by omega)

theorem scmpExpr_subBounds (n : ℕ) (p q : SExpr) (c : SCnf) :
    SubBounds n p q c :=
  (scmpExpr_order_all ((SExpr.move n p q c).wt + 1)).2.2 n p q c (by omega)

theorem scmpCnf_ordTrans (c₁ c₂ c₃ : SCnf) :
    OrdTrans (scmpCnf c₁ c₂) (scmpCnf c₂ c₃) (scmpCnf c₁ c₃) :=
  scmpCnf_trans_aux (M := scnfWt c₁ + scnfWt c₂ + scnfWt c₃ + 1)
    (fun u v w _ => scmpExpr_ordTrans u v w) c₁ c₂ c₃ (Nat.lt_succ_self _)

theorem scmpCnf_trans_le {c₁ c₂ c₃ : SCnf}
    (h1 : scmpCnf c₁ c₂ ≠ .gt) (h2 : scmpCnf c₂ c₃ ≠ .gt) : scmpCnf c₁ c₃ ≠ .gt :=
  (scmpCnf_ordTrans c₁ c₂ c₃).1 h1 h2

theorem scmpCnf_lt_of_lt_le {c₁ c₂ c₃ : SCnf}
    (h1 : scmpCnf c₁ c₂ = .lt) (h2 : scmpCnf c₂ c₃ ≠ .gt) : scmpCnf c₁ c₃ = .lt :=
  (scmpCnf_ordTrans c₁ c₂ c₃).2.1 h1 h2

theorem scmpCnf_lt_of_le_lt {c₁ c₂ c₃ : SCnf}
    (h1 : scmpCnf c₁ c₂ ≠ .gt) (h2 : scmpCnf c₂ c₃ = .lt) : scmpCnf c₁ c₃ = .lt :=
  (scmpCnf_ordTrans c₁ c₂ c₃).2.2 h1 h2

theorem scmpCnf_trans_eq {c₁ c₂ c₃ : SCnf}
    (h1 : scmpCnf c₁ c₂ = .eq) (h2 : scmpCnf c₂ c₃ = .eq) : scmpCnf c₁ c₃ = .eq := by
  have x1 := scmpCnf_trans_le (by rw [h1]; decide) (by rw [h2]; decide)
  have x2 := scmpCnf_trans_le (by rw [scmpCnf_eq_symm h2]; decide)
    (by rw [scmpCnf_eq_symm h1]; decide)
  rw [scmpCnf_swap c₃ c₁] at x2
  cases hx : scmpCnf c₁ c₃ <;> simp_all

theorem scmpCnf_congr {c₁ c₁' c₂ c₂' : SCnf}
    (h1 : scmpCnf c₁ c₁' = .eq) (h2 : scmpCnf c₂ c₂' = .eq) :
    scmpCnf c₁ c₂ = scmpCnf c₁' c₂' := by
  cases h : scmpCnf c₁ c₂ with
  | lt =>
    exact (scmpCnf_lt_of_le_lt (by rw [scmpCnf_eq_symm h1]; decide)
      (scmpCnf_lt_of_lt_le h (by rw [h2]; decide))).symm
  | eq =>
    exact (scmpCnf_trans_eq (scmpCnf_eq_symm h1) (scmpCnf_trans_eq h h2)).symm
  | gt =>
    have hlt : scmpCnf c₂ c₁ = .lt := scmpCnf_gt_iff.mp h
    have hlt' : scmpCnf c₂' c₁' = .lt :=
      scmpCnf_lt_of_le_lt (by rw [scmpCnf_eq_symm h2]; decide)
        (scmpCnf_lt_of_lt_le hlt (by rw [h1]; decide))
    exact (scmpCnf_gt_iff.mpr hlt').symm

theorem scmpCnfExpr_trans_le_right {c : SCnf} {v w : SExpr}
    (h1 : scmpCnfExpr c v ≠ .gt) (h2 : scmpExpr v w ≠ .gt) : scmpCnfExpr c w ≠ .gt := by
  rw [scmpCnfExpr_eq_scmpCnf] at h1 ⊢
  refine scmpCnf_trans_le h1 ?_
  rw [scmpCnf_cons_cons]; simp only [scmpOptExp, scmpHead]
  cases hv : scmpExpr v w <;> simp_all [scmpNote_refl]

theorem scmpCnfExpr_trans_le_left {c₁ c₂ : SCnf} {v : SExpr}
    (h1 : scmpCnf c₁ c₂ ≠ .gt) (h2 : scmpCnfExpr c₂ v ≠ .gt) : scmpCnfExpr c₁ v ≠ .gt := by
  rw [scmpCnfExpr_eq_scmpCnf] at h2 ⊢
  exact scmpCnf_trans_le h1 h2

/-- Full monotonicity of `SExpr.move` in all 4 arguments (`stage`, `p`, `q`, `c`). -/
theorem scmpExpr_move_mono {n₁ n₂ : ℕ} {p₁ p₂ q₁ q₂ : SExpr} {c₁ c₂ : SCnf}
    (hn : n₁ ≤ n₂) (hp : scmpExpr p₁ p₂ ≠ .gt) (hq : scmpExpr q₁ q₂ ≠ .gt)
    (hc : scmpCnf c₁ c₂ ≠ .gt) :
    scmpExpr (.move n₁ p₁ q₁ c₁) (.move n₂ p₂ q₂ c₂) ≠ .gt := by
  let v := SExpr.move n₂ p₂ q₂ c₂
  have sub := scmpExpr_subBounds n₂ p₂ q₂ c₂
  have hp1v : scmpExpr p₁ v = .lt := scmpExpr_lt_of_le_lt hp sub.1
  have hq1v : scmpExpr q₁ v ≠ .gt := scmpExpr_trans_le hq sub.2.1
  have hc1v : scmpCnfExpr c₁ v ≠ .gt := scmpCnfExpr_trans_le_left hc sub.2.2.2
  rw [scmpExpr_move]
  by_cases hlt : n₁ < n₂
  · simp only [hlt, ↓reduceIte, hp1v]
    cases hq1 : scmpExpr q₁ v with
    | gt => exact (hq1v hq1).elim
    | lt => exact hc1v
    | eq =>
      cases c₁ with
      | nil => decide
      | cons _ _ =>
        cases c₂ with
        | nil => exact (hc rfl).elim
        | cons _ _ =>
          have hq1_lt : scmpExpr q₁ v = .lt :=
            scmpExpr_lt_of_le_lt hq (sub.2.2.1 (List.cons_ne_nil _ _))
          rw [hq1_lt] at hq1; cases hq1
  · have h21 : ¬ n₂ < n₁ := by omega
    simp only [hlt, h21, ↓reduceIte]
    cases hp12 : scmpExpr p₁ p₂ with
    | gt => exact (hp hp12).elim
    | lt =>
      cases hq1 : scmpExpr q₁ v with
      | gt => exact (hq1v hq1).elim
      | lt => exact hc1v
      | eq =>
        cases c₁ with
        | nil => decide
        | cons _ _ =>
          cases c₂ with
          | nil => exact (hc rfl).elim
          | cons _ _ =>
            have hq1_lt : scmpExpr q₁ v = .lt :=
              scmpExpr_lt_of_le_lt hq (sub.2.2.1 (List.cons_ne_nil _ _))
            rw [hq1_lt] at hq1; cases hq1
    | eq =>
      cases hq12 : scmpExpr q₁ q₂ with
      | gt => exact (hq hq12).elim
      | lt => exact hc1v
      | eq => exact hc

/-- Congruence of `SExpr.move` w.r.t. `scmpExpr` equivalence. -/
theorem scmpExpr_move_congr {n : ℕ} {p₁ p₂ q₁ q₂ : SExpr} {c₁ c₂ : SCnf}
    (hp : scmpExpr p₁ p₂ = .eq) (hq : scmpExpr q₁ q₂ = .eq) (hc : scmpCnf c₁ c₂ = .eq) :
    scmpExpr (.move n p₁ q₁ c₁) (.move n p₂ q₂ c₂) = .eq := by
  have h1 := scmpExpr_move_mono (le_refl n) (by rw [hp]; decide) (by rw [hq]; decide)
    (by rw [hc]; decide)
  have h2 := scmpExpr_move_mono (le_refl n) (by rw [scmpExpr_eq_symm hp]; decide)
    (by rw [scmpExpr_eq_symm hq]; decide) (by rw [scmpCnf_eq_symm hc]; decide)
  rw [scmpExpr_swap (.move n p₂ q₂ c₂) (.move n p₁ q₁ c₁)] at h2
  cases hx : scmpExpr (.move n p₁ q₁ c₁) (.move n p₂ q₂ c₂) <;> simp_all

end LogicUnity.CrossRepo.RoadFiniteProof


