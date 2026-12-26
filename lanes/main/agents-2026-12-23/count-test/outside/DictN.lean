import CodeN

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The stage given by the task `tsk D`, read in ℕ**: its points, order, relations 1 and 2 are those of the data D, by the codes `cq` of the points and `cl` of the lists. These are the first lemmas for
`RunN`. -/
namespace QiOutside

open Pat
open LogicUnity.CoreTwo hiding sgl
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open Item1SchemaChallenge

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The stage of D. -/
noncomputable abbrev sD (D : Data) : Sr ℕ := stS (M := fullModel) (emS fullModel) (tsk D)

section
variable {D : Data}

theorem sD_lt (nd : D.pts.Nodup) (x y : ℕ) : (sD D).lt x y ↔ ∃ p ∈ D.pts, ∃ q ∈ D.pts, p < q ∧ x = cq p ∧ y = cq q := by
  constructor
  · rintro ⟨h, h1, h2⟩
    rw [cp0] at h1 h2
    rcases h with (h | ⟨h, -⟩) | ⟨-, h⟩ | ⟨-, h⟩ | h
    · exact h.elim
    · exact h.elim
    · rcases h with h | ⟨h, -⟩ <;> exact h.elim
    · rcases h with h | h | ⟨h, -⟩
      · exact absurd (h.trans (cp0 D)) h2
      · exact h.elim
      · exact h.elim
    · rw [ops_full] at h; exact (tk_ql nd x y).1 h
  · rintro ⟨p, hp, q, hq, h, rfl, rfl⟩; exact st_lt D hp hq h

theorem sD_lt' (nd : D.pts.Nodup) {p q : ℚ} (hp : p ∈ D.pts) (hq : q ∈ D.pts) : (sD D).lt (cq p) (cq q) ↔ p < q :=
  ⟨fun h => by obtain ⟨p', -, q', -, h, e, e'⟩ := (sD_lt nd _ _).1 h; rwa [cq_inj.1 e, cq_inj.1 e'], st_lt D hp hq⟩

theorem sD_R2 (x y : ℕ) : (sD D).R2 x y ↔ ∃ p ∈ D.g2, x = cq p.1 ∧ y = cq p.2 := by
  constructor
  · rintro ⟨h, h1, h2⟩
    rcases h with (h | ⟨-, h, -⟩) | ⟨-, z, -, h⟩ | h
    · exact h.elim
    · exact h.elim
    · rw [ops_full] at h; exact absurd h (tk_px D _ _)
    · rw [ops_full] at h; exact (tk_p2 D x y).1 h
  · rintro ⟨p, hp, rfl, rfl⟩
    refine ⟨.inr (.inr ?_), ?_, ?_⟩
    · rw [ops_full]; exact (tk_p2 D _ _).2 ⟨p, hp, rfl, rfl⟩
    · rw [cp0]; exact cq_ne _
    · rw [cp0]; exact cq_ne _
theorem sD_R2' (p q : ℚ) : (sD D).R2 (cq p) (cq q) ↔ (p, q) ∈ D.g2 := by
  rw [sD_R2]
  exact ⟨fun ⟨r, hr, e, e'⟩ => by rw [cq_inj.1 e, cq_inj.1 e']; exact hr, fun h => ⟨_, h, rfl, rfl⟩⟩

theorem sD_G (x : ℕ) : ¬ (sD D).G x := by
  rintro ⟨h | h, g⟩
  · exact h
  · exact g h

/-- The lists of points of D, in the lexicographic order of a relation that is the order on the codes. -/
theorem LL_cl {r : ℕ → ℕ → Prop} {l l' : List ℚ} (h : ∀ p ∈ l, ∀ q ∈ l', r (cq p) (cq q) ↔ p < q) : LL (o := instOpsNat) r (cl l) (cl l') ↔ l < l' := by
  have gd : ∀ (l : List ℚ) j, j < l.length → QiOutside.gt (cl l) j = cq (l.getD j 0) := fun l j hj => by rw [gt_cl l j hj, List.getD_eq_getElem _ _ hj]
  have mm : ∀ (l : List ℚ) j, j < l.length → l.getD j 0 ∈ l := fun l j hj => by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  rw [Pat.lex_iff (0 : ℚ)]
  have sh : LL (o := instOpsNat) r (cl l) (cl l') ↔ ∃ i, (∀ j, j < i → QiOutside.gt (cl l) j = QiOutside.gt (cl l') j) ∧ i < ln (cl l') ∧ (i = ln (cl l) ∨ (i < ln (cl l) ∧ r (QiOutside.gt (cl l) i) (QiOutside.gt (cl l') i))) := Iff.rfl
  rw [sh, ln_cl, ln_cl]
  refine exists_congr fun i => ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩ <;> have hi : i ≤ l.length := h3.elim (fun e => e.le) fun e => e.1.le
  · refine ⟨fun j hj => ?_, h2, h3.imp_right fun ⟨h3, h4⟩ => ⟨h3, ?_⟩⟩
    · have := h1 j hj; rw [gd _ j (hj.trans_le hi), gd _ j (hj.trans h2)] at this; exact cq_inj.1 this
    · rw [gd _ i h3, gd _ i h2] at h4; exact (h _ (mm _ _ h3) _ (mm _ _ h2)).1 h4
  · refine ⟨fun j hj => ?_, h2, h3.imp_right fun ⟨h3, h4⟩ => ⟨h3, ?_⟩⟩
    · rw [gd _ j (hj.trans_le hi), gd _ j (hj.trans h2), h1 j hj]
    · rw [gd _ i h3, gd _ i h2]; exact (h _ (mm _ _ h3) _ (mm _ _ h2)).2 h4
theorem LE_cl {r : ℕ → ℕ → Prop} {l l' : List ℚ} (h : ∀ p ∈ l, ∀ q ∈ l', r (cq p) (cq q) ↔ p < q) : LE (o := instOpsNat) r (cl l) (cl l') ↔ l ≤ l' := by
  rw [le_iff_eq_or_lt, ← LL_cl h]; exact or_congr cl_inj Iff.rfl
theorem cl_sg (q : ℚ) : sgl (cq q) = cl [q] := rfl
theorem cl_ex (c : ℕ) (h : ∀ i, i < ln c → ∃ q ∈ D.pts, QiOutside.gt c i = cq q) : ∃ l : List ℚ, c = cl l ∧ ∀ q ∈ l, q ∈ D.pts := by
  have g : ∀ x ∈ L c, ∃ q ∈ D.pts, cq q = x := fun x hx => by
    obtain ⟨i, hi, e⟩ := me_iff.1 (show me x c from hx)
    obtain ⟨q, hq, e'⟩ := h i hi
    exact ⟨q, hq, e'.symm.trans e⟩
  obtain ⟨l, hl, e⟩ : ∃ l : List ℚ, (∀ q ∈ l, q ∈ D.pts) ∧ l.map cq = L c := by
    generalize L c = m at g
    induction m with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons a m ih =>
      obtain ⟨l, h1, h2⟩ := ih fun x hx => g x (List.mem_cons_of_mem _ hx)
      obtain ⟨q, hq, e⟩ := g a (List.mem_cons_self ..)
      exact ⟨q :: l, List.forall_mem_cons.2 ⟨hq, h1⟩, by rw [List.map_cons, h2, e]⟩
  exact ⟨l, (Denumerable.eqv (List ℕ)).symm.injective (show L c = L (cl l) by rw [L_cl, e]), hl⟩

theorem PT_cl (nd : D.pts.Nodup) (l : List ℚ) : PT (o := instOpsNat) (sD D) (cl l) ↔ (∀ q ∈ l, q ∈ D.pts) ∧ l.Pairwise (· ≥ ·) := by
  have sh : PT (o := instOpsNat) (sD D) (cl l) ↔ (∀ i, i < ln (cl l) → (sD D).E (QiOutside.gt (cl l) i)) ∧ ∀ i j, j < ln (cl l) → i < j → QiOutside.gt (cl l) j = QiOutside.gt (cl l) i ∨
      (sD D).lt (QiOutside.gt (cl l) j) (QiOutside.gt (cl l) i) := Iff.rfl
  rw [sh, ln_cl, List.pairwise_iff_getElem]
  constructor
  · rintro ⟨h1, h2⟩
    have m : ∀ q ∈ l, q ∈ D.pts := fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
      have := h1 i hi; rw [gt_cl _ _ hi, st_E] at this
      obtain ⟨q, hq, e⟩ := this; rw [cq_inj.1 e]; exact hq
    refine ⟨m, fun i j hi hj hij => ?_⟩
    have := h2 i j hj hij
    rw [gt_cl _ _ hi, gt_cl _ _ hj, sD_lt' nd (m _ (List.getElem_mem hj)) (m _ (List.getElem_mem hi))] at this
    exact this.elim (fun e => (cq_inj.1 e).le) fun e => e.le
  · rintro ⟨m, h⟩
    refine ⟨fun i hi => by rw [gt_cl _ _ hi, st_E]; exact ⟨_, m _ (List.getElem_mem hi), rfl⟩, fun i j hj hij => ?_⟩
    rw [gt_cl _ _ (hij.trans hj), gt_cl _ _ hj, sD_lt' nd (m _ (List.getElem_mem _)) (m _ (List.getElem_mem _))]
    exact (h i j (hij.trans hj) hj hij).lt_or_eq.elim .inr fun e => .inl (congrArg cq e)
end

#print axioms LL_cl
#print axioms PT_cl
end QiOutside
