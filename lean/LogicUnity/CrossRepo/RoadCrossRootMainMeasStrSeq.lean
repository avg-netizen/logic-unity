import LogicUnity.CrossRepo.RoadCrossRootMainMeasStrCopy

/-!
# Descending sequences of copies

* `tup_pat`: for every m there is a pattern whose copies along X contain the increasing m-tuples of X, with the same pointwise order, for every linear order X.
  With `le_all` (a copy is determined by its seeds and marks) descending sequences of copies are the same as descending sequences of increasing tuples of X and of numbers.
* `Blk c`: for a colouring c : ℕ → C, the sum over the colours i of the order: the numbers of colour i, larger numbers first, and one element above them.
  `blk_wf`: **if C is a well-order and every colour is used finitely often, `Blk c` is a well-order.**
* `pig`: **for every c : ℕ → Fin m there is a strictly descending sequence of copies of one pattern along `Blk c`**, computed from c.

Together: if no pattern has an infinite descending sequence of copies along a well-order, then every colouring of ℕ with m colours uses a colour infinitely often. In Lean both sides are true; the
point is that the step from the one to the other uses only computable definitions.
-/

namespace LogicUnity.CrossRepo.MainMeasStr
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainMeasShe
open LogicUnity.CrossRepo.MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem seed_tup (m : ℕ) : ∃ (D : Dat) (y : Fin D.1 → (plus r h).Iter (Fin m)) (s : Fin m → Fin D.1), Ax D ∧ CopY r h D y ∧ ∀ j, y (s j) = pt r h [(some j, [])] := by
  obtain ⟨n, y, s, hy, C, e, -⟩ := in_hull r h fun j : Fin m => pt r h [(some j, [])]
  exact ⟨typ r h y, y, s, (ax_iff _).mpr (cp_typ r h hy (cl_cls r h true C)), typ_copy r h y, fun j => (congrFun e j).symm⟩

/-- **A pattern for the increasing m-tuples.** -/
theorem tup_pat (m : ℕ) : ∃ D, Ax D ∧ ∀ (X : Type v) [LinearOrder X], ∃ F : (Fin m → X) → Fin D.1 → (plus r h).Iter X,
    ∀ f g : Fin m → X, StrictMono f → StrictMono g → CopY r h D (F f) ∧ (F f ≤ F g ↔ f ≤ g) := by
  obtain ⟨D, y, s, Q, cy, e⟩ := seed_tup r h m
  refine ⟨D, Q, fun X _ => ⟨fun f => shf r h r h f ∘ y, fun f g hf hg => ⟨(shf_copy r h r h hf D y).mpr cy, ?_⟩⟩⟩
  have cf := (shf_copy r h r h hf D y).mpr cy
  have cg := (shf_copy r h r h hg D y).mpr cy
  have at_s {f : Fin m → X} (hf : StrictMono f) (j) : shf r h r h f (y (s j)) = pt r h [(some (f j), [])] := by
    rw [e j, shf_pt r h r h hf]; rfl
  constructor
  · intro H j
    have := H (s j)
    simp only [Function.comp] at this
    rw [at_s hf, at_s hg] at this
    exact not_lt.mp fun l => absurd (seed_lt' r h l) (not_lt.mpr this)
  · intro H
    obtain ⟨z, o, A⟩ := Q.2
    refine le_all r h A (copy_fs r h Q.1.canon Q.1 cf).2 (copy_fs r h Q.1.canon Q.1 cg).2 (fun p sp => ?_) fun p mp => ?_
    · obtain ⟨b, eb⟩ := seeds_of r h A (copy_fs r h Q.1.canon Q.1 cy).2 sp
      simp only [Function.comp]
      rw [eb, shf_pt r h r h hf, shf_pt r h r h hg]
      rcases (H b).lt_or_eq with l | l
      · exact (seed_lt' r h l).le
      · exact (congrArg (fun i => pt r h [(some i, [])]) l).le
    · obtain ⟨t, et⟩ : Mark r h (y p) := (iff_of_eq (congrArg (fun R : Fs _ => R.M p) (copy_fs r h Q.1.canon Q.1 cy).2)).mpr mp
      have sp (σ : Fin m → X) (hσ : StrictMono σ) : shf r h r h σ (pow r h t) = pow r h t := shf_pt r h r h hσ _
      simp only [Function.comp]
      rw [et, sp _ hf, sp _ hg]
end

/-- The sum of the reversed colour classes, each with a last element. -/
abbrev Blk {C : Type} [LinearOrder C] (c : ℕ → C) : Type := {p : C ×ₗ WithTop ℕᵒᵈ // ∀ k : ℕ, (ofLex p).2 = ((OrderDual.toDual k : ℕᵒᵈ) : WithTop ℕᵒᵈ) → c k = (ofLex p).1}

theorem blk_wf {C : Type} [LinearOrder C] [WellFoundedLT C] (c : ℕ → C) (H : ∀ i, {k | c k = i}.Finite) : WellFoundedLT (Blk c) := by
  refine ⟨WellFounded.wellFounded_iff_has_min.mpr fun S ne => ?_⟩
  let T : Set C := (fun p : Blk c => (ofLex p.1).1) '' S
  obtain ⟨i, ⟨p0, hp0, e0⟩, mi⟩ := (wellFounded_lt (α := C)).has_min T (ne.image _)
  let B : Set (Blk c) := {p | p ∈ S ∧ (ofLex p.1).1 = i}
  have fB : B.Finite := by
    have f2 : ((fun k : ℕ => ((OrderDual.toDual k : ℕᵒᵈ) : WithTop ℕᵒᵈ)) '' {k | c k = i} ∪ {⊤}).Finite := ((H i).image _).union (finite_singleton _)
    refine Finite.of_finite_image (f := fun p : Blk c => (ofLex p.1).2) (f2.subset ?_) ?_
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      rcases e : (ofLex p.1).2 with _ | k
      · exact .inr e
      · exact .inl ⟨OrderDual.ofDual k, (p.2 _ e).trans hp, e.symm⟩
    · rintro p ⟨-, hp⟩ q ⟨-, hq⟩ e
      exact Subtype.ext (ofLex.injective (Prod.ext (hp.trans hq.symm) e))
  obtain ⟨q, hq, mq⟩ := fB.exists_minimal ⟨p0, hp0, e0⟩
  refine ⟨q, hq.1, fun x hx l => ?_⟩
  rcases Prod.Lex.lt_iff.mp (show q.1 > x.1 from l) with k | ⟨k, -⟩
  · exact mi _ ⟨x, hx, rfl⟩ (hq.2 ▸ k)
  · exact absurd l (not_lt.mpr (mq ⟨hx, k.trans hq.2⟩ (le_of_lt l)))

section
variable {m : ℕ} (c : ℕ → Fin m)

/-- The last number below n of colour i, or the last element of the block. -/
def lst (i : Fin m) : ℕ → WithTop ℕᵒᵈ
  | 0 => ⊤
  | n+1 => if c n = i then ((OrderDual.toDual n : ℕᵒᵈ) : WithTop ℕᵒᵈ) else lst i n

theorem lst_spec (i : Fin m) : ∀ (n k : ℕ), lst c i n = ((OrderDual.toDual k : ℕᵒᵈ) : WithTop ℕᵒᵈ) → c k = i ∧ k < n
  | 0, k, e => absurd e (by simp [lst])
  | n+1, k, e => by
    unfold lst at e
    split_ifs at e with q
    · have : n = k := OrderDual.toDual.injective (WithTop.coe_injective e)
      exact ⟨this ▸ q, by omega⟩
    · have := lst_spec i n k e
      exact ⟨this.1, by omega⟩

/-- The n-th tuple. -/
def pgt (n : ℕ) (i : Fin m) : Blk c := ⟨toLex (i, lst c i n), fun k e => (lst_spec c i n k e).1⟩

theorem pgt_strict (n : ℕ) : StrictMono (pgt c n) := fun _ _ l => Prod.Lex.lt_iff.mpr (.inl l)

theorem pgt_desc (n : ℕ) : pgt c (n+1) < pgt c n := by
  have step : lst c (c n) (n+1) < lst c (c n) n := by
    have e : lst c (c n) (n+1) = ((OrderDual.toDual n : ℕᵒᵈ) : WithTop ℕᵒᵈ) := by simp [lst]
    rw [e]
    rcases q : lst c (c n) n with _ | k
    · exact WithTop.coe_lt_top _
    · exact WithTop.coe_lt_coe.mpr (OrderDual.toDual_lt_toDual.mpr (lst_spec c (c n) n (OrderDual.ofDual k) q).2)
  refine lt_of_le_of_ne (fun i => ?_) fun e => ?_
  · by_cases q : c n = i
    · subst q; exact (Prod.Lex.lt_iff.mpr (.inr ⟨rfl, step⟩) : (pgt c (n+1) (c n)).1 < (pgt c n (c n)).1).le
    · have : lst c i (n+1) = lst c i n := by rw [lst, if_neg q]
      exact (Subtype.ext (by simp only [pgt, this]) : pgt c (n+1) i = pgt c n i).le
  · have := congrArg (fun p : Blk c => (ofLex p.1).2) (congrFun e (c n))
    exact step.ne this

/-- **A descending sequence of copies from a colouring.** -/
theorem pig {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) :
    ∃ D, Ax D ∧ ∃ s : ℕ → Fin D.1 → (plus r h).Iter (Blk c), (∀ n, CopY r h D (s n)) ∧ ∀ n, s (n+1) < s n := by
  obtain ⟨D, A, H⟩ := tup_pat.{u, 0} r h m
  obtain ⟨F, hF⟩ := H (Blk c)
  have P (n) (k) := hF _ _ (pgt_strict c n) (pgt_strict c k)
  refine ⟨D, A, fun n => F (pgt c n), fun n => (P n n).1, fun n => lt_of_le_of_ne ((P _ _).2.mpr (pgt_desc c n).le) fun e => ?_⟩
  exact (pgt_desc c n).not_ge ((P _ _).2.mp e.ge)

end

end LogicUnity.CrossRepo.MainMeasStr
