import GenM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The stages of the free extension.** -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K : Sr (Num M)} {V Q x y l : Num M}

/-! ### 1. The structure V above N, uniformly in V -/

/-- A family of structures, given by sets. -/
structure Dn3 (S : Num M → Sr (Num M)) : Prop where
  E : Dn₂ fun V x => (S V).E x
  lt : Dn₃ fun V x y => (S V).lt x y
  R1 : Dn₃ fun V x y => (S V).R1 x y
  R2 : Dn₃ fun V x y => (S V).R2 x y
  G : Dn₂ fun V x => (S V).G x

theorem dn3_LL {r : Num M → Num M → Num M → Prop} (h : Dn₃ r) : Dn₃ fun V l l' => LL (r V) l l' := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  unfold LL; dn
theorem dn3_LE {r : Num M → Num M → Num M → Prop} (h : Dn₃ r) : Dn₃ fun V l l' => Pat.LE (r V) l l' := by
  have a := dn3_LL h
  obtain ⟨s, hs⟩ : ∃ s : Num M → Num M → Num M → Prop, s = fun V l l' => LL (r V) l l' := ⟨_, rfl⟩
  have a : Dn₃ s := hs ▸ a
  have : Dn₃ fun V l l' => l = l' ∨ s V l l' := by dn
  subst hs; exact this
theorem dn3_PT {e : Num M → Num M → Prop} {r : Num M → Num M → Num M → Prop} (h : Dn₂ e) (h' : Dn₃ r) :
    Dn₂ fun V l => (∀ i, Ops.lt i (Ops.ln l) → e V (Ops.gt l i)) ∧ ∀ i j, Ops.lt j (Ops.ln l) → Ops.lt i j → Ops.gt l j = Ops.gt l i ∨ r V (Ops.gt l j) (Ops.gt l i) := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  dn

/-- The insertion of V into the structure number V of a family. -/
theorem Dn3.ins {S : Num M → Sr (Num M)} (h : Dn3 S) : Dn3 fun V => Ins (S V) V := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  have a4 := dn_mem (M := M); have a5 := dt_pr (M := M); have a6 := dt_sg (M := M)
  have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1; have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4; have c5 := dt_cp (M := M) 5
  have W : Dn₂ (nw (α := Num M)) := by show Dn₂ fun V x : Num M => nw V x; unfold nw; dn
  have qL : Dn₃ (ql (α := Num M)) := by show Dn₃ fun V x y : Num M => ql V x y; unfold ql; dn
  have P1 : Dn₃ (p1 (α := Num M)) := by show Dn₃ fun V x t : Num M => p1 V x t; unfold p1; dn
  have P2 : Dn₃ (p2 (α := Num M)) := by show Dn₃ fun V x t : Num M => p2 V x t; unfold p2; dn
  have PX : Dn₃ (px (α := Num M)) := by show Dn₃ fun V x t : Num M => px V x t; unfold px; dn
  have MU : Dn₂ (mu (α := Num M)) := by show Dn₂ fun V x : Num M => mu V x; unfold mu; dn
  generalize he : (fun V x => (S V).E x) = e at h1
  generalize hl : (fun V x y => (S V).lt x y) = l at h2
  generalize hr : (fun V x y => (S V).R1 x y) = r at h3
  generalize hs : (fun V x y => (S V).R2 x y) = s at h4
  have IE : Dn₂ fun V x => e V x ∨ nw V x := by dn
  have IL : Dn₃ fun V x y => l V x y ∨ (nw V y ∧ l V x (Ops.cp 0 V)) ∨ (nw V x ∧ (y = Ops.cp 0 V ∨ l V (Ops.cp 0 V) y)) ∨ ql V x y := by dn
  have ILL := dn3_LL IL
  have ILE := dn3_LE IL
  have IP := dn3_PT IE IL
  have I2 : Dn₃ fun V x y => s V x y ∨ (nw V y ∧ ∃ z, (z = x ∨ s V x z) ∧ px V z y) ∨ p2 V x y := by dn
  have I1 : ∀ {p : Num M → Num M → Prop} {q u : Num M → Num M → Num M → Prop}, Dn₂ p → Dn₃ q → Dn₃ u → Dn₃ fun V x l => p V l ∧ q V (Ops.sg x) l ∧ ((e V x ∧ ∃ t, r V x t ∧ u V l t) ∨
      (nw V x ∧ ((∃ t, p1 V x t ∧ u V l t) ∨ (mu V x ∧ (u V l (Ops.sg (Ops.cp 0 V)) ∨ ∃ t, r V (Ops.cp 0 V) t ∧ u V l t))))) := by
    intro p q u hp hq hu; dn
  have I1 := I1 IP ILL ILE
  subst he hl hr hs
  exact ⟨IE, IL, I1, I2, h5⟩

theorem dn3_st (hN : DnS N) : Dn3 (stS N) := by
  have hi := dn_hi hN
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  have a6 := dt_sg (M := M); have c0 := dt_cp (M := M) 0
  have hJ : Dn3 fun V => topS N (Hi N) (Ops.cp 0 V) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hN
    have JE : Dn₂ fun V x => N.E x ∨ x = Ops.cp 0 V := by dn
    have JL : Dn₃ fun V x y => N.lt x y ∨ (N.E x ∧ y = Ops.cp 0 V) := by dn
    have JLL := dn3_LL JL
    have JP := dn3_PT JE JL
    have H : Dn₂ (hd (M := M)) := by show Dn₂ fun l e : Num M => hd l e; unfold hd; dn
    have J1 : ∀ {p : Num M → Num M → Prop} {q : Num M → Num M → Num M → Prop}, Dn₂ p → Dn₃ q →
        Dn₃ fun V x l => N.R1 x l ∨ ((N.G x ∨ x = Ops.cp 0 V) ∧ hd l (Ops.cp 0 V) ∧ p V l ∧ q V (Ops.sg x) l) := by intro p q hp hq; dn
    refine ⟨JE, JL, J1 JP JLL, ?_, ?_⟩
    · show Dn₃ fun V x y => N.R2 x y ∨ (y = Ops.cp 0 V ∧ Hi N x); dn
    · show Dn₂ fun V x => N.G x ∨ x = Ops.cp 0 V; dn
  obtain ⟨h1, h2, h3, h4, h5⟩ := hJ.ins
  have D : ∀ {e g : Num M → Num M → Prop} {l r s : Num M → Num M → Num M → Prop}, Dn₂ e → Dn₃ l → Dn₃ r → Dn₃ s → Dn₂ g →
      (Dn₂ fun V x => e V x ∧ ¬ x = Ops.cp 0 V) ∧ (Dn₃ fun V x y => l V x y ∧ ¬ x = Ops.cp 0 V ∧ ¬ y = Ops.cp 0 V) ∧
      (Dn₃ fun V x l => r V x l ∧ ¬ x = Ops.cp 0 V ∧ ∀ i, Ops.lt i (Ops.ln l) → ¬ Ops.gt l i = Ops.cp 0 V) ∧
      (Dn₃ fun V x y => s V x y ∧ ¬ x = Ops.cp 0 V ∧ ¬ y = Ops.cp 0 V) ∧ Dn₂ fun V x => g V x ∧ ¬ x = Ops.cp 0 V := by
    intro e g l r s he hl hr hs hg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dn
  obtain ⟨d1, d2, d3, d4, d5⟩ := D h1 h2 h3 h4 h5
  exact ⟨d1, d2, d3, d4, d5⟩

#print axioms dn3_st
end QiOutside
