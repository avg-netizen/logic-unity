import StageM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The recursion for the free extension.** The data of a step are a number τ: d, G, F, U, the points marked for d, and the new names. `Mv` says when data are allowed at
stage n (compare `RoadFree.Move`), `Stp` is one step, `run_ex` gives the sequence of the stages (compare `run`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K : Sr (Num M)} {V Q x y l : Num M}

/-! ### 1. Tools -/

/-- A choice of values, given by sets. -/
theorem skol {R : Num M → Num M → Num M → Prop} (h : Dn₃ R) : ∃ f, Dt₂ f ∧ ∀ a b, (∃ y, R a b y) → R a b (f a b) := by
  classical
  have ls : ∀ a b, (∃ y, R a b y) → ∃ y, R a b y ∧ ∀ z, below z y → ¬ R a b z := fun a b =>
    Dn₁.least (R := fun y => R a b y) (Dn.rel₃ h (.const _ a) (.const _ b) (.last _))
  let f := fun a b => if e : ∃ y, R a b y then (ls a b e).choose else a
  refine ⟨f, ?_, fun a b e => by show R a b (f a b); simp only [f, dif_pos e]; exact (ls a b e).choose_spec.1⟩
  have k : Dn₃ fun a b y => (R a b y ∧ ∀ z, below z y → ¬ R a b z) ∨ ((¬ ∃ y, R a b y) ∧ y = a) := by dn
  refine Dn.congr k fun u => ?_
  show _ ↔ u.2 = f u.1.1.2 u.1.2
  by_cases e : ∃ y, R u.1.1.2 u.1.2 y
  · simp only [f, dif_pos e]
    have s := (ls _ _ e).choose_spec
    generalize (ls _ _ e).choose = c at s
    constructor
    · rintro (g | g)
      · rcases num_tri u.2 c with k | k | k
        · exact absurd g.1 (s.2 _ k)
        · exact k
        · exact absurd s.1 (g.2 _ k)
      · exact absurd e g.1
    · intro g; rw [g]; exact .inl s
  · simp only [f, dif_neg e]
    exact ⟨fun g => g.elim (fun g => absurd ⟨_, g.1⟩ e) fun g => g.2, fun g => .inr ⟨e, g⟩⟩

instance : Arf₁ fun n => n.unpair.1 := arf₁ (Primrec.fst.comp Primrec.unpair).to_comp
/-- The enumeration of the data; each number occurs again and again. -/
noncomputable def en (n : Num M) : Num M := sf₁ M (fun n => n.unpair.1) n
theorem dt_en : Dt₁ (en (M := M)) := dt_sf₁ _
theorem en_fair (t m : Num M) : ∃ n, below m n ∧ en n = t := by
  have : ∀ t m : ℕ, ∃ n, m < n ∧ n.unpair.1 = t := fun t m => ⟨Nat.pair t (m + 1), lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.right_le_pair _ _), by rw [Nat.unpair_pair]⟩
  exact (show ∀ t m : Num M, ∃ n, below m n ∧ sf₁ M (fun n => n.unpair.1) n = t by transfer this) t m

theorem Dn3.comp {S : Num M → Sr (Num M)} (h : Dn3 S) {f : Num M → Num M} (hf : Dt₁ f) : Dn3 fun x => S (f x) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  generalize he : (fun V x => (S V).E x) = e at h1
  generalize hl : (fun V x y => (S V).lt x y) = l at h2
  generalize hr : (fun V x y => (S V).R1 x y) = r at h3
  generalize hs : (fun V x y => (S V).R2 x y) = s at h4
  generalize hg : (fun V x => (S V).G x) = g at h5
  have a1 : Dn₂ fun z x => e (f z) x := by dn
  have a2 : Dn₃ fun z x y => l (f z) x y := by dn
  have a3 : Dn₃ fun z x y => r (f z) x y := by dn
  have a4 : Dn₃ fun z x y => s (f z) x y := by dn
  have a5 : Dn₂ fun z x => g (f z) x := by dn
  subst he hl hr hs hg
  exact ⟨a1, a2, a3, a4, a5⟩
theorem Dn3.at {S : Num M → Sr (Num M)} (h : Dn3 S) (a : Num M) : DnS (S a) :=
  ⟨Dn.rel₂ h.E (.const _ a) (.last _), Dn.rel₃ h.lt (.const _ a) (Dt.last _).wk (.last _), Dn.rel₃ h.R1 (.const _ a) (Dt.last _).wk (.last _),
    Dn.rel₃ h.R2 (.const _ a) (Dt.last _).wk (.last _), Dn.rel₂ h.G (.const _ a) (.last _)⟩

/-- The insertion of q z into the structure number z. -/
theorem Dn3.ins' {S : Num M → Sr (Num M)} (h : Dn3 S) {q : Num M → Num M} (hq : Dt₁ q) : Dn3 fun z => Ins (S z) (q z) := by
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
  have IE : Dn₂ fun V x => e V x ∨ nw (q V) x := by dn
  have IL : Dn₃ fun V x y => l V x y ∨ (nw (q V) y ∧ l V x (Ops.cp 0 (q V))) ∨ (nw (q V) x ∧ (y = Ops.cp 0 (q V) ∨ l V (Ops.cp 0 (q V)) y)) ∨ ql (q V) x y := by dn
  have ILL := dn3_LL IL
  have ILE := dn3_LE IL
  have IP := dn3_PT IE IL
  have I2 : Dn₃ fun V x y => s V x y ∨ (nw (q V) y ∧ ∃ z, (z = x ∨ s V x z) ∧ px (q V) z y) ∨ p2 (q V) x y := by dn
  have I1 : ∀ {p : Num M → Num M → Prop} {j u : Num M → Num M → Num M → Prop}, Dn₂ p → Dn₃ j → Dn₃ u → Dn₃ fun V x l => p V l ∧ j V (Ops.sg x) l ∧ ((e V x ∧ ∃ t, r V x t ∧ u V l t) ∨
      (nw (q V) x ∧ ((∃ t, p1 (q V) x t ∧ u V l t) ∨ (mu (q V) x ∧ (u V l (Ops.sg (Ops.cp 0 (q V))) ∨ ∃ t, r V (Ops.cp 0 (q V)) t ∧ u V l t))))) := by
    intro p j u hp hj hu; dn
  have I1 := I1 IP ILL ILE
  subst he hl hr hs
  exact ⟨IE, IL, I1, I2, h5⟩

/-- "V may stand above N" is arithmetical. -/
theorem dn_sta (hN : DnS N) : Dn₁ fun V => StaM N V := by
  have hi := dn_hi hN
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  have a4 := dn_mem (M := M); have a5 := dt_pr (M := M); have a6 := dt_sg (M := M); have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1
  have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4; have c5 := dt_cp (M := M) 5
  have hE := hN.E
  have hJ : (Dn₂ fun V x => (topS N (Hi N) (Ops.cp 0 V)).E x) ∧ (Dn₃ fun V x y => (topS N (Hi N) (Ops.cp 0 V)).lt x y) ∧ Dn₃ fun V x y => (topS N (Hi N) (Ops.cp 0 V)).R2 x y := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hN
    refine ⟨?_, ?_, ?_⟩
    · show Dn₂ fun V x => N.E x ∨ x = Ops.cp 0 V; dn
    · show Dn₃ fun V x y => N.lt x y ∨ (N.E x ∧ y = Ops.cp 0 V); dn
    · show Dn₃ fun V x y => N.R2 x y ∨ (y = Ops.cp 0 V ∧ Hi N x); dn
  have W : Dn₂ (nw (α := Num M)) := by show Dn₂ fun V x : Num M => nw V x; unfold nw; dn
  have qL : Dn₃ (ql (α := Num M)) := by show Dn₃ fun V x y : Num M => ql V x y; unfold ql; dn
  have P1 : Dn₃ (p1 (α := Num M)) := by show Dn₃ fun V x t : Num M => p1 V x t; unfold p1; dn
  have P2 : Dn₃ (p2 (α := Num M)) := by show Dn₃ fun V x t : Num M => p2 V x t; unfold p2; dn
  have PX : Dn₃ (px (α := Num M)) := by show Dn₃ fun V x t : Num M => px V x t; unfold px; dn
  have MU : Dn₂ (mu (α := Num M)) := by show Dn₂ fun V x : Num M => mu V x; unfold mu; dn
  have key : ∀ {e : Num M → Num M → Prop} {l s : Num M → Num M → Num M → Prop}, Dn₂ e → Dn₃ l → Dn₃ s → Dn₁ fun V => Ok ⟨e V, l V, fun _ _ => False, s V, fun _ => False⟩ V := by
    intro e l s h1 h2 h4
    have IE : Dn₂ fun V x => e V x ∨ nw V x := by dn
    have IL : Dn₃ fun V x y => l V x y ∨ (nw V y ∧ l V x (Ops.cp 0 V)) ∨ (nw V x ∧ (y = Ops.cp 0 V ∨ l V (Ops.cp 0 V) y)) ∨ ql V x y := by dn
    have ILL := dn3_LL IL
    have ILE := dn3_LE IL
    have IP := dn3_PT IE IL
    have VI : Dn₃ fun V x i => ∃ y, (y = x ∨ s V x y) ∧ px V y i := by dn
    generalize hp : (fun V l' => (∀ i, Ops.lt i (Ops.ln l') → e V (Ops.gt l' i) ∨ nw V (Ops.gt l' i)) ∧ ∀ i j, Ops.lt j (Ops.ln l') → Ops.lt i j → Ops.gt l' j = Ops.gt l' i ∨
      (l V (Ops.gt l' j) (Ops.gt l' i) ∨ (nw V (Ops.gt l' i) ∧ l V (Ops.gt l' j) (Ops.cp 0 V)) ∨ (nw V (Ops.gt l' j) ∧ (Ops.gt l' i = Ops.cp 0 V ∨ l V (Ops.cp 0 V) (Ops.gt l' i))) ∨ ql V (Ops.gt l' j) (Ops.gt l' i))) = p at IP
    generalize hj : (fun V l' l'' => LL (fun x y => l V x y ∨ (nw V y ∧ l V x (Ops.cp 0 V)) ∨ (nw V x ∧ (y = Ops.cp 0 V ∨ l V (Ops.cp 0 V) y)) ∨ ql V x y) l' l'') = j at ILL
    generalize hu : (fun V l' l'' => Pat.LE (fun x y => l V x y ∨ (nw V y ∧ l V x (Ops.cp 0 V)) ∨ (nw V x ∧ (y = Ops.cp 0 V ∨ l V (Ops.cp 0 V) y)) ∨ ql V x y) l' l'') = u at ILE
    generalize hv : (fun V x i => ∃ y, (y = x ∨ s V x y) ∧ px V y i) = v at VI
    have f1 : Dn₁ fun V => e V (Ops.cp 0 V) := by dn
    have f2 : Dn₁ fun V => ∀ x, nw V x → ¬ e V x := by dn
    have f3 : Dn₁ fun V : Num M => ∀ i j, Ops.lt i j → Ops.lt j (Ops.ln (Ops.cp 1 V)) → ¬ Ops.gt (Ops.cp 1 V) i = Ops.gt (Ops.cp 1 V) j := by dn
    have f4 : Dn₁ fun V => ∀ x t, p1 V x t → nw V x ∧ p V t ∧ j V (Ops.sg x) t := by dn
    have f5 : Dn₁ fun V => ∀ x t i, p1 V x t → Ops.lt i (Ops.ln t) → nw V (Ops.gt t i) ∨ l V (Ops.gt t i) (Ops.cp 0 V) := by dn
    have f6 : Dn₁ fun V => ∀ x y, p2 V x y → ql V x y ∧ ∃ t, p1 V x t ∧ u V (Ops.sg y) t := by dn
    have f7 : Dn₁ fun V => ∀ x y, px V x y → nw V y ∧ s V x (Ops.cp 0 V) := by dn
    have f8 : Dn₁ fun V : Num M => ∀ x, mu V x → nw V x := by dn
    have f9 : Dn₁ fun V => ∀ x y t t', p1 V x t → p1 V y t' → ql V x y → u V (Ops.sg y) t → ∃ w, p1 V x w ∧ u V t' w := by dn
    have f10 : Dn₁ fun V : Num M => ∀ x y z, p2 V x y → p2 V y z → p2 V x z := by dn
    have f11 : Dn₁ fun V => ∀ x y z t, p2 V x z → ql V x y → ql V y z → p1 V y t → u V (Ops.sg z) t → p2 V x y := by dn
    have f12 : Dn₁ fun V => ∀ x y z, px V x y → p2 V y z → v V x z := by dn
    have f13 : Dn₁ fun V => ∀ x y z t, px V x z → ql V y z → p1 V y t → u V (Ops.sg z) t → v V x y := by dn
    have f14 : Dn₁ fun V => ∀ x y t, mu V y → ql V x y → p1 V x t → u V (Ops.sg y) t → mu V x := by dn
    have f15 : Dn₁ fun V => ∀ x y, mu V y → s V x (Ops.cp 0 V) → v V x y := by dn
    have f16 : Dn₁ fun V : Num M => ∀ x y z, p2 V x z → ql V x y → ql V y z → mu V y → p2 V x y := by dn
    refine Dn.congr (.and f1 (.and f2 (.and f3 (.and f4 (.and f5 (.and f6 (.and f7 (.and f8 (.and f9 (.and f10 (.and f11 (.and f12 (.and f13 (.and f14 (.and f15 f16))))))))))))))) fun d => ?_
    subst hp hj hu hv
    exact ⟨fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩,
      fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩⟩
  have g1 : Dn₁ fun V => ¬ N.E (Ops.cp 0 V) := by dn
  have g2 : Dn₁ fun V : Num M => ∀ x, ¬ mu V x := by dn
  refine Dn.congr (.and g1 (.and (key hJ.1 hJ.2.1 hJ.2.2) g2)) fun d => ⟨fun ⟨a, b, c⟩ => ⟨a, ⟨b.1, b.2, b.3, b.4, b.5, b.6, b.7, b.8, b.9, b.10, b.11, b.12, b.13, b.14, b.15, b.16⟩, c⟩, fun ⟨a, b, c⟩ =>
    ⟨a, ⟨b.1, b.2, b.3, b.4, b.5, b.6, b.7, b.8, b.9, b.10, b.11, b.12, b.13, b.14, b.15, b.16⟩, c⟩⟩

#print axioms dn_sta
end QiOutside
