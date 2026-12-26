import StepM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**k steps of the count, and C_k^∞, in a model of ACA₀** (compare `Chn`, `Chn.step`, `ck_wf`). `Steps M k` says that the chains of k steps exist; from it: the free extension of the
pattern C_k is well-ordered in the sense of M (`ck_wf_M`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N S : Sr (Num M)} {c : Num M → Sr (Num M)} {f g : Num M → Num M} {V₀ W F G U X d w x y l t n m a b : Num M}

/-! ### 1. States -/

/-- **States** (compare `Chn`): S is a model; X is an increasing list of good points of S, each with relation 2 to each later good point; each h in X was put on top of a model with
`StarM`. -/
structure StM (S : Sr (Num M)) (X : Num M) : Prop where
  mod : ModM S
  so : ∀ i j, below i j → below j (Ops.ln X) → S.lt (Ops.gt X i) (Ops.gt X j)
  good : ∀ h, Ops.mem h X → S.G h
  rel : ∀ h, Ops.mem h X → ∀ g, S.G g → S.lt h g → S.R2 h g
  star : ∀ h, Ops.mem h X → ∃ B X' N', GdM N' ∧ (∀ x, N'.E x ↔ S.E x ∧ S.lt x h) ∧ (∀ x, Ops.mem x X' → Ops.mem x X) ∧ SubM B N' ∧ SubM N' S ∧ StarM B X' N'

theorem mem_Sn : Ops.mem x (Sn l y) ↔ Ops.mem x l ∨ x = y := by
  have e1 : Ops.ln (Sn l y) = succ (Ops.ln l) := Ln_Sn _ _
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 h
    rw [e1] at hi
    rcases below_succ.1 hi with k | k
    · exact .inl ((mem_pl _ _).2 ⟨i, k, (Gt_Sn _ _ _ k).symm⟩)
    · exact .inr (by rw [k]; exact Gt_Sn_last _ _)
  · rintro (h | rfl)
    · obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 h
      exact (mem_pl _ _).2 ⟨i, by rw [e1]; exact below_succ.2 (.inl hi), Gt_Sn _ _ _ hi⟩
    · exact (mem_pl _ _).2 ⟨Ops.ln l, by rw [e1]; exact below_succ.2 (.inr rfl), Gt_Sn_last _ _⟩

/-- **One step**: from the chain, a state with one more point. -/
theorem StM.step (h : StM S X) (C : ChM S X c) (hd : ¬ (limS c).E d) : StM (topS (limS c) (Tp (limS c) X) d) (Sn X d) := by
  have kl := C.kl
  have gN := kl.mod.gd
  have good : ∀ x, Ops.mem x X → (limS c).G x := fun x hx => (kl.sub.g _ (h.mod.gd.gE _ (h.good x hx))).2 (h.good x hx)
  have E' : ∀ {x h'}, S.E h' → (S.E x ∧ S.lt x h' ↔ (limS c).E x ∧ (limS c).lt x h') := fun {x h'} hh =>
    ⟨fun k => ⟨kl.sub.sub _ k.1, (kl.sub.lt _ _ hh).2 k.2⟩, fun k => by have k := (kl.sub.lt _ _ hh).1 k.2; exact ⟨(h.mod.gd.lin.s _ _ k).1, k⟩⟩
  have hp : PreM (limS c) X d := ⟨kl.mod, hd, C.cert d, good, kl.rel, fun x hx => by
    obtain ⟨B, X', N', h1, h2, h3, h4, h5, h6⟩ := h.star x hx
    exact ⟨B, X', N', h1, fun y => (h2 y).trans (E' (h.mod.gd.gE _ (h.good x hx))), ⟨kl.mod, (h4.trans h5).trans kl.sub, fun y hy => kl.rel y (h3 y hy)⟩, h4, h5.trans kl.sub, h6⟩⟩
  have hs := ntop_sub hp
  have dl : ∀ x, (limS c).E x → (topS (limS c) (Tp (limS c) X) d).lt x d := fun x k => .inr ⟨k, rfl⟩
  have ld : ∀ x, (topS (limS c) (Tp (limS c) X) d).lt x d → (limS c).E x := fun x k => k.elim (fun k => absurd (gN.lin.s _ _ k).2 hd) And.left
  have XE : ∀ x, Ops.mem x X → (limS c).E x := fun x hx => gN.gE _ (good x hx)
  refine ⟨ntop_mod hp, fun i j hij hj => ?_, fun x hx => (mem_Sn.1 hx).imp (good x) id, fun x hx g hg k => ?_, fun x hx => ?_⟩
  · rw [show Ops.ln (Sn X d) = succ (Ops.ln X) from Ln_Sn _ _] at hj
    rcases below_succ.1 hj with q | q
    · have hi := lt_tr _ _ _ hij q
      rw [show Ops.gt (Sn X d) i = Ops.gt X i from Gt_Sn _ _ _ hi, show Ops.gt (Sn X d) j = Ops.gt X j from Gt_Sn _ _ _ q]
      exact hs.upL gN.lin (kl.sub.upL h.mod.gd.lin (h.so i j hij q))
    · rw [q] at hij ⊢
      rw [show Ops.gt (Sn X d) i = Ops.gt X i from Gt_Sn _ _ _ hij, show Ops.gt (Sn X d) (Ops.ln X) = d from Gt_Sn_last _ _]
      exact dl _ (XE _ ((mem_pl _ _).2 ⟨i, hij, rfl⟩))
  · have LR := (ntop_gd hp).lin
    rcases mem_Sn.1 hx with p | rfl
    · rcases hg with hg | rfl
      · have gE := gN.gE _ hg
        exact hs.upR2 gN.laws (kl.rel x p g hg ((hs.lt _ _ gE).1 k))
      · exact .inr ⟨rfl, .inr ⟨x, p, .inl rfl⟩⟩
    · rcases hg with hg | rfl
      · exact absurd (LR.tr _ _ _ k (dl _ (gN.gE _ hg))) (LR.irr _)
      · exact absurd k (LR.irr _)
  · rcases mem_Sn.1 hx with hx | rfl
    · obtain ⟨B, X', N', h1, h2, h3, h4, h5, h6⟩ := h.star x hx
      refine ⟨B, X', N', h1, fun y => (h2 y).trans ((E' (h.mod.gd.gE _ (h.good x hx))).trans ?_), fun y hy => mem_Sn.2 (.inl (h3 y hy)), h4, (h5.trans kl.sub).trans hs, h6⟩
      exact ⟨fun k => ⟨.inl k.1, hs.upL gN.lin k.2⟩, fun k => by have k := (hs.lt _ _ (XE x hx)).1 k.2; exact ⟨(gN.lin.s _ _ k).1, k⟩⟩
    · exact ⟨S, X, limS c, gN, fun y => ⟨fun k => ⟨.inl k, dl _ k⟩, fun k => ld y k.2⟩, fun y hy => mem_Sn.2 (.inl hy), kl.sub, hs, C.star⟩

/-! ### 2. k steps -/

/-- The empty structure. -/
def emS (M : Str) [T : Tru M] [Th0 M] : Sr (Num M) := ⟨fun _ => False, fun _ _ => False, fun _ _ => False, fun _ _ => False, fun _ => False⟩

theorem em_dn : DnS (emS M) := by
  have h1 : Dn₁ fun _ : Num M => False := Dn.congr (show Dn₁ fun x : Num M => ¬ x = x by dn) fun d => ⟨fun k => k rfl, False.elim⟩
  have h2 : Dn₂ fun _ _ : Num M => False := Dn.congr (show Dn₂ fun x _ : Num M => ¬ x = x by dn) fun d => ⟨fun k => k rfl, False.elim⟩
  exact ⟨h1, h2, h2, h2, h1⟩
theorem em_gd : GdM (emS M) :=
  ⟨⟨fun _ _ k => k.elim, fun _ _ k => k.elim, fun _ _ _ k => k.elim, fun _ _ k => k.elim, fun _ _ _ k => k.elim, fun _ _ _ k => k.elim, fun _ _ _ k => k.elim⟩,
    ⟨fun _ _ k => k.elim, fun _ k => k, fun _ _ _ k => k.elim, fun _ _ k => k.elim⟩, fun _ k => k.elim, fun _ _ k => k.elim, fun _ _ k => k.elim⟩
theorem em_sub (S : Sr (Num M)) : SubM (emS M) S := ⟨fun _ k => k.elim, fun _ _ k => k.elim, fun _ _ k => k.elim, fun _ _ k => k.elim, fun _ k => k.elim, fun _ _ k => k.elim⟩
theorem em_mod : ModM (emS M) :=
  ⟨em_dn, em_gd, fun _ _ k => k.elim, fun _ _ ⟨_, k, _⟩ => k.elim, fun b => (up_ex b).imp fun x hx => ⟨hx, id⟩,
    ⟨fun x => x, fun x => x, fun x => x = x, show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M), show Dt₁ fun x : Num M => x from Dt.last (Cx.nil M), by dn, fun _ k => k.elim⟩, fun _ _ k => k.elim, fun _ _ k => k.elim⟩

/-- The numeral k. -/
def nm (M : Str) [T : Tru M] [Th0 M] : ℕ → Num M
  | 0 => zero M
  | k + 1 => succ (nm M k)

/-- **The hypothesis for k steps.** `Lv i S`: S belongs to level i. For a state of level i there is a chain whose limit, with the new top, belongs to level i + 1. -/
def Steps (M : Str) [T : Tru M] [Th0 M] (k : ℕ) : Prop := ∃ Lv : ℕ → Sr (Num M) → Prop, Lv 0 (emS M) ∧
  ∀ i < k, ∀ S X, Lv i S → StM S X → ∃ c d, ChM S X c ∧ ¬ (limS c).E d ∧ Lv (i + 1) (topS (limS c) (Tp (limS c) X) d)

theorem steps {k : ℕ} (h : Steps M k) : ∃ S X, StM S X ∧ Ops.ln X = nm M k := by
  obtain ⟨Lv, h0, h1⟩ := h
  have key : ∀ i ≤ k, ∃ S X, Lv i S ∧ StM S X ∧ Ops.ln X = nm M i := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨o, ho⟩ : ∃ o : Num M, Ops.ln o = zero M := Ln_nil
      have no : ∀ x, ¬ Ops.mem x o := fun x hx => by obtain ⟨i, hi, -⟩ := (mem_pl _ _).1 hx; exact not_below_zero i (ho ▸ hi)
      exact ⟨_, o, h0, ⟨em_mod, fun i j _ hj => absurd (ho ▸ hj) (not_below_zero _), fun x hx => absurd hx (no x), fun x hx => absurd hx (no x), fun x hx => absurd hx (no x)⟩, ho⟩
    | succ i ih =>
      intro hi
      obtain ⟨S, X, l, st, e⟩ := ih (by omega)
      obtain ⟨c, d, C, hd, l'⟩ := h1 i (by omega) S X l st
      exact ⟨_, _, l', st.step C hd, (Ln_Sn _ _).trans (congrArg succ e)⟩
  obtain ⟨S, X, -, st, e⟩ := key k le_rfl
  exact ⟨S, X, st, e⟩

/-! ### 3. The pattern C_k -/

/-- V₀ is the pattern in which each earlier name has relation 2, and relation 1, to each later name (compare `Ck`). -/
structure CkM (V₀ : Num M) : Prop where
  inj : Inj (Ops.cp 1 V₀)
  d : ¬ nw V₀ (Ops.cp 0 V₀)
  t1 : ∀ x t, p1 V₀ x t ↔ ∃ y, ql V₀ x y ∧ t = Ops.sg y
  t2 : ∀ x y, p2 V₀ x y ↔ ql V₀ x y
  tx : ∀ x y, ¬ px V₀ x y
  tm : ∀ x, ¬ mu V₀ x

theorem CkM.tr (h : CkM V₀) {x y z : Num M} (h1 : ql V₀ x y) (h2 : ql V₀ y z) : ql V₀ x z := by
  obtain ⟨i, j, hij, hj, rfl, e⟩ := h1
  obtain ⟨j', l, hjl, hl, e', rfl⟩ := h2
  refine ⟨i, l, ?_, hl, rfl, rfl⟩
  rcases num_tri j j' with q | q | q
  · exact lt_tr _ _ _ (lt_tr _ _ _ hij q) hjl
  · exact lt_tr _ _ _ hij (q ▸ hjl)
  · exact absurd (e'.trans e.symm) (h.inj _ _ q hj)

/-- C_k may stand above the empty structure. -/
theorem CkM.sta (h : CkM V₀) : StaM (emS M) V₀ := by
  refine ⟨id, ⟨.inr rfl, fun x hx k => ?_, h.inj, fun x t k => ?_, fun x t i k hi => ?_, fun x y k => ?_, fun x y k => absurd k (h.tx x y), fun x k => absurd k (h.tm x), fun x y t t' k1 k2 k3 _ => ?_,
    fun x y z k1 k2 => ?_, fun x y z t _ k _ _ _ => (h.t2 _ _).2 k, fun x y z k => absurd k (h.tx x y), fun x y z t k => absurd k (h.tx x z), fun x y t k => absurd k (h.tm y), fun x y k => absurd k (h.tm y),
    fun x y z _ k _ _ => (h.t2 _ _).2 k⟩, h.tm⟩
  · rcases k with k | k
    · exact k
    · exact h.d (k ▸ hx)
  · obtain ⟨y, q, rfl⟩ := (h.t1 _ _).1 k
    refine ⟨(ql_mem' q).1, ⟨fun i hi => by rw [gt_sg _ _ hi]; exact .inr (ql_mem' q).2, fun i j hj hij => .inl (by rw [gt_sg _ _ hj, gt_sg _ _ (lt_tr _ _ _ hij hj)])⟩, LL_sg.2 (.inr (.inr (.inr q)))⟩
  · obtain ⟨y, q, rfl⟩ := (h.t1 _ _).1 k
    rw [gt_sg _ _ hi]; exact .inl (ql_mem' q).2
  · have q := (h.t2 _ _).1 k
    exact ⟨q, _, (h.t1 _ _).2 ⟨y, q, rfl⟩, .inl rfl⟩
  · obtain ⟨z, q, rfl⟩ := (h.t1 _ _).1 k2
    exact ⟨_, (h.t1 _ _).2 ⟨z, h.tr k3 q, rfl⟩, .inl rfl⟩
  · exact (h.t2 _ _).2 (h.tr ((h.t2 _ _).1 k1) ((h.t2 _ _).1 k2))

/-- **A state with k points makes C_k legal over the empty structure.** -/
theorem StM.leg (h : StM S X) (hV : CkM V₀) (e : Ops.ln X = Ops.ln (Ops.cp 1 V₀)) : LegM (emS M) V₀ := by
  have LS := h.mod.gd.lin
  have W := h.mod.gd.laws
  obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
  have dg : Dt₁ (rn (Ops.cp 1 V₀) X) := dt_rn hV.inj
  have val : ∀ x, nw V₀ x → Ops.mem (rn (Ops.cp 1 V₀) X x) X := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 hx
    rw [rn_new hV.inj hi]; exact (mem_pl _ _).2 ⟨i, by rwa [e], rfl⟩
  have lt : ∀ x y, ql V₀ x y → S.lt (rn (Ops.cp 1 V₀) X x) (rn (Ops.cp 1 V₀) X y) := by
    rintro x y ⟨i, j, hij, hj, rfl, rfl⟩
    rw [rn_new hV.inj hj, rn_new hV.inj (lt_tr _ _ _ hij hj)]; exact h.so i j hij (by rwa [e])
  have r2 : ∀ x y, ql V₀ x y → S.R2 (rn (Ops.cp 1 V₀) X x) (rn (Ops.cp 1 V₀) X y) := fun x y k =>
    h.rel _ (val _ (ql_mem' k).1) _ (h.good _ (val _ (ql_mem' k).2)) (lt x y k)
  refine legal (S := S) (H₀ := o) (D := fun _ => True) (g := rn (Ops.cp 1 V₀) X) em_gd em_dn ?_ h.mod.wf (em_sub S) (fun _ _ k => k.elim) hV.sta ?_
  · exact ⟨h.mod.dN, Dn.congr (show Dn₁ fun x : Num M => x = x by dn) fun d => ⟨fun _ => trivial, fun _ => rfl⟩, W, LS, fun _ _ _ _ _ => trivial, fun _ k => k.elim, fun _ _ k => k.elim, fun _ _ k => k.elim,
      fun _ _ k => k.elim, fun x hx => absurd hx (ho x), fun _ _ _ _ k => k.elim, fun a b _ _ q => h.mod.r1 _ _ q, fun a b _ q => h.mod.r2 _ _ q⟩
  · refine ⟨dg, fun _ k => k.elim, fun x hx => ⟨h.mod.gd.gE _ (h.good _ (val x hx)), fun y hy => absurd hy (ho y)⟩, lt, fun x t k => ?_, fun x y k => r2 x y ((hV.t2 _ _).1 k), fun x y k => absurd k (hV.tx x y),
      fun _ _ => trivial, fun _ _ _ => trivial⟩
    obtain ⟨y, q, rfl⟩ := (hV.t1 _ _).1 k
    rw [mp_sg dg]; exact W.sub _ _ (r2 x y q)

/-- **C_k^∞ is well-ordered in the sense of M, if the chains of k steps exist.** -/
theorem ck_wf_M {k : ℕ} (h : Steps M k) (hV : CkM V₀) (e : Ops.ln (Ops.cp 1 V₀) = nm M k) {V : Num M → Num M} (r : Run (emS M) V₀ V) : WfM (frS (emS M) V) := by
  obtain ⟨S, X, st, e'⟩ := steps h
  exact ((st.leg hV (e'.trans e.symm)).2 V r).1

#print axioms StM.step
#print axioms ck_wf_M
end QiOutside
