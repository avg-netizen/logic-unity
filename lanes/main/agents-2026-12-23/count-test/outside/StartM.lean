import RulesM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**A new top, the start of a free extension, and what stays true under insertions.**

* `topS N X d`: N with one point d above all others, X the points with relation 2 to d; `top_M`: the laws. It serves twice: for the new good point of a model
  (compare `RoadFree.top_laws`), and for the start of a free extension, which is an insertion below d, after which d is taken away;
* `stS N V`: V above all of N (compare `st0`), `st_inv`: the laws and the invariant `InvM` (compare `st0_laws`, `st0_inv`);
* `InvM.ins`: an insertion below a new point keeps the invariant (compare `ins_inv`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S : Sr (Num M)} {d V x y z l t : Num M} {X : Num M → Prop}

/-! ### 1. The first entry of a list -/

/-- e is the first entry of l. -/
def hd (l e : Num M) : Prop := ∃ z, (∀ j, ¬ below j z) ∧ below z (Ops.ln l) ∧ Ops.gt l z = e

theorem hd_sg (x : Num M) : hd (Ops.sg x) x := by
  obtain ⟨z, h1, h2, -⟩ := sg_pl x; exact ⟨z, h1, h2, gt_sg _ _ h2⟩
theorem hd_eq {e e' : Num M} (h : hd l e) (h' : hd l e') : e = e' := by
  obtain ⟨z, h1, h2, h3⟩ := h
  obtain ⟨z', h1', h2', h3'⟩ := h'
  obtain rfl := fst_eq h1 h1'
  exact h3.symm.trans h3'
theorem hd_LE {r : Num M → Num M → Prop} : LE r (Ops.sg y) l ↔ ∃ e, hd l e ∧ (e = y ∨ r y e) :=
  ⟨fun h => by obtain ⟨z, h1, h2, h3⟩ := sg_LE _ _ h; exact ⟨_, ⟨z, h1, h2, rfl⟩, h3⟩, fun ⟨e, ⟨z, h1, h2, h3⟩, h⟩ => LE_sg h1 h2 (h3 ▸ h)⟩
/-- The first entry of the larger list is not smaller. -/
theorem hd_mono {r : Num M → Num M → Prop} {e : Num M} (h : LE r l t) (g : hd l e) : ∃ e', hd t e' ∧ (e' = e ∨ r e e') := by
  rcases h with rfl | ⟨i, h1, h2, h3⟩
  · exact ⟨e, g, .inl rfl⟩
  obtain ⟨z, g1, g2, rfl⟩ := g
  rcases num_tri i z with k | rfl | k
  · exact absurd k (g1 _)
  · exact ⟨_, ⟨i, g1, h2, rfl⟩, .inr (h3.elim (fun h3 => absurd (h3 ▸ g2) (num_irr _)) fun h3 => h3.2)⟩
  · exact ⟨_, ⟨z, g1, lt_tr _ _ _ k h2, rfl⟩, .inl (h1 z k).symm⟩
theorem hd_E {e : Num M} (h : PT S l) (g : hd l e) : S.E e := by obtain ⟨z, -, h2, rfl⟩ := g; exact h.1 z h2
/-- The first entry is the largest one. -/
theorem hd_max {e : Num M} (h : PT S l) (g : hd l e) {i} (hi : below i (Ops.ln l)) : Ops.gt l i = e ∨ S.lt (Ops.gt l i) e := by
  obtain ⟨z, h1, h2, rfl⟩ := g
  rcases num_tri i z with k | rfl | k
  · exact absurd k (h1 _)
  · exact .inl rfl
  · exact h.2 _ _ hi k

/-! ### 2. A new top -/

/-- N with a new point d above all others; X are the points with relation 2 to d. -/
def topS (N : Sr (Num M)) (X : Num M → Prop) (d : Num M) : Sr (Num M) where
  E x := N.E x ∨ x = d
  lt x y := N.lt x y ∨ (N.E x ∧ y = d)
  R1 x l := N.R1 x l ∨ ((N.G x ∨ x = d) ∧ hd l d ∧ ((∀ i, below i (Ops.ln l) → N.E (Ops.gt l i) ∨ Ops.gt l i = d) ∧
      ∀ i j, below j (Ops.ln l) → below i j → Ops.gt l j = Ops.gt l i ∨ N.lt (Ops.gt l j) (Ops.gt l i) ∨ (N.E (Ops.gt l j) ∧ Ops.gt l i = d)) ∧
    LL (fun x y => N.lt x y ∨ (N.E x ∧ y = d)) (Ops.sg x) l)
  R2 x y := N.R2 x y ∨ (y = d ∧ X x)
  G x := N.G x ∨ x = d

/-- A structure with good points: x is good if it has relation 1 to all sums above it. (`Gd` without `g3`.) -/
structure GdM (N : Sr (Num M)) : Prop where
  laws : Lw N
  lin : LinS N
  gE : ∀ c, N.G c → N.E c
  g1 : ∀ c l, N.G c → PT N l → LL N.lt (Ops.sg c) l → N.R1 c l
  g2 : ∀ c g, N.G g → N.R1 c (Ops.sg g) → N.G c

/-- The conditions on d and X. -/
structure TopC (N : Sr (Num M)) (X : Num M → Prop) (d : Num M) : Prop where
  nE : ¬ N.E d
  t1 : ∀ x, X x → N.G x
  t2 : ∀ x y, N.R2 x y → X y → X x
  t3 : ∀ x y, X x → N.G y → N.lt x y → N.R2 x y

section top
variable (hN : GdM N) (h : TopC N X d)
include hN h

theorem top_lin : LinS (topS N X d) := by
  have hL := hN.lin
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y (g | ⟨g, rfl⟩)
    · exact ⟨.inl (hL.s _ _ g).1, .inl (hL.s _ _ g).2⟩
    · exact ⟨.inl g, .inr rfl⟩
  · rintro x (g | ⟨g, rfl⟩)
    · exact hL.irr _ g
    · exact h.nE g
  · rintro x y z (g | ⟨g, rfl⟩) (g' | ⟨g', rfl⟩)
    · exact .inl (hL.tr _ _ _ g g')
    · exact .inr ⟨(hL.s _ _ g).1, rfl⟩
    · exact absurd (hL.s _ _ g').1 h.nE
    · exact absurd g' h.nE
  · rintro x y (g | rfl) (g' | rfl)
    · exact (hL.tot _ _ g g').imp_right (Or.imp .inl .inl)
    · exact .inr (.inl (.inr ⟨g, rfl⟩))
    · exact .inr (.inr (.inr ⟨g', rfl⟩))
    · exact .inl rfl
theorem top_lt (hy : N.E y) : (topS N X d).lt x y ↔ N.lt x y := ⟨fun g => g.resolve_right fun g => h.nE (g.2 ▸ hy), .inl⟩
omit hN h in
theorem PT_top (hl : PT N l) : PT (topS N X d) l := ⟨fun i hi => .inl (hl.1 i hi), fun i j hj hij => (hl.2 i j hj hij).imp_right .inl⟩
theorem top_PT (hl : PT (topS N X d) l) (g : ¬ hd l d) : PT N l := by
  have k : ∀ i, below i (Ops.ln l) → N.E (Ops.gt l i) := fun i hi => (hl.1 i hi).resolve_right fun e => by
    have : ∃ z, (∀ j, ¬ below j z) ∧ below z (Ops.ln l) := by
      obtain ⟨z, h1, -, -⟩ := sg_pl d
      exact ⟨z, h1, by rcases num_tri z i with k | rfl | k; exacts [lt_tr _ _ _ k hi, hi, absurd k (h1 _)]⟩
    obtain ⟨z, h1, h2⟩ := this
    have m := hd_max hl ⟨z, h1, h2, rfl⟩ hi
    rw [e] at m
    rcases m with m | m | ⟨m, -⟩
    · exact g ⟨z, h1, h2, m.symm⟩
    · exact h.nE (hN.lin.s _ _ m).1
    · exact h.nE m
  exact ⟨k, fun i j hj hij => (hl.2 i j hj hij).imp_right (top_lt hN h (k i (lt_tr _ _ _ hij hj))).1⟩
theorem top_LL {l l'} (hl : PT N l') : LL (topS N X d).lt l l' ↔ LL N.lt l l' :=
  ⟨LL_mono fun i _ hi => (top_lt hN h (hl.1 i hi)).1, LL_mono fun _ _ _ => .inl⟩
theorem top_LE {l l'} (hl : PT N l') : LE (topS N X d).lt l l' ↔ LE N.lt l l' := or_congr Iff.rfl (top_LL hN h hl)
theorem top_nd (hl : PT N l) : ¬ hd l d := fun g => h.nE (hd_E hl g)
theorem top_dd {e : Num M} (g : e = d ∨ (topS N X d).lt d e) : e = d := g.elim id fun g => g.elim (fun g => absurd (hN.lin.s _ _ g).1 h.nE) fun g => absurd g.1 h.nE
theorem top_R1 (hl : PT N l) : (topS N X d).R1 x l ↔ N.R1 x l := ⟨fun g => g.resolve_right fun g => top_nd hN h hl g.2.1, .inl⟩
theorem top_R2 (hy : N.E y) : (topS N X d).R2 x y ↔ N.R2 x y := ⟨fun g => g.resolve_right fun g => h.nE (g.1 ▸ hy), .inl⟩
/-- Good points have relation 1 to all later sums. -/
theorem top_g1 {c} (hc : (topS N X d).G c) (hl : PT (topS N X d) l) (g : LL (topS N X d).lt (Ops.sg c) l) : (topS N X d).R1 c l := by
  by_cases k : hd l d
  · exact .inr ⟨hc, k, hl, g⟩
  · have hl' := top_PT hN h hl k
    rcases hc with hc | rfl
    · exact .inl (hN.g1 _ _ hc hl' ((top_LL hN h hl').1 g))
    · obtain ⟨e, h1, h2⟩ := hd_LE.1 (.inr g)
      exact absurd (top_dd hN h h2 ▸ h1) k

/-- **The laws for N with a new top.** -/
theorem top_laws_M : Lw (topS N X d) := by
  have hW := hN.laws
  have hL := hN.lin
  have L := top_lin hN h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l (g | ⟨g1, g2, g3, g4⟩)
    · obtain ⟨a, b, c⟩ := hW.s1 _ _ g
      exact ⟨.inl a, PT_top b, (top_LL hN h b).2 c⟩
    · exact ⟨g1.imp (hN.gE _) id, g3, g4⟩
  · rintro x y (g | ⟨rfl, g⟩)
    · obtain ⟨a, b, c⟩ := hW.s2 _ _ g
      exact ⟨.inl a, .inl b, .inl c⟩
    · have a := hN.gE _ (h.t1 _ g)
      exact ⟨.inl a, .inr rfl, .inr ⟨a, rfl⟩⟩
  · rintro x l t g hl hx hlt
    by_cases k : hd l d
    · rcases g with g | ⟨g1, -, -, -⟩
      · obtain ⟨e, h1, h2⟩ := hd_mono hlt k
        exact absurd (top_dd hN h h2 ▸ h1) (top_nd hN h (hW.s1 _ _ g).2.1)
      · exact .inr ⟨g1, k, hl, hx⟩
    · have hl' := top_PT hN h hl k
      rcases g with g | ⟨g1, -, -, -⟩
      · exact .inl (hW.btw _ _ _ g hl' ((top_LL hN h hl').1 hx) ((top_LE hN h (hW.s1 _ _ g).2.1).1 hlt))
      · exact top_g1 hN h g1 hl hx
  · rintro x y (g | ⟨rfl, g⟩)
    · exact .inl (hW.sub _ _ g)
    · have a := h.t1 _ g
      exact top_g1 hN h (.inl a) (PT_sg (.inr rfl)) (LL_sg.2 (.inr ⟨hN.gE _ a, rfl⟩))
  · rintro x y l g (g' | ⟨g1, g2, g3, g4⟩)
    · have hy := (hW.s1 _ _ g').1
      exact .inl (hW.tr1 _ _ _ ((top_R1 hN h (PT_sg hy)).1 g) g')
    · refine .inr ⟨?_, g2, g3, ?_⟩
      · rcases g with g | g
        · have hy := (hW.s1 _ _ g).2.1
          rcases g1 with g1 | rfl
          · exact .inl (hN.g2 _ _ g1 g)
          · exact absurd (hd_sg _) (top_nd hN h hy)
        · exact g.1
      · refine LL_tr (r := (topS N X d).lt) L.tr (b := Ops.sg y) ?_ g4
        rcases g with g | g
        · exact (top_LL hN h (hW.s1 _ _ g).2.1).2 (hW.s1 _ _ g).2.2
        · exact g.2.2.2
  · rintro x y z (g | ⟨rfl, g⟩) (g' | ⟨rfl, g'⟩)
    · exact .inl (hW.tr2 _ _ _ g g')
    · exact .inr ⟨rfl, h.t2 _ _ g g'⟩
    · exact absurd (hW.s2 _ _ g').1 h.nE
    · exact absurd (hN.gE _ (h.t1 _ g')) h.nE
  · rintro x y z (g | ⟨rfl, g⟩) g' hxy
    · have hz := (hW.s2 _ _ g).2.1
      have g' := (top_R1 hN h (PT_sg hz)).1 g'
      exact .inl (hW.mix _ _ _ g g' ((top_lt hN h (hW.s1 _ _ g').1).1 hxy))
    · rcases g' with g' | ⟨g1, -, -, g4⟩
      · exact absurd (hd_sg _) (top_nd hN h (hW.s1 _ _ g').2.1)
      · have g5 : (topS N X z).lt y z := LL_sg.1 g4
        have hy : N.G y := g1.resolve_right fun e => L.irr _ (e ▸ g5)
        exact .inl (h.t3 _ _ g hy ((top_lt hN h (hN.gE _ hy)).1 hxy))

/-- **N with a new top is again a structure with good points.** -/
theorem top_M : GdM (topS N X d) := by
  refine ⟨top_laws_M hN h, top_lin hN h, fun c g => g.imp (hN.gE _) id, fun c l => top_g1 hN h, ?_⟩
  rintro c g hg (k | k)
  · have hE := (hN.laws.s1 _ _ k).2.1
    rcases hg with hg | rfl
    · exact .inl (hN.g2 _ _ hg k)
    · exact absurd (hd_sg _) (top_nd hN h hE)
  · exact k.1
end top

theorem DnS.top (hN : DnS N) (hX : Dn₁ X) (d) : DnS (topS N X d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  have a := dt_sg (M := M); have a' := dt_ln (M := M); have a2 := dt_gt (M := M)
  have a3 : Dn₂ (M := M) Ops.lt := dn_below
  unfold topS hd LL
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> dn

/-! ### 3. A point taken away -/

def del (S : Sr (Num M)) (d : Num M) : Sr (Num M) where
  E x := S.E x ∧ ¬ x = d
  lt x y := S.lt x y ∧ ¬ x = d ∧ ¬ y = d
  R1 x l := S.R1 x l ∧ ¬ x = d ∧ ∀ i, below i (Ops.ln l) → ¬ Ops.gt l i = d
  R2 x y := S.R2 x y ∧ ¬ x = d ∧ ¬ y = d
  G x := S.G x ∧ ¬ x = d

theorem DnS.del (hN : DnS S) (d) : DnS (del S d) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  have a := dt_sg (M := M); have a' := dt_ln (M := M); have a2 := dt_gt (M := M)
  unfold QiOutside.del
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> dn

theorem nd_sg (h : ¬ x = d) : ∀ i, below i (Ops.ln (Ops.sg x)) → ¬ Ops.gt (Ops.sg x) i = d := fun i hi => by rwa [gt_sg _ _ hi]
theorem nd_sg' (h : ∀ i, below i (Ops.ln (Ops.sg x)) → ¬ Ops.gt (Ops.sg x) i = d) : ¬ x = d := by
  obtain ⟨z, -, h2, -⟩ := sg_pl x; have := h z h2; rwa [gt_sg _ _ h2] at this
theorem del_PT : PT (del S d) l ↔ PT S l ∧ ∀ i, below i (Ops.ln l) → ¬ Ops.gt l i = d :=
  ⟨fun h => ⟨⟨fun i hi => (h.1 i hi).1, fun i j hj hij => (h.2 i j hj hij).imp_right fun g => g.1⟩, fun i hi => (h.1 i hi).2⟩,
    fun h => ⟨fun i hi => ⟨h.1.1 i hi, h.2 i hi⟩, fun i j hj hij => (h.1.2 i j hj hij).imp_right fun g => ⟨g, h.2 _ hj, h.2 _ (lt_tr _ _ _ hij hj)⟩⟩⟩
theorem del_LL {l'} (h : ∀ i, below i (Ops.ln l) → ¬ Ops.gt l i = d) (h' : ∀ i, below i (Ops.ln l') → ¬ Ops.gt l' i = d) : LL (del S d).lt l l' ↔ LL S.lt l l' :=
  ⟨LL_mono fun _ _ _ g => g.1, LL_mono fun i hi hi' g => ⟨g, h i hi, h' i hi'⟩⟩
theorem del_lin (h : LinS S) : LinS (del S d) :=
  ⟨fun x y g => ⟨⟨(h.s _ _ g.1).1, g.2.1⟩, (h.s _ _ g.1).2, g.2.2⟩, fun x g => h.irr _ g.1, fun x y z g g' => ⟨h.tr _ _ _ g.1 g'.1, g.2.1, g'.2.2⟩,
    fun x y g g' => (h.tot _ _ g.1 g'.1).imp_right (Or.imp (fun k => ⟨k, g.2, g'.2⟩) fun k => ⟨k, g'.2, g.2⟩)⟩
theorem del_laws (h : Lw S) : Lw (del S d) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨g, g1, g2⟩
    obtain ⟨a, b, c⟩ := h.s1 _ _ g
    exact ⟨⟨a, g1⟩, del_PT.2 ⟨b, g2⟩, (del_LL (nd_sg g1) g2).2 c⟩
  · rintro x y ⟨g, g1, g2⟩
    obtain ⟨a, b, c⟩ := h.s2 _ _ g
    exact ⟨⟨a, g1⟩, ⟨b, g2⟩, c, g1, g2⟩
  · rintro x l t ⟨g, g1, g2⟩ hl hx hlt
    obtain ⟨p, q⟩ := del_PT.1 hl
    exact ⟨h.btw _ _ _ g p ((del_LL (nd_sg g1) q).1 hx) (LE_mono (fun _ _ _ k => k.1) hlt), g1, q⟩
  · exact fun x y g => ⟨h.sub _ _ g.1, g.2.1, nd_sg g.2.2⟩
  · exact fun x y l g g' => ⟨h.tr1 _ _ _ g.1 g'.1, g.2.1, g'.2.2⟩
  · exact fun x y z g g' => ⟨h.tr2 _ _ _ g.1 g'.1, g.2.1, g'.2.2⟩
  · exact fun x y z g g' k => ⟨h.mix _ _ _ g.1 g'.1 k.1, g.2.1, g'.2.1⟩

/-! ### 4. What stays true at every stage -/

/-- K is an extension of N by points above N, with relations 1 to them only from good points. -/
structure InvM (N K : Sr (Num M)) : Prop where
  laws : Lw K
  lin : LinS K
  gE : ∀ x, N.G x → N.E x
  E : ∀ x, N.E x → K.E x
  lt : ∀ x y, N.E y → (K.lt x y ↔ N.lt x y)
  up : ∀ x y, N.E x → K.E y → ¬ N.E y → K.lt x y
  a1 : ∀ x l, N.E x → PT N l → (K.R1 x l ↔ N.R1 x l)
  a2 : ∀ x y, N.E y → (K.R2 x y ↔ N.R2 x y)
  gd : ∀ x l, N.G x → PT K l → LL K.lt (Ops.sg x) l → K.R1 x l
  ng : ∀ x y, N.E x → K.E y → ¬ N.E y → K.R1 x (Ops.sg y) → N.G x
  bas : ∃ b, ∀ x y, N.E x → ¬ N.E y → K.R2 x y → ∃ z, below z b ∧ N.E z ∧ (z = x ∨ N.R2 x z) ∧ K.R2 z y

/-- A sum after the insertion is at most a sum of old points that is still above x. -/
theorem up_list (hL : LinS K) (hO : Ok K V) (hx : K.E x) (hd' : K.lt x (Ops.cp 0 V)) (hl : PT (Ins K V) l) (g : LL (Ins K V).lt (Ops.sg x) l) :
    ∃ t, PT K t ∧ LE (Ins K V).lt l t ∧ LL K.lt (Ops.sg x) t := by
  obtain ⟨e, he, h1⟩ := hd_LE.1 (.inr g)
  have lE := hd_E hl he
  by_cases eE : K.E e
  · -- the list e, …, e, one place longer than l
    have a : Dt₁ fun _ : Num M => e := Dt.const _ e
    obtain ⟨t, t1, t2⟩ := seq_ex a (succ (Ops.ln l))
    have t1 : Ops.ln t = succ (Ops.ln l) := t1
    have t2 : ∀ i, below i (succ (Ops.ln l)) → Ops.gt t i = e := t2
    have pt : PT K t := ⟨fun i hi => by rw [t2 i (t1 ▸ hi)]; exact eE, fun i j hj hij => .inl (by
      rw [t2 j (t1 ▸ hj), t2 i (t1 ▸ lt_tr _ _ _ hij hj)])⟩
    have le : LE (Ins K V).lt l t := by
      rcases l_diff l t with k | ⟨i, k1, k⟩
      · exact .inl k
      rcases k with ⟨k2, k3⟩ | ⟨k2, k3⟩ | ⟨k2, k3, k4⟩
      · exact .inr ⟨i, k1, k3, .inl k2⟩
      · rw [t1] at k2; exact absurd (lt_tr _ _ _ (below_succ.2 (.inr rfl)) (k2 ▸ k3)) (num_irr _)
      · rw [t2 i (t1 ▸ k3)] at k4
        exact .inr ⟨i, k1, k3, .inr ⟨k2, by rw [t2 i (t1 ▸ k3)]; exact (hd_max hl he k2).resolve_left k4⟩⟩
    refine ⟨t, pt, le, ?_⟩
    have L : ∀ {a b}, K.E a → K.E b → (Ins K V).lt a b → K.lt a b := fun ha hb => (old_lt hL hO ha hb).1
    obtain ⟨z, z1, z2, z3⟩ := sg_pl x
    have zt : below z (Ops.ln t) := by
      obtain ⟨z', k1, k2, -⟩ := he
      obtain rfl := fst_eq z1 k1
      rw [t1]; exact below_succ.2 (.inl k2)
    rcases h1 with rfl | h1
    · -- x = e: then l is longer than [x]
      obtain ⟨i, i1, i2, i3⟩ := g
      rcases i3 with i3 | ⟨i3, i4⟩
      · refine ⟨i, fun j hj => ?_, by rw [t1]; exact below_succ.2 (.inl i2), .inl i3⟩
        have hj' : below j (Ops.ln (Ops.sg e)) := i3 ▸ hj
        rw [gt_sg _ _ hj', t2 j (below_succ.2 (.inl (lt_tr _ _ _ hj i2)))]
      · obtain rfl := z3 i i3
        rw [gt_sg _ _ i3] at i4
        obtain ⟨z', k1, k2, k3⟩ := he
        obtain rfl := fst_eq z1 k1
        rw [k3] at i4
        exact absurd (L hx hx i4) (hL.irr _)
    · exact ⟨z, fun j hj => absurd hj (z1 j), zt, .inr ⟨z2, by rw [gt_sg _ _ z2, t2 z (t1 ▸ zt)]; exact L hx eE h1⟩⟩
  · have en : nw V e := lE.resolve_left eE
    exact ⟨Ops.sg (Ops.cp 0 V), PT_sg hO.hd, .inr (by
      obtain ⟨z, z1, z2, z3⟩ := he
      obtain ⟨z', k1, k2, -⟩ := sg_pl (Ops.cp 0 V)
      obtain rfl := fst_eq z1 k1
      exact ⟨z, fun j hj => absurd hj (z1 j), k2, .inr ⟨z2, by rw [z3, gt_sg _ _ k2]; exact .inr (.inr (.inl ⟨en, .inl rfl⟩))⟩⟩), LL_sg.2 hd'⟩

/-- **An insertion below a new point keeps the invariant.** -/
theorem InvM.ins (h : InvM N K) (hK : DnS K) (hO : Ok K V) (hn : ¬ N.E (Ops.cp 0 V)) : InvM N (Ins K V) := by
  have hW := h.laws
  have hL := h.lin
  obtain ⟨L', W'⟩ := ins_M hK hW hL hO
  have nE : ∀ {y}, nw V y → ¬ N.E y := fun hy g => hO.new _ hy (h.E _ g)
  have pt : ∀ {l}, PT N l → PT K l := fun hl => ⟨fun i hi => h.E _ (hl.1 i hi), fun i j hj hij => (hl.2 i j hj hij).imp_right (h.lt _ _ (hl.1 i (lt_tr _ _ _ hij hj))).2⟩
  have xd : ∀ {x}, N.E x → K.lt x (Ops.cp 0 V) := fun hx => h.up _ _ hx hO.hd hn
  refine ⟨W', L', h.gE, fun x hx => .inl (h.E x hx), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hy
    refine ⟨fun g => ?_, fun g => .inl ((h.lt _ _ hy).2 g)⟩
    rcases g with g | ⟨g, -⟩ | ⟨g, g'⟩ | g
    · exact (h.lt _ _ hy).1 g
    · exact absurd hy (nE g)
    · exact absurd (g'.elim (fun e => e ▸ xd hy) fun g' => hL.tr _ _ _ g' (xd hy)) (hL.irr _)
    · obtain ⟨i, j, h1, h2, h3, h4⟩ := g
      exact absurd hy (nE ((mem_pl _ _).2 ⟨j, h2, h4⟩))
  · intro x y hx hy hy'
    rcases hy with hy | hy
    · exact .inl (h.up _ _ hx hy hy')
    · exact .inr (.inl ⟨hy, xd hx⟩)
  · exact fun x l hx hl => (old_R1 hW hL hO (h.E _ hx) (pt hl)).trans (h.a1 _ _ hx hl)
  · exact fun x y hy => (old_R2 hW hL hO (h.E _ hy)).trans (h.a2 _ _ hy)
  · intro x l hx hl g
    have xN := h.gE x hx
    obtain ⟨t, t1, t2, t3⟩ := up_list hL hO (h.E _ xN) (xd xN) hl g
    exact ⟨hl, g, .inl ⟨h.E _ xN, t, h.gd _ _ hx t1 t3, t2⟩⟩
  · intro x y hx hy hy' g
    rcases hy with hy | hy
    · exact h.ng _ _ hx hy hy' ((old_R1 hW hL hO (h.E _ hx) (PT_sg hy)).1 g)
    · exact h.ng _ _ hx hO.hd hn (new_R1 hW hL hO (h.E _ hx) hy g).2
  · obtain ⟨b, hb⟩ := h.bas
    obtain ⟨b', hb'⟩ := bd_x V
    obtain ⟨c, c1, c2⟩ := mx_ex b b'
    refine ⟨c, fun x y hx hy g => ?_⟩
    rcases g with g | ⟨g, z, g1, g2⟩ | g
    · obtain ⟨z, z1, z2, z3, z4⟩ := hb x y hx hy g
      exact ⟨z, lt_tr _ _ _ z1 c1, z2, z3, .inl z4⟩
    · by_cases hz : N.E z
      · exact ⟨z, lt_tr _ _ _ (lt_tr _ _ _ (lt_sg _) (hb' _ _ g2)) c2, hz, g1.imp_right (h.a2 _ _ hz).1, .inr (.inl ⟨g, z, .inl rfl, g2⟩)⟩
      · rcases g1 with rfl | g1
        · exact absurd hx hz
        obtain ⟨w, w1, w2, w3, w4⟩ := hb x z hx hz g1
        exact ⟨w, lt_tr _ _ _ w1 c1, w2, w3, .inr (.inl ⟨g, z, .inr w4, g2⟩)⟩
    · exact absurd hx (nE (p2_new hW hL hO g).1)
theorem InvM.self (h : GdM N) : InvM N N :=
  ⟨h.laws, h.lin, h.gE, fun _ h => h, fun _ _ _ => Iff.rfl, fun _ _ _ g g' => absurd g g', fun _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, h.g1, fun _ _ _ g g' => absurd g g',
    ⟨zero M, fun _ _ _ g g' => absurd (h.laws.s2 _ _ g').2.1 g⟩⟩

/-! ### 5. The start -/

/-- The points that may have relation 2 to points above N: good, with relation 2 to all later good points. -/
def Hi (N : Sr (Num M)) (x : Num M) : Prop := N.G x ∧ ∀ y, N.G y → N.lt x y → N.R2 x y

theorem dn_hi (h : DnS N) : Dn₁ (Hi N) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold Hi; dn
theorem hi_C (hN : GdM N) (hd : ¬ N.E d) : TopC N (Hi N) d := by
  have hW := hN.laws
  refine ⟨hd, fun x h => h.1, fun x y g h => ⟨hN.g2 _ _ h.1 (hW.sub _ _ g), fun z hz k => ?_⟩, fun x y h => h.2 y⟩
  obtain ⟨-, yE, -⟩ := hW.s2 _ _ g
  rcases hN.lin.tot z y (hN.gE _ hz) yE with rfl | e | e
  · exact g
  · exact hW.mix _ _ _ g (hN.g1 _ _ hz (PT_sg yE) (LL_sg.2 e)) k
  · exact hW.tr2 _ _ _ g (h.2 z hz e)

/-- V above all of N. Entry 0 of V is a number d that is not a point; it stands for the end of N and is taken away. -/
noncomputable def stS (N : Sr (Num M)) (V : Num M) : Sr (Num M) := del (Ins (topS N (Hi N) (Ops.cp 0 V)) V) (Ops.cp 0 V)
/-- V may stand above N (compare `Sta`). -/
structure StaM (N : Sr (Num M)) (V : Num M) : Prop where
  nE : ¬ N.E (Ops.cp 0 V)
  ok : Ok (topS N (Hi N) (Ops.cp 0 V)) V
  mu : ∀ x, ¬ mu V x

theorem DnS.st (h : DnS N) (V) : DnS (stS N V) := ((h.top (dn_hi h) _).ins V).del _

/-- **V above N satisfies the laws and the invariant.** -/
theorem st_inv (hD : DnS N) (hN : GdM N) (hV : StaM N V) : InvM N (stS N V) ∧ (∀ x, (stS N V).E x ↔ N.E x ∨ nw V x) := by
  have hC := hi_C hN hV.nE
  have hT := top_M hN hC
  have hO := hV.ok
  have hW := hT.laws
  have hL := hT.lin
  obtain ⟨L', W'⟩ := ins_M (hD.top (dn_hi hD) _) hW hL hO
  have nd : ∀ {x}, N.E x → ¬ x = Ops.cp 0 V := fun hx e => hV.nE (e ▸ hx)
  have wd : ∀ {x}, nw V x → ¬ x = Ops.cp 0 V := fun hx e => hO.new _ hx (e ▸ hO.hd)
  have nN : ∀ {x}, nw V x → ¬ N.E x := fun hx g => hO.new _ hx (.inl g)
  have E : ∀ x, (stS N V).E x ↔ N.E x ∨ nw V x := fun x =>
    ⟨fun g => g.1.elim (fun k => .inl (k.resolve_right g.2)) .inr, fun g => g.elim (fun g => ⟨.inl (.inl g), nd g⟩) fun g => ⟨.inr g, wd g⟩⟩
  have pd : ∀ {l}, PT N l → ∀ i, below i (Ops.ln l) → ¬ Ops.gt l i = Ops.cp 0 V := fun hl i hi => nd (hl.1 i hi)
  have xd : ∀ {x}, N.E x → (topS N (Hi N) (Ops.cp 0 V)).lt x (Ops.cp 0 V) := fun hx => .inr ⟨hx, rfl⟩
  refine ⟨⟨del_laws W', del_lin L', hN.gE, fun x hx => (E x).2 (.inl hx), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, E⟩
  · intro x y hy
    refine ⟨fun g => ?_, fun g => ⟨.inl (.inl g), nd (hN.lin.s _ _ g).1, nd hy⟩⟩
    have xE : (stS N V).E x := ⟨(L'.s _ _ g.1).1, g.2.1⟩
    rcases (E x).1 xE with hx | hx
    · exact (top_lt hN hC hy).1 ((old_lt hL hO (.inl hx) (.inl hy)).1 g.1)
    · exact absurd (L'.tr _ _ _ g.1 (.inr (.inl ⟨hx, xd hy⟩))) (L'.irr _)
  · intro x y hx hy hy'
    have hy := ((E y).1 hy).resolve_left hy'
    exact ⟨.inr (.inl ⟨hy, xd hx⟩), nd hx, wd hy⟩
  · intro x l hx hl
    have k := (old_R1 hW hL hO (.inl hx) (PT_top hl)).trans (top_R1 hN hC (x := x) hl)
    exact ⟨fun g => k.1 g.1, fun g => ⟨k.2 g, nd hx, pd hl⟩⟩
  · intro x y hy
    have k := (old_R2 (x := x) hW hL hO (.inl hy)).trans (top_R2 hN hC hy)
    exact ⟨fun g => k.1 g.1, fun g => ⟨k.2 g, nd (hN.laws.s2 _ _ g).1, nd hy⟩⟩
  · intro x l hx hl g
    have hxE := hN.gE _ hx
    obtain ⟨p, q⟩ := del_PT.1 hl
    have g' := (del_LL (nd_sg (nd hxE)) q).1 g
    obtain ⟨t, t1, t2, t3⟩ := up_list hL hO (.inl hxE) (xd hxE) p g'
    exact ⟨⟨p, g', .inl ⟨.inl hxE, t, hT.g1 _ _ (.inl hx) t1 t3, t2⟩⟩, nd hxE, q⟩
  · intro x y hx hy hy' g
    have hy := ((E y).1 hy).resolve_left hy'
    have k := (new_R1 hW hL hO (.inl hx) hy g.1).2
    exact (hT.g2 _ _ (.inr rfl) k).resolve_right (nd hx)
  · obtain ⟨b, hb⟩ := bd_x V
    refine ⟨b, fun x y hx hy g => ?_⟩
    have hy : nw V y := ((E y).1 ⟨(W'.s2 _ _ g.1).2.1, g.2.2⟩).resolve_left hy
    rcases g.1 with k | ⟨k, z, k1, k2⟩ | k
    · exact absurd (hW.s2 _ _ k).2.1 (hO.new _ hy)
    · have hz : N.E z := by
        rcases (hO.sx _ _ k2).2 with e | e
        · exact absurd (hN.laws.s2 _ _ e).2.1 hV.nE
        · exact hN.gE _ e.2.1
      exact ⟨z, lt_tr _ _ _ (lt_sg _) (hb _ _ k2), hz, k1.imp_right (top_R2 hN hC hz).1, .inr (.inl ⟨k, z, .inl rfl, k2⟩), nd hz, g.2.2⟩
    · exact absurd hx (nN (p2_new hW hL hO k).1)

/-! ### 6. A template over N put below a new point -/

/-- **Rule (V).** V is allowed over N below c; b is a new point with c ⊏₂ b. Then V is allowed below b. (V′ is V with b in place of c.) -/
theorem ok_move (h : InvM N K) (hN : GdM N) {V V' c b : Num M} (e0 : Ops.cp 0 V = c) (e0' : Ops.cp 0 V' = b) (e1 : Ops.cp 1 V' = Ops.cp 1 V)
    (e2 : Ops.cp 2 V' = Ops.cp 2 V) (e3 : Ops.cp 3 V' = Ops.cp 3 V) (e4 : Ops.cp 4 V' = Ops.cp 4 V) (e5 : Ops.cp 5 V' = Ops.cp 5 V)
    (hO : Ok N V) (hm : ∀ x, ¬ mu V x) (hcb : K.R2 c b) (hb : ¬ N.E b) (hw : ∀ x, nw V x → ¬ K.E x) : Ok K V' := by
  subst e0
  have hW := h.laws
  have hL := h.lin
  have n : nw V' = nw V := funext fun x => by unfold nw; rw [e1]
  have q : ql V' = ql V := funext₂ fun x y => by unfold ql; rw [e1]
  have r1 : p1 V' = p1 V := funext₂ fun x y => by unfold p1; rw [e2]
  have r2 : p2 V' = p2 V := funext₂ fun x y => by unfold p2; rw [e3]
  have rx : px V' = px V := funext₂ fun x y => by unfold px; rw [e4]
  have m : mu V' = mu V := funext fun x => by unfold mu; rw [e5]
  have cE := hO.hd
  have hcb' := (hW.s2 _ _ hcb).2.2
  have bE := (hW.s2 _ _ hcb).2.1
  -- the orders agree on the points that occur
  let A := fun x => nw V x ∨ N.lt x (Ops.cp 0 V)
  have aE : ∀ {x}, N.lt x (Ops.cp 0 V) → N.E x := fun h => (hN.lin.s _ _ h).1
  have L : ∀ {x y}, A x → A y → (InsL K V' x y ↔ InsL N V x y) := by
    intro x y hx hy
    have cx : ∀ {x}, N.lt x (Ops.cp 0 V) → K.lt x b := fun g => hL.tr _ _ _ ((h.lt _ _ cE).2 g) hcb'
    have no : ∀ {x}, N.lt x (Ops.cp 0 V) → ¬ (x = b ∨ K.lt b x) := fun {x} g k => hL.irr x (k.elim (fun e => by have := cx g; rwa [← e] at this) fun k => hL.tr _ _ _ (cx g) k)
    have no' : ∀ {x}, N.lt x (Ops.cp 0 V) → ¬ (x = Ops.cp 0 V ∨ N.lt (Ops.cp 0 V) x) := fun {x} g k => hN.lin.irr x (k.elim (fun e => by have := g; rwa [← e] at this) fun k => hN.lin.tr _ _ _ g k)
    unfold InsL; rw [n, q, e0']
    refine or_congr ?_ (or_congr ?_ (or_congr ?_ Iff.rfl))
    · rcases hy with hy | hy
      · exact ⟨fun g => absurd (hL.s _ _ g).2 (hw _ hy), fun g => absurd (hN.lin.s _ _ g).2 (hO.new _ hy)⟩
      · exact h.lt _ _ (aE hy)
    · refine and_congr_right fun hy' => ?_
      rcases hx with hx | hx
      · exact ⟨fun g => absurd (hL.s _ _ g).1 (hw _ hx), fun g => absurd (hN.lin.s _ _ g).1 (hO.new _ hx)⟩
      · exact ⟨fun _ => hx, fun _ => cx hx⟩
    · refine and_congr_right fun hx' => ?_
      rcases hy with hy | hy
      · exact ⟨fun g => absurd (g.elim (fun e => e ▸ bE) fun g => (hL.s _ _ g).2) (hw _ hy), fun g => absurd (g.elim (fun e => e ▸ cE) fun g => (hN.lin.s _ _ g).2) (hO.new _ hy)⟩
      · exact ⟨fun g => absurd g (no hy), fun g => absurd g (no' hy)⟩
  have lA : ∀ {x t}, p1 V x t → ∀ i, below i (Ops.ln t) → A (Ops.gt t i) := fun h i hi => hO.par _ _ _ h hi
  have sA : ∀ {x}, nw V x → ∀ i, below i (Ops.ln (Ops.sg x)) → A (Ops.gt (Ops.sg x) i) := fun h i hi => by rw [gt_sg _ _ hi]; exact .inl h
  have LL' : ∀ {l l'}, (∀ i, below i (Ops.ln l) → A (Ops.gt l i)) → (∀ i, below i (Ops.ln l') → A (Ops.gt l' i)) → (LL (InsL K V') l l' ↔ LL (InsL N V) l l') :=
    fun a a' => ⟨LL_mono fun i hi hi' => (L (a i hi) (a' i hi')).1, LL_mono fun i hi hi' => (L (a i hi) (a' i hi')).2⟩
  have LE' : ∀ {l l'}, (∀ i, below i (Ops.ln l) → A (Ops.gt l i)) → (∀ i, below i (Ops.ln l') → A (Ops.gt l' i)) → (LE (InsL K V') l l' ↔ LE (InsL N V) l l') :=
    fun a a' => or_congr Iff.rfl (LL' a a')
  have vi' : ∀ {x i}, vi N V x i → vi K V' x i := fun ⟨y, h1, h2⟩ => ⟨y, h1.imp_right fun h1 => (h.a2 _ _ (hN.laws.s2 _ _ h1).2.1).2 h1, by rw [rx]; exact h2⟩
  refine ⟨by rw [e0']; exact bE, by rw [n]; exact hw, by rw [e1]; exact hO.inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t a
    rw [r1] at a; rw [n]
    obtain ⟨h1, h2, h3⟩ := hO.s1 _ _ a
    refine ⟨h1, ⟨fun i hi => ?_, fun i j hj hij => (h2.2 i j hj hij).imp_right (L (lA a j hj) (lA a i (lt_tr _ _ _ hij hj))).2⟩, (LL' (sA h1) (lA a)).2 h3⟩
    unfold InsE; rw [n]
    exact (h2.1 i hi).imp_left (h.E _)
  · intro x t i a hi
    rw [r1] at a; rw [n, e0']
    exact (lA a i hi).imp_right fun g => hL.tr _ _ _ ((h.lt _ _ cE).2 g) hcb'
  · intro x y a
    rw [r2] at a; rw [q, r1]
    obtain ⟨h1, t, h2, h3⟩ := hO.s2 _ _ a
    obtain ⟨i, j, k1, k2, k3, k4⟩ := h1
    exact ⟨⟨i, j, k1, k2, k3, k4⟩, t, h2, (LE' (sA ((mem_pl _ _).2 ⟨j, k2, k4⟩)) (lA h2)).2 h3⟩
  · intro x y a
    rw [rx] at a; rw [n, e0']
    exact ⟨(hO.sx _ _ a).1, hW.tr2 _ _ _ ((h.a2 _ _ cE).2 (hO.sx _ _ a).2) hcb⟩
  · intro x a; rw [m] at a; exact absurd a (hm x)
  · intro x y t t' a a' c e
    rw [r1] at a a'; rw [q] at c; rw [r1]
    obtain ⟨u, u1, u2⟩ := hO.c2 _ _ _ _ a a' c ((LE' (sA (hO.s1 _ _ a').1) (lA a)).1 e)
    exact ⟨u, u1, (LE' (lA a') (lA u1)).2 u2⟩
  · rw [r2]; exact hO.c4
  · intro x y z t a c c' b' e
    rw [r2] at a ⊢; rw [q] at c c'; rw [r1] at b'
    obtain ⟨i, j, k1, k2, k3, k4⟩ := c'
    exact hO.c5 _ _ _ _ a c ⟨i, j, k1, k2, k3, k4⟩ b' ((LE' (sA ((mem_pl _ _).2 ⟨j, k2, k4⟩)) (lA b')).1 e)
  · intro x y z a a'
    rw [rx] at a; rw [r2] at a'
    exact vi' (hO.c7 _ _ _ a a')
  · intro x y z t a c b' e
    rw [rx] at a; rw [q] at c; rw [r1] at b'
    exact vi' (hO.c8 _ _ _ _ a c b' ((LE' (sA (hO.sx _ _ a).1) (lA b')).1 e))
  · intro x y t a; rw [m] at a; exact absurd a (hm y)
  · intro x y a; rw [m] at a; exact absurd a (hm y)
  · intro x y z _ _ _ a; rw [m] at a; exact absurd a (hm y)

#print axioms top_M
#print axioms st_inv
#print axioms InvM.ins
#print axioms ok_move
end QiOutside
