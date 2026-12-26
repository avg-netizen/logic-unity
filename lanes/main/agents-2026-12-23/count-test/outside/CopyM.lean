import ListsM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The task that copies a finite set of points.** K is a structure given by sets of M, G a finite increasing list of its points, w new numbers for them, F a finite set of
parameters, U a finite set of target lists. `task_ex`: there is a task V that asks for all relations of G over F, with targets from U; and V is allowed at d if
`Dat` holds. Compare `RoadFree.tmpl`, `tmpl_clo`. `dat_d1`, `dat_d2`, `dat_up`: this is so for the rules of the free extension (compare `move_ok`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M]

/-! ### 1. Finite sets -/

theorem bd_m : ∀ c : Num M, ∃ b, ∀ x, Ops.mem x c → below x b := trG (fun α o => ∀ c : α, ∃ b, ∀ x, o.mem x c → o.lt x b) (by tp) fun c =>
  ⟨(L c).sum + 1, fun x h => Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _ h)⟩
theorem mem_im {f : Num M → Num M} (h : Dt₁ f) (c x : Num M) (hx : Ops.mem x c) : Ops.mem (f x) (mp f c) := by
  obtain ⟨i, h1, h2⟩ := (mem_pl _ _).1 hx
  exact (mem_pl _ _).2 ⟨i, by rwa [mp_ln h], by rw [mp_gt h _ h1, h2]⟩
theorem mk6 : ∀ a b c d e f : Num M, ∃ D, Ops.cp 0 D = a ∧ Ops.cp 1 D = b ∧ Ops.cp 2 D = c ∧ Ops.cp 3 D = d ∧ Ops.cp 4 D = e ∧ Ops.cp 5 D = f :=
  trG (fun α o => ∀ a b c d e f : α, ∃ D, o.cp 0 D = a ∧ o.cp 1 D = b ∧ o.cp 2 D = c ∧ o.cp 3 D = d ∧ o.cp 4 D = e ∧ o.cp 5 D = f) (by tp) fun a b c d e f => by
    refine ⟨Encodable.encode [a, b, c, d, e, f], ?_⟩
    show QiOutside.gt _ 0 = a ∧ QiOutside.gt _ 1 = b ∧ QiOutside.gt _ 2 = c ∧ QiOutside.gt _ 3 = d ∧ QiOutside.gt _ 4 = e ∧ QiOutside.gt _ 5 = f
    unfold QiOutside.gt; rw [L_encode]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. The data and the renaming -/

/-- Data of a copy: G is to be copied directly below d, with the new names w; F is the set of parameters; m says which points are related to d. -/
structure Dat (K : Sr (Num M)) (d G w F : Num M) (m : Num M → Prop) : Prop where
  hd : K.E d
  Gi : ∀ i j, below i j → below j (Ops.ln G) → K.lt (Ops.gt G i) (Ops.gt G j)
  GE : ∀ g, Ops.mem g G → K.E g
  wl : Ops.ln w = Ops.ln G
  wn : ∀ x, Ops.mem x w → ¬ K.E x
  wi : ∀ i j, below i j → below j (Ops.ln w) → ¬ Ops.gt w i = Ops.gt w j
  F1 : ∀ x, Ops.mem x F → K.lt x d
  F2 : ∀ x g, Ops.mem x F → Ops.mem g G → K.lt x g
  f6 : ∀ x g, Ops.mem x F → Ops.mem g G → K.R2 x g → K.R2 x d
  f9 : ∀ g g', Ops.mem g G → Ops.mem g' G → m g' → K.lt g g' → K.R1 g (Ops.sg g') → m g
  f10 : ∀ g x, Ops.mem g G → m g → K.R2 x d → ∃ y, Ops.mem y F ∧ (y = x ∨ K.R2 x y) ∧ K.R2 y g
  f5 : ∀ g g' h, Ops.mem g G → Ops.mem g' G → Ops.mem h G → K.R2 g h → K.lt g g' → K.lt g' h → m g' → K.R2 g g'

open Classical in
/-- The new name of a point of G. -/
noncomputable def rn (G w x : Num M) : Num M := if h : ∃ i, below i (Ops.ln G) ∧ Ops.gt G i = x then Ops.gt w h.choose else x

variable {K : Sr (Num M)} {d G w F U V : Num M} {m : Num M → Prop}

theorem rn_old {x : Num M} (h : ¬ Ops.mem x G) : rn G w x = x := dif_neg fun g => h ((mem_pl _ _).2 g)
theorem rn_new (gi : ∀ i j, below i j → below j (Ops.ln G) → ¬ Ops.gt G i = Ops.gt G j) {i : Num M} (h : below i (Ops.ln G)) :
    rn G w (Ops.gt G i) = Ops.gt w i := by
  have e : ∃ j, below j (Ops.ln G) ∧ Ops.gt G j = Ops.gt G i := ⟨i, h, rfl⟩
  have s := e.choose_spec
  unfold rn; rw [dif_pos e]
  congr 1
  rcases num_tri e.choose i with k | k | k
  · exact absurd s.2 (gi _ _ k h)
  · exact k
  · exact absurd s.2.symm (gi _ _ k s.1)
theorem dt_rn (gi : ∀ i j, below i j → below j (Ops.ln G) → ¬ Ops.gt G i = Ops.gt G j) : Dt₁ (rn G w) := by
  have a := dt_gt (M := M); have a' := dt_ln (M := M)
  have k : Dn₂ fun x y => (∃ i, below i (Ops.ln G) ∧ Ops.gt G i = x ∧ y = Ops.gt w i) ∨ ((¬ ∃ i, below i (Ops.ln G) ∧ Ops.gt G i = x) ∧ y = x) := by dn
  refine Dn.congr k fun u => ⟨?_, fun h => ?_⟩
  · rintro (⟨i, h1, h2, h3⟩ | ⟨h1, h2⟩)
    · exact h3.trans (by rw [← h2, rn_new gi h1])
    · exact h2.trans (show rn G w u.1.2 = u.1.2 from dif_neg h1).symm
  · by_cases e : ∃ i, below i (Ops.ln G) ∧ Ops.gt G i = u.1.2
    · obtain ⟨i, h1, h2⟩ := e
      exact .inl ⟨i, h1, h2, by rw [h, ← h2, rn_new gi h1]⟩
    · exact .inr ⟨e, h.trans (show rn G w u.1.2 = u.1.2 from dif_neg e)⟩

/-- V asks for the relations of G over F, with targets in U. -/
structure Tsk (K : Sr (Num M)) (d G w F U : Num M) (m : Num M → Prop) (V : Num M) : Prop where
  c0 : Ops.cp 0 V = d
  c1 : Ops.cp 1 V = w
  t1 : ∀ x t, p1 V x t ↔ ∃ g s, (Ops.mem g G ∧ (Ops.mem s U ∨ ∃ g', Ops.mem g' G ∧ s = Ops.sg g') ∧
    (∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) ∧ K.R1 g s) ∧ x = rn G w g ∧ t = mp (rn G w) s
  t2 : ∀ x y, p2 V x y ↔ ∃ g h, (Ops.mem g G ∧ Ops.mem h G ∧ K.R2 g h) ∧ x = rn G w g ∧ y = rn G w h
  tx : ∀ x y, px V x y ↔ ∃ g, (Ops.mem x F ∧ Ops.mem g G ∧ K.R2 x g) ∧ y = rn G w g
  tm : ∀ x, mu V x ↔ ∃ g, (Ops.mem g G ∧ m g) ∧ x = rn G w g

theorem Dat.gi (h : Dat K d G w F m) (hL : LinS K) : ∀ i j, below i j → below j (Ops.ln G) → ¬ Ops.gt G i = Ops.gt G j := fun i j hij hj e =>
  hL.irr _ (e ▸ h.Gi i j hij hj)

theorem dt_mp {f : Num M → Num M} (h : Dt₁ f) : Dt₁ (mp f) := by
  have a := dt_gt (M := M); have a' := dt_ln (M := M)
  have k : Dn₂ fun l c => Ops.ln c = Ops.ln l ∧ ∀ i, below i (Ops.ln l) → Ops.gt c i = f (Ops.gt l i) := by dn
  exact Dn.congr k fun u => ⟨fun e => (mp_eq h _ _ e.1 e.2).symm, fun e => by
    have e : u.2 = mp f u.1.2 := e
    rw [e]; exact ⟨mp_ln h _, fun i hi => mp_gt h _ hi⟩⟩

theorem bd4 (a b c e : Num M) : ∃ z, below a z ∧ below b z ∧ below c z ∧ below e z := by
  obtain ⟨x, h1, h2⟩ := mx_ex a b
  obtain ⟨y, h3, h4⟩ := mx_ex c e
  obtain ⟨z, h5, h6⟩ := mx_ex x y
  exact ⟨z, lt_tr _ _ _ h1 h5, lt_tr _ _ _ h2 h5, lt_tr _ _ _ h3 h6, lt_tr _ _ _ h4 h6⟩

/-- **The task exists.** -/
theorem task_ex (hK : DnS K) (hm : Dn₁ m) (gi : ∀ i j, below i j → below j (Ops.ln G) → ¬ Ops.gt G i = Ops.gt G j) (d F U : Num M) : ∃ V, Tsk K d G w F U m V := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rn G w := ⟨_, rfl⟩
  have r := dt_rn (w := w) gi
  rw [← hρ] at r
  have r' := dt_mp r
  obtain ⟨h1, h2, h3, h4, h5⟩ := hK
  have a := dt_sg (M := M); have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 := dn_mem (M := M)
  obtain ⟨b1, hb1⟩ := bd_m (mp ρ G)
  obtain ⟨b2, hb2⟩ := bd_m (mp (mp ρ) U)
  obtain ⟨b3, hb3⟩ := bd_m (mp (mp ρ) (mp Ops.sg G))
  obtain ⟨b4, hb4⟩ := bd_m F
  obtain ⟨b, k1, k2, k3, k4⟩ := bd4 b1 b2 b3 b4
  have e1 : ∀ g, Ops.mem g G → below (ρ g) b := fun g hg => lt_tr _ _ _ (hb1 _ (mem_im r _ _ hg)) k1
  obtain ⟨c2, q2⟩ := fin2_ex (R := fun x t => ∃ g s, (Ops.mem g G ∧ (Ops.mem s U ∨ ∃ g', Ops.mem g' G ∧ s = Ops.sg g') ∧
    (∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G) ∧ K.R1 g s) ∧ x = ρ g ∧ t = mp ρ s) (by dn) b (by
      rintro x t ⟨g, s, ⟨hg, hs, -, -⟩, rfl, rfl⟩
      refine ⟨e1 g hg, ?_⟩
      rcases hs with hs | ⟨g', hg', rfl⟩
      · exact lt_tr _ _ _ (hb2 _ (mem_im r' _ _ hs)) k2
      · exact lt_tr _ _ _ (hb3 _ (mem_im r' _ _ (mem_im a _ _ hg'))) k3)
  obtain ⟨c3, q3⟩ := fin2_ex (R := fun x y => ∃ g h, (Ops.mem g G ∧ Ops.mem h G ∧ K.R2 g h) ∧ x = ρ g ∧ y = ρ h) (by dn) b (by
    rintro x y ⟨g, h, ⟨hg, hh, -⟩, rfl, rfl⟩; exact ⟨e1 g hg, e1 h hh⟩)
  obtain ⟨c4, q4⟩ := fin2_ex (R := fun x y => ∃ g, (Ops.mem x F ∧ Ops.mem g G ∧ K.R2 x g) ∧ y = ρ g) (by dn) b (by
    rintro x y ⟨g, ⟨hx, hg, -⟩, rfl⟩; exact ⟨lt_tr _ _ _ (hb4 _ hx) k4, e1 g hg⟩)
  obtain ⟨c5, q5⟩ := fin_ex (R := fun x => ∃ g, (Ops.mem g G ∧ m g) ∧ x = ρ g) (by dn) b
  obtain ⟨V, v0, v1, v2, v3, v4, v5⟩ := mk6 d w c2 c3 c4 c5
  subst hρ
  refine ⟨V, v0, v1, ?_, ?_, ?_, ?_⟩
  · intro x t; unfold p1; rw [v2]; exact q2 x t
  · intro x y; unfold p2; rw [v3]; exact q3 x y
  · intro x y; unfold px; rw [v4]; exact q4 x y
  · intro x; unfold mu; rw [v5]; exact (q5 x).trans (and_iff_right_of_imp (by rintro ⟨g, ⟨hg, -⟩, rfl⟩; exact e1 g hg))

/-! ### 3. The task is allowed -/

theorem PT_sg {y : Num M} (hy : K.E y) : PT K (Ops.sg y) :=
  ⟨fun i hi => by rwa [gt_sg _ _ hi], fun i j hj hij => .inl (by rw [gt_sg _ _ hj, gt_sg _ _ (lt_tr _ _ _ hij hj)])⟩
theorem Pat.Lw.cutR (hW : Lw K) (hL : LinS K) {x y l : Num M} (h : K.R1 x l) (g : K.lt x y) (e : LE K.lt (Ops.sg y) l) : K.R1 x (Ops.sg y) :=
  hW.btw _ _ _ h (PT_sg (hL.s _ _ g).2) (LL_sg.2 g) e

section allowed
variable (hW : Lw K) (hL : LinS K) (h : Dat K d G w F m) (hV : Tsk K d G w F U m V)
include hL h

theorem nmF {x} (hx : Ops.mem x F) : ¬ Ops.mem x G := fun g => hL.irr _ (h.F2 _ _ hx g)
theorem rn_F {x} (hx : Ops.mem x F) : rn G w x = x := rn_old (nmF hL h hx)
theorem rn_G {g} (hg : Ops.mem g G) : Ops.mem (rn G w g) w := by
  obtain ⟨i, h1, rfl⟩ := (mem_pl _ _).1 hg
  rw [rn_new (h.gi hL) h1]; exact (mem_pl _ _).2 ⟨i, by rwa [h.wl], rfl⟩
include hV
theorem nwG {g} (hg : Ops.mem g G) : nw V (rn G w g) := by unfold nw; rw [hV.c1]; exact rn_G hL h hg
theorem nwE {x} (hx : nw V x) : ¬ K.E x := by unfold nw at hx; rw [hV.c1] at hx; exact h.wn x hx
theorem ql_G {g g'} (hg : Ops.mem g G) (hg' : Ops.mem g' G) : ql V (rn G w g) (rn G w g') ↔ K.lt g g' := by
  obtain ⟨i, h1, rfl⟩ := (mem_pl _ _).1 hg
  obtain ⟨j, h2, rfl⟩ := (mem_pl _ _).1 hg'
  rw [rn_new (h.gi hL) h1, rn_new (h.gi hL) h2]
  unfold ql; rw [hV.c1, h.wl]
  have wj : ∀ {i j}, below i (Ops.ln G) → below j (Ops.ln G) → Ops.gt w i = Ops.gt w j → i = j := fun {i j} a b e => by
    rcases num_tri i j with k | k | k
    · exact absurd e (h.wi _ _ k (by rwa [h.wl]))
    · exact k
    · exact absurd e.symm (h.wi _ _ k (by rwa [h.wl]))
  constructor
  · rintro ⟨i', j', a, b, e, e'⟩
    obtain rfl := wj (lt_tr _ _ _ a b) h1 e
    obtain rfl := wj b h2 e'
    exact h.Gi _ _ a b
  · intro k
    refine ⟨i, j, ?_, h2, rfl, rfl⟩
    rcases num_tri i j with a | rfl | a
    · exact a
    · exact absurd k (hL.irr _)
    · exact absurd (hL.tr _ _ _ k (h.Gi _ _ a h1)) (hL.irr _)

theorem ql_mem {x y} (g : ql V x y) : nw V x ∧ nw V y := by
  obtain ⟨i, j, a, b, rfl, rfl⟩ := g
  exact ⟨(mem_pl _ _).2 ⟨i, lt_tr _ _ _ a b, rfl⟩, (mem_pl _ _).2 ⟨j, b, rfl⟩⟩

/-- The renaming keeps the order of the points of F and G, in both directions. -/
theorem rn_lt {a b} (ha : Ops.mem a F ∨ Ops.mem a G) (hb : Ops.mem b F ∨ Ops.mem b G) : InsL K V (rn G w a) (rn G w b) ↔ K.lt a b := by
  have nE : ∀ {g}, Ops.mem g G → ¬ K.E (rn G w g) := fun hg => nwE hL h hV (nwG hL h hV hg)
  have FE : ∀ {x}, Ops.mem x F → K.E x := fun hx => (hL.s _ _ (h.F1 _ hx)).1
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [rn_F hL h ha, rn_F hL h hb]
    refine ⟨?_, .inl⟩
    rintro (g | ⟨g, -⟩ | ⟨g, -⟩ | g)
    · exact g
    · exact absurd (FE hb) (nwE hL h hV g)
    · exact absurd (FE ha) (nwE hL h hV g)
    · exact absurd (FE ha) (nwE hL h hV (ql_mem hL h hV g).1)
  · rw [rn_F hL h ha]
    exact ⟨fun _ => h.F2 _ _ ha hb, fun _ => .inr (.inl ⟨nwG hL h hV hb, by rw [hV.c0]; exact h.F1 _ ha⟩)⟩
  · rw [rn_F hL h hb]
    refine ⟨?_, fun g => absurd (hL.tr _ _ _ g (h.F2 _ _ hb ha)) (hL.irr _)⟩
    rintro (g | ⟨g, -⟩ | ⟨-, g⟩ | g)
    · exact absurd (hL.s _ _ g).1 (nE ha)
    · exact absurd (FE hb) (nwE hL h hV g)
    · rw [hV.c0] at g
      exact absurd (g.elim (fun g => g ▸ h.F1 _ hb) fun g => hL.tr _ _ _ g (h.F1 _ hb)) (hL.irr _)
    · exact absurd (FE hb) (nwE hL h hV (ql_mem hL h hV g).2)
  · refine ⟨?_, fun g => .inr (.inr (.inr ((ql_G hL h hV ha hb).2 g)))⟩
    rintro (g | ⟨-, g⟩ | ⟨-, g⟩ | g)
    · exact absurd (hL.s _ _ g).1 (nE ha)
    · exact absurd (hL.s _ _ g).1 (nE ha)
    · rw [hV.c0] at g
      exact absurd (g.elim (fun g => g ▸ h.hd) fun g => (hL.s _ _ g).2) (nE hb)
    · exact (ql_G hL h hV ha hb).1 g

theorem rn_inj {a b} (ha : Ops.mem a F ∨ Ops.mem a G) (hb : Ops.mem b F ∨ Ops.mem b G) (e : rn G w a = rn G w b) : a = b := by
  have hE : ∀ {x}, Ops.mem x F ∨ Ops.mem x G → K.E x := fun hx => hx.elim (fun hx => (hL.s _ _ (h.F1 _ hx)).1) (h.GE _)
  have irr : ∀ {x}, Ops.mem x F ∨ Ops.mem x G → ¬ InsL K V (rn G w x) (rn G w x) := fun hx g => hL.irr _ ((rn_lt hL h hV hx hx).1 g)
  rcases hL.tot a b (hE ha) (hE hb) with k | k | k
  · exact k
  · have := (rn_lt hL h hV ha hb).2 k; rw [e] at this; exact absurd this (irr hb)
  · have := (rn_lt hL h hV hb ha).2 k; rw [e] at this; exact absurd this (irr hb)

/-- For the entries of lists over F and G. -/
theorem rn_LE {g s} (hg : Ops.mem g G) (hs : ∀ i, below i (Ops.ln s) → Ops.mem (Ops.gt s i) F ∨ Ops.mem (Ops.gt s i) G)
    (e : LE (InsL K V) (Ops.sg (rn G w g)) (mp (rn G w) s)) : LE K.lt (Ops.sg g) s := by
  have r := dt_rn (w := w) (h.gi hL)
  rw [← mp_sg r] at e
  have k : ∀ i, below i (Ops.ln (Ops.sg g)) → Ops.mem (Ops.gt (Ops.sg g) i) F ∨ Ops.mem (Ops.gt (Ops.sg g) i) G := fun i hi => by rw [gt_sg _ _ hi]; exact .inr hg
  exact LE_mp r (fun i hi hj => (rn_lt hL h hV (k i hi) (hs i hj)).1) (fun i hi hj => rn_inj hL h hV (k i hi) (hs i hj)) e

include hW
/-- **The task is allowed.** -/
theorem task_ok : Ok K V := by
  have r := dt_rn (w := w) (h.gi hL)
  have n := fun {g} => nwG hL h hV (g := g)
  have q := fun {g g'} => ql_G hL h hV (g := g) (g' := g')
  have inj := fun {a b} (ha : Ops.mem a G) (hb : Ops.mem b G) => rn_inj hL h hV (.inr ha) (.inr hb)
  have le := fun {g s} => rn_LE hL h hV (g := g) (s := s)
  have sgG : ∀ {g}, Ops.mem g G → ∀ i, below i (Ops.ln (Ops.sg g)) → Ops.mem (Ops.gt (Ops.sg g) i) F ∨ Ops.mem (Ops.gt (Ops.sg g) i) G := fun hg i hi => by
    rw [gt_sg _ _ hi]; exact .inr hg
  have E1 : ∀ {a}, Ops.mem a F ∨ Ops.mem a G → InsE K V (rn G w a) := fun ha => ha.elim (fun ha => by
    rw [rn_F hL h ha]; exact .inl (hL.s _ _ (h.F1 _ ha)).1) fun ha => .inr (n ha)
  refine ⟨by rw [hV.c0]; exact h.hd, fun x => nwE hL h hV, by rw [hV.c1]; exact h.wi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t a
    obtain ⟨g, s, ⟨hg, -, hs, hR⟩, rfl, rfl⟩ := (hV.t1 _ _).1 a
    obtain ⟨-, h2, h3⟩ := hW.s1 _ _ hR
    refine ⟨n hg, ⟨fun i hi => ?_, fun i j hj hij => ?_⟩, ?_⟩
    · rw [mp_ln r] at hi; rw [mp_gt r _ hi]; exact E1 (hs i hi)
    · rw [mp_ln r] at hj
      have hi := lt_tr _ _ _ hij hj
      rw [mp_gt r _ hj, mp_gt r _ hi]
      exact (h2.2 i j hj hij).imp (congrArg _) (rn_lt hL h hV (hs j hj) (hs i hi)).2
    · rw [← mp_sg r]
      exact mp_LL r (fun i hi hj => (rn_lt hL h hV (sgG hg i hi) (hs i hj)).2) h3
  · intro x t i a hi
    obtain ⟨g, s, ⟨hg, -, hs, hR⟩, rfl, rfl⟩ := (hV.t1 _ _).1 a
    rw [mp_ln r] at hi; rw [mp_gt r _ hi]
    rcases hs i hi with k | k
    · right; rw [rn_F hL h k, hV.c0]; exact h.F1 _ k
    · exact .inl (n k)
  · intro x y a
    obtain ⟨g, g', ⟨hg, hg', hR⟩, rfl, rfl⟩ := (hV.t2 _ _).1 a
    exact ⟨(q hg hg').2 (hW.s2 _ _ hR).2.2, _, (hV.t1 _ _).2 ⟨g, Ops.sg g', ⟨hg, .inr ⟨g', hg', rfl⟩, sgG hg', hW.sub _ _ hR⟩, rfl, rfl⟩, .inl (mp_sg r _).symm⟩
  · intro x y a
    obtain ⟨g, ⟨hx, hg, hR⟩, rfl⟩ := (hV.tx _ _).1 a
    exact ⟨n hg, by rw [hV.c0]; exact h.f6 _ _ hx hg hR⟩
  · intro x a
    obtain ⟨g, ⟨hg, -⟩, rfl⟩ := (hV.tm _).1 a
    exact n hg
  · intro x y t t' a a' c e
    obtain ⟨g, s, ⟨hg, -, hs, hR⟩, rfl, rfl⟩ := (hV.t1 _ _).1 a
    obtain ⟨g', s', ⟨hg', hU', hs', hR'⟩, rfl, rfl⟩ := (hV.t1 _ _).1 a'
    have k := (q hg hg').1 c
    exact ⟨_, (hV.t1 _ _).2 ⟨g, s', ⟨hg, hU', hs', hW.tr1 _ _ _ (hW.cutR hL hR k (le hg' hs e)) hR'⟩, rfl, rfl⟩, .inl rfl⟩
  · intro x y z a a'
    obtain ⟨g, g', ⟨hg, hg', hR⟩, rfl, rfl⟩ := (hV.t2 _ _).1 a
    obtain ⟨g1, g2, ⟨hg1, hg2, hR'⟩, e, rfl⟩ := (hV.t2 _ _).1 a'
    obtain rfl := inj hg' hg1 e
    exact (hV.t2 _ _).2 ⟨g, g2, ⟨hg, hg2, hW.tr2 _ _ _ hR hR'⟩, rfl, rfl⟩
  · intro x y z t a c c' b e
    obtain ⟨g, g', ⟨hg, hg', hR⟩, rfl, rfl⟩ := (hV.t2 _ _).1 a
    obtain ⟨g1, s, ⟨hg1, -, hs, hR'⟩, rfl, rfl⟩ := (hV.t1 _ _).1 b
    exact (hV.t2 _ _).2 ⟨g, g1, ⟨hg, hg1, hW.mix _ _ _ hR (hW.cutR hL hR' ((q hg1 hg').1 c') (le hg' hs e)) ((q hg hg1).1 c)⟩, rfl, rfl⟩
  · intro x y z a a'
    obtain ⟨g, ⟨hx, hg, hR⟩, rfl⟩ := (hV.tx _ _).1 a
    obtain ⟨g1, g2, ⟨hg1, hg2, hR'⟩, e, rfl⟩ := (hV.t2 _ _).1 a'
    obtain rfl := inj hg hg1 e
    exact ⟨x, .inl rfl, (hV.tx _ _).2 ⟨g2, ⟨hx, hg2, hW.tr2 _ _ _ hR hR'⟩, rfl⟩⟩
  · intro x y z t a c b e
    obtain ⟨g, ⟨hx, hg, hR⟩, rfl⟩ := (hV.tx _ _).1 a
    obtain ⟨g1, s, ⟨hg1, -, hs, hR'⟩, rfl, rfl⟩ := (hV.t1 _ _).1 b
    exact ⟨x, .inl rfl, (hV.tx _ _).2 ⟨g1, ⟨hx, hg1, hW.mix _ _ _ hR (hW.cutR hL hR' ((q hg1 hg).1 c) (le hg hs e)) (h.F2 _ _ hx hg1)⟩, rfl⟩⟩
  · intro x y t a c b e
    obtain ⟨g', ⟨hg', hm⟩, rfl⟩ := (hV.tm _).1 a
    obtain ⟨g, s, ⟨hg, -, hs, hR⟩, rfl, rfl⟩ := (hV.t1 _ _).1 b
    have k := (q hg hg').1 c
    exact (hV.tm _).2 ⟨g, ⟨hg, h.f9 _ _ hg hg' hm k (hW.cutR hL hR k (le hg' hs e))⟩, rfl⟩
  · intro x y a b
    obtain ⟨g, ⟨hg, hm⟩, rfl⟩ := (hV.tm _).1 a
    rw [hV.c0] at b
    obtain ⟨z, h1, h2, h3⟩ := h.f10 _ _ hg hm b
    exact ⟨z, h2, (hV.tx _ _).2 ⟨g, ⟨h1, hg, h3⟩, rfl⟩⟩
  · intro x y z a c c' b
    obtain ⟨g, g', ⟨hg, hg', hR⟩, rfl, rfl⟩ := (hV.t2 _ _).1 a
    obtain ⟨g1, ⟨hg1, hm⟩, rfl⟩ := (hV.tm _).1 b
    exact (hV.t2 _ _).2 ⟨g, g1, ⟨hg, hg1, h.f5 _ _ _ hg hg1 hg' hR ((q hg hg1).1 c) ((q hg1 hg').1 c') hm⟩, rfl, rfl⟩
end allowed

#print axioms task_ex
#print axioms task_ok
end QiOutside
