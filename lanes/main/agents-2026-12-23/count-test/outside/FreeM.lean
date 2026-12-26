import RunM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The stages of the free extension C(Q/N).** The data of a step are a number τ: entry 0 is d, 1 the list G, 2 the parameters F, 3 the targets U, 4 the points marked for d,
5 the new names. `Mv` says when data are allowed at stage n (compare `RoadFree.Move`), `run_ex` gives the sequence of the stages (compare `run`, `run_ok`). -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K : Sr (Num M)} {V Q x y l τ : Num M}

/-! ### 1. The renaming as a relation -/

/-- y is the new name of x. -/
def Rn (τ x y : Num M) : Prop := (∃ i, Ops.lt i (Ops.ln (Ops.cp 1 τ)) ∧ Ops.gt (Ops.cp 1 τ) i = x ∧ y = Ops.gt (Ops.cp 5 τ) i) ∨ (¬ Ops.mem x (Ops.cp 1 τ) ∧ y = x)
def Img (τ s t : Num M) : Prop := Ops.ln t = Ops.ln s ∧ ∀ i, Ops.lt i (Ops.ln s) → Rn τ (Ops.gt s i) (Ops.gt t i)
/-- τ and t have the same data, except for the names. -/
def Cmp (t τ : Num M) : Prop := Ops.cp 0 τ = Ops.cp 0 t ∧ Ops.cp 1 τ = Ops.cp 1 t ∧ Ops.cp 2 τ = Ops.cp 2 t ∧ Ops.cp 3 τ = Ops.cp 3 t ∧ Ops.cp 4 τ = Ops.cp 4 t
/-- The list G has no point twice. -/
def Inj (G : Num M) : Prop := ∀ i j, Ops.lt i j → Ops.lt j (Ops.ln G) → ¬ Ops.gt G i = Ops.gt G j

theorem Rn_iff (gi : Inj (Ops.cp 1 τ)) : Rn τ x y ↔ y = rn (Ops.cp 1 τ) (Ops.cp 5 τ) x := by
  constructor
  · rintro (⟨i, h1, rfl, h3⟩ | ⟨h1, h2⟩)
    · exact h3.trans (rn_new gi h1).symm
    · exact h2.trans (rn_old h1).symm
  · intro h
    by_cases e : Ops.mem x (Ops.cp 1 τ)
    · obtain ⟨i, h1, rfl⟩ := (mem_pl _ _).1 e
      exact .inl ⟨i, h1, rfl, h.trans (rn_new gi h1)⟩
    · exact .inr ⟨e, h.trans (rn_old e)⟩
theorem Img_iff (gi : Inj (Ops.cp 1 τ)) {s t : Num M} : Img τ s t ↔ t = mp (rn (Ops.cp 1 τ) (Ops.cp 5 τ)) s := by
  have r := dt_rn (w := Ops.cp 5 τ) gi
  constructor
  · rintro ⟨h1, h2⟩
    exact (mp_eq r _ _ h1 fun i hi => (Rn_iff gi).1 (h2 i hi)).symm
  · rintro rfl
    exact ⟨mp_ln r _, fun i hi => (Rn_iff gi).2 (mp_gt r _ hi)⟩

/-- Q is the task for the data τ (`Tsk`, without functions). -/
def TR (K : Sr (Num M)) (τ Q : Num M) : Prop :=
  Ops.cp 0 Q = Ops.cp 0 τ ∧ Ops.cp 1 Q = Ops.cp 5 τ ∧
  (∀ x t, p1 Q x t ↔ ∃ g s, (Ops.mem g (Ops.cp 1 τ) ∧ (Ops.mem s (Ops.cp 3 τ) ∨ ∃ g', Ops.mem g' (Ops.cp 1 τ) ∧ s = Ops.sg g') ∧
    (∀ i, Ops.lt i (Ops.ln s) → Ops.mem (Ops.gt s i) (Ops.cp 2 τ) ∨ Ops.mem (Ops.gt s i) (Ops.cp 1 τ)) ∧ K.R1 g s) ∧ Rn τ g x ∧ Img τ s t) ∧
  (∀ x y, p2 Q x y ↔ ∃ g h, (Ops.mem g (Ops.cp 1 τ) ∧ Ops.mem h (Ops.cp 1 τ) ∧ K.R2 g h) ∧ Rn τ g x ∧ Rn τ h y) ∧
  (∀ x y, px Q x y ↔ ∃ g, (Ops.mem x (Ops.cp 2 τ) ∧ Ops.mem g (Ops.cp 1 τ) ∧ K.R2 x g) ∧ Rn τ g y) ∧
  ∀ x, mu Q x ↔ ∃ g, (Ops.mem g (Ops.cp 1 τ) ∧ Ops.mem g (Ops.cp 4 τ)) ∧ Rn τ g x
/-- The task for data τ. -/
abbrev TT (K : Sr (Num M)) (τ Q : Num M) : Prop := Tsk K (Ops.cp 0 τ) (Ops.cp 1 τ) (Ops.cp 5 τ) (Ops.cp 2 τ) (Ops.cp 3 τ) (fun g => Ops.mem g (Ops.cp 4 τ)) Q
theorem TR_iff (gi : Inj (Ops.cp 1 τ)) : TR K τ Q ↔ TT K τ Q := by
  unfold TR
  simp only [Rn_iff gi, Img_iff gi]
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

section dn
theorem dn_rn : Dn₃ (Rn (M := M)) := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below
  have a4 := dn_mem (M := M); have c1 := dt_cp (M := M) 1; have c5 := dt_cp (M := M) 5
  show Dn₃ fun τ x y : Num M => Rn τ x y; unfold Rn; dn
theorem dn_img : Dn₃ (Img (M := M)) := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below; have r := dn_rn (M := M)
  show Dn₃ fun τ x y : Num M => Img τ x y; unfold Img; dn
theorem dn_cmp : Dn₂ (Cmp (M := M)) := by
  have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1; have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4
  show Dn₂ fun t τ : Num M => Cmp t τ; unfold Cmp; dn
theorem dn_TR {S : Num M → Sr (Num M)} (h : Dn3 S) : Dn₃ fun V τ Q => TR (S V) τ Q := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below; have r := dn_rn (M := M); have r' := dn_img (M := M)
  have a4 := dn_mem (M := M); have a5 := dt_pr (M := M); have a6 := dt_sg (M := M); have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1
  have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4; have c5 := dt_cp (M := M) 5
  have h3 := h.R1; have h4 := h.R2
  have P1 : Dn₃ (p1 (α := Num M)) := by show Dn₃ fun V x t : Num M => p1 V x t; unfold p1; dn
  have P2 : Dn₃ (p2 (α := Num M)) := by show Dn₃ fun V x t : Num M => p2 V x t; unfold p2; dn
  have PX : Dn₃ (px (α := Num M)) := by show Dn₃ fun V x t : Num M => px V x t; unfold px; dn
  have MU : Dn₂ (mu (α := Num M)) := by show Dn₂ fun V x : Num M => mu V x; unfold mu; dn
  have key : ∀ {r1 r2 : Num M → Num M → Num M → Prop}, Dn₃ r1 → Dn₃ r2 → Dn₃ fun V τ Q => TR ⟨fun _ => False, fun _ _ => False, r1 V, r2 V, fun _ => False⟩ τ Q := by
    intro r1 r2 h1 h2
    unfold TR; dsimp only
    refine .and (by dn) (.and (by dn) (.and ?_ (.and ?_ (.and ?_ ?_)))) <;> dn
  exact key h3 h4
end dn

/-! ### 2. Allowed data -/

/-- The part of the conditions that is the same for all rules. -/
def Cm (N K : Sr (Num M)) (t : Num M) : Prop :=
  K.E (Ops.cp 0 t) ∧ ¬ N.E (Ops.cp 0 t) ∧ (∀ i j, Ops.lt i j → Ops.lt j (Ops.ln (Ops.cp 1 t)) → K.lt (Ops.gt (Ops.cp 1 t) i) (Ops.gt (Ops.cp 1 t) j)) ∧
    (∀ g, Ops.mem g (Ops.cp 1 t) → K.E g) ∧ ∀ x, Ops.mem x (Ops.cp 2 t) → K.lt x (Ops.cp 0 t)
/-- Downward reflection, relation 1. -/
def Md1 (K : Sr (Num M)) (t : Num M) : Prop :=
  ∃ b, K.R1 (Ops.cp 0 t) b ∧ (∀ g, Ops.mem g (Ops.cp 1 t) → (g = Ops.cp 0 t ∨ K.lt (Ops.cp 0 t) g) ∧ LL K.lt (Ops.sg g) b) ∧
    (∀ s, Ops.mem s (Ops.cp 3 t) → LL K.lt s b) ∧ ∀ x, ¬ Ops.mem x (Ops.cp 4 t)
/-- Downward reflection, relation 2. -/
def Md2 (K : Sr (Num M)) (t : Num M) : Prop :=
  ∃ b, K.R2 (Ops.cp 0 t) b ∧ (∀ g, Ops.mem g (Ops.cp 1 t) → (g = Ops.cp 0 t ∨ K.lt (Ops.cp 0 t) g) ∧ K.lt g b) ∧
    (∀ x g, Ops.mem g (Ops.cp 1 t) → K.R2 x (Ops.cp 0 t) → K.R2 x g → ∃ y, Ops.mem y (Ops.cp 2 t) ∧ (y = x ∨ K.R2 x y) ∧ K.R2 y g) ∧
    ∀ g, Ops.mem g (Ops.cp 1 t) → (Ops.mem g (Ops.cp 4 t) ↔ K.R1 g (Ops.sg b))
/-- Upward reflection of points that came directly below a after the stage P. -/
def Mu' (N P K : Sr (Num M)) (t : Num M) : Prop :=
  ∃ a, P.E a ∧ ¬ N.E a ∧ K.R2 a (Ops.cp 0 t) ∧ (∀ g, Ops.mem g (Ops.cp 1 t) → ¬ N.E g ∧ K.lt g a ∧ ∀ z, P.E z → K.lt z a → K.lt z g) ∧
    (∀ x, Ops.mem x (Ops.cp 2 t) → P.E x ∧ K.lt x a) ∧ ∀ x, ¬ Ops.mem x (Ops.cp 4 t)
/-- The names w of τ are a copy of G in S. -/
def KpR (S : Sr (Num M)) (τ : Num M) : Prop :=
  Ops.ln (Ops.cp 5 τ) = Ops.ln (Ops.cp 1 τ) ∧ (∀ i j, Ops.lt i j → Ops.lt j (Ops.ln (Ops.cp 1 τ)) → S.lt (Ops.gt (Ops.cp 5 τ) i) (Ops.gt (Ops.cp 5 τ) j)) ∧
  (∀ i s t, Ops.lt i (Ops.ln (Ops.cp 1 τ)) → (Ops.mem s (Ops.cp 3 τ) ∨ ∃ g', Ops.mem g' (Ops.cp 1 τ) ∧ s = Ops.sg g') →
    (∀ j, Ops.lt j (Ops.ln s) → Ops.mem (Ops.gt s j) (Ops.cp 2 τ) ∨ Ops.mem (Ops.gt s j) (Ops.cp 1 τ)) →
    S.R1 (Ops.gt (Ops.cp 1 τ) i) s → Img τ s t → S.R1 (Ops.gt (Ops.cp 5 τ) i) t) ∧
  (∀ i j, Ops.lt i (Ops.ln (Ops.cp 1 τ)) → Ops.lt j (Ops.ln (Ops.cp 1 τ)) → S.R2 (Ops.gt (Ops.cp 1 τ) i) (Ops.gt (Ops.cp 1 τ) j) → S.R2 (Ops.gt (Ops.cp 5 τ) i) (Ops.gt (Ops.cp 5 τ) j)) ∧
  ∀ x i, Ops.mem x (Ops.cp 2 τ) → Ops.lt i (Ops.ln (Ops.cp 1 τ)) → S.R2 x (Ops.gt (Ops.cp 1 τ) i) → S.R2 x (Ops.gt (Ops.cp 5 τ) i)
/-- G has copies cofinally below c. -/
def CofD (N : Sr (Num M)) (c t : Num M) : Prop :=
  ∀ H, (∀ h, Ops.mem h H → N.lt h c) → ∃ τ, Cmp t τ ∧ KpR N τ ∧ ∀ i, Ops.lt i (Ops.ln (Ops.cp 1 τ)) → N.lt (Ops.gt (Ops.cp 5 τ) i) c ∧ ∀ h, Ops.mem h H → N.lt h (Ops.gt (Ops.cp 5 τ) i)
/-- Upward reflection from a point c of N. -/
def Mv' (N K : Sr (Num M)) (t : Num M) : Prop :=
  ∃ c, N.G c ∧ K.R2 c (Ops.cp 0 t) ∧ (∀ g, Ops.mem g (Ops.cp 1 t) → N.E g ∧ N.lt g c) ∧
    (∀ x, Ops.mem x (Ops.cp 2 t) → N.lt x c ∧ ∀ g, Ops.mem g (Ops.cp 1 t) → N.lt x g ∧ (N.R2 x g → N.R2 x c)) ∧ CofD N c t ∧ ∀ x, ¬ Ops.mem x (Ops.cp 4 t)

def Le (j n : Num M) : Prop := j = n ∨ Ops.lt j n
/-- **The data t are allowed at stage n** of the sequence S. -/
def Mv (N : Sr (Num M)) (S : Num M → Sr (Num M)) (n t : Num M) : Prop :=
  Cm N (S n) t ∧ (Md1 (S n) t ∨ Md2 (S n) t ∨ (∃ j, Le j n ∧ Mu' N (S j) (S n) t) ∨ Mv' N (S n) t)

/-- Allowed data with new names satisfy `Dat`. -/
theorem mv_dat (hN : GdM N) {S : Num M → Sr (Num M)} {n t : Num M} (h : InvM N (S n)) (hH : ∀ j, Le j n → HisM (S n) (S j).E) (hm : Mv N S n t) (e : Cmp t τ)
    (w1 : Ops.ln (Ops.cp 5 τ) = Ops.ln (Ops.cp 1 τ)) (w2 : ∀ x, Ops.mem x (Ops.cp 5 τ) → ¬ (S n).E x) (w3 : Inj (Ops.cp 5 τ)) :
    Dat (S n) (Ops.cp 0 τ) (Ops.cp 1 τ) (Ops.cp 5 τ) (Ops.cp 2 τ) fun g => Ops.mem g (Ops.cp 4 τ) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := e
  have hW := h.laws
  have hL := h.lin
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hm⟩ := hm
  rw [e1] at w1
  simp only [e0, e1, e2, e4]
  have geo : Geo (S n) (Ops.cp 0 t) (Ops.cp 1 t) (Ops.cp 5 τ) (Ops.cp 2 t) := ⟨h3, h4, w1, w2, w3, h5⟩
  have no : ∀ {m : Num M → Prop}, (∀ x, ¬ m x) → m = fun _ => False := fun g => funext fun x => propext ⟨g x, False.elim⟩
  rcases hm with ⟨b, m1, m2, m3, m4⟩ | ⟨b, m1, m2, m3, m4⟩ | ⟨j, hj, a, m1, m2, m3, m4, m5, m6⟩ | ⟨c, m1, m2, m3, m4, m5, m6⟩
  · rw [no m4]; exact dat_d1 hW hL geo m1 m2
  · have D := dat_d2 hW hL geo m1 m2 fun x g hg k1 k2 => m3 x g hg k1 k2
    exact ⟨D.hd, D.Gi, D.GE, D.wl, D.wn, D.wi, D.F1, D.F2, D.f6, fun g g' hg hg' k k1 k2 => (m4 _ hg).2 (D.f9 g g' hg hg' ((m4 _ hg').1 k) k1 k2),
      fun g x hg k => D.f10 g x hg ((m4 _ hg).1 k), fun g g' h hg hg' hh k k1 k2 k3 => D.f5 g g' h hg hg' hh k k1 k2 ((m4 _ hg').1 k3)⟩
  · rw [no m6]
    refine dat_up h1 geo (fun x g hx hg => (m4 g hg).2.2 _ (m5 x hx).1 (m5 x hx).2) fun x g hx hg k => ?_
    exact hW.tr2 _ _ _ (((hH j hj).2 a g x m1 (h4 g hg) (m4 g hg).2.1 (m4 g hg).2.2 (m5 x hx).1).2 k) m3
  · rw [no m6]
    refine dat_up h1 geo (fun x g hx hg => (h.lt _ _ (m3 g hg).1).2 ((m4 x hx).2 g hg).1) fun x g hx hg k => ?_
    exact hW.tr2 _ _ _ ((h.a2 _ _ (hN.gE _ m1)).2 (((m4 x hx).2 g hg).2 ((h.a2 _ _ (m3 g hg).1).1 k))) m2

/-! ### 3. "Allowed" is arithmetical -/

section dn
theorem dn_mv (hN : DnS N) {S : Num M → Sr (Num M)} (h : Dn3 S) : Dn₃ fun n c t => Mv N (fun j => S (Ops.gt c j)) n t := by
  have a' := dt_ln (M := M); have a2 := dt_gt (M := M); have a3 : Dn₂ (M := M) Ops.lt := dn_below; have r := dn_rn (M := M); have r' := dn_img (M := M); have r2 := dn_cmp (M := M)
  have a4 := dn_mem (M := M); have a6 := dt_sg (M := M); have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1
  have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4; have c5 := dt_cp (M := M) 5
  obtain ⟨n1, n2, n3, n4, n5⟩ := hN
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  have hj := dn3_LL h2
  generalize he : (fun V x => (S V).E x) = e at h1
  generalize hl : (fun V x y => (S V).lt x y) = l at h2
  generalize hr : (fun V x y => (S V).R1 x y) = r at h3
  generalize hs : (fun V x y => (S V).R2 x y) = s at h4
  generalize hu : (fun V a b => LL (fun x y => (S V).lt x y) a b) = u at hj
  have k0 : Dn₂ fun V t => e V (Ops.cp 0 t) ∧ ¬ N.E (Ops.cp 0 t) ∧ (∀ i j, Ops.lt i j → Ops.lt j (Ops.ln (Ops.cp 1 t)) → l V (Ops.gt (Ops.cp 1 t) i) (Ops.gt (Ops.cp 1 t) j)) ∧
    (∀ g, Ops.mem g (Ops.cp 1 t) → e V g) ∧ ∀ x, Ops.mem x (Ops.cp 2 t) → l V x (Ops.cp 0 t) := by dn
  have k1 : Dn₂ fun V t => ∃ b, r V (Ops.cp 0 t) b ∧ (∀ g, Ops.mem g (Ops.cp 1 t) → (g = Ops.cp 0 t ∨ l V (Ops.cp 0 t) g) ∧ u V (Ops.sg g) b) ∧
    (∀ s, Ops.mem s (Ops.cp 3 t) → u V s b) ∧ ∀ x, ¬ Ops.mem x (Ops.cp 4 t) := by dn
  have k2 : Dn₂ fun V t => ∃ b, s V (Ops.cp 0 t) b ∧ (∀ g, Ops.mem g (Ops.cp 1 t) → (g = Ops.cp 0 t ∨ l V (Ops.cp 0 t) g) ∧ l V g b) ∧
    (∀ x g, Ops.mem g (Ops.cp 1 t) → s V x (Ops.cp 0 t) → s V x g → ∃ y, Ops.mem y (Ops.cp 2 t) ∧ (y = x ∨ s V x y) ∧ s V y g) ∧
    ∀ g, Ops.mem g (Ops.cp 1 t) → (Ops.mem g (Ops.cp 4 t) ↔ r V g (Ops.sg b)) := by dn
  have k3 : Dn₃ fun P V t => ∃ a, e P a ∧ ¬ N.E a ∧ s V a (Ops.cp 0 t) ∧ (∀ g, Ops.mem g (Ops.cp 1 t) → ¬ N.E g ∧ l V g a ∧ ∀ z, e P z → l V z a → l V z g) ∧
    (∀ x, Ops.mem x (Ops.cp 2 t) → e P x ∧ l V x a) ∧ ∀ x, ¬ Ops.mem x (Ops.cp 4 t) := by dn
  have kp : Dn₁ (KpR N) := by
    show Dn₁ fun τ => KpR N τ; unfold KpR
    refine .and (by dn) (.and (by dn) (.and ?_ (.and ?_ ?_))) <;> dn
  have kc : Dn₂ (CofD N) := by show Dn₂ fun c t => CofD N c t; unfold CofD; dn
  have k4 : Dn₂ fun V t => ∃ c, N.G c ∧ s V c (Ops.cp 0 t) ∧ (∀ g, Ops.mem g (Ops.cp 1 t) → N.E g ∧ N.lt g c) ∧
    (∀ x, Ops.mem x (Ops.cp 2 t) → N.lt x c ∧ ∀ g, Ops.mem g (Ops.cp 1 t) → N.lt x g ∧ (N.R2 x g → N.R2 x c)) ∧ CofD N c t ∧ ∀ x, ¬ Ops.mem x (Ops.cp 4 t) := by dn
  have fin : ∀ {A B C D : Num M → Num M → Prop} {E : Num M → Num M → Num M → Prop}, Dn₂ A → Dn₂ B → Dn₂ C → Dn₂ D → Dn₃ E →
      Dn₃ fun n c t => A (Ops.gt c n) t ∧ (B (Ops.gt c n) t ∨ C (Ops.gt c n) t ∨ (∃ j, (j = n ∨ Ops.lt j n) ∧ E (Ops.gt c j) (Ops.gt c n) t) ∨ D (Ops.gt c n) t) := by
    intro A B C D E hA hB hC hD hE; dn
  have := fin k0 k1 k2 k4 k3
  subst he hl hr hs hu
  exact this
end dn

/-! ### 4. The recursion -/

/-- New names, also different from e. -/
def Fr (K : Sr (Num M)) (e τ : Num M) : Prop := Ops.ln (Ops.cp 5 τ) = Ops.ln (Ops.cp 1 τ) ∧ (∀ x, Ops.mem x (Ops.cp 5 τ) → ¬ K.E x ∧ ¬ x = e) ∧ Inj (Ops.cp 5 τ)

/-- **One step** with the data t: from stage n to stage n + 1. -/
def Stp (N : Sr (Num M)) (V : Num M → Num M) (t n : Num M) : Prop :=
  (Mv N (fun j => stS N (V j)) n t ∧ ∃ τ Q, Cmp t τ ∧ Fr (stS N (V n)) (Ops.cp 0 (V n)) τ ∧ TT (stS N (V n)) τ Q ∧ StaM N (V (succ n)) ∧
    stS N (V (succ n)) = Ins (stS N (V n)) Q) ∨ (¬ Mv N (fun j => stS N (V j)) n t ∧ V (succ n) = V n)

#print axioms mv_dat
#print axioms dn_mv
end QiOutside
