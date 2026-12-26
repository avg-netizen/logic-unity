import RenM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Change of names: runs, legal tasks, models.** -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S P : Sr (Num M)} {σ ρ f : Num M → Num M} {V V' Q Q' V₀ V₁ W W' x y l l' t t' u τ τ' a b c d n H s : Num M}

/-! ### 1. Data -/

/-- t' are the data t with the names changed. -/
structure Dm (σ : Num M → Num M) (t t' : Num M) : Prop where
  c0 : Ops.cp 0 t' = σ (Ops.cp 0 t)
  c1 : Ops.cp 1 t' = mp σ (Ops.cp 1 t)
  c2 : Ops.cp 2 t' = mp σ (Ops.cp 2 t)
  c3 : Ops.cp 3 t' = mp (mp σ) (Ops.cp 3 t)
  c4 : Ops.cp 4 t' = mp σ (Ops.cp 4 t)
  c5 : Ops.cp 5 t' = mp σ (Ops.cp 5 t)

theorem dm_ex (σ : Num M → Num M) (t : Num M) : ∃ t', Dm σ t t' := by
  obtain ⟨t', a, b, c, d, e, f⟩ := mk6 (σ (Ops.cp 0 t)) (mp σ (Ops.cp 1 t)) (mp σ (Ops.cp 2 t)) (mp (mp σ) (Ops.cp 3 t)) (mp σ (Ops.cp 4 t)) (mp σ (Ops.cp 5 t))
  exact ⟨t', a, b, c, d, e, f⟩

variable (hs : Ivl σ)
include hs

theorem Ivl.mm2 (l : Num M) : mp (mp σ) (mp (mp σ) l) = l := by
  have d := dt_mp hs.dt
  exact (mp_mp d d (dt_comp d d) l).trans (mp_id (dt_comp d d) fun i _ => hs.mm _)
theorem Dm.symm (h : Dm σ t t') : Dm σ t' t :=
  ⟨by rw [h.c0, hs.i], by rw [h.c1, hs.mm], by rw [h.c2, hs.mm], by rw [h.c3, hs.mm2], by rw [h.c4, hs.mm], by rw [h.c5, hs.mm]⟩
theorem Ivl.fa {P : Num M → Prop} : (∀ x, P (σ x)) ↔ ∀ x, P x := ⟨fun h x => hs.i x ▸ h (σ x), fun h x => h _⟩
theorem Ivl.fal {P : Num M → Prop} : (∀ x, P (mp σ x)) ↔ ∀ x, P x := ⟨fun h x => hs.mm x ▸ h (mp σ x), fun h x => h _⟩
theorem Ivl.ex {P : Num M → Prop} : (∃ x, P (σ x)) ↔ ∃ x, P x := ⟨fun ⟨x, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨σ x, by rwa [hs.i]⟩⟩
theorem Ivl.exl {P : Num M → Prop} : (∃ x, P (mp σ x)) ↔ ∃ x, P x := ⟨fun ⟨x, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨mp σ x, by rwa [hs.mm]⟩⟩
theorem Ivl.fa2 {P : Num M → Num M → Prop} : (∀ x y, P (σ x) (σ y)) ↔ ∀ x y, P x y := ⟨fun h x y => hs.i x ▸ hs.i y ▸ h (σ x) (σ y), fun h x y => h _ _⟩
theorem Ivl.ex2 {P : Num M → Num M → Prop} : (∃ x y, P (σ x) (σ y)) ↔ ∃ x y, P x y := ⟨fun ⟨x, y, h⟩ => ⟨_, _, h⟩, fun ⟨x, y, h⟩ => ⟨σ x, σ y, by rwa [hs.i, hs.i]⟩⟩
theorem Ivl.exl2 {P : Num M → Num M → Prop} : (∃ x y, P (σ x) (mp σ y)) ↔ ∃ x y, P x y := ⟨fun ⟨x, y, h⟩ => ⟨_, _, h⟩, fun ⟨x, y, h⟩ => ⟨σ x, mp σ y, by rwa [hs.i, hs.mm]⟩⟩
theorem Ivl.eq' : x = σ y ↔ σ x = y := hs.eq.symm
omit hs in
theorem tE : (trS σ S).E x ↔ S.E (σ x) := Iff.rfl
omit hs in
theorem tL : (trS σ S).lt x y ↔ S.lt (σ x) (σ y) := Iff.rfl
omit hs in
theorem tR1 : (trS σ S).R1 x l ↔ S.R1 (σ x) (mp σ l) := Iff.rfl
omit hs in
theorem tR2 : (trS σ S).R2 x y ↔ S.R2 (σ x) (σ y) := Iff.rfl
omit hs in
theorem tG : (trS σ S).G x ↔ S.G (σ x) := Iff.rfl

section data
variable (h : Dm σ t t')
include h
theorem Dm.m1 : Ops.mem x (Ops.cp 1 t') ↔ Ops.mem (σ x) (Ops.cp 1 t) := by rw [h.c1]; exact hs.mem
theorem Dm.m2 : Ops.mem x (Ops.cp 2 t') ↔ Ops.mem (σ x) (Ops.cp 2 t) := by rw [h.c2]; exact hs.mem
theorem Dm.m3 : Ops.mem x (Ops.cp 3 t') ↔ Ops.mem (mp σ x) (Ops.cp 3 t) := by rw [h.c3]; exact hs.mem2
theorem Dm.m4 : Ops.mem x (Ops.cp 4 t') ↔ Ops.mem (σ x) (Ops.cp 4 t) := by rw [h.c4]; exact hs.mem
theorem Dm.m5 : Ops.mem x (Ops.cp 5 t') ↔ Ops.mem (σ x) (Ops.cp 5 t) := by rw [h.c5]; exact hs.mem
theorem Dm.l1 : Ops.ln (Ops.cp 1 t') = Ops.ln (Ops.cp 1 t) := by rw [h.c1, mp_ln hs.dt]
theorem Dm.l5 : Ops.ln (Ops.cp 5 t') = Ops.ln (Ops.cp 5 t) := by rw [h.c5, mp_ln hs.dt]
theorem Dm.g1 (hi : below x (Ops.ln (Ops.cp 1 t))) : Ops.gt (Ops.cp 1 t') x = σ (Ops.gt (Ops.cp 1 t) x) := by rw [h.c1, mp_gt hs.dt _ hi]
theorem Dm.g5 (hi : below x (Ops.ln (Ops.cp 5 t))) : Ops.gt (Ops.cp 5 t') x = σ (Ops.gt (Ops.cp 5 t) x) := by rw [h.c5, mp_gt hs.dt _ hi]

theorem Dm.rn (e : Ops.ln (Ops.cp 5 t) = Ops.ln (Ops.cp 1 t)) : Rn t' x y ↔ Rn t (σ x) (σ y) := by
  unfold Rn
  rw [h.l1 hs, h.m1 hs]
  refine or_congr (exists_congr fun i => and_congr_right fun hi => ?_) (and_congr Iff.rfl ⟨congrArg σ, hs.inj⟩)
  rw [h.g1 hs hi, h.g5 hs (by rw [e]; exact hi), hs.eq, hs.eq]
theorem Dm.img (e : Ops.ln (Ops.cp 5 t) = Ops.ln (Ops.cp 1 t)) : Img t' x y ↔ Img t (mp σ x) (mp σ y) := by
  unfold Img
  rw [mp_ln hs.dt, mp_ln hs.dt]
  refine and_congr_right fun k => forall_congr' fun i => forall_congr' fun hi => ?_
  have hi : below i (Ops.ln x) := hi
  rw [h.rn hs e, mp_gt hs.dt _ hi, mp_gt hs.dt _ (by rw [k]; exact hi)]

theorem Dm.cm : Cm (trS σ N) (trS σ K) t' ↔ Cm N K t := by
  unfold Cm
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ((forall_congr' fun g => ?_).trans hs.fa) ((forall_congr' fun x => ?_).trans hs.fa))))
  · rw [h.c0, tE, hs.i]
  · rw [h.c0, tE, hs.i]
  · rw [h.l1 hs]
    exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij => forall_congr' fun hj => by rw [h.g1 hs hj, h.g1 hs (lt_tr _ _ _ hij hj), tL, hs.i, hs.i]
  · rw [h.m1 hs, tE]
  · rw [h.m2 hs, tL, h.c0, hs.i]
theorem Dm.md1 : Md1 (trS σ K) t' ↔ Md1 K t := by
  unfold Md1
  refine (exists_congr fun b => ?_).trans hs.exl
  refine and_congr (by rw [h.c0, tR1, hs.i]) (and_congr ((forall_congr' fun g => ?_).trans hs.fa) (and_congr ((forall_congr' fun s => ?_).trans hs.fal) ((forall_congr' fun x => ?_).trans hs.fa)))
  · rw [h.m1 hs, hs.LLs, hs.sg, h.c0, tL, hs.i, hs.eq']
  · rw [h.m3 hs, hs.LLs]
  · rw [h.m4 hs]
theorem Dm.md2 : Md2 (trS σ K) t' ↔ Md2 K t := by
  unfold Md2
  refine (exists_congr fun b => ?_).trans hs.ex
  refine and_congr (by rw [h.c0, tR2, hs.i]) (and_congr ((forall_congr' fun g => ?_).trans hs.fa) (and_congr ((forall_congr' fun x => forall_congr' fun g => ?_).trans hs.fa2) ((forall_congr' fun x => ?_).trans hs.fa)))
  · rw [h.m1 hs, h.c0, tL, tL, hs.i, hs.eq']
  · rw [h.m1 hs, h.c0, tR2, tR2, hs.i]
    refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => (exists_congr fun y => ?_).trans hs.ex
    rw [h.m2 hs, tR2, tR2]
    exact and_congr Iff.rfl (and_congr (or_congr ⟨congrArg σ, hs.inj⟩ Iff.rfl) Iff.rfl)
  · rw [h.m1 hs, h.m4 hs, tR1, hs.sg]
theorem Dm.mu : Mu' (trS σ N) (trS σ P) (trS σ K) t' ↔ Mu' N P K t := by
  unfold Mu'
  refine (exists_congr fun b => ?_).trans hs.ex
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr (by rw [h.c0, tR2, hs.i]) (and_congr ((forall_congr' fun g => ?_).trans hs.fa) (and_congr ((forall_congr' fun x => ?_).trans hs.fa) ((forall_congr' fun x => ?_).trans hs.fa)))))
  · rw [h.m1 hs]
    exact forall_congr' fun _ => and_congr Iff.rfl (and_congr Iff.rfl ((forall_congr' fun z => Iff.rfl).trans (hs.fa (P := fun z => P.E z → K.lt z (σ b) → K.lt z (σ g)))))
  · rw [h.m2 hs]; exact Iff.rfl
  · rw [h.m4 hs]

theorem Dm.kp (k : KpR N t) : KpR (trS σ N) t' := by
  obtain ⟨e, k1, k2, k3, k4⟩ := k
  have g5 : ∀ {i}, below i (Ops.ln (Ops.cp 1 t)) → Ops.gt (Ops.cp 5 t') i = σ (Ops.gt (Ops.cp 5 t) i) := fun hi => h.g5 hs (by rw [e]; exact hi)
  refine ⟨by rw [h.l1 hs, h.l5 hs, e], ?_, ?_, ?_, ?_⟩ <;> rw [h.l1 hs]
  · intro i j hij hj; rw [g5 hj, g5 (lt_tr _ _ _ hij hj), tL, hs.i, hs.i]; exact k1 i j hij hj
  · intro i s u hi hs' hf hr hm
    rw [h.g1 hs hi, tR1, hs.i] at hr
    rw [g5 hi, tR1, hs.i]
    refine k2 i (mp σ s) (mp σ u) hi ?_ ?_ hr ((h.img hs e).1 hm)
    · exact hs'.imp (h.m3 hs).1 fun ⟨g, g1, g2⟩ => ⟨_, (h.m1 hs).1 g1, by rw [g2, hs.sg]⟩
    · exact (hs.all (P' := fun x => Ops.mem x (Ops.cp 2 t) ∨ Ops.mem x (Ops.cp 1 t)) fun _ => or_congr (h.m2 hs) (h.m1 hs)).1 hf
  · intro i j hi hj; rw [h.g1 hs hi, h.g1 hs hj, g5 hi, g5 hj, tR2, tR2, hs.i, hs.i, hs.i, hs.i]; exact k3 i j hi hj
  · intro x i hx hi; rw [h.g1 hs hi, g5 hi, tR2, tR2, hs.i, hs.i]; exact k4 _ i ((h.m2 hs).1 hx) hi
theorem Dm.cmp (e : Cmp t τ) (h' : Dm σ τ τ') : Cmp t' τ' := by
  obtain ⟨a, b, c, d, e⟩ := e
  exact ⟨by rw [h.c0, h'.c0, a], by rw [h.c1, h'.c1, b], by rw [h.c2, h'.c2, c], by rw [h.c3, h'.c3, d], by rw [h.c4, h'.c4, e]⟩
theorem Dm.cof₁ (k : CofD N c t) : CofD (trS σ N) (σ c) t' := by
  intro H hH
  obtain ⟨τ, a, b, d⟩ := k (mp σ H) fun y hy => by have := hH _ (hs.mem.1 hy); rwa [tL, hs.i, hs.i] at this
  obtain ⟨τ', h'⟩ := dm_ex σ τ
  refine ⟨τ', h.cmp hs a h', h'.kp hs b, fun i hi => ?_⟩
  have hi : below i (Ops.ln (Ops.cp 1 τ)) := by rwa [h'.l1 hs] at hi
  rw [h'.g5 hs (by rw [b.1]; exact hi), tL, hs.i, hs.i]
  exact ⟨(d i hi).1, fun y hy => by rw [tL, hs.i]; exact (d i hi).2 _ (hs.mem.2 (by rw [hs.i]; exact hy))⟩
theorem Dm.cof : CofD (trS σ N) c t' ↔ CofD N (σ c) t :=
  ⟨fun k => by have := (h.symm hs).cof₁ hs k; rwa [hs.tt] at this, fun k => by have := h.cof₁ hs k; rwa [hs.i] at this⟩
theorem Dm.mv' : Mv' (trS σ N) (trS σ K) t' ↔ Mv' N K t := by
  unfold Mv'
  refine (exists_congr fun b => ?_).trans hs.ex
  refine and_congr Iff.rfl (and_congr (by rw [h.c0, tR2, hs.i]) (and_congr ((forall_congr' fun g => ?_).trans hs.fa) (and_congr ((forall_congr' fun x => ?_).trans hs.fa) (and_congr (h.cof hs) ((forall_congr' fun x => ?_).trans hs.fa)))))
  · rw [h.m1 hs]; exact Iff.rfl
  · rw [h.m2 hs]
    exact forall_congr' fun _ => and_congr Iff.rfl ((forall_congr' fun g => by rw [h.m1 hs]; exact Iff.rfl).trans (hs.fa (P := fun g => Ops.mem g (Ops.cp 1 t) → N.lt (σ x) g ∧ (N.R2 (σ x) g → N.R2 (σ x) (σ b)))))
  · rw [h.m4 hs]
theorem Dm.mv {A : Num M → Sr (Num M)} : Mv (trS σ N) (fun j => trS σ (A j)) n t' ↔ Mv N A n t :=
  and_congr (h.cm hs) (or_congr (h.md1 hs) (or_congr (h.md2 hs) (or_congr (exists_congr fun j => and_congr Iff.rfl (h.mu hs)) (h.mv' hs))))

theorem Dm.ij (k : Inj (Ops.cp 5 t)) : Inj (Ops.cp 5 t') := fun i j hij hj e => by
  rw [h.l5 hs] at hj
  rw [h.g5 hs hj, h.g5 hs (lt_tr _ _ _ hij hj)] at e
  exact k i j hij hj (hs.inj e)
theorem Dm.fr (k : Fr K a t) : Fr (trS σ K) (σ a) t' :=
  ⟨by rw [h.l1 hs, h.l5 hs, k.1], fun x hx => ⟨(k.2.1 _ ((h.m5 hs).1 hx)).1, fun e => (k.2.1 _ ((h.m5 hs).1 hx)).2 (hs.eq.2 e)⟩, h.ij hs k.2.2⟩
theorem Dm.tr (e : Ops.ln (Ops.cp 5 t) = Ops.ln (Ops.cp 1 t)) (r : Rt σ Q Q') (k : TR K t Q) : TR (trS σ K) t' Q' := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := k
  refine ⟨by rw [r.c0, k0, h.c0], by rw [r.c1, k1, h.c5], fun x u => ?_, fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · rw [r.p1, k2]
    refine Iff.symm ((exists_congr fun g => exists_congr fun s => ?_).trans hs.exl2)
    rw [h.rn hs e, h.img hs e, h.m1 hs, h.m3 hs, tR1]
    refine and_congr (and_congr Iff.rfl (and_congr (or_congr Iff.rfl ((exists_congr fun g' => ?_).trans hs.ex)) (and_congr (hs.all (P' := fun x => Ops.mem x (Ops.cp 2 t) ∨ Ops.mem x (Ops.cp 1 t)) fun _ => or_congr (h.m2 hs) (h.m1 hs)) Iff.rfl))) Iff.rfl
    rw [h.m1 hs, ← hs.sg]
    exact and_congr Iff.rfl ⟨congrArg _, fun q => by rw [← hs.mm s, q, hs.mm]⟩
  · rw [r.p2, k3]
    refine Iff.symm ((exists_congr fun g => exists_congr fun s => ?_).trans hs.ex2)
    rw [h.rn hs e, h.rn hs e, h.m1 hs, h.m1 hs, tR2]
  · rw [r.px, k4]
    refine Iff.symm ((exists_congr fun g => ?_).trans hs.ex)
    rw [h.rn hs e, h.m1 hs, h.m2 hs, tR2]
  · rw [r.mu, k5]
    refine Iff.symm ((exists_congr fun g => ?_).trans hs.ex)
    rw [h.rn hs e, h.m1 hs, h.m4 hs]
end data

/-! ### 2. Runs -/

theorem Ivl.his (h : HisM K P.E) : HisM (trS σ K) (trS σ P).E := by
  refine ⟨fun x => h.1 _, fun c q x h1 h2 h3 h4 h5 => ?_⟩
  have := h.2 (σ c) (σ q) (σ x) h1 h2 h3 (fun z hz k => by have := h4 (σ z) (by rw [tE, hs.i]; exact hz) (by rw [tL, hs.i]; exact k); rwa [tL, hs.i] at this) h5
  rwa [tR1, tR1, hs.sg, hs.sg]

theorem rt_fun (V₀ V₁ : Num M) (h : Rt σ V₀ V₁) : ∃ ρ : Num M → Num M, Dt₁ ρ ∧ (∀ x, Rt σ x (ρ x)) ∧ ρ V₀ = V₁ := by
  have d := hs.dt; have d' := dt_mp hs.dt; have a4 := dn_mem (M := M); have a5 := dt_pr (M := M)
  have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1; have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4; have c5 := dt_cp (M := M) 5
  have k : Dn₂ fun V V' : Num M => Ops.cp 0 V' = σ (Ops.cp 0 V) ∧ Ops.cp 1 V' = mp σ (Ops.cp 1 V) ∧ (∀ x t, Ops.mem (Ops.pr x t) (Ops.cp 2 V') ↔ Ops.mem (Ops.pr (σ x) (mp σ t)) (Ops.cp 2 V)) ∧
    (∀ x t, Ops.mem (Ops.pr x t) (Ops.cp 3 V') ↔ Ops.mem (Ops.pr (σ x) (σ t)) (Ops.cp 3 V)) ∧ (∀ x t, Ops.mem (Ops.pr x t) (Ops.cp 4 V') ↔ Ops.mem (Ops.pr (σ x) (σ t)) (Ops.cp 4 V)) ∧
    ∀ x, Ops.mem x (Ops.cp 5 V') ↔ Ops.mem (σ x) (Ops.cp 5 V) := by dn
  have k : Dn₂ (Rt (M := M) σ) := Dn.congr k fun u => ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  obtain ⟨f, df, hf⟩ := skol (R := fun _ V V' => Rt σ V V') (Dn.rel₂ k (Dt.last _).wk (.last _))
  have dg : Dt₁ (f (zero M)) := show Dt (Cx.nil M).more fun d => f (zero M) d.2 from .fn₂ df (.const _ _) (.last _)
  obtain ⟨g, dg', g1, g2⟩ := dt_ite (P := fun x => x = V₀) (.eq (.last _) (.const _ _)) (show Dt₁ fun _ : Num M => V₁ from show Dt (Cx.nil M).more fun _ => V₁ from .const _ _) dg
  refine ⟨g, dg', fun x => ?_, g1 _ rfl⟩
  by_cases e : x = V₀
  · rw [g1 x e, e]; exact h
  · rw [g2 x e]; exact hf _ x (rt_ex hs x)
theorem dm_fun : ∃ δ : Num M → Num M, Dt₁ δ ∧ ∀ x, Dm σ x (δ x) := by
  have d := hs.dt; have d' := dt_mp hs.dt; have d2 := dt_mp (dt_mp hs.dt)
  have c0 := dt_cp (M := M) 0; have c1 := dt_cp (M := M) 1; have c2 := dt_cp (M := M) 2; have c3 := dt_cp (M := M) 3; have c4 := dt_cp (M := M) 4; have c5 := dt_cp (M := M) 5
  have k : Dn₂ fun t t' : Num M => Ops.cp 0 t' = σ (Ops.cp 0 t) ∧ Ops.cp 1 t' = mp σ (Ops.cp 1 t) ∧ Ops.cp 2 t' = mp σ (Ops.cp 2 t) ∧ Ops.cp 3 t' = mp (mp σ) (Ops.cp 3 t) ∧
    Ops.cp 4 t' = mp σ (Ops.cp 4 t) ∧ Ops.cp 5 t' = mp σ (Ops.cp 5 t) := by dn
  have k : Dn₂ (Dm (M := M) σ) := Dn.congr k fun u => ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
  obtain ⟨f, df, hf⟩ := skol (R := fun _ V V' => Dm σ V V') (Dn.rel₂ k (Dt.last _).wk (.last _))
  exact ⟨f (zero M), show Dt (Cx.nil M).more fun d => f (zero M) d.2 from .fn₂ df (.const _ _) (.last _), fun x => hf _ x (dm_ex σ x)⟩

variable {F : Num M → Num M} (hρ : ∀ x, Rt σ x (ρ x))
include hρ
theorem Dm.stp (h : Dm σ t t') (hL : LinS (stS N (F n))) (k : Stp N F t n) : Stp (trS σ N) (fun n => ρ (F n)) t' n := by
  have e : (fun j => stS (trS σ N) (ρ (F j))) = fun j => trS σ (stS N (F j)) := funext fun j => ((hρ (F j)).st hs).symm
  rcases k with ⟨hm, τ, Q, k1, k2, k3, k4, k5⟩ | ⟨hm, k⟩
  · obtain ⟨τ', h'⟩ := dm_ex σ τ
    obtain ⟨Q', r⟩ := rt_ex hs Q
    have gi : Inj (Ops.cp 1 τ) := by rw [k1.2.1]; exact fun i j hij hj q => hL.irr _ (q ▸ hm.1.2.2.1 i j hij hj)
    have gi' : Inj (Ops.cp 1 τ') := fun i j hij hj q => by
      rw [h'.l1 hs] at hj
      rw [h'.g1 hs hj, h'.g1 hs (lt_tr _ _ _ hij hj)] at q
      exact gi i j hij hj (hs.inj q)
    refine .inl ⟨by rw [e]; exact (h.mv hs).2 hm, τ', Q', h.cmp hs k1 h', ?_, ?_, (hρ _).sta hs k4, ?_⟩
    · show Fr (stS (trS σ N) (ρ (F n))) (Ops.cp 0 (ρ (F n))) τ'
      rw [← (hρ (F n)).st hs, (hρ (F n)).c0]; exact h'.fr hs k2
    · show TT (stS (trS σ N) (ρ (F n))) τ' Q'
      rw [← (hρ (F n)).st hs]; exact (TR_iff gi').1 (h'.tr hs k2.1 r ((TR_iff gi).2 k3))
    · show stS (trS σ N) (ρ (F (succ n))) = Ins (stS (trS σ N) (ρ (F n))) Q'
      rw [← (hρ (F n)).st hs, ← (hρ (F (succ n))).st hs, k5, r.ins hs]
  · exact .inr ⟨by rw [e]; exact fun q => hm ((h.mv hs).1 q), congrArg ρ k⟩

/-- **A run with the names changed is a run.** -/
theorem Run.tr (dρ : Dt₁ ρ) (h : Run N V₀ F) : Run (trS σ N) (ρ V₀) (fun n => ρ (F n)) := by
  obtain ⟨δ, dδ, hδ⟩ := dm_fun hs
  refine ⟨hs.dnS h.dN, hs.gd h.gd, dt_comp dρ h.dt, congrArg ρ h.z, fun n => ⟨(hρ _).sta hs (h.ok n).1, fun j hj => ?_⟩, fun n => δ (h.e n), dt_comp dδ h.dt_e, fun t m => ?_, fun n => (hδ _).stp hs hρ (h.inv n).lin (h.st n)⟩
  · show HisM (stS (trS σ N) (ρ (F n))) (stS (trS σ N) (ρ (F j))).E
    rw [← (hρ _).st hs, ← (hρ _).st hs]; exact hs.his ((h.ok n).2 j hj)
  · obtain ⟨t', ht⟩ := dm_ex σ t
    obtain ⟨n, n1, n2⟩ := h.fair t' m
    exact ⟨n, n1, (ht.symm hs).cmp hs n2 (hδ _)⟩
theorem EnE.tr {E δ : Num M → Num M} (dδ : Dt₁ δ) (hδ : ∀ x, Dm σ x (δ x)) (hL : ∀ n, LinS (stS N (F n))) (h : EnE N F E) : EnE (trS σ N) (fun n => ρ (F n)) fun n => δ (E n) := by
  refine ⟨dt_comp dδ h.1, fun t m => ?_, fun n => (hδ _).stp hs hρ (hL n) (h.2.2 n)⟩
  obtain ⟨t', ht⟩ := dm_ex σ t
  obtain ⟨n, n1, n2⟩ := h.2.1 t' m
  exact ⟨n, n1, (ht.symm hs).cmp hs n2 (hδ _)⟩
theorem fr_tr (F : Num M → Num M) : frS (trS σ N) (fun n => ρ (F n)) = trS σ (frS N F) := by
  have e : ∀ n, stS (trS σ N) (ρ (F n)) = trS σ (stS N (F n)) := fun n => ((hρ (F n)).st hs).symm
  refine sr_ext (fun x => ?_) (fun x y => ?_) (fun x l => ?_) (fun x y => ?_) fun x => Iff.rfl <;>
  · exact exists_congr fun n => by rw [e n]; exact Iff.rfl

#print axioms Run.tr
#print axioms fr_tr
end QiOutside
