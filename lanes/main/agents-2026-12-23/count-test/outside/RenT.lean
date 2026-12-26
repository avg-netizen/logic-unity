import RenR

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Change of names: reflection, legal tasks, models; a model that avoids given names.** -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K S P B : Sr (Num M)} {σ ρ f F : Num M → Num M} {V V' Q Q' V₀ V₁ W W' X x y l l' t t' u τ τ' a b c d n H s v : Num M}

variable (hs : Ivl σ)
include hs

/-! ### 1. Reflection -/

theorem Rt.pm (h : Rt σ W W') : Pm W' x ↔ Pm W (σ x) := by
  unfold Pm
  refine and_congr (not_congr (h.nw hs)) (or_congr ((exists_congr fun y => h.px _ _).trans hs.ex) ?_)
  refine Iff.trans (exists_congr fun y => exists_congr fun t => ?_) (hs.exl2 (P := fun y t => ∃ i, Pat.p1 W y t ∧ below i (Ops.ln t) ∧ Ops.gt t i = σ x))
  rw [h.p1, mp_ln hs.dt]
  exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun hi => by rw [mp_gt hs.dt _ hi]; exact ⟨congrArg σ, hs.inj⟩
theorem Ivl.dc (df : Dt₁ f) : Dt₁ fun x => σ (f (σ x)) := dt_comp hs.dt (dt_comp df hs.dt)
theorem Ivl.mc (df : Dt₁ f) (t : Num M) : mp (fun x => σ (f (σ x))) t = mp σ (mp f (mp σ t)) := by
  rw [mp_mp df hs.dt (dt_comp df hs.dt), mp_mp hs.dt (dt_comp df hs.dt) (hs.dc df)]
/-- A realization with the names changed. -/
theorem Rt.rl (h : Rt σ W W') (df : Dt₁ f) (r : Rl S W f) : Rl (trS σ S) W' fun x => σ (f (σ x)) := by
  refine ⟨fun x hx => ?_, fun x y k => ?_, fun x t k => ?_, fun x y k => ?_, fun x y k => ?_, fun x hx => ?_⟩
  · rw [tE, hs.i]; exact r.E _ ((h.nw hs).1 hx)
  · rw [tL, hs.i, hs.i]; exact r.lt _ _ ((h.ql hs).1 k)
  · rw [tR1, hs.i, hs.mc df, hs.mm]; exact r.r1 _ _ ((h.p1 _ _).1 k)
  · rw [tR2, hs.i, hs.i]; exact r.r2 _ _ ((h.p2 _ _).1 k)
  · rw [tR2, hs.i, hs.i]; exact r.rx _ _ ((h.px _ _).1 k)
  · rw [r.fx _ ((h.pm hs).1 hx), hs.i]
/-- And back. -/
theorem Rt.rl' (h : Rt σ W W') (df : Dt₁ f) (r : Rl (trS σ S) W' f) : Rl S W fun x => σ (f (σ x)) := by have := (h.symm hs).rl hs df r; rwa [hs.tt] at this

theorem Rt.cof (h : Rt σ W W') (k : Cof S W (σ a)) : Cof (trS σ S) W' a := by
  intro H hH
  obtain ⟨f, df, rf, hf⟩ := k (mp σ H) fun y hy => by have := hH _ (hs.mem.1 hy); rwa [tL, hs.i] at this
  refine ⟨_, hs.dc df, h.rl hs df rf, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hf _ ((h.nw hs).1 hx)
  exact ⟨by rw [tL, hs.i]; exact h1, fun y hy => by rw [tL, hs.i]; exact h2 _ (hs.mem.2 (by rw [hs.i]; exact hy))⟩
theorem Rt.cof' (h : Rt σ W W') (k : Cof (trS σ S) W' a) : Cof S W (σ a) := by have := (h.symm hs).cof hs (S := trS σ S) (a := σ a) (by rw [hs.i]; exact k); rwa [hs.tt] at this
theorem Ivl.le : le' (trS σ S) a x ↔ le' S (σ a) (σ x) := or_congr ⟨congrArg σ, hs.inj⟩ Iff.rfl
theorem Ivl.ref1 (h : Ref1 S (σ a) (mp σ b)) : Ref1 (trS σ S) a b := by
  intro W f hT hP df r hb ht
  obtain ⟨W', hW⟩ := rt_ex hs W
  have hW := hW.symm hs
  refine hW.cof hs (h W' _ ((hW.symm hs).tw hs hT) (fun x hx => ?_) (hs.dc df) (hW.rl' hs df r) (fun x hx => ?_) fun x t k => ?_)
  · have := hP _ ((hW.pm hs).2 (by rwa [hs.i] : Pm W' (σ (σ x)))); rwa [tL, hs.i] at this
  · obtain ⟨h1, h2⟩ := hb (σ x) ((hW.nw hs).2 (by rwa [hs.i]))
    exact ⟨hs.le.1 h1, by rw [← hs.sg]; exact hs.LLs.1 h2⟩
  · rw [hs.mc df]; exact hs.LLs.1 (ht (σ x) (mp σ t) ((hW.p1 _ _).2 (by rwa [hs.i, hs.mm])))
theorem Ivl.ref2 (h : Ref2 S (σ a) (σ b)) : Ref2 (trS σ S) a b := by
  intro W f hT hP df r hb H hH
  obtain ⟨W', hW⟩ := rt_ex hs W
  have hW := hW.symm hs
  obtain ⟨f', ⟨df', rf', hf'⟩, mk⟩ := h W' _ ((hW.symm hs).tw hs hT) (fun x hx => by
    have := hP _ ((hW.pm hs).2 (by rwa [hs.i] : Pm W' (σ (σ x)))); rwa [tL, hs.i] at this) (hs.dc df) (hW.rl' hs df r) (fun x hx => by
    obtain ⟨h1, h2⟩ := hb (σ x) ((hW.nw hs).2 (by rwa [hs.i])); exact ⟨hs.le.1 h1, h2⟩) (mp σ H) fun y hy => by
      have := hH _ (hs.mem.1 hy); rwa [tL, hs.i] at this
  refine ⟨_, ⟨hs.dc df', hW.rl hs df' rf', fun x hx => ?_⟩, fun x hx q => ?_⟩
  · obtain ⟨h1, h2⟩ := hf' _ ((hW.nw hs).1 hx)
    exact ⟨by rw [tL, hs.i]; exact h1, fun y hy => by rw [tL, hs.i]; exact h2 _ (hs.mem.2 (by rw [hs.i]; exact hy))⟩
  · rw [tR1, hs.i, hs.sg]
    refine mk _ ((hW.nw hs).1 hx) ?_
    rw [tR1, hs.sg] at q
    show S.R1 (σ (f (σ (σ x)))) _
    rwa [hs.i]
theorem Ivl.up (h : Up S (σ a) (σ b)) : Up (trS σ S) a b := by
  intro W hT hP k
  obtain ⟨W', hW⟩ := rt_ex hs W
  have hW := hW.symm hs
  exact hW.cof hs (h W' ((hW.symm hs).tw hs hT) (fun x hx => by have := hP _ ((hW.pm hs).2 (by rwa [hs.i] : Pm W' (σ (σ x)))); rwa [tL, hs.i] at this) (hW.cof' hs k))

/-! ### 2. Legal tasks and models -/

theorem Rt.leg (h : Rt σ V₀ V₁) (k : LegM N V₀) : LegM (trS σ N) V₁ := by
  refine ⟨h.sta hs k.1, fun V r => ?_⟩
  obtain ⟨ρ, dρ, hρ, e⟩ := rt_fun hs V₁ V₀ (h.symm hs)
  have r' := r.tr hs hρ dρ
  have fe := fr_tr hs hρ (N := trS σ N) V
  rw [hs.tt] at r' fe
  rw [e] at r'
  have fe : frS (trS σ N) V = trS σ (frS N fun n => ρ (V n)) := by rw [fe, hs.tt]
  obtain ⟨h1, h2⟩ := k.2 _ r'
  rw [fe]
  exact ⟨hs.wf h1, fun c u hc hu q => hs.ref2 (h2 _ _ hc hu q)⟩
theorem Rt.leg' (h : Rt σ V₀ V₁) (k : LegM (trS σ N) V₁) : LegM N V₀ := by have := (h.symm hs).leg hs k; rwa [hs.tt] at this

/-- A witness that V₀ is illegal, with the names changed. -/
theorem IlW.tr {V E δ : Num M → Num M} {P : Num M → Prop} (hρ : ∀ x, Rt σ x (ρ x)) (dρ : Dt₁ ρ) (dδ : Dt₁ δ) (hδ : ∀ x, Dm σ x (δ x)) (k : IlW N V₀ V E P) :
    IlW (trS σ N) (ρ V₀) (fun n => ρ (V n)) (fun n => δ (E n)) fun x => P (σ x) := by
  rcases k with k | ⟨r, en, k⟩
  · exact .inl fun q => k (by have := ((hρ V₀).symm hs).sta hs q; rwa [hs.tt] at this)
  · refine .inr ⟨r.tr hs hρ dρ, en.tr hs hρ dδ hδ fun n => (r.inv n).lin, ?_⟩
    rw [fr_tr hs hρ V]
    rcases k with ⟨⟨x, h1, h2⟩, h3⟩ | ⟨c, u, h1, h2, h3, h4⟩
    · refine .inl ⟨⟨σ x, by rw [tE, hs.i]; exact h1, by show P _; rw [hs.i]; exact h2⟩, fun x hx px => ?_⟩
      obtain ⟨y, y1, y2, y3⟩ := h3 _ hx px
      exact ⟨σ y, by rw [tE, hs.i]; exact y1, by show P _; rw [hs.i]; exact y2, by rw [tL, hs.i]; exact y3⟩
    · refine .inr ⟨σ c, σ u, by rw [tE, hs.i]; exact h1, by rw [tE, hs.i]; exact h2, by rw [tR2, hs.i, hs.i]; exact h3, fun q => h4 ?_⟩
      have := hs.ref2 (S := trS σ (frS N V)) (a := c) (b := u) q
      rwa [hs.tt] at this

/-- A certificate with the names changed. -/
theorem CrtJ.tr {J J' : Num M → Num M → Sr (Num M) → Prop} {α : Num M → Num M} (hρ : ∀ x, Rt σ x (ρ x)) (C : CrtJ J S (σ v) α)
    (hJ : ∀ l V₁ K, J l (ρ V₁) K → J' l V₁ (trS σ K)) : CrtJ J' (trS σ S) v fun l => σ (α l) := by
  have E : ∀ l, QiOutside.rs (trS σ S) (σ (α l)) = trS σ (QiOutside.rs S (α l)) := fun l => by have := hs.rs (S := S) (a := σ (α l)); rw [hs.i] at this; exact this.symm
  refine ⟨dt_comp hs.dt C.dt, fun l => by rw [tL, hs.i]; exact C.lt l, fun l l' q => (C.mo l l' q).imp (congrArg σ) fun k => by rw [tL, hs.i, hs.i]; exact k, fun x q => ?_, fun l => by rw [E]; exact hs.sub (C.sub l), fun l V₁ hd hn st => ?_⟩
  · obtain ⟨l, hl⟩ := C.cof _ q
    exact ⟨l, by rw [tL, hs.i]; exact hl⟩
  · have R := hρ V₁
    rw [E] at st
    obtain ⟨l', hl', k⟩ := C.ex l (ρ V₁) (fun q => hd (by rw [R.c0] at q; exact q)) (fun x hx q => hn (σ x) ((R.nw hs).1 hx) (by rw [tL, hs.i]; exact q)) (by have := R.sta hs st; rwa [hs.tt] at this)
    refine ⟨l', hl', k.imp ?_ fun k => ?_⟩
    · rintro ⟨g, dg, rg, hg⟩
      refine ⟨_, hs.dc dg, by rw [E]; exact (R.symm hs).rl hs dg rg, fun x hx y hy => ?_⟩
      rw [tL, hs.i] at hy ⊢
      exact hg _ (((R.symm hs).nw hs).1 hx) _ hy
    · rw [E]; exact hJ _ _ _ k

/-- **The certificates of all good points, with the names changed**, are again given by three sets. -/
theorem CtW.tr {α β : Num M → Num M} {e : Num M → Prop} (C : CtW S α β e) : ∃ α' β' e', CtW (trS σ S) α' β' e' := by
  obtain ⟨π, κ, dπ, dκ, hπ⟩ := prj (M := M)
  obtain ⟨o', ho⟩ := rt_ex hs (zero M)
  obtain ⟨ρ, dρ, hρ, -⟩ := rt_fun hs _ o' ho
  have d1 := hs.dt; have a1 := C.da; have a2 := C.db; have a3 := C.de; have a5 := dt_pr (M := M)
  obtain ⟨δ, dδ, hδ⟩ := dm_fun hs
  -- the task is carried back by ρ; the first stage of the run gets the number of the task
  have dw : Dt₁ fun q => β (Ops.pr (Ops.pr (Ops.pr (σ (π (π (π q)))) (κ (π (π q)))) (ρ (κ (π q)))) (κ q)) := by dn
  obtain ⟨γ, dγ, g1, g2⟩ := dt_ite (P := fun q => β (Ops.pr (Ops.pr (Ops.pr (σ (π (π (π q)))) (κ (π (π q)))) (ρ (κ (π q)))) (κ q)) = ρ (κ (π q))) (f := fun q => κ (π q))
    (g := fun q => ρ (β (Ops.pr (Ops.pr (Ops.pr (σ (π (π (π q)))) (κ (π (π q)))) (ρ (κ (π q)))) (κ q)))) (by dn) (by dn) (dt_comp dρ dw)
  obtain ⟨θ, dθ, h1, h2⟩ := dt_ite (P := fun q => π (κ q) = zero M) (.eq (.fn₁ dπ (.fn₁ dκ (.last _))) (.const _ _)) dγ (dt_comp dδ dw)
  have z : ¬ succ (zero M) = zero M := fun e => by
    have k : below (zero M) (succ (zero M)) := below_succ.2 (.inr rfl)
    rw [e] at k; exact not_below_zero _ k
  refine ⟨fun q => σ (α (Ops.pr (σ (π q)) (κ q))), θ, fun q => e (Ops.pr (Ops.pr (Ops.pr (σ (π (π (π q)))) (κ (π (π q)))) (ρ (κ (π q)))) (σ (κ q))), by dn, dθ, by dn, fun v hv => ?_⟩
  simp only [(hπ _ _).1, (hπ _ _).2]
  refine (C.k (σ v) hv).tr hs hρ fun l V₁ K k => ?_
  obtain ⟨ρ', dρ', r1, r2⟩ := dt_ite (P := fun x => x = ρ V₁) (f := fun _ => V₁) (g := ρ) (by dn) (show Dt (Cx.nil M).more fun _ => V₁ from .const _ _) dρ
  have hρ' : ∀ x, Rt σ x (ρ' x) := fun x => by
    by_cases q : x = ρ V₁
    · rw [r1 x q, q]; exact (hρ V₁).symm hs
    · rw [r2 x q]; exact hρ x
  have := IlW.tr hs hρ' dρ' dδ hδ k
  rw [r1 _ rfl] at this
  unfold JW
  simp only [(hπ _ _).1, (hπ _ _).2]
  have e1 : (fun i => θ (Ops.pr (Ops.pr (Ops.pr v l) V₁) (Ops.pr (zero M) i))) = fun n => ρ' (β (Ops.pr (Ops.pr (Ops.pr (σ v) l) (ρ V₁)) (Ops.pr (zero M) n))) := funext fun n => by
    rw [h1 _ (by simp only [(hπ _ _).1, (hπ _ _).2])]
    by_cases q : β (Ops.pr (Ops.pr (Ops.pr (σ v) l) (ρ V₁)) (Ops.pr (zero M) n)) = ρ V₁
    · rw [r1 _ q, g1 _ (by simp only [(hπ _ _).1, (hπ _ _).2]; exact q)]; simp only [(hπ _ _).1, (hπ _ _).2]
    · rw [r2 _ q, g2 _ (by simp only [(hπ _ _).1, (hπ _ _).2]; exact q)]; simp only [(hπ _ _).1, (hπ _ _).2]
  have e2 : (fun i => θ (Ops.pr (Ops.pr (Ops.pr v l) V₁) (Ops.pr (succ (zero M)) i))) = fun n => δ (β (Ops.pr (Ops.pr (Ops.pr (σ v) l) (ρ V₁)) (Ops.pr (succ (zero M)) n))) := funext fun n => by
    rw [h2 _ (by simp only [(hπ _ _).1, (hπ _ _).2]; exact z)]; simp only [(hπ _ _).1, (hπ _ _).2]
  rw [e1, e2]; exact this

/-- **A model with the names changed is a model.** -/
theorem ModM.tr (h : ModM S) (fr : Fre (trS σ S)) : ModM (trS σ S) := by
  obtain ⟨a, b, e, C⟩ := h.cert
  exact ⟨hs.dnS h.dN, hs.gd h.gd, hs.g3 h.g3, hs.wf h.wf, fr, C.tr hs, fun a b k => hs.ref1 (h.r1 _ _ k), fun a b k => ⟨hs.ref2 (h.r2 _ _ k).1, hs.up (h.r2 _ _ k).2⟩⟩

/-- A structure whose points are not moved is not changed. -/
theorem Ivl.fix (hN : GdM N) (k : ∀ x, N.E x → σ x = x) : trS σ N = N := by
  have e : ∀ {x}, N.E (σ x) → σ x = x := fun h => by have := k _ h; rw [hs.i] at this; exact this.symm
  have L := hN.lin.s; have W := hN.laws
  refine sr_ext (fun x => ⟨fun h => ?_, fun h => ?_⟩) (fun x y => ⟨fun h => ?_, fun h => ?_⟩) (fun x l => ⟨fun h => ?_, fun h => ?_⟩) (fun x y => ⟨fun h => ?_, fun h => ?_⟩) fun x => ⟨fun h => ?_, fun h => ?_⟩
  · have h : N.E (σ x) := h; rwa [e h] at h
  · rw [tE, k x h]; exact h
  · have h : N.lt (σ x) (σ y) := h; rwa [e (L _ _ h).1, e (L _ _ h).2] at h
  · rw [tL, k x (L _ _ h).1, k y (L _ _ h).2]; exact h
  · have h : N.R1 (σ x) (mp σ l) := h
    have q := (W.s1 _ _ h).2.1
    have : mp σ l = l := by have := mp_id hs.dt (l := mp σ l) fun i hi => k _ (q.1 i hi); rw [hs.mm] at this; exact this.symm
    rwa [e (W.s1 _ _ h).1, this] at h
  · rw [tR1, k x (W.s1 _ _ h).1, mp_id hs.dt fun i hi => k _ ((W.s1 _ _ h).2.1.1 i hi)]; exact h
  · have h : N.R2 (σ x) (σ y) := h; rwa [e (W.s2 _ _ h).1, e (W.s2 _ _ h).2.1] at h
  · rw [tR2, k x (W.s2 _ _ h).1, k y (W.s2 _ _ h).2.1]; exact h
  · have h : N.G (σ x) := h; rwa [e (hN.gE _ h)] at h
  · rw [tG, k x (hN.gE _ h)]; exact h

#print axioms Rt.leg
#print axioms IlW.tr
#print axioms ModM.tr
#print axioms Ivl.fix
end QiOutside
