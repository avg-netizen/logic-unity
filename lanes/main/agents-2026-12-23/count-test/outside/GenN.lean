import DictN

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The stage given by the task `tsk D` is D, relation 1 included** (`sD_eq`), for the data D of the program; and the task may stand above the empty structure (`sta_tsk`). -/
namespace QiOutside

open Pat
open LogicUnity.CoreTwo hiding sgl
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open Item1SchemaChallenge

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- D as a structure on codes. -/
def sG (D : Data) : Sr ℕ where
  E x := ∃ q ∈ D.pts, x = cq q
  lt x y := ∃ p ∈ D.pts, ∃ q ∈ D.pts, p < q ∧ x = cq p ∧ y = cq q
  R1 x l := ∃ q l', x = cq q ∧ l = cl l' ∧ D.R1 q l'
  R2 x y := ∃ p ∈ D.g2, x = cq p.1 ∧ y = cq p.2
  G _ := False

/-- What is known of the data of the program. -/
structure GdD (D : Data) : Prop where
  ok : Oks (toSg D.toStage)
  wf : D.Wf
  nd : D.pts.Nodup

section
variable {D : Data}

theorem sG_lt {p q : ℚ} (hp : p ∈ D.pts) (hq : q ∈ D.pts) : (sG D).lt (cq p) (cq q) ↔ p < q :=
  ⟨fun ⟨p', _, q', _, h, e, e'⟩ => by rwa [cq_inj.1 e, cq_inj.1 e'], fun h => ⟨p, hp, q, hq, h, rfl, rfl⟩⟩
theorem sG_R1 {q : ℚ} {l : List ℚ} : (sG D).R1 (cq q) (cl l) ↔ D.R1 q l :=
  ⟨fun ⟨q', l', e, e', h⟩ => by rwa [cq_inj.1 e, cl_inj.1 e'], fun h => ⟨q, l, rfl, rfl, h⟩⟩
theorem sG_R2 {p q : ℚ} : (sG D).R2 (cq p) (cq q) ↔ (p, q) ∈ D.g2 :=
  ⟨fun ⟨r, hr, e, e'⟩ => by rw [cq_inj.1 e, cq_inj.1 e']; exact hr, fun h => ⟨_, h, rfl, rfl⟩⟩
theorem sG_LL {l l' : List ℚ} (h : ∀ q ∈ l, q ∈ D.pts) (h' : ∀ q ∈ l', q ∈ D.pts) : LL (o := instOpsNat) (sG D).lt (cl l) (cl l') ↔ l < l' := LL_cl fun p hp q hq => sG_lt (h p hp) (h' q hq)
theorem sG_LE {l l' : List ℚ} (h : ∀ q ∈ l, q ∈ D.pts) (h' : ∀ q ∈ l', q ∈ D.pts) : LE (o := instOpsNat) (sG D).lt (cl l) (cl l') ↔ l ≤ l' := LE_cl fun p hp q hq => sG_lt (h p hp) (h' q hq)
theorem sG_PT (nd : D.pts.Nodup) {c : ℕ} : PT (o := instOpsNat) (sG D) c ↔ ∃ l, c = cl l ∧ (∀ q ∈ l, q ∈ D.pts) ∧ l.Pairwise (· ≥ ·) := by
  have e1 : (sG D).E = (sD D).E := funext fun x => propext (st_E D x).symm
  have e2 : (sG D).lt = (sD D).lt := funext fun x => funext fun y => propext (sD_lt nd x y).symm
  have k : PT (o := instOpsNat) (sG D) c ↔ PT (o := instOpsNat) (sD D) c := by unfold PT; rw [e1, e2]
  rw [k]
  constructor
  · intro h
    obtain ⟨l, rfl, m⟩ := cl_ex (D := D) c fun i hi => (st_E D _).1 (h.1 i hi)
    exact ⟨l, rfl, (PT_cl nd l).1 h⟩
  · rintro ⟨l, rfl, h⟩; exact (PT_cl nd l).2 h

theorem sG_lin (D : Data) : LinS (sG D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y ⟨p, hp, q, hq, -, rfl, rfl⟩; exact ⟨⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩
  · rintro x ⟨p, hp, q, hq, h, e, e'⟩; exact h.ne (cq_inj.1 (e.symm.trans e'))
  · rintro x y z ⟨p, hp, q, hq, h, rfl, rfl⟩ ⟨p', hp', q', hq', h', e, rfl⟩; exact ⟨p, hp, q', hq', h.trans (cq_inj.1 e ▸ h'), rfl, rfl⟩
  · rintro x y ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    rcases lt_trichotomy p q with h | h | h
    · exact .inr (.inl ⟨p, hp, q, hq, h, rfl, rfl⟩)
    · exact .inl (congrArg cq h)
    · exact .inr (.inr ⟨q, hq, p, hp, h, rfl, rfl⟩)

theorem sG_laws (h : GdD D) : Lw (o := instOpsNat) (sG D) := by
  have H := h.ok.laws
  have s1 : ∀ {q l}, D.R1 q l → q ∈ D.pts ∧ (∀ y ∈ l, y ∈ D.pts) ∧ l.Pairwise (· ≥ ·) ∧ [q] < l := fun g => ⟨(H.s1 g).1, g.1, g.2.1, g.2.2.1⟩
  have s2 : ∀ {p q}, (p, q) ∈ D.g2 → p ∈ D.pts ∧ q ∈ D.pts ∧ p < q := fun g => H.s2 g
  have sg : ∀ {q : ℚ}, q ∈ D.pts → ∀ y ∈ [q], y ∈ D.pts := fun h y hy => List.mem_singleton.1 hy ▸ h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨q, l, rfl, rfl, g⟩
    obtain ⟨a, b, c, d⟩ := s1 g
    exact ⟨⟨q, a, rfl⟩, (sG_PT h.nd).2 ⟨l, rfl, b, c⟩, (sG_LL (l := [q]) (sg a) b).2 d⟩
  · rintro _ _ ⟨⟨p, q⟩, g, rfl, rfl⟩
    obtain ⟨a, b, c⟩ := s2 g
    exact ⟨⟨p, a, rfl⟩, ⟨q, b, rfl⟩, (sG_lt a b).2 c⟩
  · rintro _ c _ ⟨q, t, rfl, rfl, g⟩ hc h1 h2
    obtain ⟨l, rfl, m, s⟩ := (sG_PT h.nd).1 hc
    obtain ⟨a, b, -, -⟩ := s1 g
    exact sG_R1.2 (H.btw g ⟨m, s⟩ ((sG_LL (l := [q]) (sg a) m).1 h1) ((sG_LE m b).1 h2))
  · rintro _ _ ⟨⟨p, q⟩, g, rfl, rfl⟩; exact (sG_R1 (l := [q])).2 (H.sub g)
  · rintro x _ _ ⟨p, l, rfl, e, g⟩ ⟨q, l', rfl, rfl, g'⟩
    have e : l = [q] := (cl_inj.1 (show cl [q] = cl l from e)).symm
    subst e; exact sG_R1.2 (H.tr1 g g')
  · rintro x _ _ ⟨⟨p, q⟩, g, rfl, rfl⟩ ⟨⟨q', r⟩, g', e, rfl⟩
    have e : q = q' := cq_inj.1 e
    subst e; exact sG_R2.2 (H.tr2 g g')
  · rintro _ y _ ⟨⟨p, r⟩, g, rfl, rfl⟩ ⟨q, l, rfl, e, g'⟩ hl
    have e : l = [r] := (cl_inj.1 (show cl [r] = cl l from e)).symm
    subst e
    have pq := (sG_lt (s2 g).1 (s1 g').1).1 hl
    exact sG_R2.2 (H.mix g g' pq)

/-- The task names D over the empty structure. -/
theorem gen_tsk (h : GdD D) : Gen (M := fullModel) (emS fullModel) (sG D) (tsk D) := by
  have H := h.ok.laws
  have hw := h.wf
  refine ⟨⟨by rw [ops_full]; exact sG_laws h, sG_lin D, fun _ k => k, fun _ k => k.elim, fun _ _ k => k.elim, fun _ _ k => k.elim, fun _ _ k => k.elim, fun _ _ k => k.elim,
      fun _ _ k => k.elim, fun _ _ k => k.elim, ⟨zero _, fun _ _ k => k.elim⟩⟩, fun x => ?_, fun _ => Iff.rfl, fun _ _ k => k, fun k => k, ?_, fun x => ?_, fun i j hij hj => ?_, fun x t => ?_, fun x y => ?_, fun x y => ?_,
      fun x l => ?_, fun x t => ?_, fun x y => ?_, fun x y k => k.elim⟩
  · rw [ops_full, tk_nw]; exact ⟨.inr, fun k => k.resolve_left id⟩
  · rw [cp0, ops_full, tk_nw]; rintro ⟨q, -, e⟩; exact cq_ne q e.symm
  · rw [ops_full]; exact tk_mu D x
  · rw [ops_full] at hj ⊢
    have ij : i < j := (below_full).1 hij
    have hj : j < (srtd D).length := by
      have : j < ln (QiOutside.gt (tsk D) 1) := (below_full).1 hj
      rwa [tk1, ln_cl] at this
    exact ⟨_, srtd_mem.1 (List.getElem_mem (ij.trans hj)), _, srtd_mem.1 (List.getElem_mem hj),
      lt_of_le_of_ne (List.pairwise_iff_getElem.1 (srtd_srt D) i j (ij.trans hj) hj ij) fun e => ij.ne ((List.Nodup.getElem_inj_iff ((srtd_perm D).nodup_iff.2 h.nd)).1 e),
      (by show QiOutside.gt (QiOutside.gt (tsk D) 1) i = _; rw [tk1, gt_cl _ _ (ij.trans hj)]), (by show QiOutside.gt (QiOutside.gt (tsk D) 1) j = _; rw [tk1, gt_cl _ _ hj])⟩
  · rw [ops_full, tk_p1, tk_nw]; rintro ⟨p, hp, rfl, rfl⟩; exact ⟨p.1, (H.s1 (hw p hp)).1, rfl⟩
  · rw [ops_full, tk_p2, tk_nw, tk_nw]; rintro ⟨p, hp, rfl, rfl⟩; exact ⟨⟨_, (H.s2 (x := p.1) (y := p.2) hp).1, rfl⟩, ⟨_, (H.s2 (x := p.1) (y := p.2) hp).2.1, rfl⟩⟩
  · rw [ops_full]; exact fun k => absurd k (tk_px D x y)
  · rw [ops_full, tk_nw]
    rintro ⟨q, hq, rfl⟩
    have sg : ∀ y ∈ [q], y ∈ D.pts := fun y hy => List.mem_singleton.1 hy ▸ hq
    constructor
    · rintro ⟨q', l', e, rfl, g⟩
      obtain rfl := cq_inj.1 e
      obtain ⟨a, b, c, p, hp, rfl, d⟩ := g
      exact ⟨(sG_PT h.nd).2 ⟨l', rfl, a, b⟩, (sG_LL (l := [p.1]) sg a).2 c, cl p.2, (tk_p1 D _ _).2 ⟨p, hp, rfl, rfl⟩, (sG_LE a (hw p hp).1).2 d⟩
    · rintro ⟨a, b, t, c, d⟩
      obtain ⟨l', rfl, a, a'⟩ := (sG_PT h.nd).1 a
      obtain ⟨p, hp, e, rfl⟩ := (tk_p1 D _ _).1 c
      obtain rfl := cq_inj.1 e
      exact sG_R1.2 ⟨a, a', (sG_LL (l := [p.1]) sg a).1 b, p, hp, rfl, (sG_LE a (hw p hp).1).1 d⟩
  · rw [ops_full, tk_p1]; rintro ⟨p, hp, rfl, rfl⟩
    obtain ⟨a, b, c, -⟩ := hw p hp
    exact ⟨(sG_PT h.nd).2 ⟨_, rfl, a, b⟩, (sG_LL (l := [p.1]) (fun y hy => List.mem_singleton.1 hy ▸ (H.s1 (hw p hp)).1) a).2 c⟩
  · rw [ops_full, tk_p2]; exact fun _ _ => Iff.rfl

theorem sta_tsk (h : GdD D) : StaM (M := fullModel) (emS fullModel) (tsk D) := (gen_st (M := fullModel) em_dn em_gd (gen_tsk h)).1
theorem sD_eq (h : GdD D) : sD D = sG D := (gen_st (M := fullModel) em_dn em_gd (gen_tsk h)).2

/-- The data of the program are good. -/
theorem gd_put {i : Instr} (h : GdD D) (c : D.Can i) : GdD (D.put i) := by
  obtain ⟨d, P, ν, w, h3⟩ := step_nx h.ok (put_step h.ok h.wf c)
  have C := copy_of h.ok h.wf c
  refine ⟨nx_ok h.ok h3, put_wf h.ok h.wf c, List.nodup_append'.2 ⟨h.nd, ?_, ?_⟩⟩
  · refine List.Nodup.map_on (fun x hx y hy e => ?_) (c.1.2.2.2.imp fun h => h.ne)
    rcases lt_trichotomy x y with g | g | g
    · exact absurd e (C.mono x (List.mem_toFinset.2 hx) y (List.mem_toFinset.2 hy) g).ne
    · exact g
    · exact absurd e (C.mono y (List.mem_toFinset.2 hy) x (List.mem_toFinset.2 hx) g).ne'
  · intro x hx hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    have p := C.place g (List.mem_toFinset.2 hg)
    exact lt_irrefl _ (p.2 _ hx p.1)
theorem gd_prog (k n : ℕ) : GdD (prog k LogicUnity.CoreTwo.tl n) := by
  induction n with
  | zero => exact ⟨(prog_ok k _ 0).1, (prog_ok k _ 0).2, ch_nd k⟩
  | succ n ih =>
    rw [prog]
    split_ifs with c
    · exact gd_put ih c
    · exact ih
end
#print axioms sD_eq
#print axioms gd_prog
end QiOutside
