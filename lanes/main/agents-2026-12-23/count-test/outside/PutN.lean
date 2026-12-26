import GenN

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**A step of the program is an insertion** (`put_eq`): the data after the step, as a structure, are `Ins K Q`, where K are the data before and Q is the task for the copy (`TT`). -/
namespace QiOutside

open Pat
open LogicUnity.CoreTwo hiding sgl
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open Item1SchemaChallenge

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The marked points of G. -/
def mkd (D : Data) (i : Instr) : List ℚ := i.G.filter fun g => i.rule = 1 ∧ D.R1 g [i.a]
/-- The data of an instruction, for the enumeration. -/
noncomputable def dat (D : Data) (i : Instr) : ℕ := Encodable.encode [cq i.d, cl i.G, cl i.F, Encodable.encode (i.T.map cl), cl (mkd D i)]
/-- The data with names. -/
noncomputable def dtn (D : Data) (i : Instr) : ℕ := Encodable.encode [cq i.d, cl i.G, cl i.F, Encodable.encode (i.T.map cl), cl (mkd D i), cl (i.G.map (D.place i))]

theorem me_cl {x : ℕ} {l : List ℚ} : me x (cl l) ↔ ∃ q ∈ l, x = cq q := by
  show x ∈ L (cl l) ↔ _
  rw [L_cl, List.mem_map]; exact exists_congr fun q => and_congr_right fun _ => eq_comm
theorem me_T {x : ℕ} {T : List (List ℚ)} : me x (Encodable.encode (T.map cl)) ↔ ∃ t ∈ T, x = cl t := by
  show x ∈ L _ ↔ _
  rw [L_encode, List.mem_map]; exact exists_congr fun q => and_congr_right fun _ => eq_comm

section
variable {D : Data} {i : Instr}

theorem gG (hc : D.Can i) (j l : ℕ) (jl : below (M := fullModel) j l) (hl : below (M := fullModel) l ((instOpsNum_patternM (M := fullModel)).ln (cl i.G))) :
    ¬ (instOpsNum_patternM (M := fullModel)).gt (cl i.G) j = (instOpsNum_patternM (M := fullModel)).gt (cl i.G) l := by
  rw [ops_full] at hl ⊢
  have jl : j < l := below_full.1 jl
  have hl : l < i.G.length := by have : l < ln (cl i.G) := below_full.1 hl; rwa [ln_cl] at this
  show ¬ QiOutside.gt (cl i.G) j = QiOutside.gt (cl i.G) l
  rw [gt_cl _ _ hl, gt_cl _ _ (jl.trans hl)]
  exact fun e => (List.pairwise_iff_getElem.1 hc.1.2.2.2 j l (jl.trans hl) hl jl).ne (cq_inj.1 e)

theorem rn_cq (hc : D.Can i) (x : ℚ) : rn (M := fullModel) (cl i.G) (cl (i.G.map (D.place i))) (cq x) = cq (D.place i x) := by
  by_cases h : x ∈ i.G
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 h
    have k := rn_new (M := fullModel) (w := cl (i.G.map (D.place i))) (gG hc) (i := j) (by rw [ops_full]; exact below_full.2 (by show j < ln (cl i.G); rw [ln_cl]; exact hj))
    rw [ops_full] at k
    have k : rn (M := fullModel) (cl i.G) (cl (i.G.map (D.place i))) (QiOutside.gt (cl i.G) j) = QiOutside.gt (cl (i.G.map (D.place i))) j := k
    rw [gt_cl _ _ hj, gt_cl _ _ (by rwa [List.length_map]), List.getElem_map] at k
    exact k
  · rw [rn_old (M := fullModel) (by rw [ops_full]; exact fun k => by obtain ⟨q, hq, e⟩ := me_cl.1 k; exact h (cq_inj.1 e ▸ hq))]
    rw [Data.place, if_neg h]

theorem mp_cl (hc : D.Can i) (s : List ℚ) : mp (M := fullModel) (rn (M := fullModel) (cl i.G) (cl (i.G.map (D.place i)))) (cl s) = cl (s.map (D.place i)) := by
  have dr := dt_rn (M := fullModel) (w := cl (i.G.map (D.place i))) (gG hc)
  have e1 := mp_ln (M := fullModel) dr (cl s)
  have e2 := fun j => mp_gt (M := fullModel) dr (cl s) (i := j)
  rw [ops_full] at e1 e2
  have e1 : ln (mp (M := fullModel) (rn (M := fullModel) (cl i.G) (cl (i.G.map (D.place i)))) (cl s)) = s.length := e1.trans (ln_cl s)
  refine gt_ext _ _ (by rw [e1, ln_cl, List.length_map]) fun j hj => ?_
  rw [e1] at hj
  refine (e2 j (below_full.2 (by show j < ln (cl s); rwa [ln_cl]))).trans ?_
  show rn (M := fullModel) _ _ (QiOutside.gt (cl s) j) = _
  rw [gt_cl _ _ hj, rn_cq hc, gt_cl _ _ (by rwa [List.length_map]), List.getElem_map]

/-- What the task for the copy says. -/
structure QD (D : Data) (i : Instr) (Q : ℕ) : Prop where
  c0 : QiOutside.gt Q 0 = cq i.d
  c1 : QiOutside.gt Q 1 = cl (i.G.map (D.place i))
  t1 : ∀ x t, p1 Q x t ↔ ∃ g ∈ i.G, ∃ s, (s ∈ i.T ∨ ∃ h ∈ i.G, s = [h]) ∧ D.R1 g s ∧ x = cq (D.place i g) ∧ t = cl (s.map (D.place i))
  t2 : ∀ x y, p2 Q x y ↔ ∃ g ∈ i.G, ∃ h ∈ i.G, (g, h) ∈ D.g2 ∧ x = cq (D.place i g) ∧ y = cq (D.place i h)
  tx : ∀ x y, px Q x y ↔ ∃ f ∈ i.F, ∃ g ∈ i.G, (f, g) ∈ D.g2 ∧ x = cq f ∧ y = cq (D.place i g)
  tm : ∀ x, mu Q x ↔ ∃ g ∈ i.G, (i.rule = 1 ∧ D.R1 g [i.a]) ∧ x = cq (D.place i g)

theorem qd_of (hc : D.Can i) {Q : ℕ} (h : Tsk (M := fullModel) (sG D) (cq i.d) (cl i.G) (cl (i.G.map (D.place i))) (cl i.F) (Encodable.encode (i.T.map cl)) (fun g => (instOpsNum_patternM (M := fullModel)).mem g (cl (mkd D i))) Q) : QD D i Q := by
  obtain ⟨c0, c1, t1, t2, tx, tm⟩ := h
  rw [ops_full] at c0 c1 t1 t2 tx tm
  refine ⟨c0, c1, fun x t => (t1 x t).trans ⟨?_, ?_⟩, fun x y => (t2 x y).trans ⟨?_, ?_⟩, fun x y => (tx x y).trans ⟨?_, ?_⟩, fun x => (tm x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨g, s, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
    obtain ⟨g, hg, rfl⟩ := me_cl.1 h1
    obtain ⟨_, s, e, rfl, h4⟩ := h4
    obtain rfl := cq_inj.1 e
    refine ⟨g, hg, s, ?_, h4, rn_cq hc g, mp_cl hc s⟩
    rcases h2 with h2 | ⟨g', h2, e⟩
    · obtain ⟨t, ht, e⟩ := me_T.1 h2; exact .inl (cl_inj.1 e ▸ ht)
    · obtain ⟨h, hh, rfl⟩ := me_cl.1 h2; exact .inr ⟨h, hh, cl_inj.1 e⟩
  · rintro ⟨g, hg, s, h1, h2, rfl, rfl⟩
    refine ⟨cq g, cl s, ⟨me_cl.2 ⟨g, hg, rfl⟩, ?_, fun j hj => ?_, sG_R1.2 h2⟩, (rn_cq hc g).symm, (mp_cl hc s).symm⟩
    · exact h1.imp (fun h => me_T.2 ⟨s, h, rfl⟩) fun ⟨h, hh, e⟩ => ⟨cq h, me_cl.2 ⟨h, hh, rfl⟩, by rw [e]; rfl⟩
    · have hj : j < s.length := by have : j < ln (cl s) := below_full.1 hj; rwa [ln_cl] at this
      show me (QiOutside.gt (cl s) j) _ ∨ me (QiOutside.gt (cl s) j) _
      rw [gt_cl _ _ hj, me_cl, me_cl]
      have k : s[j] ∈ i.F ∨ s[j] ∈ i.G := by
        rcases h1 with h1 | ⟨h, hh, rfl⟩
        · exact (hc.1.2.2.1 s h1).1 _ (List.getElem_mem hj)
        · exact .inr (by rw [List.mem_singleton.1 (List.getElem_mem hj)]; exact hh)
      exact k.imp (fun k => ⟨_, k, rfl⟩) fun k => ⟨_, k, rfl⟩
  · rintro ⟨g, h, ⟨h1, h2, h3⟩, rfl, rfl⟩
    obtain ⟨g, hg, rfl⟩ := me_cl.1 h1; obtain ⟨h, hh, rfl⟩ := me_cl.1 h2
    exact ⟨g, hg, h, hh, sG_R2.1 h3, rn_cq hc g, rn_cq hc h⟩
  · rintro ⟨g, hg, h, hh, h3, rfl, rfl⟩
    exact ⟨cq g, cq h, ⟨me_cl.2 ⟨g, hg, rfl⟩, me_cl.2 ⟨h, hh, rfl⟩, sG_R2.2 h3⟩, (rn_cq hc g).symm, (rn_cq hc h).symm⟩
  · rintro ⟨g, ⟨h1, h2, h3⟩, rfl⟩
    obtain ⟨f, hf, rfl⟩ := me_cl.1 h1; obtain ⟨g, hg, rfl⟩ := me_cl.1 h2
    exact ⟨f, hf, g, hg, sG_R2.1 h3, rfl, rn_cq hc g⟩
  · rintro ⟨f, hf, g, hg, h3, rfl, rfl⟩
    exact ⟨cq g, ⟨me_cl.2 ⟨f, hf, rfl⟩, me_cl.2 ⟨g, hg, rfl⟩, sG_R2.2 h3⟩, (rn_cq hc g).symm⟩
  · rintro ⟨g, ⟨h1, h2⟩, rfl⟩
    obtain ⟨g, hg, rfl⟩ := me_cl.1 h2
    obtain ⟨h3, h4⟩ := List.mem_filter.1 hg
    exact ⟨g, h3, by simpa using h4, rn_cq hc g⟩
  · rintro ⟨g, hg, h, rfl⟩
    exact ⟨cq g, ⟨me_cl.2 ⟨g, hg, rfl⟩, me_cl.2 ⟨g, List.mem_filter.2 ⟨hg, by simpa using h⟩, rfl⟩⟩, (rn_cq hc g).symm⟩

theorem q_nw {Q : ℕ} (q : QD D i Q) (x : ℕ) : nw Q x ↔ ∃ g ∈ i.G, x = cq (D.place i g) := by
  show me x (QiOutside.gt Q 1) ↔ _
  rw [q.c1, me_cl]
  exact ⟨fun ⟨p, hp, e⟩ => by obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp; exact ⟨g, hg, e⟩, fun ⟨g, hg, e⟩ => ⟨_, List.mem_map_of_mem hg, e⟩⟩

theorem q_ql {Q : ℕ} (h : GdD D) (hc : D.Can i) (q : QD D i Q) (x y : ℕ) : ql Q x y ↔ ∃ g ∈ i.G, ∃ g' ∈ i.G, D.place i g < D.place i g' ∧ x = cq (D.place i g) ∧ y = cq (D.place i g') := by
  have C := copy_of h.ok h.wf hc
  have sh : ql Q x y ↔ ∃ a b, a < b ∧ b < ln (QiOutside.gt Q 1) ∧ QiOutside.gt (QiOutside.gt Q 1) a = x ∧ QiOutside.gt (QiOutside.gt Q 1) b = y := Iff.rfl
  rw [sh, q.c1, ln_cl]
  have pw := List.pairwise_iff_getElem.1 hc.1.2.2.2
  constructor
  · rintro ⟨a, b, ab, hb, rfl, rfl⟩
    have hb' : b < i.G.length := by rwa [List.length_map] at hb
    refine ⟨_, List.getElem_mem (ab.trans hb'), _, List.getElem_mem hb', C.mono _ (List.mem_toFinset.2 (List.getElem_mem _)) _ (List.mem_toFinset.2 (List.getElem_mem _)) (pw a b (ab.trans hb') hb' ab), ?_, ?_⟩
    · rw [gt_cl _ _ (ab.trans hb), List.getElem_map]
    · rw [gt_cl _ _ hb, List.getElem_map]
  · rintro ⟨g, hg, g', hg', l, rfl, rfl⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 hg
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hg'
    refine ⟨a, b, ?_, by rwa [List.length_map], ?_, ?_⟩
    · rcases lt_trichotomy a b with k | k | k
      · exact k
      · subst k; exact absurd l (lt_irrefl _)
      · exact absurd l (C.mono _ (List.mem_toFinset.2 hg') _ (List.mem_toFinset.2 hg) (pw b a hb ha k)).not_gt
    · rw [gt_cl _ _ (by rwa [List.length_map]), List.getElem_map]
    · rw [gt_cl _ _ (by rwa [List.length_map]), List.getElem_map]

/-- **The step of the program is the insertion.** -/
theorem put_eq {Q : ℕ} (h : GdD D) (hc : D.Can i) (q : QD D i Q) : sG (D.put i) = Ins (sG D) Q := by
  have C := copy_of h.ok h.wf hc
  have h' := gd_put h hc
  obtain ⟨hd, hb⟩ := allowed_below h.ok (allowed_of h.ok hc.2)
  have hd : i.d ∈ D.pts := hd
  have mP : ∀ p, p ∈ (D.put i).pts ↔ p ∈ D.pts ∨ ∃ g ∈ i.G, p = D.place i g := fun p => by
    show p ∈ D.pts ++ i.G.map _ ↔ _
    rw [List.mem_append, List.mem_map]; exact or_congr_right (exists_congr fun g => and_congr_right fun _ => eq_comm)
  have pl : ∀ g ∈ i.G, D.place i g < i.d ∧ ∀ x ∈ D.pts, x < i.d → x < D.place i g := fun g hg => C.place g (List.mem_toFinset.2 hg)
  have np : ∀ g ∈ i.G, D.place i g ∉ D.pts := fun g hg k => lt_irrefl _ ((pl g hg).2 _ k (pl g hg).1)
  have eE : (sG (D.put i)).E = InsE (sG D) Q := funext fun x => propext (by
    show (∃ q ∈ (D.put i).pts, x = cq q) ↔ (∃ q ∈ D.pts, x = cq q) ∨ nw Q x
    rw [q_nw q]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ((mP p).1 hp).imp (fun k => ⟨p, k, rfl⟩) fun ⟨g, hg, e⟩ => ⟨g, hg, congrArg cq e⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨g, hg, rfl⟩)
      · exact ⟨p, (mP p).2 (.inl hp), rfl⟩
      · exact ⟨_, (mP _).2 (.inr ⟨g, hg, rfl⟩), rfl⟩)
  have eL : (sG (D.put i)).lt = InsL (sG D) Q := funext fun x => funext fun y => propext (by
    show _ ↔ (sG D).lt x y ∨ (nw Q y ∧ (sG D).lt x (QiOutside.gt Q 0)) ∨ (nw Q x ∧ (y = QiOutside.gt Q 0 ∨ (sG D).lt (QiOutside.gt Q 0) y)) ∨ ql Q x y
    rw [q_nw q, q_nw q, q_ql h hc q, q.c0]
    constructor
    · rintro ⟨p, hp, r, hr, l, rfl, rfl⟩
      rcases (mP p).1 hp with hp | ⟨g, hg, rfl⟩ <;> rcases (mP r).1 hr with hr | ⟨g', hg', rfl⟩
      · exact .inl ((sG_lt hp hr).2 l)
      · exact .inr (.inl ⟨⟨g', hg', rfl⟩, (sG_lt hp hd).2 (l.trans (pl _ hg').1)⟩)
      · refine .inr (.inr (.inl ⟨⟨g, hg, rfl⟩, ?_⟩))
        rcases lt_trichotomy r i.d with k | k | k
        · exact absurd l ((pl _ hg).2 _ hr k).not_gt
        · exact .inl (congrArg cq k)
        · exact .inr ((sG_lt hd hr).2 k)
      · exact .inr (.inr (.inr ⟨g, hg, g', hg', l, rfl, rfl⟩))
    · have iP : ∀ {p}, p ∈ D.pts → p ∈ (D.put i).pts := fun k => (mP _).2 (.inl k)
      have iG : ∀ {g}, g ∈ i.G → D.place i g ∈ (D.put i).pts := fun k => (mP _).2 (.inr ⟨_, k, rfl⟩)
      rintro (⟨p, hp, r, hr, l, rfl, rfl⟩ | ⟨⟨g, hg, rfl⟩, ⟨p, hp, r, hr, l, rfl, e⟩⟩ | ⟨⟨g, hg, rfl⟩, rfl | ⟨p, hp, r, hr, l, e, rfl⟩⟩ | ⟨g, hg, g', hg', l, rfl, rfl⟩)
      · exact ⟨p, iP hp, r, iP hr, l, rfl, rfl⟩
      · exact ⟨p, iP hp, _, iG hg, (pl g hg).2 p hp (cq_inj.1 e ▸ l), rfl, rfl⟩
      · exact ⟨_, iG hg, _, iP hd, (pl g hg).1, rfl, rfl⟩
      · exact ⟨_, iG hg, r, iP hr, (pl g hg).1.trans (cq_inj.1 e ▸ l), rfl, rfl⟩
      · exact ⟨_, iG hg, _, iG hg', l, rfl, rfl⟩)
  have eP : ∀ c, InsP (sG D) Q c ↔ PT (o := instOpsNat) (sG (D.put i)) c := fun c => by unfold InsP PT; rw [eE, eL]
  refine sr_ext' eE eL (funext fun x => funext fun c => propext ?_) (funext fun x => funext fun y => propext ?_) rfl
  · -- relation 1
    have eN : ∀ p : ℚ, nw Q (cq p) ↔ ∃ g ∈ i.G, p = D.place i g := fun p => (q_nw q _).trans (exists_congr fun g => and_congr_right fun _ => cq_inj)
    show _ ↔ InsP (sG D) Q c ∧ LL (o := instOpsNat) (InsL (sG D) Q) (sgl x) c ∧ (((sG D).E x ∧ ∃ t, (sG D).R1 x t ∧ LE (o := instOpsNat) (InsL (sG D) Q) c t) ∨
      (nw Q x ∧ ((∃ t, p1 Q x t ∧ LE (o := instOpsNat) (InsL (sG D) Q) c t) ∨ (mu Q x ∧ (LE (o := instOpsNat) (InsL (sG D) Q) c (sgl (QiOutside.gt Q 0)) ∨ ∃ t, (sG D).R1 (QiOutside.gt Q 0) t ∧ LE (o := instOpsNat) (InsL (sG D) Q) c t)))))
    rw [eP, ← eL, q.c0]
    have H' := h'.ok.laws
    have old : ∀ {l : List ℚ}, (∀ y ∈ l, y ∈ D.pts) → ∀ y ∈ l, y ∈ (D.put i).pts := fun k y hy => (mP y).2 (.inl (k y hy))
    have sD : ∀ y ∈ [i.d], y ∈ (D.put i).pts := fun y hy => List.mem_singleton.1 hy ▸ (mP _).2 (.inl hd)
    have mT : ∀ s, (s ∈ i.T ∨ ∃ h ∈ i.G, s = [h]) → ∀ y ∈ s.map (D.place i), y ∈ (D.put i).pts := by
      intro s hs y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have k : z ∈ i.F ∨ z ∈ i.G := by
        rcases hs with hs | ⟨h, hh, rfl⟩
        · exact (hc.1.2.2.1 s hs).1 z hz
        · exact .inr (List.mem_singleton.1 hz ▸ hh)
      by_cases g : z ∈ i.G
      · exact (mP _).2 (.inr ⟨z, g, rfl⟩)
      · rw [Data.place, if_neg g]; exact (mP _).2 (.inl (hc.1.2.1 z (k.resolve_right g)))
    have r1 := C.r1
    constructor
    · rintro ⟨p, l, rfl, rfl, gg⟩
      obtain ⟨⟨a1, a2⟩, a3, u, a4, a5⟩ := (r1 p l).1 gg
      have pE : ∀ y ∈ [p], y ∈ (D.put i).pts := fun y hy => List.mem_singleton.1 hy ▸ (H'.s1 gg).1
      refine ⟨(sG_PT h'.nd).2 ⟨l, rfl, a1, a2⟩, (sG_LL (l := [p]) pE a1).2 a3, ?_⟩
      rcases a5 with a5 | ⟨g, hg, rfl, a5⟩
      · exact .inl ⟨⟨p, (h.ok.laws.s1 a5).1, rfl⟩, cl u, sG_R1.2 a5, (sG_LE a1 (old a5.1)).2 a4⟩
      · have hg := List.mem_toFinset.1 hg
        refine .inr ⟨(q_nw q _).2 ⟨g, hg, rfl⟩, ?_⟩
        rcases a5 with ⟨t, ht, a5, rfl⟩ | ⟨⟨m1, -, m2⟩, a5⟩
        · have ht : t ∈ i.T ∨ ∃ h ∈ i.G, t = [h] := ht.imp List.mem_toFinset.1 fun ⟨h, hh, e⟩ => ⟨h, List.mem_toFinset.1 hh, e⟩
          exact .inl ⟨_, (q.t1 _ _).2 ⟨g, hg, t, ht, a5, rfl, rfl⟩, (sG_LE a1 (mT t ht)).2 a4⟩
        · refine .inr ⟨(q.tm _).2 ⟨g, hg, ⟨m1, m2⟩, rfl⟩, ?_⟩
          rcases a5 with rfl | a5
          · exact .inl ((sG_LE (l' := [i.d]) a1 sD).2 a4)
          · exact .inr ⟨cl u, sG_R1.2 a5, (sG_LE a1 (old a5.1)).2 a4⟩
    · rintro ⟨a, b, k⟩
      obtain ⟨l, rfl, a1, a2⟩ := (sG_PT h'.nd).1 a
      have fin : ∀ p, x = cq p → p ∈ (D.put i).pts → (∃ u, l ≤ u ∧ (D.R1 p u ∨ ∃ g ∈ i.G.toFinset, p = D.place i g ∧
          ((∃ t, (t ∈ i.T.toFinset ∨ ∃ h ∈ i.G.toFinset, t = [h]) ∧ D.R1 g t ∧ u = t.map (D.place i)) ∨ (g ∈ D.mu i ∧ (u = [i.d] ∨ D.R1 i.d u))))) → (sG (D.put i)).R1 x (cl l) := by
        rintro p rfl hp k
        exact sG_R1.2 ((r1 p l).2 ⟨⟨a1, a2⟩, (sG_LL (l := [p]) (fun y hy => List.mem_singleton.1 hy ▸ hp) a1).1 b, k⟩)
      rcases k with ⟨⟨p, hp, rfl⟩, _, ⟨p', u, e, rfl, k⟩, k'⟩ | ⟨n, k⟩
      · obtain rfl := cq_inj.1 e
        exact fin p rfl ((mP p).2 (.inl hp)) ⟨u, (sG_LE a1 (old k.1)).1 k', .inl k⟩
      · obtain ⟨g, hg, rfl⟩ := (q_nw q _).1 n
        refine fin _ rfl ((mP _).2 (.inr ⟨g, hg, rfl⟩)) ?_
        rcases k with ⟨_, k, k'⟩ | ⟨m, k⟩
        · obtain ⟨g', hg', t, ht, k3, e, rfl⟩ := (q.t1 _ _).1 k
          exact ⟨_, (sG_LE a1 (mT t ht)).1 k', .inr ⟨g', List.mem_toFinset.2 hg', cq_inj.1 e, .inl ⟨t, ht.imp List.mem_toFinset.2 fun ⟨h, hh, e⟩ => ⟨h, List.mem_toFinset.2 hh, e⟩, k3, rfl⟩⟩⟩
        · obtain ⟨g', hg', ⟨m1, m2⟩, e⟩ := (q.tm _).1 m
          have mm : g' ∈ D.mu i := ⟨m1, hg', m2⟩
          rcases k with k | ⟨_, ⟨p', u, e', rfl, k⟩, k'⟩
          · exact ⟨[i.d], (sG_LE (l' := [i.d]) a1 sD).1 k, .inr ⟨g', List.mem_toFinset.2 hg', cq_inj.1 e, .inr ⟨mm, .inl rfl⟩⟩⟩
          · obtain rfl := cq_inj.1 e'
            exact ⟨u, (sG_LE a1 (old k.1)).1 k', .inr ⟨g', List.mem_toFinset.2 hg', cq_inj.1 e, .inr ⟨mm, .inr k⟩⟩⟩
  · -- relation 2
    show _ ↔ (sG D).R2 x y ∨ (nw Q y ∧ ∃ z, (z = x ∨ (sG D).R2 x z) ∧ px Q z y) ∨ p2 Q x y
    have r2 : ∀ a b, (a, b) ∈ (D.put i).g2 ↔ (a, b) ∈ D.g2 ∨ (∃ g ∈ i.G.toFinset, b = D.place i g ∧ D.toStage.Via i.F.toFinset a g) ∨ ∃ g ∈ i.G.toFinset, ∃ h ∈ i.G.toFinset, a = D.place i g ∧ b = D.place i h ∧ (g, h) ∈ D.g2 := C.r2
    constructor
    · rintro ⟨⟨a, b⟩, kk, rfl, rfl⟩
      rcases (r2 a b).1 kk with k | ⟨g, hg, rfl, k⟩ | ⟨g, hg, g', hg', rfl, rfl, k⟩
      · exact .inl (sG_R2.2 k)
      · have hg := List.mem_toFinset.1 hg
        obtain ⟨f, hf, k1, k2⟩ := via_of.1 k
        exact .inr (.inl ⟨(q_nw q _).2 ⟨g, hg, rfl⟩, cq f, k1.imp (fun e => congrArg cq e.symm) sG_R2.2, (q.tx _ _).2 ⟨f, hf, g, hg, k2, rfl, rfl⟩⟩)
      · exact .inr (.inr ((q.t2 _ _).2 ⟨g, List.mem_toFinset.1 hg, g', List.mem_toFinset.1 hg', k, rfl, rfl⟩))
    · rintro (⟨⟨a, b⟩, k, rfl, rfl⟩ | ⟨-, z, k1, k2⟩ | k)
      · exact sG_R2.2 ((r2 a b).2 (.inl k))
      · obtain ⟨f, hf, g, hg, k7, rfl, rfl⟩ := (q.tx _ _).1 k2
        obtain ⟨a, rfl, k5⟩ : ∃ a, x = cq a ∧ (a = f ∨ (a, f) ∈ D.g2) := by
          rcases k1 with rfl | ⟨⟨a, b⟩, k4, rfl, e⟩
          · exact ⟨f, rfl, .inl rfl⟩
          · exact ⟨a, rfl, .inr (by rw [cq_inj.1 e]; exact k4)⟩
        exact sG_R2.2 ((r2 _ _).2 (.inr (.inl ⟨g, List.mem_toFinset.2 hg, rfl, via_of.2 ⟨f, hf, k5, k7⟩⟩)))
      · obtain ⟨g, hg, g', hg', k6, rfl, rfl⟩ := (q.t2 _ _).1 k
        exact sG_R2.2 ((r2 _ _).2 (.inr (.inr ⟨g, List.mem_toFinset.2 hg, g', List.mem_toFinset.2 hg', rfl, rfl, k6⟩)))
end
#print axioms put_eq
#print axioms qd_of
end QiOutside
