import PutN

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Allowed data and instructions of the program.** `mv_of_can`: an instruction that can be carried out has data allowed by `Mv`. `mv_mono`: allowed data stay allowed. -/
namespace QiOutside

open Pat
open LogicUnity.CoreTwo hiding sgl
open LogicUnity.CrossRepo.RoadCoreGen
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open Item1SchemaChallenge

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- Stage n of the program. -/
noncomputable abbrev pg (k n : ℕ) : Data := prog k LogicUnity.CoreTwo.tl n
/-- The three rules, for the stage n, on points: d, G, F and the entries 3 and 4 of the data t. -/
def Rl3 (k n t : ℕ) (d : ℚ) (G F : List ℚ) : Prop :=
  (∃ b, (pg k n).R1 d b ∧ (∀ g ∈ G, d ≤ g ∧ [g] < b) ∧ (∀ s, me s (QiOutside.gt t 3) → LL (o := instOpsNat) (sG (pg k n)).lt s (cl b)) ∧ ∀ x, ¬ me x (QiOutside.gt t 4)) ∨
  (∃ b, (d, b) ∈ (pg k n).g2 ∧ (∀ g ∈ G, d ≤ g ∧ g < b) ∧ (∀ x, ∀ g ∈ G, (x, d) ∈ (pg k n).g2 → (x, g) ∈ (pg k n).g2 → (pg k n).Via F x g) ∧ ∀ g ∈ G, me (cq g) (QiOutside.gt t 4) ↔ (pg k n).R1 g [b]) ∨
  ∃ j ≤ n, ∃ a ∈ (pg k j).pts, (a, d) ∈ (pg k n).g2 ∧ (∀ g ∈ G, g < a ∧ ∀ z ∈ (pg k j).pts, z < a → z < g) ∧ (∀ x ∈ F, x ∈ (pg k j).pts ∧ x < a) ∧ ∀ x, ¬ me x (QiOutside.gt t 4)
/-- Allowed data, on points. -/
def MvD (k n t : ℕ) : Prop := ∃ (d : ℚ) (G F : List ℚ), QiOutside.gt t 0 = cq d ∧ QiOutside.gt t 1 = cl G ∧ QiOutside.gt t 2 = cl F ∧ d ∈ (pg k n).pts ∧ G.Pairwise (· < ·) ∧ (∀ g ∈ G, g ∈ (pg k n).pts) ∧
  (∀ f ∈ F, f ∈ (pg k n).pts ∧ f < d) ∧ Rl3 k n t d G F

theorem mem_cl_of {D : Data} (c : ℕ) (h : ∀ x, me x c → (sG D).E x) : ∃ l : List ℚ, c = cl l ∧ ∀ q ∈ l, q ∈ D.pts :=
  cl_ex c fun i hi => h _ (me_iff.2 ⟨i, hi, rfl⟩)

theorem mv_iff (k n t : ℕ) : Mv (M := fullModel) (emS fullModel) (fun j => sG (pg k j)) n t ↔ MvD k n t := by
  have gd := gd_prog k n
  have H := gd.ok.laws
  have le1 : ∀ {d g : ℚ}, d ∈ (pg k n).pts → g ∈ (pg k n).pts → ((cq g = cq d ∨ (sG (pg k n)).lt (cq d) (cq g)) ↔ d ≤ g) := fun hd hg => by
    rw [cq_inj, sG_lt hd hg, le_iff_eq_or_lt, eq_comm]
  have sg : ∀ {q : ℚ}, q ∈ (pg k n).pts → ∀ y ∈ [q], y ∈ (pg k n).pts := fun h y hy => List.mem_singleton.1 hy ▸ h
  unfold Mv Cm Md1 Md2 Mu' Mv'
  rw [ops_full]
  constructor
  · rintro ⟨⟨⟨d, hd, e0⟩, -, h2, h3, h4⟩, h⟩
    have e0 : QiOutside.gt t 0 = cq d := e0
    obtain ⟨G, e1, hG⟩ := mem_cl_of (D := pg k n) (QiOutside.gt t 1) h3
    obtain ⟨F, e2, hF⟩ := mem_cl_of (D := pg k n) (QiOutside.gt t 2) fun x hx => ((sG_lin _).s _ _ (h4 x hx)).1
    have mG : ∀ g ∈ G, me (cq g) (QiOutside.gt t 1) := fun g hg => by rw [e1]; exact me_cl.2 ⟨g, hg, rfl⟩
    have mF : ∀ g ∈ F, me (cq g) (QiOutside.gt t 2) := fun g hg => by rw [e2]; exact me_cl.2 ⟨g, hg, rfl⟩
    refine ⟨d, G, F, e0, e1, e2, hd, List.pairwise_iff_getElem.2 fun i j hi hj ij => ?_, hG, fun f hf => ⟨hF f hf, ?_⟩, ?_⟩
    · have := h2 i j ij (show j < ln (QiOutside.gt t 1) by rw [e1, ln_cl]; exact hj)
      change (sG (pg k n)).lt (QiOutside.gt (QiOutside.gt t 1) i) (QiOutside.gt (QiOutside.gt t 1) j) at this
      rw [e1, gt_cl _ _ hi, gt_cl _ _ hj] at this
      exact (sG_lt (hG _ (List.getElem_mem _)) (hG _ (List.getElem_mem _))).1 this
    · have := h4 _ (mF f hf)
      change (sG (pg k n)).lt (cq f) (QiOutside.gt t 0) at this
      rw [e0] at this; exact (sG_lt (hF f hf) hd).1 this
    · rcases h with ⟨b, b1, b2, b3, b4⟩ | ⟨b, b1, b2, b3, b4⟩ | ⟨j, hj, a, a1, -, a2, a3, a4, a5⟩ | ⟨c, hc, -⟩
      · obtain ⟨d', b, e, rfl, b1⟩ := b1
        obtain rfl := cq_inj.1 (e0.symm.trans e)
        refine .inl ⟨b, b1, fun g hg => ⟨(le1 hd (hG g hg)).1 ?_, (sG_LL (l := [g]) (sg (hG g hg)) b1.1).1 (b2 _ (mG g hg)).2⟩, b3, b4⟩
        have := (b2 _ (mG g hg)).1
        change cq g = QiOutside.gt t 0 ∨ (sG (pg k n)).lt (QiOutside.gt t 0) (cq g) at this
        rwa [e0] at this
      · obtain ⟨⟨d', b⟩, b1, e, rfl⟩ := b1
        obtain rfl := cq_inj.1 (e0.symm.trans e)
        have hb := (H.s2 b1).2.1
        refine .inr (.inl ⟨b, b1, fun g hg => ⟨(le1 hd (hG g hg)).1 ?_, (sG_lt (hG g hg) hb).1 (b2 _ (mG g hg)).2⟩, fun x g hg k1 k2 => ?_, fun g hg => (b4 _ (mG g hg)).trans (sG_R1 (l := [b]))⟩)
        · have := (b2 _ (mG g hg)).1
          change cq g = QiOutside.gt t 0 ∨ (sG (pg k n)).lt (QiOutside.gt t 0) (cq g) at this
          rwa [e0] at this
        · obtain ⟨y, y1, y2, y3⟩ := b3 (cq x) (cq g) (mG g hg) (show (sG (pg k n)).R2 (cq x) (QiOutside.gt t 0) by rw [e0]; exact sG_R2.2 k1) (sG_R2.2 k2)
          have y1 : me y (QiOutside.gt t 2) := y1
          rw [e2] at y1
          obtain ⟨f, hf, rfl⟩ := me_cl.1 y1
          exact ⟨f, hf, y2.imp (fun e => (cq_inj.1 e).symm) sG_R2.1, sG_R2.1 y3⟩
      · obtain ⟨a, ha, rfl⟩ := a1
        have a2 : (sG (pg k n)).R2 (cq a) (QiOutside.gt t 0) := a2
        rw [e0] at a2
        have a2 := sG_R2.1 a2
        have hj : j ≤ n := hj.elim (fun e => e.le) fun e => Nat.le_of_lt (below_full.1 e)
        refine .inr (.inr ⟨j, hj, a, ha, a2, fun g hg => ?_, fun x hx => ?_, a5⟩)
        · obtain ⟨-, k1, k2⟩ := a3 _ (mG g hg)
          have aE := (H.s2 a2).1
          exact ⟨(sG_lt (hG g hg) aE).1 k1, fun z hz l => (sG_lt (pts_mono hj hz) (hG g hg)).1 (k2 _ ⟨z, hz, rfl⟩ ((sG_lt (pts_mono hj hz) aE).2 l))⟩
        · obtain ⟨⟨x', hx', e⟩, k2⟩ := a4 _ (mF x hx)
          exact ⟨cq_inj.1 e ▸ hx', (sG_lt (hF x hx) (H.s2 a2).1).1 k2⟩
      · exact hc.elim
  · rintro ⟨d, G, F, e0, e1, e2, hd, hs, hG, hF, h⟩
    have mG : ∀ {x}, me x (QiOutside.gt t 1) → ∃ g ∈ G, x = cq g := fun h => by rw [e1] at h; exact me_cl.1 h
    have mF : ∀ {x}, me x (QiOutside.gt t 2) → ∃ g ∈ F, x = cq g := fun h => by rw [e2] at h; exact me_cl.1 h
    refine ⟨⟨⟨d, hd, e0⟩, id, fun i j ij hj => ?_, fun g hg' => ?_, fun x hx => ?_⟩, ?_⟩
    · have ij : i < j := ij
      have hj : j < G.length := by have : j < ln (QiOutside.gt t 1) := hj; rwa [e1, ln_cl] at this
      show (sG (pg k n)).lt (QiOutside.gt (QiOutside.gt t 1) i) (QiOutside.gt (QiOutside.gt t 1) j)
      rw [e1, gt_cl _ _ hj, gt_cl _ _ (ij.trans hj)]
      exact (sG_lt (hG _ (List.getElem_mem _)) (hG _ (List.getElem_mem _))).2 (List.pairwise_iff_getElem.1 hs i j (ij.trans hj) hj ij)
    · obtain ⟨g, hg, rfl⟩ := mG hg'; exact ⟨g, hG g hg, rfl⟩
    · obtain ⟨f, hf, rfl⟩ := mF hx
      show (sG (pg k n)).lt (cq f) (QiOutside.gt t 0)
      rw [e0]; exact (sG_lt (hF f hf).1 hd).2 (hF f hf).2
    · rcases h with ⟨b, b1, b2, b3, b4⟩ | ⟨b, b1, b2, b3, b4⟩ | ⟨j, hj, a, ha, a2, a3, a4, a5⟩
      · refine .inl ⟨cl b, ?_, fun g hg' => ?_, b3, b4⟩
        · show (sG (pg k n)).R1 (QiOutside.gt t 0) _; rw [e0]; exact sG_R1.2 b1
        · obtain ⟨g, hg, rfl⟩ := mG hg'
          refine ⟨?_, (sG_LL (l := [g]) (sg (hG g hg)) b1.1).2 (b2 g hg).2⟩
          show cq g = QiOutside.gt t 0 ∨ (sG (pg k n)).lt (QiOutside.gt t 0) (cq g)
          rw [e0]; exact (le1 hd (hG g hg)).2 (b2 g hg).1
      · have hb := (H.s2 b1).2.1
        refine .inr (.inl ⟨cq b, ?_, fun g hg' => ?_, fun x g hg' k1 k2 => ?_, fun g hg' => ?_⟩)
        · show (sG (pg k n)).R2 (QiOutside.gt t 0) _; rw [e0]; exact sG_R2.2 b1
        · obtain ⟨g, hg, rfl⟩ := mG hg'
          refine ⟨?_, (sG_lt (hG g hg) hb).2 (b2 g hg).2⟩
          show cq g = QiOutside.gt t 0 ∨ (sG (pg k n)).lt (QiOutside.gt t 0) (cq g)
          rw [e0]; exact (le1 hd (hG g hg)).2 (b2 g hg).1
        · obtain ⟨g, hg, rfl⟩ := mG hg'
          obtain ⟨⟨x, g'⟩, k2, rfl, e⟩ := k2
          obtain rfl := cq_inj.1 e
          have k1 : (sG (pg k n)).R2 (cq x) (QiOutside.gt t 0) := k1
          rw [e0] at k1
          obtain ⟨f, hf, c1, c2⟩ := b3 x g hg (sG_R2.1 k1) k2
          exact ⟨cq f, by show me (cq f) (QiOutside.gt t 2); rw [e2]; exact me_cl.2 ⟨f, hf, rfl⟩, c1.imp (fun e => congrArg cq e.symm) sG_R2.2, sG_R2.2 c2⟩
        · obtain ⟨g, hg, rfl⟩ := mG hg'
          exact (b4 g hg).trans (sG_R1 (l := [b])).symm
      · have aE := (H.s2 a2).1
        refine .inr (.inr (.inl ⟨j, hj.eq_or_lt.imp id below_full.2, cq a, ⟨a, ha, rfl⟩, id, ?_, fun g hg' => ?_, fun x hx => ?_, a5⟩))
        · show (sG (pg k n)).R2 _ (QiOutside.gt t 0); rw [e0]; exact sG_R2.2 a2
        · obtain ⟨g, hg, rfl⟩ := mG hg'
          refine ⟨id, (sG_lt (hG g hg) aE).2 (a3 g hg).1, ?_⟩
          rintro _ ⟨z, hz, rfl⟩ l
          exact (sG_lt (pts_mono hj hz) (hG g hg)).2 ((a3 g hg).2 z hz ((sG_lt (pts_mono hj hz) aE).1 l))
        · obtain ⟨f, hf, rfl⟩ := mF hx
          exact ⟨⟨f, (a4 f hf).1, rfl⟩, (sG_lt (hF f hf).1 aE).2 (a4 f hf).2⟩

/-- Old relations do not change. -/
theorem pg_mono (k : ℕ) {m n : ℕ} (h : m ≤ n) : (∀ x ∈ (pg k m).pts, ∀ l, IsSum {x | x ∈ (pg k m).pts} l → ((pg k n).R1 x l ↔ (pg k m).R1 x l)) ∧
    ∀ x, ∀ y ∈ (pg k m).pts, ((x, y) ∈ (pg k n).g2 ↔ (x, y) ∈ (pg k m).g2) :=
  have hq := sq_mono (sq_of (s := fun n => (pg k n).toStage) (chain_stage k) (prog_step k _)) h
  ⟨hq.2.1, hq.2.2⟩

/-- **Allowed data stay allowed.** -/
theorem mv_mono {k m n t : ℕ} (h : m ≤ n) (hm : MvD k m t) : MvD k n t := by
  obtain ⟨d, G, F, e0, e1, e2, hd, hs, hG, hF, hr⟩ := hm
  obtain ⟨m1, m2⟩ := pg_mono k h
  have H := (gd_prog k m).ok.laws
  refine ⟨d, G, F, e0, e1, e2, pts_mono h hd, hs, fun g hg => pts_mono h (hG g hg), fun f hf => ⟨pts_mono h (hF f hf).1, (hF f hf).2⟩, ?_⟩
  rcases hr with ⟨b, b1, b2, b3, b4⟩ | ⟨b, b1, b2, b3, b4⟩ | ⟨j, hj, a, ha, a2, a3⟩
  · refine .inl ⟨b, (m1 d hd b ⟨b1.1, b1.2.1⟩).2 b1, b2, fun s hs => LL_mono (fun i _ _ => ?_) (b3 s hs), b4⟩
    rintro ⟨p, hp, q, hq, l, e, e'⟩; exact ⟨p, pts_mono h hp, q, pts_mono h hq, l, e, e'⟩
  · have hb := (H.s2 b1).2.1
    refine .inr (.inl ⟨b, (m2 _ _ hb).2 b1, b2, fun x g hg k1 k2 => ?_, fun g hg => (b4 g hg).trans (m1 g (hG g hg) [b] ⟨fun y hy => List.mem_singleton.1 hy ▸ hb, List.pairwise_singleton _ _⟩).symm⟩)
    obtain ⟨f, hf, c1, c2⟩ := b3 x g hg ((m2 _ _ hd).1 k1) ((m2 _ _ (hG g hg)).1 k2)
    exact ⟨f, hf, c1.imp_right (m2 _ _ (hF f hf).1).2, (m2 _ _ (hG g hg)).2 c2⟩
  · exact .inr (.inr ⟨j, hj.trans h, a, ha, (m2 _ _ hd).2 a2, a3⟩)

/-- The earlier sets of points are those of earlier stages. -/
theorem old_ex {k n : ℕ} {m : List ℚ} (h : m ∈ (pg k n).old) : ∃ j ≤ n, ∀ x, x ∈ m ↔ x ∈ (pg k j).pts := by
  induction n with
  | zero => obtain rfl := List.mem_singleton.1 (show m ∈ [_] from h); exact ⟨0, le_rfl, fun _ => Iff.rfl⟩
  | succ n ih =>
    have ih' : m ∈ (pg k n).old → ∃ j ≤ n + 1, ∀ x, x ∈ m ↔ x ∈ (pg k j).pts := fun h => by obtain ⟨j, hj, e⟩ := ih h; exact ⟨j, hj.trans n.le_succ, e⟩
    by_cases c : (pg k n).Can (LogicUnity.CoreTwo.tl n)
    · have e : pg k (n + 1) = (pg k n).put (LogicUnity.CoreTwo.tl n) := by show prog k _ (n + 1) = _; rw [prog, if_pos c]
      rw [e] at h
      rcases List.mem_cons.1 (show m ∈ _ :: _ from h) with h | h
      · exact ⟨n + 1, le_rfl, fun x => by rw [e, h]; rfl⟩
      · exact ih' h
    · have e : pg k (n + 1) = pg k n := by show prog k _ (n + 1) = _; rw [prog, if_neg c]
      rw [e] at h; exact ih' h
theorem old_pts (k j : ℕ) : ∃ m ∈ (pg k j).old, ∀ x, x ∈ m ↔ x ∈ (pg k j).pts := by
  induction j with
  | zero => exact ⟨_, List.mem_singleton.2 rfl, fun _ => Iff.rfl⟩
  | succ n ih =>
    by_cases c : (pg k n).Can (LogicUnity.CoreTwo.tl n)
    · have e : pg k (n + 1) = (pg k n).put (LogicUnity.CoreTwo.tl n) := by show prog k _ (n + 1) = _; rw [prog, if_pos c]
      rw [e]; exact ⟨_, List.mem_cons_self .., fun _ => Iff.rfl⟩
    · have e : pg k (n + 1) = pg k n := by show prog k _ (n + 1) = _; rw [prog, if_neg c]
      rw [e]; exact ih

/-- The data t ask for the instruction i. -/
structure Mt (D : Data) (t : ℕ) (i : Instr) : Prop where
  c0 : QiOutside.gt t 0 = cq i.d
  c1 : QiOutside.gt t 1 = cl i.G
  c2 : QiOutside.gt t 2 = cl i.F
  c3 : ∀ l : List ℚ, (∀ x ∈ l, x ∈ i.F ∨ x ∈ i.G) → l.Pairwise (· ≥ ·) → (me (cl l) (QiOutside.gt t 3) ↔ l ∈ i.T)
  c4 : ∀ g ∈ i.G, me (cq g) (QiOutside.gt t 4) ↔ i.rule = 1 ∧ D.R1 g [i.a]

/-- **An instruction that can be carried out has allowed data.** -/
theorem mv_of_can {k n : ℕ} {i : Instr} (hc : (pg k n).Can i) : MvD k n (dat (pg k n) i) ∧ Mt (pg k n) (dat (pg k n) i) i := by
  have gd := gd_prog k n
  have e0 : QiOutside.gt (dat (pg k n) i) 0 = cq i.d := tk_get _ _
  have e1 : QiOutside.gt (dat (pg k n) i) 1 = cl i.G := tk_get _ _
  have e2 : QiOutside.gt (dat (pg k n) i) 2 = cl i.F := tk_get _ _
  have e3 : QiOutside.gt (dat (pg k n) i) 3 = Encodable.encode (i.T.map cl) := tk_get _ _
  have e4 : QiOutside.gt (dat (pg k n) i) 4 = cl (mkd (pg k n) i) := tk_get _ _
  have m4 : ∀ g ∈ i.G, me (cq g) (QiOutside.gt (dat (pg k n) i) 4) ↔ i.rule = 1 ∧ (pg k n).R1 g [i.a] := fun g hg => by
    rw [e4, me_cl]
    exact ⟨fun ⟨q, hq, e⟩ => by obtain rfl := cq_inj.1 e; simpa using (List.mem_filter.1 hq).2, fun h => ⟨g, List.mem_filter.2 ⟨hg, by simpa using h⟩, rfl⟩⟩
  have n4 : i.rule ≠ 1 → ∀ x, ¬ me x (QiOutside.gt (dat (pg k n) i) 4) := fun h x hx => by
    rw [e4] at hx
    obtain ⟨q, hq, -⟩ := me_cl.1 hx
    exact h (by simpa using (List.mem_filter.1 hq).2 : i.rule = 1 ∧ _).1
  obtain ⟨hd, hb⟩ := allowed_below gd.ok (allowed_of gd.ok hc.2)
  refine ⟨⟨i.d, i.G, i.F, e0, e1, e2, hd, hc.1.2.2.2, hc.1.1, fun f hf => ⟨hc.1.2.1 f hf, (hb f (List.mem_toFinset.2 hf)).1⟩, ?_⟩, e0, e1, e2, fun l _ _ => ?_, m4⟩
  · obtain ⟨hf, hr⟩ := hc
    unfold Data.Rule at hr
    split at hr
    · rename_i e
      refine .inl ⟨i.b, hr.1, hr.2.1, fun s hs => ?_, n4 (by omega)⟩
      rw [e3] at hs
      obtain ⟨t, ht, rfl⟩ := me_T.1 hs
      exact (sG_LL (fun x hx => ((hf.2.2.1 t ht).1 x hx).elim (hf.2.1 x) (hf.1 x)) hr.1.1).2 (hr.2.2.1 t ht)
    · rename_i e
      exact .inr (.inl ⟨i.a, hr.1, hr.2.1, fun x g hg k1 k2 => hr.2.2.2 x (gd.ok.laws.s2 k1).1 g hg ⟨k1, k2⟩, fun g hg => (m4 g hg).trans (and_iff_right e)⟩)
    · rename_i e
      obtain ⟨j, hj, h⟩ := old_ex hr.1
      exact .inr (.inr ⟨j, hj, i.a, (h _).1 hr.2.1, hr.2.2.1, fun g hg => ⟨(hr.2.2.2.1 g hg).1, fun z hz => (hr.2.2.2.1 g hg).2 z ((h z).2 hz)⟩,
        fun x hx => ⟨(h x).1 (hr.2.2.2.2 x hx).1, (hr.2.2.2.2 x hx).2⟩, n4 (by omega)⟩)
    · exact hr.elim
  · rw [e3, me_T]; exact ⟨fun ⟨t, ht, e⟩ => cl_inj.1 e ▸ ht, fun h => ⟨l, h, rfl⟩⟩
#print axioms mv_iff
#print axioms mv_mono
#print axioms mv_of_can
end QiOutside
