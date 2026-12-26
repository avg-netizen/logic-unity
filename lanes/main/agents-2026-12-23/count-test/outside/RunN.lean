import StpN

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The program is a run** (`run_n`), so **the core of R₂⁺ has order type |Π¹₂-CA₀|** (`core_two_pto`). -/
namespace QiOutside

open Pat
open LogicUnity.CoreTwo hiding sgl
open LogicUnity.CrossRepo.RoadCoreGen
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open Item1SchemaChallenge

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {D : Data} {i : Instr}
theorem qd_mt {t₀ : ℕ} (hc : D.Can i) (mt : Mt D t₀ i) {Q : ℕ} (h : Tsk (M := fullModel) (sG D) (cq i.d) (cl i.G) (cl (i.G.map (D.place i))) (cl i.F) (QiOutside.gt t₀ 3) (fun g => (instOpsNum_patternM (M := fullModel)).mem g (QiOutside.gt t₀ 4)) Q) : QD D i Q := by
  obtain ⟨c0, c1, t1, t2, tx, tm⟩ := h
  rw [ops_full] at c0 c1 t1 t2 tx tm
  refine ⟨c0, c1, fun x t => (t1 x t).trans ⟨?_, ?_⟩, fun x y => (t2 x y).trans ⟨?_, ?_⟩, fun x y => (tx x y).trans ⟨?_, ?_⟩, fun x => (tm x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨g, s, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩
    obtain ⟨g, hg, rfl⟩ := me_cl.1 h1
    obtain ⟨_, s, e, rfl, h4⟩ := h4
    obtain rfl := cq_inj.1 e
    refine ⟨g, hg, s, ?_, h4, rn_cq hc g, mp_cl hc s⟩
    rcases h2 with h2 | ⟨g', h2, e⟩
    · refine .inl ((mt.c3 s (fun x hx => ?_) h4.2.1).1 h2)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      have k := h3 j (below_full.2 (by show j < ln (cl s); rwa [ln_cl]))
      change me (QiOutside.gt (cl s) j) _ ∨ me (QiOutside.gt (cl s) j) _ at k
      rw [gt_cl _ _ hj, me_cl, me_cl] at k
      exact k.imp (fun ⟨q, hq, e⟩ => cq_inj.1 e ▸ hq) fun ⟨q, hq, e⟩ => cq_inj.1 e ▸ hq
    · obtain ⟨h, hh, rfl⟩ := me_cl.1 h2; exact .inr ⟨h, hh, cl_inj.1 e⟩
  · rintro ⟨g, hg, s, h1, h2, rfl, rfl⟩
    refine ⟨cq g, cl s, ⟨me_cl.2 ⟨g, hg, rfl⟩, ?_, fun j hj => ?_, sG_R1.2 h2⟩, (rn_cq hc g).symm, (mp_cl hc s).symm⟩
    · exact h1.imp (fun h => (mt.c3 s (hc.1.2.2.1 s h).1 (hc.1.2.2.1 s h).2).2 h) fun ⟨h, hh, e⟩ => ⟨cq h, me_cl.2 ⟨h, hh, rfl⟩, by rw [e]; rfl⟩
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
    obtain ⟨g, hg, rfl⟩ := me_cl.1 h1
    have h2' := h2
    exact ⟨g, hg, (mt.c4 g hg).1 h2', rn_cq hc g⟩
  · rintro ⟨g, hg, h, rfl⟩
    exact ⟨cq g, ⟨me_cl.2 ⟨g, hg, rfl⟩, (mt.c4 g hg).2 h⟩, (rn_cq hc g).symm⟩

end

/-- **Allowed data come from an instruction.** -/
theorem can_of_mv {k n t : ℕ} (h : MvD k n t) : ∃ i, (pg k n).Can i ∧ Mt (pg k n) t i := by
  obtain ⟨d, G, F, e0, e1, e2, hd, hs, hG, hF, hr⟩ := h
  have fin : {l : List ℚ | me (cl l) (QiOutside.gt t 3) ∧ (∀ x ∈ l, x ∈ F ∨ x ∈ G) ∧ l.Pairwise (· ≥ ·)}.Finite :=
    ((List.finite_toSet (L (QiOutside.gt t 3))).preimage (f := cl) fun _ _ _ _ e => cl_inj.1 e).subset fun l h => h.1
  obtain ⟨T, hT⟩ : ∃ T : List (List ℚ), ∀ l, l ∈ T ↔ me (cl l) (QiOutside.gt t 3) ∧ (∀ x ∈ l, x ∈ F ∨ x ∈ G) ∧ l.Pairwise (· ≥ ·) := ⟨fin.toFinset.toList, fun l => by simp⟩
  have fits : ∀ r b a, (pg k n).Fits ⟨r, d, G, F, T, b, a⟩ := fun r b a => ⟨hG, fun x hx => (hF x hx).1, fun t ht => ((hT t).1 ht).2, hs⟩
  have c3 : ∀ l : List ℚ, (∀ x ∈ l, x ∈ F ∨ x ∈ G) → l.Pairwise (· ≥ ·) → (me (cl l) (QiOutside.gt t 3) ↔ l ∈ T) := fun l h1 h2 => ((hT l).trans (and_iff_left ⟨h1, h2⟩)).symm
  rcases hr with ⟨b, b1, b2, b3, b4⟩ | ⟨b, b1, b2, b3, b4⟩ | ⟨j, hj, a, ha, a2, a3, a4, a5⟩
  · refine ⟨⟨0, d, G, F, T, b, 0⟩, ⟨fits _ _ _, b1, b2, fun l hl => ?_, fun x hx => (hF x hx).2⟩, e0, e1, e2, c3, fun g hg => ⟨fun h => absurd h (b4 _), fun h => absurd (show (0 : ℕ) = 1 from h.1) (by decide)⟩⟩
    obtain ⟨h1, h2, h3⟩ := (hT l).1 hl
    exact (sG_LL (fun x hx => (h2 x hx).elim (fun h => (hF x h).1) (hG x)) b1.1).1 (b3 _ h1)
  · exact ⟨⟨1, d, G, F, T, [], b⟩, ⟨fits _ _ _, b1, b2, fun x hx => (hF x hx).2, fun x hx g hg h => b3 x g hg h.1 h.2⟩, e0, e1, e2, c3, fun g hg => (b4 g hg).trans (and_iff_right rfl).symm⟩
  · obtain ⟨m, hm, e⟩ := old_pts k j
    exact ⟨⟨2, d, G, F, T, m, a⟩, ⟨fits _ _ _, prog_old k _ hj m hm, (e a).2 ha, a2, fun g hg => ⟨(a3 g hg).1, fun z hz => (a3 g hg).2 z ((e z).1 hz)⟩, fun x hx => ⟨(e x).2 (a4 x hx).1, (a4 x hx).2⟩⟩,
      e0, e1, e2, c3, fun g hg => ⟨fun h => absurd h (a5 _), fun h => absurd (show (2 : ℕ) = 1 from h.1) (by decide)⟩⟩

theorem st_pg (k : ℕ) : (fun j => stS (M := fullModel) (emS fullModel) (Wc k j)) = fun j => sG (pg k j) := funext fun j => sD_eq (gd_prog k j)

/-- **The step, for the data.** -/
theorem stp_of {k n t : ℕ} (c : (pg k n).Can (LogicUnity.CoreTwo.tl n)) (mt : Mt (pg k n) t (LogicUnity.CoreTwo.tl n)) (mv : MvD k n t) : Stp (M := fullModel) (emS fullModel) (Wc k) t n := by
  have gd := gd_prog k n
  generalize hi : LogicUnity.CoreTwo.tl n = i at c mt
  have e : pg k (n + 1) = (pg k n).put i := by show prog k _ (n + 1) = _; rw [prog, hi, if_pos c]
  have K : stS (M := fullModel) (emS fullModel) (Wc k n) = sG (pg k n) := sD_eq gd
  have K' : stS (M := fullModel) (emS fullModel) (Wc k (n + 1)) = sG ((pg k n).put i) := by rw [← e]; exact sD_eq (gd_prog k (n + 1))
  have dn : DnS (M := fullModel) (sG (pg k n)) := K ▸ (em_dn (M := fullModel)).st _
  let τ : ℕ := Encodable.encode [QiOutside.gt t 0, QiOutside.gt t 1, QiOutside.gt t 2, QiOutside.gt t 3, QiOutside.gt t 4, cl (i.G.map ((pg k n).place i))]
  have t0 : QiOutside.gt τ 0 = QiOutside.gt t 0 := tk_get _ _
  have t1 : QiOutside.gt τ 1 = QiOutside.gt t 1 := tk_get _ _
  have t2 : QiOutside.gt τ 2 = QiOutside.gt t 2 := tk_get _ _
  have t3 : QiOutside.gt τ 3 = QiOutside.gt t 3 := tk_get _ _
  have t4 : QiOutside.gt τ 4 = QiOutside.gt t 4 := tk_get _ _
  have t5 : QiOutside.gt τ 5 = cl (i.G.map ((pg k n).place i)) := tk_get _ _
  obtain ⟨Q, hQ⟩ := task_ex (M := fullModel) (w := cl (i.G.map ((pg k n).place i))) (m := fun g => (instOpsNum_patternM (M := fullModel)).mem g (QiOutside.gt t 4)) dn
    (Dn.rel₂ dn_mem (.last _) (.const _ _)) (gG c) (cq i.d) (cl i.F) (QiOutside.gt t 3)
  have hq := qd_mt c mt hQ
  have gd' := gd_put gd c
  refine .inl ⟨by rw [st_pg]; exact (mv_iff k n t).2 mv, τ, Q, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Cmp; rw [ops_full]; exact ⟨t0, t1, t2, t3, t4⟩
  · rw [K]; unfold Fr Inj; rw [ops_full]
    refine ⟨?_, fun x hx => ?_, fun a b ab hb => ?_⟩
    · show ln (QiOutside.gt τ 5) = ln (QiOutside.gt τ 1); rw [t5, t1, mt.c1, ln_cl, ln_cl, List.length_map]
    · have hx : me x (QiOutside.gt τ 5) := hx
      rw [t5] at hx
      obtain ⟨p, hp, rfl⟩ := me_cl.1 hx
      refine ⟨fun ⟨q, hq, e⟩ => ?_, fun e => cq_ne p (e.trans (tk0 _))⟩
      exact (List.nodup_append'.1 gd'.nd).2.2 hq (cq_inj.1 e ▸ hp)
    · have ab : a < b := ab
      have hb : b < ln (QiOutside.gt τ 5) := hb
      show ¬ QiOutside.gt (QiOutside.gt τ 5) a = QiOutside.gt (QiOutside.gt τ 5) b
      rw [t5, ln_cl] at hb
      rw [t5, gt_cl _ _ hb, gt_cl _ _ (ab.trans hb)]
      exact fun e => ab.ne ((List.Nodup.getElem_inj_iff (List.nodup_append'.1 gd'.nd).2.1).1 (cq_inj.1 e))
  · rw [K]
    show Tsk (M := fullModel) (sG (pg k n)) ((instOpsNum_patternM (M := fullModel)).cp 0 τ) ((instOpsNum_patternM (M := fullModel)).cp 1 τ) ((instOpsNum_patternM (M := fullModel)).cp 5 τ) ((instOpsNum_patternM (M := fullModel)).cp 2 τ)
      ((instOpsNum_patternM (M := fullModel)).cp 3 τ) (fun g => (instOpsNum_patternM (M := fullModel)).mem g ((instOpsNum_patternM (M := fullModel)).cp 4 τ)) Q
    have cp : ∀ j, (instOpsNum_patternM (M := fullModel)).cp j τ = QiOutside.gt τ j := fun j => by rw [ops_full]; rfl
    rw [cp, cp, cp, cp, cp, cp, t0, t1, t2, t3, t4, t5, mt.c0, mt.c1, mt.c2]
    exact hQ
  · exact sta_tsk (gd_prog k (n + 1))
  · rw [K]; refine Eq.trans K' ?_; rw [ops_full]; exact put_eq gd c hq

/-! ### The enumeration -/
/-- The instruction that is never carried out. -/
def jk : Instr := ⟨3, 0, [], [], [], [], 0⟩
/-- The data proposed at stage n. -/
def pt (n : ℕ) : ℕ := n.unpair.2.unpair.1
abbrev SN (k t n : ℕ) : Prop := Stp (M := fullModel) (emS fullModel) (Wc k) t n

theorem stp_no {k n t : ℕ} (c : ¬ (pg k n).Can (LogicUnity.CoreTwo.tl n)) (mv : ¬ MvD k n t) : SN k t n := by
  refine .inr ⟨by rw [st_pg]; exact fun h => mv ((mv_iff k n t).1 h), ?_⟩
  show Wc k (n + 1) = Wc k n
  unfold Wc; rw [prog, if_neg c]

theorem stp_ex' (k n : ℕ) : ∃ t, SN k t n := by
  by_cases c : (pg k n).Can (LogicUnity.CoreTwo.tl n)
  · obtain ⟨h1, h2⟩ := mv_of_can c; exact ⟨_, stp_of c h2 h1⟩
  · refine ⟨tsk (pg k n), stp_no c ?_⟩
    rintro ⟨d, G, F, e, -⟩; exact cq_ne d (e.symm.trans (tk0 _))

/-- What was possible at stage m is possible at each later stage n, with the same data. -/
theorem can_later {k m n t : ℕ} {i : Instr} (h : m ≤ n) (c : (pg k m).Can i) (mt : Mt (pg k m) t i) : (pg k n).Can i ∧ Mt (pg k n) t i := by
  obtain ⟨m1, m2⟩ := pg_mono k h
  have gd := gd_prog k m
  refine ⟨(can_mono (D' := pg k n) gd.ok (fun x hx => pts_mono h hx) m1 m2 (prog_old k _ h) c).1, mt.c0, mt.c1, mt.c2, mt.c3, fun g hg => (mt.c4 g hg).trans (and_congr_right fun e => ?_)⟩
  have ha : i.a ∈ (pg k m).pts := by
    have r := c.2
    unfold Data.Rule at r
    split at r
    · omega
    · exact (gd.ok.laws.s2 r.1).2.1
    · omega
    · exact r.elim
  exact (m1 g (c.1.1 g hg) [i.a] ⟨fun y hy => List.mem_singleton.1 hy ▸ ha, List.pairwise_singleton _ _⟩).symm

/-- **Each data return, at a stage where they fit the step.** -/
theorem fair_n (k t m : ℕ) : ∃ n, m < n ∧ pt n = t ∧ SN k t n := by
  have T : ∀ (i : Instr) r, LogicUnity.CoreTwo.tl (Nat.pair (Encodable.encode i) r) = i := fun i r => by simp [LogicUnity.CoreTwo.tl]
  have p2 : ∀ a r, pt (Nat.pair a (Nat.pair t r)) = t := fun a r => by simp [pt]
  have big : ∀ a r, r ≤ Nat.pair a (Nat.pair t r) := fun a r => (Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)
  by_cases h : ∃ n₀, m < n₀ ∧ MvD k n₀ t
  · obtain ⟨n₀, h1, h2⟩ := h
    obtain ⟨i, c, mt⟩ := can_of_mv h2
    have le := big (Encodable.encode i) n₀
    obtain ⟨c', mt'⟩ := can_later le c mt
    exact ⟨_, h1.trans_le le, p2 _ _, stp_of (by rw [T]; exact c') (by rw [T]; exact mt') (mv_mono le h2)⟩
  · push Not at h
    have le := big (Encodable.encode jk) (m + 1)
    exact ⟨_, le, p2 _ _, stp_no (by rw [T]; exact fun c => c.2) (h _ le)⟩

open Classical in
/-- The enumeration. -/
noncomputable def eN (k n : ℕ) : ℕ := if SN k (pt n) n then pt n else Nat.find (stp_ex' k n)
theorem eN_ok (k n : ℕ) : SN k (eN k n) n := by
  classical
  unfold eN; split_ifs with h
  · exact h
  · exact Nat.find_spec (stp_ex' k n)

theorem ptP : Primrec pt := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

/-- A uniformly definable relation is arithmetical in ℕ. -/
theorem ari_un {R : ∀ P : Pt, Num P.M → Num P.M → Prop} (h : Un₂ R) {S : ℕ → ℕ → Prop} (e : ∀ (Z : Real fullModel) (a b : ℕ), R ⟨fullModel, tru_full, th0_full, Z⟩ a b ↔ S a b) : Ari₂ S := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨Z, hZ⟩ := empty_ex fullModel
  refine .mk ⟨p.sub ![.var 1, .var 0], fun v => (p.holds_sub _ _ _).trans ?_⟩
  refine Iff.trans ?_ ((hp ⟨⟨⟨fullModel, tru_full, th0_full, Z⟩, v 0⟩, v 1⟩).trans (e Z _ _))
  dsimp only
  rw [show (fun x => member (M := fullModel) x Z) = noSet fullModel from hZ]
  refine Iff.of_eq ?_
  congr 1; funext i; fin_cases i <;> rfl

theorem eN_arf (k : ℕ) : Arf₁ (eN k) := by
  have ha := wc_arf k
  have hp : Arf₁ pt := arf₁ ptP.to_comp
  have uW : Ut₂ fun P (_ : Num P.M) n => sf₁ P.M (Wc k) n := Ut.fn₁ (ut_sf₁ (Wc k)) (Ut.last _)
  have s0 := u3_stu u3_em uW
  have up := ut_sf₁ pt
  have s1 : Un₂ fun P n t => StU (emS P.M) (fun n => sf₁ P.M (Wc k) n) t n := .rel₃ s0 (.zero _) (Ut.last _).wk (Ut.last _)
  have b := un_below
  have u : Un₂ fun P n y => (StU (emS P.M) (fun n => sf₁ P.M (Wc k) n) (sf₁ P.M pt n) n ∧ y = sf₁ P.M pt n) ∨
      (¬ StU (emS P.M) (fun n => sf₁ P.M (Wc k) n) (sf₁ P.M pt n) n ∧ StU (emS P.M) (fun n => sf₁ P.M (Wc k) n) y n ∧ ∀ z, below z y → ¬ StU (emS P.M) (fun n => sf₁ P.M (Wc k) n) z n) := by un
  refine .mk (ari_un u fun Z n y => ?_)
  have e1 : (fun n => sf₁ fullModel (Wc k) n) = Wc k := funext fun n => sf₁_full (Wc k) n
  have st : ∀ t : ℕ, StU (M := fullModel) (emS fullModel) (Wc k) t n ↔ SN k t n := fun t =>
    stu_iff.trans (and_iff_right (by rw [show stS (M := fullModel) (emS fullModel) (Wc k n) = sG (pg k n) from sD_eq (gd_prog k n)]; exact sG_lin _))
  dsimp only
  rw [e1, sf₁_full pt n, st, st]
  classical
  unfold eN
  split_ifs with h
  · exact ⟨fun k => k.elim And.right fun k => absurd h k.1, fun e => .inl ⟨h, e⟩⟩
  · constructor
    · rintro (k | ⟨-, k1, k2⟩)
      · exact absurd k.1 h
      · exact ((Nat.find_eq_iff (stp_ex' k n)).2 ⟨k1, fun m hm g => k2 m (below_full.2 hm) ((st m).2 g)⟩).symm
    · rintro rfl
      exact .inr ⟨h, Nat.find_spec (stp_ex' k n), fun z hz g => Nat.find_min (stp_ex' k n) (below_full.1 hz) ((st z).1 g)⟩

theorem run_n (k : ℕ) : RunN k := by
  have ha := wc_arf k
  have he := eN_arf k
  have dW : Dt₁ (M := fullModel) (Wc k) := by have := dt_sf₁ (M := fullModel) (Wc k); rwa [show sf₁ fullModel (Wc k) = Wc k from funext fun n => sf₁_full _ n] at this
  have dE : Dt₁ (M := fullModel) (eN k) := by have := dt_sf₁ (M := fullModel) (eN k); rwa [show sf₁ fullModel (eN k) = eN k from funext fun n => sf₁_full _ n] at this
  have en : EnE (M := fullModel) (emS fullModel) (Wc k) (eN k) := by
    refine ⟨dE, fun t m => ?_, eN_ok k⟩
    obtain ⟨n, h1, h2, h3⟩ := fair_n k t m
    refine ⟨n, below_full.2 h1, ?_⟩
    rw [show eN k n = t by unfold eN; rw [h2, if_pos h3]]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨eN k, he, ⟨em_dn, em_gd, dW, rfl, fun n => ⟨sta_tsk (gd_prog k n), fun j hj => ?_⟩, eN k, en⟩, en⟩
  have hj : j ≤ n := hj.elim (fun e => e.le) fun e => Nat.le_of_lt (below_full.1 e)
  have gd := gd_prog k n
  rw [show stS (M := fullModel) (emS fullModel) (Wc k n) = sG (pg k n) from sD_eq gd, show stS (M := fullModel) (emS fullModel) (Wc k j) = sG (pg k j) from sD_eq (gd_prog k j)]
  unfold HisM; rw [ops_full]
  obtain ⟨m, hm, e⟩ := old_pts k j
  obtain ⟨-, H⟩ := gd.ok.his {x | x ∈ m} ⟨m, prog_old k _ hj m hm, rfl⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact ⟨q, pts_mono hj hq, rfl⟩
  · rintro _ _ _ ⟨c, hc, rfl⟩ ⟨q, hq, rfl⟩ l g ⟨x, hx, rfl⟩
    have cE := pts_mono hj hc
    have h := H c ((e c).2 hc) q hq ((sG_lt hq cE).1 l) (fun z hz l' => (sG_lt (pts_mono hj ((e z).1 hz)) hq).1 (g _ ⟨z, (e z).1 hz, rfl⟩ ((sG_lt (pts_mono hj ((e z).1 hz)) cE).2 l'))) x ((e x).2 hx)
    exact ⟨fun k => (sG_R1 (l := [c])).2 (h.1 ((sG_R1 (l := [q])).1 k)), fun k => sG_R2.2 (h.2 (sG_R2.1 k))⟩

/-- **The order type of the core of R₂⁺ is the ordinal of Π¹₂-CA₀.** -/
theorem core_two_pto : LogicUnity.Strength.HasType (fun x y : LogicUnity.OrderThree.Core 2 true => x < y) (BMSBounds.pto 2) := core_two_of_run run_n
/-- The same for the row limits: the core of R₂⁺ and the matrices of three rows have one order type. -/
theorem core_two_three_rows : LogicUnity.Strength.HasType (fun x y : LogicUnity.OrderThree.Core 2 true => x < y) (BMSBounds.pto 2) ∧
    LogicUnity.Strength.HasType (LogicUnity.Strength.MatLt 3) (BMSBounds.pto 2) := ⟨core_two_pto, pto_matrices 2⟩
#print axioms fair_n
#print axioms core_two_three_rows
#print axioms core_two_pto
end QiOutside
