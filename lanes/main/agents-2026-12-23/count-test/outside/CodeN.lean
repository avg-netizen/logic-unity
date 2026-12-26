import EmbM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**The program of `CoreTwo` as a sequence of tasks in ℕ.** `Wc k n` is the number of the task that describes stage n of `CoreTwo.prog k tl`: the names are the codes of the points, the relations are
the lists `g1`, `g2` of the stage. It is computable, and `Wc k 0` is the pattern C_k with k names. `RunN k`: this sequence is a run, with some arithmetical enumeration. `core_two_of_run`: if
`RunN k` holds for each k, then the core of R₂⁺ has order type `pto 2`. So the rest of the count is a statement on finite structures in ℕ, without models. -/
namespace QiOutside

open Pat
open LogicUnity.CoreTwo hiding sgl
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory pto)
open BMSBounds.RealSubmodel (Family model)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Item1IntrinsicArithmeticLeaves (Arithmetic)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The code of a point. It is not 0. -/
noncomputable def cq (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q + 1
theorem cq_inj {p q : ℚ} : cq p = cq q ↔ p = q := by unfold cq; rw [Nat.add_right_cancel_iff]; exact (@Encodable.encode_inj ℚ Primcodable.toEncodable p q)
theorem cqP : Primrec cq := Primrec.succ.comp Primrec.encode
/-- The code of a list of points. -/
noncomputable def cl (l : List ℚ) : ℕ := Encodable.encode (l.map cq)
theorem clP : Primrec cl := Primrec.encode.comp (Primrec.list_map .id (cqP.comp .snd))
/-- The points of a stage in increasing order. -/
def isrt (a : ℚ) (s : List ℚ) : List ℚ := s.filter (fun x => decide (x < a)) ++ a :: s.filter (fun x => decide (¬ x < a))
def srtd (D : Data) : List ℚ := D.pts.foldr isrt []
theorem isrt_mem {a x : ℚ} {s : List ℚ} : x ∈ isrt a s ↔ x = a ∨ x ∈ s := by
  unfold isrt
  simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  by_cases h : x < a <;> (simp only [h, not_true_eq_false, not_false_eq_true, and_true, and_false, false_or, or_false]; try tauto)
theorem isrt_srt {a : ℚ} {s : List ℚ} (h : s.Pairwise (· ≤ ·)) : (isrt a s).Pairwise (· ≤ ·) := by
  unfold isrt
  refine List.pairwise_append.2 ⟨h.filter _, List.pairwise_cons.2 ⟨fun x hx => ?_, h.filter _⟩, fun x hx y hy => ?_⟩
  · exact not_lt.1 (by simpa using (List.mem_filter.1 hx).2)
  · have h1 : x < a := by simpa using (List.mem_filter.1 hx).2
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h1.le
    · exact h1.le.trans (not_lt.1 (by simpa using (List.mem_filter.1 hy).2))
theorem srtd_mem {D : Data} {q : ℚ} : q ∈ srtd D ↔ q ∈ D.pts := by
  unfold srtd
  induction D.pts with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, isrt_mem, ih, List.mem_cons]
theorem srtd_srt (D : Data) : (srtd D).Pairwise (· ≤ ·) := by
  unfold srtd
  induction D.pts with
  | nil => exact List.Pairwise.nil
  | cons a l ih => exact isrt_srt ih

/-- The task of a stage. -/
noncomputable def tsk (D : Data) : ℕ := Encodable.encode [0, cl (srtd D), Encodable.encode (D.g1.map fun p => Nat.pair (cq p.1) (cl p.2)), Encodable.encode (D.g2.map fun p => Nat.pair (cq p.1) (cq p.2)),
  Encodable.encode ([] : List ℕ), Encodable.encode ([] : List ℕ)]
noncomputable def Wc (k n : ℕ) : ℕ := tsk (prog k tl n)

/-- The sum with the code a, as a list of codes of points. -/
noncomputable def fc (a : ℕ) : ℕ := cl (dl a.unpair.2)
theorem fcP : Primrec fc := clP.comp (dlP.comp (Primrec.snd.comp Primrec.unpair))

/-- **The remaining statement**: the program is a run. -/
def RunN (k : ℕ) : Prop := ∃ e : ℕ → ℕ, Arf₁ e ∧ Run (M := fullModel) (emS fullModel) (Wc k 0) (Wc k) ∧ EnE (M := fullModel) (emS fullModel) (Wc k) e

/-- **The count from a run in ℕ and an increasing map in ℕ**, all with arithmetical graphs. -/
theorem sf₂_full (F : ℕ → ℕ → ℕ) [r : Arf₂ F] (a b : ℕ) : sf₂ fullModel F a b = F a b := by
  refine ((sf₂_iff (M := fullModel) r a b (F a b)).1 ?_).symm
  exact (sr_full (R := fun v : Fin 3 → ℕ => v 2 = F (v 0) (v 1)) r.out.out ![a, b, F a b]).2 rfl
theorem sr₂_full (R : ℕ → ℕ → Prop) [r : Ari₂ R] (a b : ℕ) : sr₂ fullModel R a b ↔ R a b := sr_full (R := fun v : Fin 2 → ℕ => R (v 0) (v 1)) r.out ![a, b]

theorem count_map {R : ℕ → ℕ → ℕ → Prop} (hR : ∀ k, Ari₂ fun x y => R k x y ∧ x ≠ y) (h : ∀ k, ∃ (W e f : ℕ → ℕ) (v : ℕ), Arf₁ W ∧ Arf₁ e ∧ Arf₁ f ∧
    (Run (M := fullModel) (emS fullModel) v W ∧ EnE (M := fullModel) (emS fullModel) W e) ∧ CkM (M := fullModel) v ∧ Len fullModel v k ∧
    ∀ x y : ℕ, R k x y ∧ x ≠ y → SL (frS (M := fullModel) (emS fullModel) W) (f x) (f y)) : CountT R := fun k => by
  obtain ⟨W, e, f, v, hW, he, hf, r, c, l, o⟩ := h k
  obtain ⟨p, hp⟩ := (hR k).out
  obtain ⟨φ, h1, h2⟩ := Df.formula (Φ := fun M P w => p.holds (M := M) P w) ⟨_, fun _ _ _ => Iff.rfl⟩
  have rd : ∀ (M : Str) [Tru M] (x y : Num M), Rel M φ x y ↔ sr₂ M (fun x y => R k x y ∧ x ≠ y) x y := fun M T x y => (h2 M x y).trans (sr_iff (M := M) hp ![x, y])
  have uW : Ut₂ fun P (_ : Num P.M) n => sf₁ P.M W n := Ut.fn₁ (ut_sf₁ W) (Ut.last _)
  have uE : Ut₂ fun P (_ : Num P.M) n => sf₁ P.M e n := Ut.fn₁ (ut_sf₁ e) (Ut.last _)
  have e1 : (fun n => sf₁ fullModel W n) = W := funext fun n => sf₁_full W n
  have e2 : (fun n => sf₁ fullModel e n) = e := funext fun n => sf₁_full e n
  have e3 : cst fullModel v = v := sf₁_full (fun _ => v) _
  have r1 := u3_run u3_em uW uE (W := fun P _ => cst P.M v) (ut_cst v) fun P q => em_dn
  have hRk := hR k
  have ul : Un₂ fun P x y => sr₂ P.M (fun x y => R k x y ∧ x ≠ y) x y := un_sr₂ (r := hRk) _
  have us : Un₂ fun P x y => SL (frS (emS P.M) fun n => sf₁ P.M W n) (sf₁ P.M f x) (sf₁ P.M f y) :=
    .rel₃ (un_SL (u3_em.fr uW)) (.zero _) (.fn₁ (ut_sf₁ f) (Ut.last _).wk) (.fn₁ (ut_sf₁ f) (Ut.last _))
  have ua : Un₀ fun P => ∀ x y, sr₂ P.M (fun x y => R k x y ∧ x ≠ y) x y → SL (frS (emS P.M) fun n => sf₁ P.M W n) (sf₁ P.M f x) (sf₁ P.M f y) := by un
  have t := un_tru (R := fun P => ((Run (emS P.M) (cst P.M v) (fun n => sf₁ P.M W n) ∧ EnE (emS P.M) (fun n => sf₁ P.M W n) fun n => sf₁ P.M e n) ∧ CkM (cst P.M v) ∧ Len P.M (cst P.M v) k) ∧
      ∀ x y, sr₂ P.M (fun x y => R k x y ∧ x ≠ y) x y → SL (frS (emS P.M) fun n => sf₁ P.M W n) (sf₁ P.M f x) (sf₁ P.M f y))
    (.and (.and (.rel₁ r1 (.zero _)) (.and (.rel₁ un_ckm (ut_cst v)) (.eq (.fn₁ ut_ln (.fn₁ (ut_cp 1) (ut_cst v))) (ut_nm k)))) ua) (fun _ _ => Iff.rfl) fun Z => by
      dsimp only; rw [e1, e2, e3]
      refine ⟨⟨r, c, l⟩, fun x y g => ?_⟩
      rw [sf₁_full, sf₁_full]
      exact o x y ((sr_full (R := fun w : Fin 2 → ℕ => R k (w 0) (w 1) ∧ w 0 ≠ w 1) ⟨p, hp⟩ ![x, y]).1 g)
  refine ⟨φ, h1, fun x y => (h2 fullModel x y).trans (hp _), fun M hm T P => ?_⟩
  obtain ⟨C, TC, HC, hP, -, wf⟩ := ck_wf hm k P
  refine ⟨C, hP, fun Q ⟨x, hx⟩ => ?_⟩
  obtain ⟨⟨⟨r, -⟩, c, l⟩, o⟩ := t ⟨model C, TC, HC, Q⟩
  have w := wf _ c l _ r
  have dQ := mem_dn (M := model C) Q
  have df : Dt₁ (M := model C) (sf₁ (model C) f) := dt_sf₁ _
  by_cases ex : ∃ l, PT (frS (emS (model C)) fun n => sf₁ (model C) W n) l ∧ ∃ x, member x Q ∧ l = sf₁ (model C) f x
  · obtain ⟨_, -, ⟨y, y2, rfl⟩, y3⟩ := list_wf r.dnF w r.invF.lin (Q := fun l => ∃ x, member x Q ∧ l = sf₁ (model C) f x) (by dn) ex
    exact ⟨y, y2, fun z hz hq => y3 _ (o z y ((rd (model C) z y).1 hz)) ⟨z, hq, rfl⟩⟩
  · exact ⟨x, hx, fun z hz hq => ex ⟨_, (o z x ((rd (model C) z x).1 hz)).2.1, x, hx, rfl⟩⟩

/-! ### The operations of ℕ as a structure -/
theorem ops_full : instOpsNum_patternM (M := fullModel) = instOpsNat := by
  have h1 : (instOpsNum_patternM (M := fullModel)).ln = ln := funext fun x => sf₁_full ln x
  have h2 : (instOpsNum_patternM (M := fullModel)).sg = sgl := funext fun x => sf₁_full sgl x
  have h3 : (instOpsNum_patternM (M := fullModel)).gt = QiOutside.gt := funext fun x => funext fun y => sf₂_full QiOutside.gt x y
  have h4 : (instOpsNum_patternM (M := fullModel)).pr = Nat.pair := funext fun x => funext fun y => sf₂_full Nat.pair x y
  have h5 : (instOpsNum_patternM (M := fullModel)).mem = me := funext fun x => funext fun y => propext (sr₂_full me x y)
  have h6 : (instOpsNum_patternM (M := fullModel)).cp = fun i c => QiOutside.gt c i := funext fun i => funext fun x => sf₁_full (fun c => QiOutside.gt c i) x
  show (⟨(instOpsNum_patternM (M := fullModel)).lt, (instOpsNum_patternM (M := fullModel)).ln, (instOpsNum_patternM (M := fullModel)).gt, (instOpsNum_patternM (M := fullModel)).sg,
    (instOpsNum_patternM (M := fullModel)).pr, (instOpsNum_patternM (M := fullModel)).mem, (instOpsNum_patternM (M := fullModel)).cp⟩ : Ops ℕ) = _
  have h7 : (instOpsNum_patternM (M := fullModel)).lt = fun a b : ℕ => a < b := funext fun x => funext fun y => propext (by
    exact below_full)
  rw [h1, h2, h3, h4, h5, h6, h7]
  rfl

/-! ### The entries of the task -/
section task
variable (D : Data)
theorem tk_get (i : ℕ) (l : List ℕ) : QiOutside.gt (Encodable.encode l) i = l.getD i 0 := by unfold QiOutside.gt; rw [L_encode]
theorem tk0 : QiOutside.gt (tsk D) 0 = 0 := tk_get _ _
theorem tk1 : QiOutside.gt (tsk D) 1 = cl (srtd D) := tk_get _ _
theorem tk2 : QiOutside.gt (tsk D) 2 = Encodable.encode (D.g1.map fun p => Nat.pair (cq p.1) (cl p.2)) := tk_get _ _
theorem tk3 : QiOutside.gt (tsk D) 3 = Encodable.encode (D.g2.map fun p => Nat.pair (cq p.1) (cq p.2)) := tk_get _ _
theorem tk4 : QiOutside.gt (tsk D) 4 = Encodable.encode ([] : List ℕ) := tk_get _ _
theorem tk5 : QiOutside.gt (tsk D) 5 = Encodable.encode ([] : List ℕ) := tk_get _ _
theorem L_cl (l : List ℚ) : L (cl l) = l.map cq := L_encode _
theorem cl_inj {l l' : List ℚ} : cl l = cl l' ↔ l = l' := ⟨fun h => (List.map_injective_iff.2 fun _ _ => cq_inj.1) (Encodable.encode_injective h), fun h => h ▸ rfl⟩
theorem ln_cl (l : List ℚ) : ln (cl l) = l.length := by unfold ln; rw [L_cl, List.length_map]
theorem gt_cl (l : List ℚ) (i : ℕ) (h : i < l.length) : QiOutside.gt (cl l) i = cq l[i] := by
  unfold QiOutside.gt; rw [L_cl, List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]

theorem tk_nw (x : ℕ) : nw (tsk D) x ↔ ∃ q ∈ D.pts, x = cq q := by
  show x ∈ L (QiOutside.gt (tsk D) 1) ↔ _
  rw [tk1, L_cl, List.mem_map]
  exact ⟨fun ⟨q, h, e⟩ => ⟨q, srtd_mem.1 h, e.symm⟩, fun ⟨q, h, e⟩ => ⟨q, srtd_mem.2 h, e.symm⟩⟩
theorem tk_p2 (x y : ℕ) : p2 (tsk D) x y ↔ ∃ p ∈ D.g2, x = cq p.1 ∧ y = cq p.2 := by
  show Nat.pair x y ∈ L (QiOutside.gt (tsk D) 3) ↔ _
  rw [tk3, L_encode, List.mem_map]
  exact exists_congr fun p => and_congr_right fun _ => by rw [Nat.pair_eq_pair]; exact and_congr eq_comm eq_comm
theorem tk_p1 (x t : ℕ) : p1 (tsk D) x t ↔ ∃ p ∈ D.g1, x = cq p.1 ∧ t = cl p.2 := by
  show Nat.pair x t ∈ L (QiOutside.gt (tsk D) 2) ↔ _
  rw [tk2, L_encode, List.mem_map]
  exact exists_congr fun p => and_congr_right fun _ => by rw [Nat.pair_eq_pair]; exact and_congr eq_comm eq_comm
theorem tk_px (x y : ℕ) : ¬ px (tsk D) x y := by
  show ¬ Nat.pair x y ∈ L (QiOutside.gt (tsk D) 4)
  rw [tk4, L_encode]; exact List.not_mem_nil
theorem tk_mu (x : ℕ) : ¬ mu (tsk D) x := by
  show ¬ x ∈ L (QiOutside.gt (tsk D) 5)
  rw [tk5, L_encode]; exact List.not_mem_nil
theorem tk_ql_of {p q : ℚ} (hp : p ∈ D.pts) (hq : q ∈ D.pts) (h : p < q) : ql (tsk D) (cq p) (cq q) := by
  obtain ⟨i, hi, e1⟩ := List.mem_iff_getElem.1 (srtd_mem.2 hp)
  obtain ⟨j, hj, e2⟩ := List.mem_iff_getElem.1 (srtd_mem.2 hq)
  have s := List.pairwise_iff_getElem.1 (srtd_srt D)
  have ij : i < j := by
    rcases lt_trichotomy i j with k | k | k
    · exact k
    · subst k; exact absurd (e1.symm.trans e2) h.ne
    · have := s j i hj hi k
      exact absurd (show q ≤ p from by rw [← e1, ← e2]; exact this) (not_le.2 h)
  refine ⟨i, j, ij, ?_, ?_, ?_⟩
  · show j < ln (QiOutside.gt (tsk D) 1); rw [tk1, ln_cl]; exact hj
  · show QiOutside.gt (QiOutside.gt (tsk D) 1) i = _; rw [tk1, gt_cl _ _ hi, e1]
  · show QiOutside.gt (QiOutside.gt (tsk D) 1) j = _; rw [tk1, gt_cl _ _ hj, e2]
end task

/-! ### The stage given by the task -/
section stage
variable (D : Data)
theorem cp0 : (instOpsNum_patternM (M := fullModel)).cp 0 (tsk D) = (0 : ℕ) := by rw [ops_full]; exact tk0 D
theorem cq_ne (q : ℚ) : ¬ cq q = 0 := Nat.succ_ne_zero _
theorem st_E (x : ℕ) : (stS (M := fullModel) (emS fullModel) (tsk D)).E x ↔ ∃ q ∈ D.pts, x = cq q := by
  show ((False ∨ x = (instOpsNum_patternM (M := fullModel)).cp 0 (tsk D)) ∨ nw (o := instOpsNum_patternM (M := fullModel)) (tsk D) x) ∧ ¬ x = (instOpsNum_patternM (M := fullModel)).cp 0 (tsk D) ↔ _
  rw [cp0, ops_full, tk_nw]
  constructor
  · rintro ⟨(h | h) | h, g⟩
    · exact h.elim
    · exact absurd h g
    · exact h
  · rintro ⟨q, hq, rfl⟩; exact ⟨.inr ⟨q, hq, rfl⟩, cq_ne q⟩
theorem st_lt {p q : ℚ} (hp : p ∈ D.pts) (hq : q ∈ D.pts) (h : p < q) : (stS (M := fullModel) (emS fullModel) (tsk D)).lt (cq p) (cq q) := by
  refine ⟨.inr (.inr (.inr ?_)), ?_, ?_⟩
  · rw [ops_full]; exact tk_ql_of D hp hq h
  · rw [cp0]; exact cq_ne p
  · rw [cp0]; exact cq_ne q
end stage

theorem pts_mono {k : ℕ} {q : ℚ} {n m : ℕ} (h : n ≤ m) (g : q ∈ (prog k tl n).pts) : q ∈ (prog k tl m).pts := by
  induction h with
  | refl => exact g
  | step _ ih =>
    rw [prog]
    split_ifs
    · unfold Data.put; exact List.mem_append_left _ ih
    · exact ih

/-- **The sums of the program in their order, as sums over the union of the tasks.** -/
theorem mapSL (k : ℕ) (x y : ℕ) (h : Rk k x y ∧ x ≠ y) : SL (frS (M := fullModel) (emS fullModel) (Wc k)) (fc x) (fc y) := by
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, le⟩, ne⟩ := h
  have lt : dl x.unpair.2 < dl y.unpair.2 := by
    refine lt_of_le_of_ne le fun e => ne ?_
    have e2 : x.unpair.2 = y.unpair.2 := by rw [← a1, ← b1, e]
    have e1 : x.unpair.1 = y.unpair.1 := by
      rcases lt_trichotomy x.unpair.1 y.unpair.1 with g | g | g
      · exact absurd (e ▸ a3) (b4 _ (List.mem_range.2 g))
      · exact g
      · exact absurd (e ▸ b3) (a4 _ (List.mem_range.2 g))
    rw [← Nat.pair_unpair x, ← Nat.pair_unpair y, e1, e2]
  let n := max x.unpair.1 y.unpair.1
  have a3 : ∀ q ∈ dl x.unpair.2, q ∈ (prog k tl n).pts := fun q hq => pts_mono (le_max_left _ _) (a3 q hq)
  have b3 : ∀ q ∈ dl y.unpair.2, q ∈ (prog k tl n).pts := fun q hq => pts_mono (le_max_right _ _) (b3 q hq)
  have hE : ∀ q ∈ (prog k tl n).pts, (frS (M := fullModel) (emS fullModel) (Wc k)).E (cq q) := fun q hq => ⟨n, (st_E _ _).2 ⟨q, hq, rfl⟩⟩
  have hL : ∀ p ∈ (prog k tl n).pts, ∀ q ∈ (prog k tl n).pts, p < q → (frS (M := fullModel) (emS fullModel) (Wc k)).lt (cq p) (cq q) := fun p hp q hq h => ⟨n, st_lt _ hp hq h⟩
  have pt : ∀ l : List ℚ, l.Pairwise (· ≥ ·) → (∀ q ∈ l, q ∈ (prog k tl n).pts) → PT (o := instOpsNat) (frS (M := fullModel) (emS fullModel) (Wc k)) (cl l) := fun l s m => by
    refine ⟨fun i hi => ?_, fun i j hj hij => ?_⟩
    · have hi : i < l.length := ln_cl l ▸ hi
      show (frS (M := fullModel) (emS fullModel) (Wc k)).E (QiOutside.gt (cl l) i)
      rw [gt_cl l i hi]; exact hE _ (m _ (List.getElem_mem hi))
    · have hj : j < l.length := ln_cl l ▸ hj
      have hij : i < j := hij
      show QiOutside.gt (cl l) j = QiOutside.gt (cl l) i ∨ (frS (M := fullModel) (emS fullModel) (Wc k)).lt (QiOutside.gt (cl l) j) (QiOutside.gt (cl l) i)
      rw [gt_cl l j hj, gt_cl l i (hij.trans hj)]
      rcases (List.pairwise_iff_getElem.1 s i j (hij.trans hj) hj hij).lt_or_eq with g | g
      · exact .inr (hL _ (m _ (List.getElem_mem _)) _ (m _ (List.getElem_mem _)) g)
      · exact .inl (by rw [g])
  unfold SL
  rw [ops_full]
  refine ⟨pt _ a2 a3, pt _ b2 b3, ?_⟩
  obtain ⟨i, h1, h2, h3⟩ := (Pat.lex_iff (0 : ℚ) _ _).1 lt
  have hi : i ≤ (dl x.unpair.2).length := h3.elim (fun e => e.le) fun e => e.1.le
  have gd : ∀ (l : List ℚ) j, j < l.length → QiOutside.gt (cl l) j = cq (l.getD j 0) := fun l j hj => by rw [gt_cl l j hj, List.getD_eq_getElem _ _ hj]
  have mm : ∀ (l : List ℚ) j, j < l.length → l.getD j 0 ∈ l := fun l j hj => by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  refine ⟨i, fun j hj => ?_, ?_, ?_⟩
  · have hj : j < i := hj
    show QiOutside.gt (cl _) j = QiOutside.gt (cl _) j
    rw [gd _ j (hj.trans_le hi), gd _ j (hj.trans h2), h1 j hj]
  · show i < ln (cl _); rw [ln_cl]; exact h2
  · show i = ln (cl _) ∨ (i < ln (cl _) ∧ (frS (M := fullModel) (emS fullModel) (Wc k)).lt (QiOutside.gt (cl _) i) (QiOutside.gt (cl _) i))
    rw [ln_cl]
    refine h3.imp_right fun ⟨h3, h4⟩ => ⟨h3, ?_⟩
    rw [gd _ i h3, gd _ i h2]
    exact hL _ (a3 _ (mm _ _ h3)) _ (b3 _ (mm _ _ h2)) h4


/-! ### The tasks are computable -/
theorem isrtP : Primrec fun p : ℚ × List ℚ => isrt p.1 p.2 :=
  Primrec.list_append.comp (filt (p := fun (p : ℚ × List ℚ) x => x < p.1) .snd (ltQ .snd (Primrec.fst.comp .fst)))
    (Primrec.list_cons.comp .fst (filt (p := fun (p : ℚ × List ℚ) x => ¬ x < p.1) .snd (ltQ .snd (Primrec.fst.comp .fst)).not))
theorem srtdP : Primrec srtd := Primrec.list_foldr (h := fun _ (p : ℚ × List ℚ) => isrt p.1 p.2) d_pts (.const []) (isrtP.comp Primrec.snd).to₂
theorem tskP1 : Primrec fun D : Data => Encodable.encode (D.g1.map fun p => Nat.pair (cq p.1) (cl p.2)) :=
  Primrec.encode.comp (Primrec.list_map d_g1 (Primrec₂.natPair.comp (cqP.comp (Primrec.fst.comp .snd)) (clP.comp (Primrec.snd.comp .snd))))
theorem tskP2 : Primrec fun D : Data => Encodable.encode (D.g2.map fun p => Nat.pair (cq p.1) (cq p.2)) :=
  Primrec.encode.comp (Primrec.list_map d_g2 (Primrec₂.natPair.comp (cqP.comp (Primrec.fst.comp .snd)) (cqP.comp (Primrec.snd.comp .snd))))
theorem tskP : Primrec tsk :=
  Primrec.encode.comp (Primrec.list_cons.comp (.const 0) (Primrec.list_cons.comp (clP.comp srtdP) (Primrec.list_cons.comp tskP1 (Primrec.list_cons.comp tskP2 (.const [Encodable.encode ([] : List ℕ), Encodable.encode ([] : List ℕ)])))))
theorem wc_arf (k : ℕ) : Arf₁ (Wc k) := by
  have h : Primrec fun n => prog k tl n := prog_prim.comp ((Primrec.const k).pair .id)
  exact arf₁ (tskP.comp h).to_comp

/-! ### The first task is C_k -/
theorem isrt_perm (a : ℚ) (s : List ℚ) : (isrt a s).Perm (a :: s) := by
  unfold isrt
  refine List.perm_middle.trans (List.Perm.cons a ?_)
  have := List.filter_append_perm (fun x => decide (x < a)) s
  refine (List.Perm.of_eq ?_).trans this
  congr 1; exact List.filter_congr fun x _ => by by_cases h : x < a <;> simp [h]
theorem srtd_perm (D : Data) : (srtd D).Perm D.pts := by
  unfold srtd
  induction D.pts with
  | nil => exact .refl _
  | cons a l ih => exact (isrt_perm _ _).trans (ih.cons a)
theorem tk_ql {D : Data} (nd : D.pts.Nodup) (x y : ℕ) : ql (tsk D) x y ↔ ∃ p ∈ D.pts, ∃ q ∈ D.pts, p < q ∧ x = cq p ∧ y = cq q := by
  constructor
  · rintro ⟨i, j, ij, hj, rfl, rfl⟩
    have ij : i < j := ij
    have hj : j < (srtd D).length := by
      have : j < ln (QiOutside.gt (tsk D) 1) := hj
      rwa [tk1, ln_cl] at this
    have hi := ij.trans hj
    refine ⟨(srtd D)[i], srtd_mem.1 (List.getElem_mem hi), (srtd D)[j], srtd_mem.1 (List.getElem_mem hj), ?_, ?_, ?_⟩
    · refine lt_of_le_of_ne (List.pairwise_iff_getElem.1 (srtd_srt D) i j hi hj ij) fun e => ij.ne ?_
      exact (List.Nodup.getElem_inj_iff ((srtd_perm D).nodup_iff.2 nd)).1 e
    · show QiOutside.gt (QiOutside.gt (tsk D) 1) i = _; rw [tk1, gt_cl _ _ hi]
    · show QiOutside.gt (QiOutside.gt (tsk D) 1) j = _; rw [tk1, gt_cl _ _ hj]
  · rintro ⟨p, hp, q, hq, h, rfl, rfl⟩; exact tk_ql_of D hp hq h

theorem ch_nd (k : ℕ) : (Data.chain k).pts.Nodup := (List.nodup_range (n := k)).map fun _ _ h => Nat.cast_injective h
theorem ch_pts (k : ℕ) (x : ℚ) : x ∈ (Data.chain k).pts ↔ ∃ i < k, x = (i : ℚ) := by simp [Data.chain, eq_comm]
theorem ch_g2 (k : ℕ) (x y : ℚ) : (x, y) ∈ (Data.chain k).g2 ↔ x ∈ (Data.chain k).pts ∧ y ∈ (Data.chain k).pts ∧ x < y := by
  rw [ch_pts, ch_pts]
  simp only [Data.chain, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, i, hi, rfl, rfl⟩; exact ⟨⟨i, hi.trans hj, rfl⟩, ⟨j, hj, rfl⟩, Nat.cast_lt.2 hi⟩
  · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, hj, i, Nat.cast_lt.1 h, rfl, rfl⟩
theorem ch_ql (k x y : ℕ) : ql (Wc k 0) x y ↔ ∃ p ∈ (Data.chain k).g2, x = cq p.1 ∧ y = cq p.2 := by
  refine (tk_ql (ch_nd k) x y).trans ⟨fun ⟨p, hp, q, hq, h, e⟩ => ⟨(p, q), (ch_g2 k p q).2 ⟨hp, hq, h⟩, e⟩, fun ⟨⟨p, q⟩, h, e⟩ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := (ch_g2 k p q).1 h
  exact ⟨p, h1, q, h2, h3, e⟩

theorem wc_ck (k : ℕ) : CkM (M := fullModel) (Wc k 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Inj; rw [ops_full]
    intro i j ij hj e
    have ij : i < j := ij
    have hj : j < (srtd (Data.chain k)).length := by
      have : j < ln (QiOutside.gt (tsk (Data.chain k)) 1) := hj
      rwa [tk1, ln_cl] at this
    have e : QiOutside.gt (QiOutside.gt (tsk (Data.chain k)) 1) i = QiOutside.gt (QiOutside.gt (tsk (Data.chain k)) 1) j := e
    rw [tk1, gt_cl _ _ hj, gt_cl _ _ (ij.trans hj)] at e
    exact ij.ne ((List.Nodup.getElem_inj_iff ((srtd_perm _).nodup_iff.2 (ch_nd k))).1 (cq_inj.1 e))
  · rw [ops_full]
    intro h
    obtain ⟨q, -, e⟩ := (tk_nw (Data.chain k) _).1 h
    exact cq_ne q (e.symm.trans (tk0 _))
  · rw [ops_full]; intro x t
    refine (tk_p1 (Data.chain k) x t).trans ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (show p ∈ (Data.chain k).g2.map fun q => (q.1, [q.2]) from hp)
      exact ⟨cq q.2, (ch_ql k _ _).2 ⟨q, hq, rfl, rfl⟩, rfl⟩
    · rintro ⟨y, h, rfl⟩
      obtain ⟨q, hq, rfl, rfl⟩ := (ch_ql k _ _).1 h
      exact ⟨(q.1, [q.2]), List.mem_map.2 ⟨q, hq, rfl⟩, rfl, rfl⟩
  · rw [ops_full]; intro x y; exact (tk_p2 (Data.chain k) x y).trans (ch_ql k x y).symm
  · rw [ops_full]; intro x y; exact tk_px _ x y
  · rw [ops_full]; intro x; exact tk_mu _ x

theorem nm_full (k : ℕ) : nm fullModel k = k := by
  induction k with
  | zero => rfl
  | succ k ih => show succ (nm fullModel k) = _; rw [ih]; rfl
theorem wc_len (k : ℕ) : Len fullModel (Wc k 0) k := by
  unfold Len; rw [ops_full, nm_full]
  show ln (QiOutside.gt (tsk (Data.chain k)) 1) = k
  rw [tk1, ln_cl, (srtd_perm _).length_eq]
  simp [Data.chain]

/-- **If the program is a run for each k, the order type of the core of R₂⁺ is the ordinal of Π¹₂-CA₀.** -/
theorem core_two_of_run (h : ∀ k, RunN k) : LogicUnity.Strength.HasType (fun x y : LogicUnity.OrderThree.Core 2 true => x < y) (pto 2) := by
  have cR : Codes Rk := by
    refine ⟨rkP.computablePred, fun k x y h => ⟨⟨h.1, h.1, le_rfl⟩, h.2.1, h.2.1, le_rfl⟩, fun k s hg => ?_⟩
    obtain ⟨e, he⟩ := LogicUnity.CrossRepo.RoadCoreGen.fair_ex
    obtain ⟨E⟩ := iso_run hg he
    obtain ⟨E'⟩ := iso_run (prog_gen k LogicUnity.CoreTwo.tl tl_often) he
    obtain ⟨c, hc⟩ := rk_iso k
    let F := E.trans E'.symm
    refine ⟨F.toEquiv.trans c, fun l l' => Iff.trans ?_ (hc (F l) (F l'))⟩
    have h : (F l').1 < (F l).1 ↔ l'.1 < l.1 := F.map_rel_iff (a := l') (b := l)
    rw [← not_lt, ← not_lt, h]
  refine core_two (derivations_true (count_map (codes_ari cR) fun k => ?_)) cR
  obtain ⟨e, he, r, g⟩ := h k
  exact ⟨Wc k, e, fc, Wc k 0, wc_arf k, he, arf₁ fcP.to_comp, ⟨r, g⟩, wc_ck k, wc_len k, mapSL k⟩

#print axioms count_map
#print axioms mapSL
#print axioms core_two_of_run
end QiOutside
