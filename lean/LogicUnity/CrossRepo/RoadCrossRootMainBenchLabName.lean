import LogicUnity.CrossRepo.RoadCrossRootMainBenchLabDef

/-!
# From decomposed patterns to all patterns

How the second score of `lab` (all patterns) comes from the first score of `fin` (decomposed patterns, `MainMeasFin.Good`).

* `dia_all`: a decomposed pattern with all allowed facts about a tuple decides all facts about it.
* `rfn D`: a finite list of decomposed patterns, a primitive recursive function of the pattern D alone (`rfn_primrec`). The points of D are the points 1, …, n of
  each pattern on the list.
* `names_forgotten`: **in every world the minimal copies of D are exactly the restrictions of the least copies of the patterns `rfn D`**, and every copy of a pattern on
  the list restricts to a copy of D.
* `not_exhausted`: **the restrictions of all copies do not exhaust the copies of D**, for any finite list of decomposed patterns: for the pattern with one point and
  no fact, every place of a decomposed pattern has at most one natural number as a value (`built_nt`).
* `lab_limits`: what the level `lab` does not show, together.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab

set_option autoImplicit false

universe u v w

/-! ### The allowed facts decide all facts -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w}
  [LinearOrder I] [LinearOrder J] {n : ℕ}

theorem dia_copy (X : Fin n → (plus r h).Iter I) : CopY r h (dia r h X) X := fun _ hf hc =>
  (((mem_dia r h).mp hf).2.trans ⟨fun ⟨_, k⟩ => k, fun k => ⟨hc, k⟩⟩).symm

theorem dia_all {X : Fin n → (plus r h).Iter I} (n0 : 0 < n) (x0 : X ⟨0, n0⟩ = qp r h 0) {Y : Fin n → (plus r' h').Iter J}
    (H : CopY r' h' (dia r h X) Y) (c : Cd) (hc : In n c) : yh r h X c hc ↔ yh r' h' Y c hc := by
  have same {c : Cd} (h1 : c.1 < 8) (h2 : In n c) (h3 : Al r h X c) : yh r h X c h2 ↔ yh r' h' Y c h2 := by
    obtain ⟨b, m, e⟩ := dia_sign r h h1 h2 h3
    exact e.symm.trans (H _ m h2).symm
  have low {c : Cd} (l : c.1 ≠ 5) (l' : c.1 ≠ 7) : Al r h X c := ⟨fun e => absurd e l, fun e => absurd e l'⟩
  have mk (a : Fin n) : Mark r h (X a) ↔ Mark r' h' (Y a) := by
    have hc : In n (6, a.1, a.1, a.1) := ⟨a.2, a.2, a.2⟩
    have := same (c := (6, a.1, a.1, a.1)) (by norm_num) hc (low (by simp) (by simp))
    rwa [yh_mark r h X hc rfl, yh_mark r' h' Y hc rfl] at this
  have on (a : Fin n) : X a = qp r h 0 ↔ Y a = qp r' h' 0 := by
    have hc : In n (3, a.1, a.1, a.1) := ⟨a.2, a.2, a.2⟩
    have := same (c := (3, a.1, a.1, a.1)) (by norm_num) hc (low (by simp) (by simp))
    rwa [yh_low r h X hc (by norm_num), yh_low r' h' Y hc (by norm_num)] at this
  suffices G : ∀ c (hc : In n c), c.1 ≤ 7 → (yh r h X c hc ↔ yh r' h' Y c hc) from
    (yh_low7 r h X c hc).symm.trans ((G (low7 c) hc (min_le_right _ _)).trans (yh_low7 r' h' Y c hc))
  intro c hc l7
  by_cases c5 : c.1 = 5
  · by_cases m : Mark r h (X ⟨_, hc.2.1⟩)
    · exact same (by omega) hc ⟨fun _ => ⟨hc.2.1, m⟩, fun e => by omega⟩
    · rw [yh_tim r h X hc c5, yh_tim r' h' Y hc c5]
      exact iff_of_false (fun ⟨j, e, _⟩ => m ⟨j, e⟩) fun ⟨j, e, _⟩ => m ((mk _).mpr ⟨j, e⟩)
  by_cases c7 : c.1 = 7
  · by_cases m : Mark r h (X ⟨_, hc.2.1⟩)
    · by_cases p : Mark r h (X ⟨_, hc.1⟩)
      · exact same (by omega) hc ⟨fun e => by omega, fun _ => ⟨.inr ⟨hc.1, p⟩, hc.2.1, m⟩⟩
      rw [yh_next r h X hc c7, yh_next r' h' Y hc c7]
      by_cases q : X ⟨_, hc.1⟩ = qp r h 0
      · have hc' : In n (7, 0, c.2.2.1, c.2.2.1) := ⟨n0, hc.2.1, hc.2.1⟩
        have := same (c := (7, 0, c.2.2.1, c.2.2.1)) (by norm_num) hc' ⟨fun e => by simp at e, fun _ => ⟨.inl rfl, hc.2.1, m⟩⟩
        rw [yh_next r h X hc' rfl, yh_next r' h' Y hc' rfl] at this
        have this : Next r h (X ⟨0, n0⟩) (X ⟨_, hc.2.1⟩) ↔ Next r' h' (Y ⟨0, n0⟩) (Y ⟨_, hc.2.1⟩) := this
        rw [q, (on _).mp q, ← x0, ← (on ⟨0, n0⟩).mp x0]; exact this
      · refine iff_of_false ?_ ?_
        · rintro ⟨_ | v, e, -⟩
          exacts [q e, p ⟨v, e⟩]
        · rintro ⟨_ | v, e, -⟩
          exacts [q ((on _).mpr e), p ((mk _).mpr ⟨v, e⟩)]
    · rw [yh_next r h X hc c7, yh_next r' h' Y hc c7]
      exact iff_of_false (fun ⟨v, _, e⟩ => m ⟨v, e⟩) fun ⟨v, _, e⟩ => m ((mk _).mpr ⟨v, e⟩)
  · exact same (by omega) hc (low c5 c7)

end

/-! ### The refinements, as a program -/

/-- The point has the name of a mark. -/
def MxN (w : List (Tm ℕ)) (a : ℕ) : Prop := a < w.length ∧ 2 ≤ plc (nmA w a)

instance (w : List (Tm ℕ)) (a : ℕ) : Decidable (MxN w a) := by unfold MxN; infer_instance

/-- The allowed facts, on names. -/
def AlN (c : Cd) (w : List (Tm ℕ)) : Prop := (c.1 = 5 → MxN w c.2.2.1) ∧ (c.1 = 7 → (c.2.1 = 0 ∨ MxN w c.2.1) ∧ MxN w c.2.2.1)

instance (c : Cd) (w : List (Tm ℕ)) : Decidable (AlN c w) := by unfold AlN; infer_instance

/-- All allowed facts about a list of names. -/
def diaN (w : List (Tm ℕ)) : Dat := (w.length, ((codes 3 w.length).filter fun c => decide (AlN c w)).map fun c => (c, decide (TstY w c)))

/-- 1, the names of v, and what they are made of. -/
def cl1 (v : List (Tm ℕ)) : List (Tm ℕ) := clo ([(none, [])] :: v.map nrm)

/-- **The refinements of D**: the decomposed patterns of its minimal copies. -/
def rfn (D : Dat) : List Dat := (minY D).map fun v => diaN (cl1 v)

theorem diaN_primrec : Primrec diaN := by
  have m {β : Type} [Primcodable β] {f : β → List (Tm ℕ)} {a : β → ℕ} (hf : Primrec f) (ha : Primrec a) : PrimrecPred fun x => MxN (f x) (a x) :=
    (MainMeasMov.pr_lt ha (Primrec.list_length.comp hf)).and (MainMeasMov.pr_le (Primrec.const 2) (plc_primrec.comp (nmA_primrec hf ha)))
  have k : Primrec fun x : Cd × List (Tm ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have a : Primrec fun x : Cd × List (Tm ℕ) => x.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have b : Primrec fun x : Cd × List (Tm ℕ) => x.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have al : PrimrecRel AlN := (MainMeasMov.pr_imp (MainMeasMov.pr_eq k (Primrec.const 5)) (m Primrec.snd b)).and
    (MainMeasMov.pr_imp (MainMeasMov.pr_eq k (Primrec.const 7)) (((MainMeasMov.pr_eq a (Primrec.const 0)).or (m Primrec.snd a)).and (m Primrec.snd b)))
  have F : Primrec fun w : List (Tm ℕ) => (codes 3 w.length).filter fun c => decide (AlN c w) :=
    al.listFilter.comp (codes_primrec.comp (Primrec.const 3) Primrec.list_length) Primrec.id
  exact Primrec.list_length.pair (Primrec.list_map (g := fun (w : List (Tm ℕ)) c => (c, decide (TstY w c))) F
    (Primrec.snd.pair (tstY_primrec.comp Primrec.fst Primrec.snd).decide))

/-- **The refinements are a primitive recursive function of the pattern.** -/
theorem rfn_primrec : Primrec rfn := by
  have c : Primrec cl1 := clo_primrec.comp (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_map Primrec.id (nrm_pr.comp Primrec.snd)))
  exact Primrec.list_map (g := fun (_ : Dat) v => diaN (cl1 v)) minY_primrec ((diaN_primrec.comp c).comp Primrec.snd)

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

theorem diaN_eq (w : List (Tm ℕ)) : diaN w = dia r h (ptl r h w) := by
  classical
  have T {c : Cd} (hc : In w.length c) : TstY w c ↔ yh r h (ptl r h w) c hc := by
    rw [← pts_ptl]; exact tstY_iff r h w hc
  have M (a : ℕ) : MxN w a ↔ Mx r h (ptl r h w) a := by
    refine exists_prop.symm.trans (exists_congr fun ha => ?_)
    have P (j) : plc (nmA w a) = j + 1 + 1 ↔ ptl r h w ⟨a, ha⟩ = pow r h j := by
      rw [← pts_ptl]; exact plc_iff r h (nmA w a) (j+1)
    exact ⟨fun l => ⟨plc (nmA w a) - 2, (P _).mp (by omega)⟩, fun ⟨j, e⟩ => by have := (P j).mpr e; omega⟩
  unfold diaN dia
  refine Prod.ext rfl ?_
  have e1 : (codes 3 w.length).filter (fun c => decide (AlN c w)) = (codes 3 w.length).filter fun c => decide (Al r h (ptl r h w) c) :=
    List.filter_congr fun c _ => decide_eq_decide.mpr (by simp only [AlN, Al, M])
  change List.map _ _ = List.map _ _
  rw [e1]
  refine List.map_congr_left fun c hc => Prod.ext rfl ?_
  have hi := (mem_codes.mp (List.mem_filter.mp hc).1).2
  exact Bool.eq_iff_iff.mpr (by
    rw [decide_eq_true_iff, decide_eq_true_iff]; exact (T hi).trans ⟨fun k => ⟨hi, k⟩, fun ⟨_, k⟩ => k⟩)

/-- The points of the refinement. -/
noncomputable def X1 (v : List (Tm ℕ)) : Fin (cl1 v).length → (plus r h).Iter ℕ := ptl r h (cl1 v)

theorem len1 (v : List (Tm ℕ)) : v.length + 1 ≤ (cl1 v).length := by simp [cl1, clo]

theorem X1_zero (v : List (Tm ℕ)) : X1 r h v ⟨0, by have := len1 v; omega⟩ = qp r h 0 := by simp [X1, ptl, cl1, clo, qp]

theorem X1_succ (v : List (Tm ℕ)) (a : ℕ) (ha : a < v.length) : X1 r h v ⟨a+1, by have := len1 v; omega⟩ = pt r h (nmA v a) := by
  have : X1 r h v ⟨a+1, by have := len1 v; omega⟩ = pt r h (nrm v[a]) := by
    simp [X1, ptl, cl1, clo, ha]
  rw [this, nmA, List.getD_eq_getElem _ _ ha]
  exact (pt_eq_iff r h _ _).mpr (nrm_idem _)

theorem good1 (v : List (Tm ℕ)) : Good (dia r h (X1 r h v)) :=
  dia_good r h (ty_full r h 0 ([(none, [])] :: v.map nrm)) (by have := len1 v; exact lt_of_lt_of_le (Nat.succ_pos _) this) (X1_zero r h v)

/-- If the points of v use only the seeds below k, so do the points of the refinement. -/
theorem X1_before {v : List (Tm ℕ)} {k : ℕ} (H : ∀ a < v.length, pt r h (nmA v a) < pt r h [(some k, [])]) (i) :
    X1 r h v i < pt r h [(some k, [])] := by
  have seed : ∀ L ∈ ([(none, [])] :: v.map nrm : List (Tm ℕ)), ∀ t ∈ nrm L, ∀ i, t.1 = some i → i < k := by
    intro L hL t ht i hi
    rcases List.mem_cons.mp hL with rfl | hL
    · have ht : t ∈ [((none, []) : Nm ℕ)] := ht
      rw [List.mem_singleton.mp ht] at hi; exact absurd hi (by simp)
    · obtain ⟨M, hM, rfl⟩ := List.mem_map.mp hL
      rw [nrm_idem] at ht
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hM
      have := H a ha
      rw [nmA, List.getD_eq_getElem _ _ ha, (pt_eq_iff r h _ (nrm v[a])).mpr (nrm_idem _).symm, before_iff] at this
      exact this t ht i hi
  change pt r h (cl1 v)[i] < _
  rw [before_iff]
  intro t ht j hj
  rcases mem_clo.mp (List.getElem_mem i.2 : (cl1 v)[i.1] ∈ cl1 v) with m | ⟨L, hL, K', e⟩ | ⟨L, hL, t', ht', l, l', e, e'⟩
  · refine seed _ m t ?_ j hj
    rcases List.mem_cons.mp m with e | m
    · have ht : t ∈ (cl1 v)[i.1] := ht
      rw [e] at ht ⊢; exact ht
    · obtain ⟨M, hM, e⟩ := List.mem_map.mp m
      have ht : t ∈ (cl1 v)[i.1] := ht
      rw [← e] at ht ⊢; rw [nrm_idem]; exact ht
  · exact seed L hL t (by rw [e]; exact List.mem_append_right _ ht) j hj
  · have ht : t ∈ (cl1 v)[i.1] := ht
    rw [e', List.mem_singleton] at ht
    exact seed L hL t' ht' j (by rw [← hj, ht])

end

/-! ### Minimal copies are restrictions of least copies -/

/-- The point a of D in a refinement. -/
def pl {D E : Dat} (l : D.1 + 1 ≤ E.1) (a : Fin D.1) : Fin E.1 := ⟨a.1 + 1, by have := a.2; omega⟩

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type v} [LinearOrder J] {D : Dat}

theorem X1_pl {v : List (Tm ℕ)} (len : v.length = D.1) (l : D.1 + 1 ≤ (dia r h (X1 r h v)).1) : X1 r h v ∘ pl l = pts r h D.1 v :=
  funext fun a => X1_succ r h v a.1 (by rw [len]; exact a.2)

/-- Copies of a refinement restrict to copies of D. -/
theorem res_copy {v : List (Tm ℕ)} (len : v.length = D.1) (cv : CopY r h D (pts r h D.1 v)) (l : D.1 + 1 ≤ (dia r h (X1 r h v)).1)
    {Y : Fin (dia r h (X1 r h v)).1 → (plus r' h').Iter J} (H : CopY r' h' (dia r h (X1 r h v)) Y) : CopY r' h' D (Y ∘ pl l) := by
  have n0 : 0 < (cl1 v).length := lt_of_lt_of_le (Nat.succ_pos _) (len1 v)
  intro f hf hc
  refine Iff.trans ?_ (cv f hf hc)
  rw [← X1_pl r h len l]
  exact (yh_comp r' h' Y (pl l) f.1 hc).trans ((dia_all r h r' h' n0 (X1_zero r h v) H _ _).symm.trans (yh_comp r h (X1 r h v) (pl l) f.1 hc).symm)

/-- If a minimal copy of D is the restriction of a copy of the refinement, it is the restriction of the least one. -/
theorem res_least {v : List (Tm ℕ)} (len : v.length = D.1) (cv : CopY r h D (pts r h D.1 v)) (l : D.1 + 1 ≤ (dia r h (X1 r h v)).1)
    {y : Fin D.1 → (plus r' h').Iter J} (M : Minimal (CopY r' h' D) y) {X c : Fin (dia r h (X1 r h v)).1 → (plus r' h').Iter J}
    (_ : CopY r' h' (dia r h (X1 r h v)) X) (e : X ∘ pl l = y) (hc : CopY r' h' (dia r h (X1 r h v)) c) (lc : c ≤ X) : c ∘ pl l = y := by
  have a : c ∘ pl l ≤ y := e ▸ fun a => lc (pl l a)
  exact le_antisymm a (M.le_of_le (res_copy r h r' h' len cv l hc) a)

end

/-- **The minimal copies of any pattern are the restrictions of the least copies of finitely many decomposed patterns**, which a program finds from the pattern
alone. This holds in every world, with the same list. -/
theorem names_forgotten (D : Dat) : (∀ E ∈ rfn D, Good E ∧ D.1 + 1 ≤ E.1) ∧ ∀ w : Iterate.{u, v},
    (∀ E ∈ rfn D, ∀ (l : D.1 + 1 ≤ E.1) (X : Fin E.1 → (plus w.reg w.unc).Iter w.I), lab.Copy E w X → lab.Copy D w (X ∘ pl l)) ∧
    ∀ y : Fin D.1 → (plus w.reg w.unc).Iter w.I, Minimal (lab.Copy D w) y ↔
      ∃ E ∈ rfn D, ∃ (l : D.1 + 1 ≤ E.1) (X : Fin E.1 → (plus w.reg w.unc).Iter w.I), lab.LeastCopy E w X ∧ y = X ∘ pl l := by
  have len {v} (hv : v ∈ minY D) : v.length = D.1 := len_cndY (List.mem_filter.mp hv).1
  constructor
  · intro E hE
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hE
    let θ : Cardinal.{0} := Order.succ ℵ₀
    have r : θ.IsRegular := isRegular_succ le_rfl
    have h : ℵ₀ < θ := Order.lt_succ _
    refine ⟨?_, len hv ▸ len1 v⟩
    rw [diaN_eq r h]; exact good1 r h v
  rintro ⟨θ, r, h, J⟩
  have cv {v} (hv : v ∈ minY D) : Minimal (CopY r h D) (pts r h D.1 v) := (minY_iff r h D _).mpr ⟨v, hv, rfl⟩
  have eqE (v) : diaN (cl1 v) = dia r h (X1 r h v) := diaN_eq r h (cl1 v)
  have ll {v} (hv : v ∈ minY D) : D.1 + 1 ≤ (dia r h (X1 r h v)).1 := len hv ▸ len1 v
  -- it is enough to know the least copies of the refinements
  suffices H : (∀ y : Fin D.1 → (plus r h).Iter J, Minimal (CopY r h D) y → ∃ v, ∃ hv : v ∈ minY D, ∃ X : Fin (dia r h (X1 r h v)).1 → (plus r h).Iter J,
      CopY r h (dia r h (X1 r h v)) X ∧ X ∘ pl (ll hv) = y) ∧
      ∀ v (hv : v ∈ minY D) (c : Fin (dia r h (X1 r h v)).1 → (plus r h).Iter J), CopY r h (dia r h (X1 r h v)) c →
        (∀ d, CopY r h (dia r h (X1 r h v)) d → c ≤ d) → Minimal (CopY r h D) (c ∘ pl (ll hv)) by
    refine ⟨fun E hE => ?_, fun y => ⟨fun M => ?_, ?_⟩⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hE
      rw [eqE v]
      exact fun l X hX => res_copy r h r h (len hv) (cv hv).prop l hX
    · obtain ⟨v, hv, X, hX, e⟩ := H.1 y M
      refine ⟨_, List.mem_map_of_mem hv, ?_⟩
      rw [eqE v]
      obtain ⟨c, hc, lc⟩ := fin_passes.{u, v}.2.1 ⟨θ, r, h, J⟩ ⟨_, good1 r h v⟩ ⟨X, hX⟩
      exact ⟨ll hv, c, ⟨hc, lc⟩, (res_least r h r h (len hv) (cv hv).prop (ll hv) M hX e hc (lc X hX)).symm⟩
    · rintro ⟨E, hE, l, X, hX, rfl⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hE
      revert l X
      rw [eqE v]
      exact fun l X hX => H.2 v hv X hX.1 hX.2
  rcases finite_or_infinite J with fi | inf
  · obtain ⟨k, σ, hσ, hk⟩ := exists_begin J
    -- if v fits into J, so does the refinement
    have fit {v} (hv : v ∈ minY D) (b : ∀ a, pts r h D.1 v a < pt r h [(some k, [])]) : ∃ X : Fin (dia r h (X1 r h v)).1 → (plus r h).Iter J,
        CopY r h (dia r h (X1 r h v)) X ∧ shf r h r h σ ∘ (X ∘ pl (ll hv)) = pts r h D.1 v := by
      obtain ⟨X, e⟩ := (shf_ranges r h r h hσ hk (X1 r h v)).mp (X1_before r h fun a ha => b ⟨a, len hv ▸ ha⟩)
      refine ⟨X, (shf_copy r h r h hσ (dia r h (X1 r h v)) X).mp ?_, ?_⟩
      · exact (iff_of_eq (congrArg (CopY r h (dia r h (X1 r h v))) e)).mpr (dia_copy r h (X1 r h v))
      · rw [← Function.comp_assoc, ← X1_pl r h (len hv) (ll hv)]
        exact congrArg (fun Z => Z ∘ pl (ll hv)) e
    constructor
    · intro y M
      obtain ⟨v, hv, e⟩ := (minY_iff r h D _).mp ((min_fin r h r h hσ hk D y).mp M)
      obtain ⟨X, hX, eX⟩ := fit hv ((shf_ranges r h r h hσ hk _).mpr ⟨y, e⟩)
      exact ⟨v, hv, X, hX, shf_inj r h r h hσ (eX.trans e.symm)⟩
    · intro v hv c hc lc
      obtain ⟨c0, hc0, l0⟩ := fin_passes.{u, 0}.2.1 ⟨θ, r, h, ℕ⟩ ⟨_, good1 r h v⟩ ⟨X1 r h v, dia_copy r h _⟩
      have e0 := res_least r h r h (len hv) (cv hv).prop (ll hv) (cv hv) (dia_copy r h _) (X1_pl r h (len hv) (ll hv)) hc0 (l0 _ (dia_copy r h _))
      have up : c0 ≤ shf r h r h σ ∘ c := l0 _ ((shf_copy r h r h hσ _ c).mpr hc)
      have b : ∀ a, pts r h D.1 v a < pt r h [(some k, [])] := fun a => by
        rw [← e0]
        exact (up (pl (ll hv) a)).trans_lt ((shf_range r h r h hσ hk _).mpr ⟨_, rfl⟩)
      obtain ⟨X, hX, eX⟩ := fit hv b
      have M : Minimal (CopY r h D) (X ∘ pl (ll hv)) := (min_fin r h r h hσ hk D _).mpr (eX ▸ cv hv)
      rw [res_least r h r h (len hv) (cv hv).prop (ll hv) M hX rfl hc (lc X hX)]
      exact M
  · obtain ⟨en, hen⟩ := exists_first (J := J)
    have es := First.strict hen
    have cX (v) : CopY r h (dia r h (X1 r h v)) (shf r h r h en ∘ X1 r h v) := (shf_copy r h r h es _ _).mpr (dia_copy r h _)
    have eX {v} (hv : v ∈ minY D) : (shf r h r h en ∘ X1 r h v) ∘ pl (ll hv) = shf r h r h en ∘ pts r h D.1 v := by
      rw [Function.comp_assoc, X1_pl r h (len hv)]
    constructor
    · intro y M
      obtain ⟨x, Mx, rfl⟩ := (min_inf r h r h hen D y).mp M
      obtain ⟨v, hv, rfl⟩ := (minY_iff r h D x).mp Mx
      exact ⟨v, hv, _, cX v, eX hv⟩
    · intro v hv c hc lc
      have M := (min_inf r h r h hen D _).mpr ⟨_, cv hv, rfl⟩
      rw [res_least r h r h (len hv) (cv hv).prop (ll hv) M (cX v) (eX hv) hc (lc _ (cX v))]
      exact M

/-! ### Not all copies -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- **A place of a decomposed pattern has at most one natural number as a value.** -/
theorem built_nt {E : Dat} {a : Fin E.1} (B : Built (patx E) a) : ∃ m, ∀ X : Fin E.1 → (plus r h).Iter I, CopY r h E X → ∀ k, X a = nt r h k → k = m := by
  have use {X : Fin E.1 → (plus r h).Iter I} (H : CopY r h E X) {g : Fx E.1} (ng : ∀ j a b, g ≠ .mul j a b) (hg : (g, true) ∈ patx E) : fholds r h X g := by
    obtain ⟨f, hf, hc, e⟩ := mem_patx.mp hg
    have e1 : g = factx f.1 hc := congrArg Prod.fst e
    have e2 : true = f.2 := congrArg Prod.snd e
    have l : f.1.1 < 5 := by
      by_contra l
      refine ng (f.1.1 - 5) ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ ?_
      rw [e1, factx, if_neg (by omega), if_neg (by omega)]
    have := (H f hf hc).mpr e2.symm
    rw [yh_low r h X hc l] at this
    rw [e1]; exact this
  induction B with
  | zero a m =>
    refine ⟨0, fun X H k e => ?_⟩
    have : iadd r h (X a) (X a) = X a := use H (by simp) m
    rw [e, nt_add, nt_inj] at this; omega
  | ind a m =>
    refine ⟨1, fun X H k e => nt_ind r h (I := I) k ?_⟩
    have : Ind r h (X a) := use H (by simp) m
    rwa [e] at this
  | sum a b c m _ _ ia ib =>
    obtain ⟨p, hp⟩ := ia
    obtain ⟨q, hq⟩ := ib
    refine ⟨p + q, fun X H k e => ?_⟩
    have s : iadd r h (X a) (X b) = X c := use H (by simp) m
    rw [e] at s
    have z1 (x : (plus r h).Iter I) : iadd r h x (nt r h 0) = x := by
      obtain ⟨L, rfl⟩ := all_named r h x
      rw [nt, iadd_pt]; simp
    have z2 (x : (plus r h).Iter I) : iadd r h (nt r h 0) x = x := by
      obtain ⟨L, rfl⟩ := all_named r h x
      rw [nt, iadd_pt]; simp
    have la : X a ≤ nt r h k := by
      have := add_mono r h (le_refl (X a)) (nt_zero_le r h (X b))
      rwa [z1, s] at this
    have lb : X b ≤ nt r h k := by
      have := add_mono r h (nt_zero_le r h (X a)) (le_refl (X b))
      rwa [z2, s] at this
    obtain ⟨i, -, ei⟩ := nt_cases r h (la.trans_lt ((nt_lt r h).mpr (Nat.lt_succ_self k)))
    obtain ⟨j, -, ej⟩ := nt_cases r h (lb.trans_lt ((nt_lt r h).mpr (Nat.lt_succ_self k)))
    rw [ei, ej, nt_add, nt_inj] at s
    rw [← s, hp X H i ei, hq X H j ej]

end

/-- **Finitely many decomposed patterns do not give all copies**, in any world: for the pattern with one point and no fact, of which every point is a copy, some
point is not a value of the given places. -/
theorem not_exhausted (w : Iterate.{u, v}) (R : List (Σ E : FinPat, Fin E.1.1)) : ∃ p : (plus w.reg w.unc).Iter w.I, lab.Copy (1, []) w (fun _ => p) ∧
    ∀ E ∈ R, ∀ X, fin.Copy E.1 w X → X E.2 ≠ p := by
  choose m hm using fun E : (Σ E : FinPat, Fin E.1.1) => built_nt w.reg w.unc (I := w.I) (((isFull_iff _).mp E.1.2.1).1 E.2)
  refine ⟨nt w.reg w.unc ((R.map m).foldr max 0 + 1), fun _ hf => absurd hf List.not_mem_nil, fun E hE X hX e => ?_⟩
  have := hm E X hX _ e
  have := le_foldr_max (List.mem_map_of_mem (f := m) hE)
  omega

/-! ### What the level does not show -/

/-- The maps that carry copies to copies fix all points without seeds: they see the iteration only in the seeds. -/
theorem lab_fixes {w w' : Iterate.{u, v}} {g : (plus w.reg w.unc).Iter w.I → (plus w'.reg w'.unc).Iter w'.I} (H : lab.Carries w w' g) (L : List (List ℕ)) :
    g (pt w.reg w.unc (con L w.I)) = pt w'.reg w'.unc (con L w'.I) := by
  obtain ⟨σ, -, e⟩ := (lab_recover w w' g).mp H
  rw [e]
  refine congrArg _ ?_
  simp only [con, List.map_map]
  exact List.map_congr_left fun l _ => rfl

/-- **The limits of the level.** (1) In every world a pattern that decides all facts about its points has copies, but no least one. (2) Every point without a seed is a
constant. (3) The maps that carry copies to copies fix these points. (4) In every world finitely many decomposed patterns do not give all copies of a pattern. -/
theorem lab_limits :
    (∀ w : Iterate.{u, v}, ∃ (D : Dat) (x : Fin D.1 → (plus w.reg w.unc).Iter w.I), D = typ w.reg w.unc x ∧ lab.Occurs D w ∧ ¬ ∃ c, lab.LeastCopy D w c) ∧
    (∀ L : List (List ℕ), ∃ (D : Dat) (i : Fin D.1), (∀ w : Iterate.{u, v}, Infinite w.I → lab.Occurs D w) ∧
      ∀ (w : Iterate.{u, v}) (x : Fin D.1 → (plus w.reg w.unc).Iter w.I), lab.Copy D w x → x i = pt w.reg w.unc (con L w.I)) ∧
    (∀ (w w' : Iterate.{u, v}) (g : (plus w.reg w.unc).Iter w.I → (plus w'.reg w'.unc).Iter w'.I), lab.Carries w w' g →
      ∀ L : List (List ℕ), g (pt w.reg w.unc (con L w.I)) = pt w'.reg w'.unc (con L w'.I)) ∧
    ∀ (w : Iterate.{u, v}) (R : List (Σ E : FinPat, Fin E.1.1)), ∃ p : (plus w.reg w.unc).Iter w.I, lab.Copy (1, []) w (fun _ => p) ∧
      ∀ E ∈ R, ∀ X, fin.Copy E.1 w X → X E.2 ≠ p := by
  refine ⟨fun w => ?_, lab_const, fun w w' g H L => lab_fixes H L, not_exhausted⟩
  obtain ⟨c, n⟩ := typ_no_least w.reg w.unc (I := w.I)
  exact ⟨_, _, rfl, ⟨_, c⟩, n⟩

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.rfn_primrec
#print axioms LogicUnity.CrossRepo.MainBench.names_forgotten
#print axioms LogicUnity.CrossRepo.MainBench.not_exhausted
#print axioms LogicUnity.CrossRepo.MainBench.lab_limits
