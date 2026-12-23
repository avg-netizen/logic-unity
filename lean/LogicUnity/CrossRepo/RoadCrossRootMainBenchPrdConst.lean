import LogicUnity.CrossRepo.RoadCrossRootMainBenchPrdDef
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdNeed
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef

/-!
# What the level `prd` does not show

* `prd_const`: **every point without a seed is a constant of the level**: some pattern, which occurs in every world, has a place with this value in every copy, in
  every world. So for these points recovery says only that the relations generate them.
* `prd_const_iff`: these are all constants: a point with a seed is a place of two different copies of each of its patterns in some world.
* `prd_free`: there are patterns with copies that are not images of the least copy under any embedding: one letter.
* `prd_need`: without one of the relations +, ·, "closed", powers the level fails recovery.
* `prd_few`: condition F of `MainBenchContDef`: up to having the same copies there are finitely many patterns with n points.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren nf nf_idem nf_iff nlt)
open LogicUnity.CrossRepo.MainMeasSum (Tm ex Fine Over fine_nonempty)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPrd

set_option autoImplicit false

universe u v w

/-- Names without seeds. -/
abbrev N0 : Type := Tx PEmpty.{1}

/-- The point without a seed in every world. -/
def cx (N : N0) (J : Type w) : Tx J := rnx (PEmpty.elim : PEmpty.{1} → J) N

theorem pe_mono {J : Type w} [LinearOrder J] : StrictMono (PEmpty.elim : PEmpty.{1} → J) := fun i => i.elim

/-! ### Letters without seeds -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- In all copies of patterns that contain the names l, the letters of l have fixed values. -/
def Qc (l : List N0) : Prop := ∀ v : List N0, Cls (base ++ v) → (∀ N ∈ l, N ∈ base ++ v) → ∀ {J : Type w} [LinearOrder J] (t : ℕ → Nm J),
  LT (dv r h (base ++ v)) t → ∀ N ∈ l, ∀ τ ∈ N.flatten, ∀ a < (base ++ v).length, E (base ++ v) a = [[τ]] → t a = ren PEmpty.elim (nf τ)

/-- Equal letters have equal values. -/
theorem same_let {v : List N0} {J : Type w} [LinearOrder J] {t : ℕ → Nm J} (L : LT (dv r h v) t) {a b : ℕ} {τ τ' : Nm PEmpty.{1}} (ha : a < v.length) (hb : b < v.length)
    (ea : E v a = [[τ]]) (eb : E v b = [[τ']]) (e : nf τ = nf τ') : t a = t b := by
  have p : ptx r h (E v a) = ptx r h (E v b) := by rw [ea, eb, ptx_nf r h τ, ptx_nf r h τ', e]
  have go {a b : ℕ} (ha : a < v.length) (hb : b < v.length) (la : Le v a) (lb : Le v b) (p : ptx r h (E v a) = ptx r h (E v b)) : ¬ nlt (t a) (t b) = true := by
    intro c
    have f : ((0, a, b, a), false) ∈ (dv r h v).2 := (mem_dv r h).mpr (.ord ha hb la lb (iff_of_false Bool.false_ne_true (by rw [p]; exact lt_irrefl _)))
    exact Bool.false_ne_true (((L.2 _ f).1 rfl ((dv_lr r h).mpr ⟨ha, la⟩) ((dv_lr r h).mpr ⟨hb, lb⟩)).mp c)
  rcases nlt_tri (L.1 a) (L.1 b) with c | c | c
  · exact absurd c (go ha hb ⟨_, ea⟩ ⟨_, eb⟩ p)
  · exact c
  · exact absurd c (go hb ha ⟨_, eb⟩ ⟨_, ea⟩ p.symm)

theorem qc_app {l l' : List N0} (H : Qc.{u, w} r h l) (H' : Qc.{u, w} r h l') : Qc.{u, w} r h (l ++ l') := by
  intro v C m J _ t L N hN
  rcases List.mem_append.mp hN with hN | hN
  · exact H v C (fun K hK => m K (List.mem_append_left _ hK)) t L N hN
  · exact H' v C (fun K hK => m K (List.mem_append_right _ hK)) t L N hN

theorem base_len (v : List N0) : 2 < (base ++ v).length := by simp [base]

theorem qc_zero : Qc.{u, w} r h [[[fn 0]]] := by
  intro v C m J _ t L N hN τ ht a ha ea
  obtain rfl := List.mem_singleton.mp hN
  obtain rfl : τ = fn 0 := by simpa using ht
  have l := base_len v
  have m1 : ((6, 0, 0, 1), true) ∈ (dv r h (base ++ v)).2 := (mem_dv r h).mpr (.pow (t := fn 0) (j := 0) (by omega) (by omega) (by omega) rfl rfl rfl)
  have m2 : ((6, 0, 1, 2), true) ∈ (dv r h (base ++ v)).2 := (mem_dv r h).mpr (.pow (t := fn 0) (j := 1) (by omega) (by omega) (by omega) rfl (by
    change ([[mj 0 (fn 0)]] : N0) = _
    rw [mj_zero]) rfl)
  exact (same_let r h L ha (by omega) ea (show E (base ++ v) 0 = [[fn 0]] from rfl) rfl).trans (L.first m1 m2)

/-- A power by a mark of fixed letters is fixed. -/
theorem qc_mj {l : List N0} (H : Qc.{u, w} r h l) {τ : Nm PEmpty.{1}} {k : ℕ} (h1 : [[τ]] ∈ l) (h2 : [[fn k]] ∈ l) : Qc.{u, w} r h ([[mj k τ]] :: l) := by
  intro v C m J _ t L N hN x hx c hc ec
  rcases List.mem_cons.mp hN with rfl | hN
  swap
  · exact H v C (fun K hK => m K (List.mem_cons_of_mem _ hK)) t L N hN x hx c hc ec
  obtain rfl : x = mj k τ := by simpa using hx
  have F := H v C (fun K hK => m K (List.mem_cons_of_mem _ hK)) t L
  obtain ⟨a, ha, ea⟩ := get_of_mem (m _ (List.mem_cons_of_mem _ h1))
  obtain ⟨b, hb, eb⟩ := get_of_mem (m _ (List.mem_cons_of_mem _ h2))
  have ea := (E_get ea).2
  have eb := (E_get eb).2
  have f : ((6, a, b, c), true) ∈ (dv r h (base ++ v)).2 := (mem_dv r h).mpr (.pow ha hb hc ea eb ec)
  obtain ⟨j, e1, e2⟩ := ((L.2 _ f).2.2 rfl).mpr rfl
  simp only at e1 e2
  rw [F _ h2 (fn k) (by simp) b hb eb, fn_nf, ren_fn] at e1
  rw [e2, F _ h1 τ (by simp) a ha ea, ← fn_inj e1, ← ren_mj]
  congr 1
  have n : nf (mj k τ) = mj k τ := nf_idem _
  rw [n]
  refine ((mj_iff (t := nf τ) (t' := mj k τ) n).mpr ⟨rfl, ?_⟩).symm
  have := ((mj_iff (t := τ) (t' := mj k τ) n).mp rfl).2
  refine Eq.trans ?_ this
  congr 1
  exact MainMeasCalc.val_norm τ.2

theorem qc_fn (k : ℕ) : ∃ l, [[fn k]] ∈ l ∧ Qc.{u, w} r h l := by
  induction k with
  | zero => exact ⟨_, List.mem_cons_self, qc_zero r h⟩
  | succ k ih =>
    obtain ⟨l, m, H⟩ := ih
    have := qc_mj r h (qc_app r h (qc_zero.{u, w} r h) H) (τ := fn k) (k := 0) (List.mem_append_right _ m) (List.mem_append_left _ List.mem_cons_self)
    rw [mj_zero] at this
    exact ⟨_, List.mem_cons_self, this⟩

theorem qc_all (o : Option PEmpty.{1}) (l : List ℕ) : nf (o, l) = (o, l) → ∃ L : List N0, [[(o, l)]] ∈ L ∧ Qc.{u, w} r h L := by
  obtain rfl : o = none := by cases o with | none => rfl | some i => exact i.elim
  induction l using List.reverseRecOn with
  | nil => intro _; exact ⟨_, List.mem_cons_self, qc_zero r h⟩
  | append_singleton l k ih =>
    intro n
    obtain ⟨L, m, H⟩ := ih ((nf_iff _).mpr (List.pairwise_append.mp ((nf_iff _).mp n)).1)
    obtain ⟨L', m', H'⟩ := qc_fn.{u, w} r h k
    have := qc_mj r h (qc_app r h H H') (List.mem_append_left _ m) (List.mem_append_right _ m')
    have e : mj k ((none, l) : Nm PEmpty.{1}) = (none, l ++ [k]) := n
    rw [e] at this
    exact ⟨_, List.mem_cons_self, this⟩

theorem qc_list (T : List (Nm PEmpty.{1})) (n : ∀ τ ∈ T, nf τ = τ) : ∃ L : List N0, (∀ τ ∈ T, [[τ]] ∈ L) ∧ Qc.{u, w} r h L := by
  induction T with
  | nil => exact ⟨_, fun τ hτ => absurd hτ List.not_mem_nil, qc_zero r h⟩
  | cons τ T ih =>
    obtain ⟨L, m, H⟩ := ih fun τ hτ => n τ (List.mem_cons_of_mem _ hτ)
    obtain ⟨L', m', H'⟩ := qc_all.{u, w} r h τ.1 τ.2 (n τ List.mem_cons_self)
    refine ⟨L' ++ L, fun x hx => ?_, qc_app r h H' H⟩
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [List.mem_append_left _ m', List.mem_append_right _ (m x hx)]

/-- Terms may be replaced by their normal forms. -/
theorem ptx_nfx {I : Type v} [LinearOrder I] (N : Tx I) : ptx r h N = ptx r h (N.map (List.map nf)) := by
  refine ptx_eq r h fun F s g a b => ?_
  unfold evx
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun L hL => ?_)
  have o := over_fl a L hL
  rw [Function.comp_apply, ev_ex fun t ht i hi => (g.1 i (o t ht i hi)).1, ev_ex, List.map_map]
  · congr 2
    exact List.map_congr_left fun t _ => by rw [Function.comp_apply, MainMeasSum.ex_nf]
  · intro t ht i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    exact (g.1 i (o x hx i hi)).1

end

/-! ### Constants -/

/-- **Every point without a seed is a constant of the level.** -/
theorem prd_const (N : N0) : ∃ (D : PPat) (a : Fin D.1.1), (∀ w : Iterate.{u, v}, prd.Occurs D w) ∧
    ∀ (w : Iterate.{u, v}) (x), prd.Copy D w x → x a = ptx w.reg w.unc (cx N w.I) := by
  let θ : Cardinal.{u} := Order.succ ℵ₀
  have r : θ.IsRegular := isRegular_succ le_rfl
  have h : ℵ₀ < θ := Order.lt_succ _
  -- normal terms
  let N' : N0 := N.map (List.map nf)
  have nN : ∀ τ ∈ N'.flatten, nf τ = τ := by
    intro τ hτ
    obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp hτ
    obtain ⟨K, -, rfl⟩ := List.mem_map.mp hL
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
    exact nf_idem x
  obtain ⟨l, ml, Q⟩ := qc_list.{u, v} r h ([fn 0, mj 0 (fn 0), mj 1 (fn 0)] ++ N'.flatten) (by
    intro τ hτ
    rcases List.mem_append.mp hτ with c | c
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
      rcases c with rfl | rfl | rfl
      exacts [fn_nf 0, nf_idem _, nf_idem _]
    · exact nN τ c)
  obtain ⟨v, C, m, s⟩ := cls_all (N' :: l)
  have G := dv_good r h C
  obtain ⟨S, t, L, e⟩ := (cop_iff r h G _).mp (dv_copy r h (base ++ v))
  obtain ⟨a, ha, ea⟩ := get_of_mem (m N' List.mem_cons_self)
  have ea := (E_get ea).2
  refine ⟨⟨dv r h (base ++ v), G⟩, ⟨a, ha⟩, fun w => ⟨_, (cop_iff w.reg w.unc G _).mpr ⟨S, _, MainMeasPrd.lt_ren L (pe_mono (J := w.I)), rfl⟩⟩, fun w x hx => ?_⟩
  obtain ⟨-, t', L', rfl⟩ := (cop_iff w.reg w.unc G _).mp hx
  -- the letters have fixed values
  have key : ∀ b < (base ++ v).length, ∀ τ, E (base ++ v) b = [[τ]] → t' b = ren PEmpty.elim (t b) := by
    intro b hb τ eb
    have e1 : t b = nf τ := by
      have := congrFun e ⟨b, hb⟩
      rw [vx_lr r h t hb ((dv_lr r h).mpr ⟨hb, τ, eb⟩)] at this
      simp only at this
      rw [eb] at this
      exact ((let_eq r h (nf_idem _) (L.1 _)).mp ((ptx_nf r h τ).symm.trans this)).symm
    have mem : ∃ K ∈ l, τ ∈ K.flatten := by
      have hE : MainMeasPrd.E (base ++ v) b ∈ base ++ v := by
        have q : MainMeasPrd.E (base ++ v) b = (base ++ v)[b] := (E_get (List.getElem?_eq_getElem hb)).2
        rw [q]; exact List.getElem_mem hb
      rw [eb] at hE
      rcases List.mem_append.mp hE with c | c
      · refine ⟨[[τ]], ml τ (List.mem_append_left _ ?_), by simp⟩
        simpa [base] using c
      · obtain ⟨K, hK, ht⟩ := s _ c τ (by simp)
        rcases List.mem_cons.mp hK with rfl | hK
        · exact ⟨[[τ]], ml τ (List.mem_append_right _ ht), by simp⟩
        · exact ⟨K, hK, ht⟩
    obtain ⟨K, hK, ht⟩ := mem
    rw [e1]
    exact Q v C (fun M hM => m M (List.mem_cons_of_mem _ hM)) t' L' K hK τ ht b hb eb
  have e2 : ptx r h N = ptx r h (sub t (wo (dv r h (base ++ v)) a)) := by
    rw [ptx_nfx r h N]
    have := congrFun e ⟨a, ha⟩
    simp only at this
    rw [ea] at this; exact this
  rw [cx, (ren_eq r h w.reg w.unc pe_mono _ _).mpr e2, rnx_sub]
  refine congrArg (ptx w.reg w.unc) (List.map_congr_left fun K hK => List.map_congr_left fun b hb => ?_)
  obtain ⟨lb, τ, eb⟩ := (dv_lr r h).mp (wo_lr G (show a < (dv r h (base ++ v)).1 from ha) K hK b hb)
  exact key b lb τ eb

/-- A point that two shifts to disjoint seeds move to the same point has a name without seeds. -/
theorem no_seed {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J] {σ τ : I → J} (hσ : StrictMono σ)
    (hτ : StrictMono τ) (l : ∀ i, σ i < τ i) {N : Tx I} (e : ptx r h (rnx σ N) = ptx r h (rnx τ N)) : ∃ M : N0, ptx r h N = ptx r h (cx M I) := by
  obtain ⟨F, s, g, a, b, -⟩ := three r h (rnx σ N) (rnx τ N) []
  have e' := (eq_fine r h g a b).mp e
  have ov {ρ : I → J} (a : MainMeasSum.supp (rnx ρ N).flatten ⊆ F) {t : Nm I} (ht : t ∈ N.flatten) : Over F (ren ρ t) := by
    obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
    exact over_fl a _ (List.mem_map_of_mem hL) _ (List.mem_map_of_mem ht)
  let E0 : Set P2.{u} := {q | ∃ t ∈ N.flatten, q = (ex s (ren σ t), ex s (ren τ t))}
  have o : Op E0 := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    rw [← MainMeasSum.ex_right h g _ _ (ov a ht) (ov a ht'), ← MainMeasSum.ex_right h g _ _ (ov b ht) (ov b ht'), MainMeasCalc.nlt_ren hσ, MainMeasCalc.nlt_ren hτ]
  have val {ρ : I → J} (a : MainMeasSum.supp (rnx ρ N).flatten ⊆ F) : evx s (rnx ρ N) = (N.map fun L => ω ^ (L.map fun t => ω ^ ex s (ren ρ t)).sum).sum := by
    unfold evx rnx
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun L hL => ?_)
    rw [Function.comp_apply, ev_ex, List.map_map]
    · rfl
    · intro t ht i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact (g.1 i (ov a (List.mem_flatten.mpr ⟨L, hL, hx⟩) i hi)).1
  have m : ((evx s (rnx σ N), evx s (rnx τ N)) : P2.{u}) ∈ Su (Su E0) := by
    rw [val a, val b]
    exact Su.of_names fun L hL => Su.of_names fun t ht => ⟨t, List.mem_flatten.mpr ⟨L, hL, ht⟩, rfl⟩
  rw [← e'] at m
  have m := Su.fixed (Su.op o) m
  -- the terms that are not moved have no seed
  have ns : ∀ q ∈ E0, q.1 = q.2 → ∃ l : List ℕ, q.1 = MainMeasCalc.val l := by
    rintro _ ⟨t, ht, rfl⟩ k
    obtain ⟨_ | i, l'⟩ := t
    · exact ⟨l', rfl⟩
    · exfalso
      have := (MainMeasSum.ex_right h g _ _ (ov a ht) (ov b ht)).mp ((MainMeasExp.nlt_iff _ _).mpr (.inl (l i)))
      exact this.ne k
  have one : ∀ q ∈ {q | q ∈ Su E0 ∧ q.1 = q.2}, ∃ L : List (List ℕ), q.1 = (L.map fun l => ω ^ MainMeasCalc.val.{u} l).sum := by
    rintro ⟨x, y⟩ ⟨hq, k⟩
    simp only at k
    subst k
    obtain ⟨m, hm, k⟩ := Su.fixed o hq
    replace k : x = sm Prod.fst m := congrArg Prod.fst k
    simp only [k]
    clear k hq
    induction m with
    | nil => exact ⟨[], rfl⟩
    | cons q m ih =>
      obtain ⟨L, hL⟩ := ih fun q hq => hm q (List.mem_cons_of_mem _ hq)
      obtain ⟨l', hl⟩ := ns q (hm q List.mem_cons_self).1 (hm q List.mem_cons_self).2
      exact ⟨l' :: L, by rw [sm_cons, hL, hl, List.map_cons, List.sum_cons]⟩
  obtain ⟨m, hm, k⟩ := m
  replace k : evx s (rnx σ N) = sm Prod.fst m := congrArg Prod.fst k
  have two : ∃ M : List (List (List ℕ)), sm Prod.fst m = (M.map fun L => ω ^ (L.map fun l => ω ^ MainMeasCalc.val.{u} l).sum).sum := by
    clear k
    induction m with
    | nil => exact ⟨[], rfl⟩
    | cons q m ih =>
      obtain ⟨M, hM⟩ := ih fun q hq => hm q (List.mem_cons_of_mem _ hq)
      obtain ⟨L, hL⟩ := one q (hm q List.mem_cons_self)
      exact ⟨L :: M, by rw [sm_cons, hM, hL, List.map_cons, List.sum_cons]⟩
  obtain ⟨M, hM⟩ := two
  let M0 : N0 := M.map (List.map fun l => (none, l))
  have vM : evx s (cx M0 J) = (M.map fun L => ω ^ (L.map fun l => ω ^ MainMeasCalc.val.{u} l).sum).sum := by
    unfold evx cx rnx
    rw [List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
    rw [Function.comp_apply, Function.comp_apply, ev_ex, List.map_map, List.map_map]
    · rfl
    · intro t ht i hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact absurd hi (by simp [ren])
  have c0 : MainMeasSum.supp (cx M0 J).flatten ⊆ F := by
    intro i hi
    rw [MainMeasSum.supp, List.mem_toFinset, List.mem_filterMap] at hi
    obtain ⟨t, ht, k⟩ := hi
    obtain ⟨L, hL, ht⟩ := List.mem_flatten.mp ht
    obtain ⟨L, -, rfl⟩ := List.mem_map.mp hL
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ht
    obtain ⟨_ | j, x⟩ := x
    · exact absurd k (by simp [ren])
    · exact j.elim
  refine ⟨M0, (ren_eq r h r h hσ _ _).mp ?_⟩
  have : rnx σ (cx M0 I) = cx M0 J := by
    simp only [cx, rnx, List.map_map]
    refine List.map_congr_left fun L _ => ?_
    simp only [Function.comp_apply, List.map_map]
    exact List.map_congr_left fun t _ => by obtain ⟨_ | j, x⟩ := t; exacts [rfl, j.elim]
  rw [this, eq_fine r h g a c0, k, hM, vM]

/-- **The constants are exactly the points without a seed**: p is one iff p lies at a place of a copy of some pattern that has the same value in any two copies in
one world. -/
theorem prd_const_iff (w : Iterate.{u, v}) (p : prd.Pt w) : (∃ (D : PPat) (a : Fin D.1.1), (∃ x, prd.Copy D w x ∧ x a = p) ∧
    ∀ (w' : Iterate.{u, v}) (x y), prd.Copy D w' x → prd.Copy D w' y → x a = y a) ↔ ∃ M : N0, p = ptx w.reg w.unc (cx M w.I) := by
  constructor
  · rintro ⟨D, a, ⟨x, hx, rfl⟩, H⟩
    have wf : WellFoundedLT (w.I ⊕ₗ w.I) := ⟨Sum.lex_wf w.wf.wf w.wf.wf⟩
    let W : Iterate.{u, v} := ⟨w.θ, w.reg, w.unc, w.I ⊕ₗ w.I⟩
    choose nm hnm using ptx_onto w.reg w.unc (I := w.I)
    have go {σ : w.I → W.I} (hσ : StrictMono σ) : prd.Copy D W ((fun p => ptx W.reg W.unc (rnx σ (nm p))) ∘ x) :=
      copy_ren w.reg w.unc W.reg W.unc D.2 hσ (fun N => (ren_eq w.reg w.unc W.reg W.unc hσ _ _).mpr (hnm _)) hx
    have := H W _ _ (go (σ := fun i => Sum.inlₗ i) Sum.Lex.inl_strictMono) (go (σ := fun i => Sum.inrₗ i) Sum.Lex.inr_strictMono)
    obtain ⟨M, hM⟩ := no_seed w.reg w.unc (σ := fun i => (Sum.inlₗ i : w.I ⊕ₗ w.I)) (τ := fun i => Sum.inrₗ i) Sum.Lex.inl_strictMono Sum.Lex.inr_strictMono
      (fun i => Sum.Lex.inl_lt_inr i i) this
    exact ⟨M, (hnm _).symm.trans hM⟩
  · rintro ⟨M, rfl⟩
    obtain ⟨D, a, o, H⟩ := prd_const.{u, v} M
    obtain ⟨x, hx⟩ := o w
    exact ⟨D, a, ⟨x, hx, H w x hx⟩, fun w' x y hx hy => (H w' x hx).trans (H w' y hy).symm⟩

/-! ### Patterns with many copies -/

/-- One letter. -/
def oneL : PPat := ⟨(1, [((3, 0, 0, 0), true), ((4, 0, 0, 0), true)]), by decide⟩

/-- Its copies are the letters. -/
theorem oneL_copy (w : Iterate.{u, v}) (t : Nm w.I) : prd.Copy oneL w (fun _ => ptx w.reg w.unc [[t]]) := by
  intro f hf hc
  have hf : f = ((3, 0, 0, 0), true) ∨ f = ((4, 0, 0, 0), true) := by simpa [oneL] using hf
  rcases hf with rfl | rfl
  · exact iff_of_true (indA_one w.reg w.unc _) rfl
  · exact iff_of_true (indM_let w.reg w.unc _) rfl

/-- **Some patterns have copies that are not images of the least copy under any embedding**, in every world: the least copy of `oneL` is ω, which every embedding
fixes, but ω^ω is a copy, too. -/
theorem prd_free (w : Iterate.{u, v}) : ∃ c x, prd.LeastCopy oneL w c ∧ prd.Copy oneL w x ∧ ∀ g, prd.Emb w w g → x ≠ g ∘ c := by
  refine ⟨fun _ => ptx w.reg w.unc [[fn 0]], fun _ => ptx w.reg w.unc [[fn 1]], ⟨oneL_copy w _, fun d hd a => ?_⟩, oneL_copy w _, ?_⟩
  · have m1 : ((3, 0, 0, 0), true) ∈ oneL.1.2 := by decide
    have m2 : ((4, 0, 0, 0), true) ∈ oneL.1.2 := by decide
    have k : In oneL.1.1 (3, 0, 0, 0) := ⟨by decide, by decide, by decide⟩
    have k' : In oneL.1.1 (4, 0, 0, 0) := ⟨by decide, by decide, by decide⟩
    obtain rfl : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.2)
    obtain ⟨t, n, e⟩ := (letter_iff w.reg w.unc (d ⟨0, by decide⟩)).mp ⟨(hd _ m1 k).mpr rfl, (hd _ m2 k').mpr rfl⟩
    change ptx w.reg w.unc [[fn 0]] ≤ d ⟨0, by decide⟩
    rw [e, ← not_lt, let_lt]
    intro c
    obtain ⟨i, l, -⟩ := below_fn n c
    exact Nat.not_lt_zero _ l
  · rintro g ⟨σ, -, e⟩ k
    have k := congrFun k ⟨0, by decide⟩
    have k : ptx w.reg w.unc [[fn 1]] = g (ptx w.reg w.unc [[fn 0]]) := k
    rw [e] at k
    have : (fn 1 : Nm w.I) = fn 0 := (let_eq w.reg w.unc (fn_nf 1) (fn_nf 0)).mp k
    exact absurd (fn_inj this) one_ne_zero

/-! ### The four relations are needed, for the level -/

/-- **Without one of the relations x + y = z (1), x·y = z (2), "closed" (5), powers (6) recovery fails**: there is a map that carries the copies of all patterns without
these facts to copies and is no embedding. For "closed" the world has to have a seed. -/
theorem prd_need (w : Iterate.{u, v}) (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ (k = 5 ∧ Nonempty w.I) ∨ k = 6) : ∃ g : prd.Pt w → prd.Pt w,
    (∀ D : PPat, (∀ f ∈ D.1.2, f.1.1 ≠ k) → ∀ x, prd.Copy D w x → prd.Copy D w (g ∘ x)) ∧ ¬ prd.Emb w w g := by
  have go (H : ∃ g : (times w.reg w.unc).Iter w.I → (times w.reg w.unc).Iter w.I, (∀ i < 7, i ≠ k → Kp w.reg w.unc g i) ∧ ¬ Shift w.reg w.unc g) :
      ∃ g : prd.Pt w → prd.Pt w, (∀ D : PPat, (∀ f ∈ D.1.2, f.1.1 ≠ k) → ∀ x, prd.Copy D w x → prd.Copy D w (g ∘ x)) ∧ ¬ prd.Emb w w g := by
    obtain ⟨g, h1, h2⟩ := H
    exact ⟨g, fun D no x hx => kp_copy w.reg w.unc h1 D.2 no hx, h2⟩
  rcases hk with rfl | rfl | ⟨rfl, ⟨i⟩⟩ | rfl
  exacts [go (add_needed w.reg w.unc), go (mul_needed w.reg w.unc), go (closed_needed w.reg w.unc i), go (power_needed w.reg w.unc)]

/-- Condition F. -/
theorem prd_few : (prd.{u, v}).Few := prd_lang.few

end LogicUnity.CrossRepo.MainBench
