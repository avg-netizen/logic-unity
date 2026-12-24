import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinDef

/-!
# Points without a seed are constants of the finite language

* `decomp_const`: for the level `decomp`, every point without a seed is the value of a place of some pattern in every copy, in every world (proof of audit 33).
* `down_pat`: for every decomposed pattern with a copy there is a pattern of `fin` whose copies contain a copy of it.
* `fin_const`: so **the same holds for `fin`**. Recovery for these points says that the relations generate them from 1 and the consecutive marks. The rest of
  recovery is about the seeds.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin

set_option autoImplicit false

universe u v w

/-- The name without seeds, over any index order. -/
def con (L : List (List ℕ)) (I : Type v) : Tm I := L.map fun l => (none, l)

theorem ren_con (L : List (List ℕ)) {I : Type*} {J : Type*} (σ : I → J) : (con L I).map (ren σ) = con L J := by
  simp only [con, List.map_map]; exact List.map_congr_left fun _ _ => rfl

theorem eq_con {I : Type v} {K : Tm I} (h : ∀ t ∈ K, t.1 = none) : ∃ M, K = con M I := ⟨K.map Prod.snd, by
  rw [con, List.map_map]
  conv_lhs => rw [← List.map_id K]
  exact List.map_congr_left fun t ht => Prod.ext (h t ht) rfl⟩

/-- **Every point without a seed is a constant of the level**: some decomposed pattern has a point with the value `con L` in every copy, in every world. -/
theorem decomp_const (L : List (List ℕ)) : ∃ (D : DPat) (i : Fin D.1.1), (∃ (θ : Cardinal.{u}) (r : θ.IsRegular) (h : ℵ₀ < θ) (x : Fin D.1.1 → (plus r h).Iter ℕ), Cop r h (patx D.1) x) ∧
      ∀ (w : Iterate.{u, v}) (x), decomp.Copy D w x → x i = pt w.reg w.unc (con L w.I) := by
  let θ : Cardinal.{u} := Order.succ ℵ₀
  have r : θ.IsRegular := isRegular_succ le_rfl
  have h : ℵ₀ < θ := Order.lt_succ _
  obtain ⟨N, hN⟩ := exists_pw [con L ℕ]
  obtain ⟨a, -, ea⟩ := ptl_mem r h (mem_clo.mpr (.inl List.mem_cons_self) : con L ℕ ∈ clo [con L ℕ])
  refine ⟨tyP r h N [con L ℕ], a, ⟨θ, r, h, _, (cop_ty r h r h _).mpr fun _ _ => Iff.rfl⟩, fun w x hx => ?_⟩
  -- into a world with an index
  have go {J : Type v} [LinearOrder J] [Nonempty J] (y : Fin (clo [con L ℕ]).length → (plus w.reg w.unc).Iter J)
      (hy : Cop w.reg w.unc (patx (tyP r h N [con L ℕ]).1) y) : y a = pt w.reg w.unc (con L J) := by
    obtain ⟨σ, -, e⟩ := rigid r h w.reg w.unc hN hy
    rw [e a]
    have := ea
    rw [this, ← ren_con L σ]
    -- the normal form may be replaced by the name
    have e1 := (pt_eq_iff r h (nrm (con L ℕ)) (con L ℕ)).mpr (nrm_idem _)
    have k1 : ∀ t ∈ nrm (con L ℕ), t.1 = none := by
      intro t ht
      cases c : t.1 with
      | none => rfl
      | some i =>
        exfalso
        have b := (before_iff r h (con L ℕ) 0).mpr fun t ht k hk => by
          obtain ⟨l, -, rfl⟩ := List.mem_map.mp ht; exact absurd hk (by simp)
        rw [← e1] at b
        exact Nat.not_lt_zero _ ((before_iff r h _ 0).mp b t ht i c)
    obtain ⟨M, hM⟩ := eq_con k1
    rw [hM, ren_con, ren_con]
    -- compare over the empty order
    have p0 : pt w.reg w.unc (con M PEmpty.{1}) = pt w.reg w.unc (con L PEmpty) := by
      have := (eq_ren w.reg w.unc r h (σ := (PEmpty.elim : PEmpty.{1} → ℕ)) (fun i => i.elim) (con M PEmpty) (con L PEmpty)).mp
      rw [ren_con, ren_con, ← hM] at this
      exact this e1
    have := (eq_ren w.reg w.unc w.reg w.unc (σ := (PEmpty.elim : PEmpty.{1} → J)) (fun i => i.elim) (con M PEmpty) (con L PEmpty)).mpr p0
    rwa [ren_con, ren_con] at this
  rcases isEmpty_or_nonempty w.I with em | ne
  · -- no indices: pass to ℕ
    choose nm hnm using all_named w.reg w.unc (I := w.I)
    let τ : w.I → ULift.{v} ℕ := isEmptyElim
    have hτ : StrictMono τ := fun j => isEmptyElim j
    have c := (cop_map w.reg w.unc w.reg w.unc hτ (fun b => nm (x b)) (patx (tyP r h N [con L ℕ]).1)).mpr (by
      rw [show (fun b => pt w.reg w.unc (nm (x b))) = x from funext fun b => hnm _]; exact hx)
    have g := go _ c
    have e2 : pt w.reg w.unc ((nm (x a)).map (ren τ)) = pt w.reg w.unc ((con L w.I).map (ren τ)) := by rw [ren_con]; exact g
    rw [← hnm (x a)]
    exact (eq_ren w.reg w.unc w.reg w.unc hτ _ _).mp e2
  · exact go x hx

/-- **A decomposed pattern with fixed marks inside a pattern of `fin`.** -/
theorem down_pat {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] (D : DPat) (x : Fin D.1.1 → (plus r h).Iter I)
    (hx : Cop r h (patx D.1) x) : ∃ (D' : FinPat) (e : Fin D.1.1 → Fin D'.1.1), ∀ {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type w}
      [LinearOrder J] (Y : Fin D'.1.1 → (plus r' h').Iter J), CopY r' h' D'.1 Y → Cop r' h' (patx D.1) (Y ∘ e) := by
  obtain ⟨N, hN⟩ := exists_bound (patx D.1)
  choose L hL using fun a => all_named r h (x a)
  let v : List (Tm I) := [(none, [])] :: ((List.range N).map (fun j => [(none, [j])]) ++ List.ofFn L)
  let X := ptl r h (clo v)
  have n0 : 0 < (clo v).length := by simp [clo, v]
  have x0 : X ⟨0, n0⟩ = pt r h [(none, [])] := by simp [X, ptl, clo, v]
  have G := dia_good r h (ty_full r h 0 v) n0 x0
  have at' {M : Tm I} (hM : M ∈ v) : ∃ a, X a = pt r h M := by
    obtain ⟨a, e, -⟩ := ptl_mem r h (mem_clo.mpr (.inl hM) : M ∈ clo v)
    exact ⟨a, e⟩
  choose e he using fun a => at' (M := L a) (by simp [v])
  have xe : X ∘ e = x := funext fun a => (he a).trans (hL a)
  refine ⟨⟨dia r h X, G⟩, e, fun {θ'} r' h' {J} _ (Y : Fin (clo v).length → (plus r' h').Iter J) K => ?_⟩
  have same {c : Cd} (h1 : c.1 < 8) (h2 : In (clo v).length c) (h3 : Al r h X c) : yh r h X c h2 ↔ yh r' h' Y c h2 := by
    obtain ⟨b, m, e⟩ := dia_sign r h h1 h2 h3
    exact e.symm.trans (K _ m h2).symm
  have low {c : Cd} (l : c.1 < 5) : Al r h X c := ⟨fun e => by omega, fun e => by omega⟩
  -- 1 and the marks are fixed
  have g0 : Y ⟨0, n0⟩ = qp r' h' 0 := by
    have hc : In (clo v).length (3, 0, 0, 0) := ⟨n0, n0, n0⟩
    have := same (c := (3, 0, 0, 0)) (by norm_num) hc (low (by norm_num))
    rw [yh_low r h X hc (by norm_num), yh_low r' h' _ hc (by norm_num)] at this
    exact this.mp x0
  have ex (j : ℕ) (hj : j < N) : ∃ a, X a = pow r h j := at' (by simp [v]; exact .inl hj)
  have fix (j : ℕ) : j < N → ∃ a, X a = pow r h j ∧ Y a = pow r' h' j := by
    have go {a b : Fin (clo v).length} {k : ℕ} (ha : X a = qp r h k) (ga : Y a = qp r' h' k) (sm : a.1 = 0 ∨ Mark r h (X a))
        (hb : X b = pow r h k) : Y b = pow r' h' k := by
      have hc : In (clo v).length (7, a.1, b.1, b.1) := ⟨a.2, b.2, b.2⟩
      have := same (c := (7, a.1, b.1, b.1)) (by norm_num) hc ⟨fun e => by simp at e, fun _ => ⟨sm.imp id fun m => ⟨a.2, m⟩, b.2, k, hb⟩⟩
      rw [yh_next r h X hc rfl, yh_next r' h' _ hc rfl] at this
      obtain ⟨i, e1, e2⟩ := this.mp ⟨k, ha, hb⟩
      have e1 : Y a = qp r' h' i := e1
      rw [(qp_strict r' h').injective (ga.symm.trans e1)]
      exact e2
    induction j with
    | zero =>
      intro hj
      obtain ⟨b, hb⟩ := ex 0 hj
      exact ⟨b, hb, go (a := ⟨0, n0⟩) x0 g0 (.inl rfl) hb⟩
    | succ j ih =>
      intro hj
      obtain ⟨a, ha, ga⟩ := ih (by omega)
      obtain ⟨b, hb⟩ := ex (j+1) hj
      exact ⟨b, hb, go (k := j+1) ha ga (.inr ⟨j, ha⟩) hb⟩
  intro f hf
  rw [← hx f hf, ← xe]
  have fN := hN f hf
  obtain ⟨f, s⟩ := f
  rcases f with f | a | ⟨j, a, b⟩
  · obtain ⟨hc, k⟩ := factx_codex (Fx.map e (.base f))
    have l : (codex (Fx.map e (.base f))).1 < 5 := by
      rcases f with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a
      · exact (by norm_num : 0 < 5)
      · exact (by norm_num : 1 < 5)
      · exact (by norm_num : 2 < 5)
      · exact (by norm_num : 3 < 5)
    have := same (by omega) hc (low l)
    rw [yh_low r h X hc l, yh_low r' h' _ hc l, k, fholds_map, fholds_map] at this
    exact this.symm
  · have hc : In (clo v).length (4, (e a).1, (e a).1, (e a).1) := ⟨(e a).2, (e a).2, (e a).2⟩
    have := same (c := (4, (e a).1, (e a).1, (e a).1)) (by norm_num) hc (low (by norm_num))
    rw [yh_low r h X hc (by norm_num), yh_low r' h' _ hc (by norm_num)] at this
    exact this.symm
  · have hj : j < N := fN
    obtain ⟨m, hm, gm⟩ := fix j hj
    have hc : In (clo v).length (5, (e a).1, m.1, (e b).1) := ⟨(e a).2, m.2, (e b).2⟩
    have := same (c := (5, (e a).1, m.1, (e b).1)) (by norm_num) hc ⟨fun _ => ⟨m.2, j, hm⟩, fun k => by simp at k⟩
    rw [yh_tim r h X hc rfl, yh_tim r' h' _ hc rfl] at this
    have this : Tim r h (X (e a)) (X m) (X (e b)) ↔ Tim r' h' (Y (e a)) (Y m) (Y (e b)) := this
    rw [gm, hm, tim_pow, tim_pow] at this
    exact this.symm

/-- **Every point without a seed is a constant of the level `fin`.** -/
theorem fin_const (L : List (List ℕ)) : ∃ (D : FinPat) (i : Fin D.1.1), ∀ (w : Iterate.{u, v}) (x), fin.Copy D w x → x i = pt w.reg w.unc (con L w.I) := by
  obtain ⟨D, i, ⟨θ, r, h, x, hx⟩, H⟩ := decomp_const.{u, v} L
  obtain ⟨D', e, K⟩ := down_pat.{u, 0, v} r h D x hx
  exact ⟨D', e i, fun w' y hy => H w' (y ∘ e) (K w'.reg w'.unc y hy)⟩

end LogicUnity.CrossRepo.MainBench
