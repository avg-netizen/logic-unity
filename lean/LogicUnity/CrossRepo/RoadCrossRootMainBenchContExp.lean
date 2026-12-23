import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpLang

/-!
# Constants in the level of decomposed names

* `const_named`: every point without a seed is a constant of `decomp`: some decomposed pattern has a point with this value in every
  copy, in every world.
* `empty_world`: along the empty index order every point is such a constant, and the identity is the only embedding.

These are theorems of audit 33.
-/

namespace LogicUnity.CrossRepo.MainBenchCont

set_option autoImplicit false

open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainBench
universe u v

/-- The name without seeds, over any index order. -/
def con (L : List (List ℕ)) (I : Type v) : Tm I := L.map fun l => (none, l)

theorem ren_con (L : List (List ℕ)) {I : Type*} {J : Type*} (σ : I → J) : (con L I).map (ren σ) = con L J := by
  simp only [con, List.map_map]; exact List.map_congr_left fun _ _ => rfl

theorem eq_con {I : Type v} {K : Tm I} (h : ∀ t ∈ K, t.1 = none) : ∃ M, K = con M I := ⟨K.map Prod.snd, by
  rw [con, List.map_map]
  conv_lhs => rw [← List.map_id K]
  exact List.map_congr_left fun t ht => Prod.ext (h t ht) rfl⟩

/-- **Every point without a seed is a constant of the level**: some decomposed pattern has a point with the value `con L` in every copy, in every world. -/
theorem const_named (L : List (List ℕ)) : ∃ (D : DPat) (i : Fin D.1.1), ∀ (w : Iterate.{u, v}) (x), decomp.Copy D w x → x i = pt w.reg w.unc (con L w.I) := by
  let θ : Cardinal.{u} := Order.succ ℵ₀
  have r : θ.IsRegular := isRegular_succ le_rfl
  have h : ℵ₀ < θ := Order.lt_succ _
  obtain ⟨N, hN⟩ := exists_pw [con L ℕ]
  obtain ⟨a, -, ea⟩ := ptl_mem r h (mem_clo.mpr (.inl List.mem_cons_self) : con L ℕ ∈ clo [con L ℕ])
  refine ⟨tyP r h N [con L ℕ], a, fun w x hx => ?_⟩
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

/-- **Along the empty index order every point of the world is such a constant**, and the only embedding of the world into itself is the identity. -/
theorem empty_world (w : Iterate.{u, v}) [IsEmpty w.I] : (∀ p : decomp.Pt w, ∃ L, p = pt w.reg w.unc (con L w.I)) ∧
    ∀ g, decomp.Emb w w g → g = id := by
  have nm (K : Tm w.I) : ∃ L, K = con L w.I := ⟨K.map Prod.snd, by
    rw [con, List.map_map]
    conv_lhs => rw [← List.map_id K]
    exact List.map_congr_left fun t _ => by obtain ⟨_ | i, l⟩ := t; exacts [rfl, isEmptyElim i]⟩
  refine ⟨fun p => ?_, fun g ⟨σ, hσ, e⟩ => funext fun p => ?_⟩
  · obtain ⟨K, rfl⟩ := all_named w.reg w.unc p
    obtain ⟨L, rfl⟩ := nm K
    exact ⟨L, rfl⟩
  · obtain ⟨K, rfl⟩ := all_named w.reg w.unc p
    obtain ⟨L, rfl⟩ := nm K
    rw [e, ren_con]; rfl

#print axioms const_named
#print axioms empty_world
end LogicUnity.CrossRepo.MainBenchCont
