import LogicUnity.CrossRepo.RoadWeakBaseClnNat
open Lean Elab Command LogicUnity.CrossRepo LogicUnity.CrossRepo.MainBench
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut ax : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (env.header.moduleNames[i.toNat]!.toString.splitOn "RoadWeakBaseCln").length > 1 then
        n := n + 1
        for a in (← liftCoreM (collectAxioms c)) do ax := ax.insert a
  logInfo m!"{toString n} declarations, axioms: {toString ax.toList}"
#print axioms MainBench.Cln.clos_list
#print axioms MainBench.Cln.closed_parts
#print axioms MainBench.Cln.shifts_no
#print axioms WeakBase.Cln.resC_exact
#print axioms WeakBase.Cln.resC_nat
open Set LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasFin LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainBench.Cln
universe u v
/-- the copies of the level `clos true` are the `CopY` of `HasTy`, by definition -/
example (w : Iterate.{u, v}) (P : KPat true) (c : Fin P.1.1 → (plus w.reg w.unc).Iter w.I) : (clos true).Copy P w c ↔ CopY w.reg w.unc P.1 c := Iff.rfl
/-- `ResC` on ℕ is `SrvN` for the set of the entries of the list, along all well-orders of the model -/
example (m : ℕ) : WeakBase.Ret.ResC WeakBase.standard m ↔ ∀ Θ : Set ℕ, ∃ T : ℕ, WeakBase.Cln.Ent T ⊆ Θ ∧ ∀ D L : Set ℕ, WeakBase.WO (𝔐 := WeakBase.standard) D L → WeakBase.Cln.SrvN D L m Θ (WeakBase.Cln.Ent T) := WeakBase.Cln.resC_srv
/-- the remark of the note: the mark number 0 has another type than the mark number 1 -/
example : typN (hs [(mk 0 : MainMeasSum.Tm ℕ)]) ≠ typN (hs [(mk 1 : MainMeasSum.Tm ℕ)]) := by decide +kernel
/-- m = 0: the list for Θ = all types is one type, in every world -/
example : ∃ T : Set (Ty 0), T.Finite ∧ T ⊆ univ ∧ ∀ w : Iterate.{u, v}, Srv w.reg w.unc w.I univ T := clos_list univ
/-- the converse half for the range: the copy of a type is itself closed -/
example (w : Iterate.{u, v}) {m : ℕ} (q : Ty m) (x : Fin m → (plus w.reg w.unc).Iter w.I) (H : HasTy w.reg w.unc q x) : ∃ y : Fin q.1.1.1 → (plus w.reg w.unc).Iter w.I, StrictMono y ∧ Cl w.reg w.unc (range y) ∧ x = y ∘ q.2 ∧ ∀ S, Cl w.reg w.unc S → range x ⊆ S → range y ⊆ S := by
  obtain ⟨y, hy, e, l⟩ := H
  obtain ⟨-, a, b⟩ := cp_of_copy w.reg w.unc q.1.2 hy
  exact ⟨y, a, b.1 rfl, e, l⟩
/-- the property of `shifts_no` breaks the hypothesis of `closed_parts`, as it must: with that hypothesis there is a list -/
example : ¬ ∀ (P : KPat true) (w w' : Iterate.{u, v}) (c : Fin P.1.1 → (plus w.reg w.unc).Iter w.I) (d : Fin P.1.1 → (plus w'.reg w'.unc).Iter w'.I) (s : Fin 1 → Fin P.1.1),
    (clos true).Copy P w c → (clos true).Copy P w' d → (c ∘ s = fun _ => pt w.reg w.unc (mk 2)) → (d ∘ s = fun _ => pt w'.reg w'.unc (mk 2)) := by
  intro H
  let w : Iterate.{u, v} := ⟨_, Cardinal.isRegular_succ le_rfl, Order.lt_succ _, PUnit⟩
  obtain ⟨q, ⟨y, hy, ey, -⟩, ⟨z, hz, ez, -⟩⟩ := mk_ty w.reg w.unc w.I
  have := H q.1 w w z y q.2 hz hy ez.symm
  rw [← ey] at this
  have k : pt w.reg w.unc (mk 1 : Tm w.I) < pt w.reg w.unc (mk 2) := (cmp_iff _ _ _ _).mp rfl
  exact k.ne (congrFun this 0)
