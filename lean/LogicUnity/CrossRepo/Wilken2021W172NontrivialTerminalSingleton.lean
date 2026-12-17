import LogicUnity.CrossRepo.Wilken2021W171TerminalWideDepthAudit

namespace LogicUnity.CrossRepo.Wilken2021W172NontrivialTerminalSingleton
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase floorBase_IsE1 floorBase_cover)
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W170GridDepthSuccessor
noncomputable section

theorem interior_mu_gt_one {a : O} (ae : IsEps a) (R : a∉range upsilon) :
    1 < segmentMu a := by
  let t := floorBase a
  have te := floorBase_IsE1 a
  have ta : t < a := max_lt ((upsilonSeg_spec a).2.1.lt_of_ne (fun e => R ⟨_,e⟩)) (one_lt_of_eps ae)
  have T := evalTheta te (epsP₁₉ ae) ta.le (floorBase_cover a)
  have D := epsilon_delta_ne_zero te ae ta T
  have N : ¬∃ i,a=upsilon (i+1) := fun ⟨i,h⟩ => R ⟨i+1,h.symm⟩
  obtain ⟨x,k,_,nn,_,μ⟩ := mu_normal (baseLadder te) (baseLadder (.inr ae)) (baseΩ_zero a) T D
  rw [segmentMu,dif_neg N]
  change 1 < muOp (baseΩ t) (baseΩ a) a
  rw [μ]
  have p : 0 < x+↑k := pos_iff_ne_zero.2 nn
  have q : x+↑k ≤ x+↑(k+chi (baseΩ a) x) :=
    add_le_add_right (Nat.cast_le.2 (Nat.le_add_right _ _)) x
  exact (one_lt_omega0.trans_le (left_le_opow ω (p.trans_le q)))

theorem nu_child_continues (c : IndexChain) {v : O} (S : indexOf c=some (.nu v)) :
    nextRows (append c.rows (.nu v))≠none := by
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have E : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have N : r≠[] := c.nonemptyRow r (List.getLast_mem c.nonempty)
  let a := (maxBase c.rows c.rows.length).value
  let b := lastEnd c.rows c.rows.length
  have L : c.rows.length=p.length+1 := by rw [E]; simp
  have ch : choose r.length a b=some (.nu v) := by
    change choose (rowAt c.rows c.rows.length).length a b=some (.nu v) at S
    have R : rowAt c.rows c.rows.length=r := by rw [E]; simp [rowAt]
    rwa [R] at S
  obtain ⟨ab,be,B,V⟩ := choose_nu_data ch
  let d := p++[r++[v]]
  have D : append c.rows (.nu v)=d := by rw [E,append_nu_form]
  have dl : d.length=p.length+1 := by simp [d]
  have dr : rowAt d d.length=r++[v] := by rw [dl]; simp [d,rowAt]
  have wide : 1 < (rowAt d d.length).length := by
    rw [dr,List.length_append,List.length_singleton]
    have K := List.length_pos_iff.2 N
    omega
  have base : (maxBase d d.length).value=b := by
    change (baseAt d d.length (rowAt d d.length).length).value=_
    rw [base_previous_column _ _ _ wide,dr,dl,List.length_append,List.length_singleton,Nat.add_sub_cancel]
    change endpoint d (p.length+1) r.length=lastEnd c.rows c.rows.length
    unfold endpoint nth entryAt lastEnd
    rw [L]
    have R : rowAt c.rows (p.length+1)=r := by rw [E]; simp [rowAt]
    rw [R]
    simp [d,List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast N,List.getLast_eq_getElem,
      List.getElem_append_left (by have := List.length_pos_iff.2 N; omega : r.length-1<r.length)]
  have lst : lastEnd d d.length=v := by
    unfold lastEnd
    rw [dr]
    have P : IsAddPrincipal v := V.symm ▸ segment_mu_principal be (fun ⟨i,_,E⟩ => B ⟨i,E.symm⟩)
    simpa [List.getLastD_eq_getLast?,List.getLast?_append] using tEnd_of_principal P.1 P.2
  have v1 : 1 < v := (interior_mu_gt_one be B).trans_eq V.symm
  have rt : ¬(b < v ∧ v∈range upsilon) := by
    rintro ⟨l,i,e⟩
    have F := infinity_below_root (.inr be) (l.trans_eq e.symm)
    have w := (interior_mu_lambda_lt be B).1
    rw [← V] at w
    exact w.not_ge (F.trans_eq e)
  rw [D]
  intro n
  have O : choose (rowAt d d.length).length (maxBase d d.length).value (lastEnd d d.length)=none := by
    unfold nextRows at n
    cases H : choose (rowAt d d.length).length (maxBase d d.length).value (lastEnd d d.length) with
    | none => rfl
    | some a => simp [H] at n
  rw [base,lst,choose_none_iff] at O
  exact O.elim rt (fun h => h.elim (fun q => wide.ne' q.1) (fun q => v1.ne' q.2))

theorem stopped_child_singleton (c : IndexChain) {d : Grid} (S : stopZero c.rows=some d)
    (stop : stopZero d=none) : (rowAt d d.length).length=1 := by
  have nz : c.rows≠[[0]] := by intro E; simp [stopZero,E] at S
  rw [stopZero_agrees nz,nextRows_eq_ec,ec] at S
  cases I : indexOf c with
  | none => simp [I] at S
  | some k =>
    have D : append c.rows k=d := by simpa [I] using S
    have zn : d≠[[0]] := by
      intro e
      have C := append_one c.nonempty k
      rw [D,e] at C
      have H : 0 < c.rows.flatten.length := by
        obtain ⟨r,R⟩ := List.exists_mem_of_ne_nil c.rows c.nonempty
        have L : 0 < r.length := List.length_pos_iff.2 (c.nonemptyRow r R)
        exact List.length_pos_iff.2 (by
          intro h
          have s : r=[] := List.flatten_eq_nil_iff.1 h r R
          simp [s] at L)
      change 1 = c.rows.flatten.length+1 at C
      omega
    rw [stopZero_agrees zn] at stop
    cases k with
    | kappa u =>
      rw [← D]
      change (rowAt (c.rows++[[u]]) ((c.rows++[[u]]) : Grid).length).length=1
      simp [rowAt]
    | nu v => exact (nu_child_continues c I (D.symm ▸ stop)).elim

theorem nontrivial_maxplus_singleton (c : IndexChain) (G : GuardedRegular c)
    (steps : 0 < (maxplus c G).1) :
    (rowAt (maxplus c G).2 (maxplus c G).2.length).length=1 := by
  let out := maxplus c G
  have P := maxplus_spec c G
  obtain ⟨n,H⟩ := Nat.exists_eq_succ_of_ne_zero steps.ne'
  have E := P.1
  rw [H,show n.succ=n+1 by rfl,corrected_add] at E
  cases S : correctedRun n c.rows with
  | none => simp [S] at E
  | some g =>
    obtain ⟨d,D,_⟩ := corrected_run_regular c G S
    have st : stopZero d.rows=some out.2 := by
      rw [S,Option.bind_some,correctedRun] at E
      cases h : stopZero g <;> simp [h,correctedRun] at E ⊢
      simpa [D,h] using E
    exact stopped_child_singleton d st P.2

#print axioms interior_mu_gt_one
#print axioms nu_child_continues
#print axioms nontrivial_maxplus_singleton
end
end LogicUnity.CrossRepo.Wilken2021W172NontrivialTerminalSingleton
