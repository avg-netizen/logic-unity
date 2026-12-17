import LogicUnity.CrossRepo.Wilken2021W144CompressedCriticalChi

namespace LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W139NuFullRegularity
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
noncomputable section

theorem below_row {g : Grid} {i j : ℕ} : BelowMu g (i,j) ↔
    ∃ r x y, g[i]?=some r ∧ r[j]?=some x ∧ r[j+1]?=some y ∧ y < segmentMu (tEnd x) := by
  unfold BelowMu entryAt
  cases E : g[i]? <;> simp

theorem old_cell (c : IndexChain) (a : Next) {i j : ℕ} (D : (i,j)∈dom c.rows) :
    entryAt (append c.rows a) i j=entryAt c.rows i j ∧
      indexPrefix (append c.rows a) i j=indexPrefix c.rows i j := by
  obtain ⟨r,R,J⟩ := dom_iff_row.1 D
  have I := (List.getElem?_eq_some_iff.1 R).choose
  cases a with
  | kappa y =>
    exact ⟨by simp [append,entryAt,List.getElem?_append_left I],(old_prefix_under_suffix _ _ I _).2⟩
  | nu y =>
    let p := c.rows.dropLast
    let w := c.rows.getLast c.nonempty
    have E : c.rows=p++[w] := (List.dropLast_append_getLast c.nonempty).symm
    rw [E,append_nu_form]
    by_cases L : i < p.length
    · exact ⟨by simp [entryAt,List.getElem?_append_left L],
        ((old_prefix_under_suffix p [w++[y]] L j).2).trans (old_prefix_under_suffix p [w] L j).2.symm⟩
    · have E' : i=p.length := by simp [E] at I; omega
      subst i
      have F : j < w.length := (last_dom p w j).1 (E ▸ D)
      refine ⟨?_,?_⟩
      · simp [entryAt,List.getElem?_append_left F]
      · rw [last_prefix,last_prefix,List.take_append_of_le_length (by omega : j+1 ≤ w.length)]

theorem below_preserved (c : IndexChain) (a : Next) (p : Pos) (B : BelowMu c.rows p) :
    BelowMu (append c.rows a) p := by
  obtain ⟨x,y,X,Y,E⟩ := B
  have DX : (p.1,p.2)∈dom c.rows := by change (entryAt _ _ _).isSome=true; simp [X]
  have DY : (p.1,p.2+1)∈dom c.rows := by change (entryAt _ _ _).isSome=true; simp [Y]
  exact ⟨x,y,(old_cell c a DX).1.trans X,(old_cell c a DY).1.trans Y,E⟩

theorem below_kappa_exact (g : Grid) (v : O) (p : Pos) :
    BelowMu (g++[[v]]) p → BelowMu g p := by
  rcases p with ⟨i,j⟩
  intro B
  rw [below_row] at B ⊢
  obtain ⟨r,x,y,R,X,Y,E⟩ := B
  by_cases I : i < g.length
  · exact ⟨r,x,y,by rwa [List.getElem?_append_left I] at R,X,Y,E⟩
  · have H := (List.getElem?_eq_some_iff.1 R).choose
    have eq : i=g.length := by simp at H; omega
    subst i
    have U : r=[v] := by simpa using R.symm
    rw [U] at Y
    have D : j+1 < ([v]:List O).length := (List.getElem?_eq_some_iff.1 Y).choose
    simp at D

theorem below_nu_exact (p : Grid) (r : List O) (v : O) (_rn : r ≠ [])
    (mu : v=segmentMu (tEnd (r.getLastD 0))) (b : Pos) :
    BelowMu (p++[r++[v]]) b → BelowMu (p++[r]) b := by
  rcases b with ⟨i,j⟩
  intro B
  rw [below_row] at B ⊢
  obtain ⟨w,x,y,R,X,Y,T⟩ := B
  by_cases I : i < p.length
  · rw [List.getElem?_append_left I] at R
    exact ⟨w,x,y,by rwa [List.getElem?_append_left I],X,Y,T⟩
  · have H := (List.getElem?_eq_some_iff.1 R).choose
    have eq : i=p.length := by simp at H; omega
    subst i
    have e : w=r++[v] := by simpa using R.symm
    rw [e] at X Y
    have jh : j+1 < (r++[v]).length := (List.getElem?_eq_some_iff.1 Y).choose
    by_cases jl : j+1 < r.length
    · rw [List.getElem?_append_left (by omega)] at X
      rw [List.getElem?_append_left jl] at Y
      exact ⟨r,x,y,by simp,X,Y,T⟩
    · have k : j+1=r.length := by simp at jh; omega
      have X' : r[j]?=some x := by rwa [List.getElem?_append_left (by omega)] at X
      have Y' : y=v := by
        rw [k,List.getElem?_append_right le_rfl,Nat.sub_self] at Y
        exact (Option.some.inj Y).symm
      have X'' : x=r.getLastD 0 := by
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,
          show r.length-1=j by omega,X']
        rfl
      rw [Y',X'',mu] at T
      exact (lt_irrefl _ T).elim

theorem below_exact (c : IndexChain) (a : Next) (S : indexOf c=some a) (p : Pos) :
    BelowMu (append c.rows a) p ↔ BelowMu c.rows p := by
  refine ⟨?_,below_preserved c a p⟩
  cases a with
  | kappa y => exact below_kappa_exact c.rows y p
  | nu y =>
    let p₀ := c.rows.dropLast
    let r := c.rows.getLast c.nonempty
    have E : c.rows=p₀++[r] := (List.dropLast_append_getLast c.nonempty).symm
    have L : lastEnd c.rows c.rows.length=tEnd (r.getLastD 0) := by
      unfold lastEnd
      rw [E,show (p₀++[r] : Grid).length=p₀.length+1 by simp]
      simp [rowAt]
    have mu := (choose_nu_data S).2.2.2
    rw [L] at mu
    rw [E,append_nu_form]
    exact below_nu_exact p₀ r y (c.nonemptyRow r (List.getLast_mem _)) mu p

theorem run_add (m n : ℕ) (g : Grid) :
    run (m+n) g=(run m g).bind (run n) := by
  induction m generalizing g with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    change (nextRows g).bind (run (m+n))=((nextRows g).bind (run m)).bind (run n)
    cases h : nextRows g with
    | none => rfl
    | some r => simpa using ih r

theorem critical_step (c : IndexChain) (a : Next) (S : indexOf c=some a) {p : Pos}
    (C : CriticalAt c.rows p) : CriticalAt (append c.rows a) p := by
  obtain ⟨⟨B,Max⟩,χ,⟨n,R⟩⟩ := C
  obtain ⟨x,y,X,Y,A⟩ := B
  have DX : (p.1,p.2)∈dom c.rows := by change (entryAt _ _ _).isSome=true; simp [X]
  have DY : (p.1,p.2+1)∈dom c.rows := by change (entryAt _ _ _).isSome=true; simp [Y]
  have E : nextRows c.rows=some (append c.rows a) := by rw [nextRows_eq_ec,ec,S]; rfl
  refine ⟨⟨below_preserved c a _ ⟨x,y,X,Y,A⟩,
    fun q h => Max q ((below_exact c a S q).1 h)⟩,?_,?_⟩
  · change chiExt (baseΩ (tEnd ((entryAt (append c.rows a) p.1 p.2).getD 0)))
      (tEnd ((entryAt (append c.rows a) p.1 (p.2+1)).getD 0))=1
    rw [(old_cell c a DX).1,(old_cell c a DY).1]
    exact χ
  · refine ⟨n+1,?_⟩
    rw [(old_cell c a DY).2,run_add,R,Option.bind_some,run,E]
    rfl

theorem first_loss_same_critical (c d : IndexChain) (G : Wilken2021W130CountableMaxplusExistence.GuardedRegular c)
    (nz : c.rows ≠ [[0]]) (T : Tracking c) (a : Next) (S : indexOf c=some a)
    (D : d.rows=append c.rows a) (N : ¬ Tracking d) {p : Pos} (P : CriticalAt c.rows p) :
    Rejection d.rows p := by
  have E : ec c=some d.rows := by rw [D,ec,S]; rfl
  obtain ⟨q,Q,_⟩ := first_rejection_unique c d G nz T E N
  have Z : CriticalAt d.rows p := D.symm ▸ critical_step c a S P
  exact (critical_unique Q.2.1 Z) ▸ Q
end
end LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
#print axioms old_cell
#print axioms below_exact
#print axioms critical_step
#print axioms first_loss_same_critical
