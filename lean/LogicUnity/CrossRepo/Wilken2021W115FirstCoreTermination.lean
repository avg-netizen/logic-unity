import LogicUnity.CrossRepo.Wilken2021W114WideStartEntry

namespace LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination
open LogicUnity.CrossRepo.Wilken2021W113FirstCoreStartState
open LogicUnity.CrossRepo.Wilken2021W114WideStartEntry
open LogicUnity.CrossRepo.Wilken2021W61ZeroExtensionBoundary
noncomputable section

private theorem prefix_start (n : ℕ) : ∃ r, segPrefix 0 (n+1)=upsilon 1::r := by
  induction n with
  | zero => exact ⟨[],by simp [segPrefix]⟩
  | succ n ih =>
    obtain ⟨r,R⟩ := ih
    exact ⟨r++[upsilon (0+↑(n+1)+1)],by rw [segPrefix,R]; rfl⟩

theorem initial_core {r : Grid} (h : firstVal r < infOp 1) : initialSegment r=(0,0) := by
  unfold initialSegment
  rw [upsilonSeg_eq_zero_iff.2 (h.trans_eq upsilon_one.symm)]
  change (0,prefixLen 0 (firstRow r))=(0,0)
  cases H : prefixLen 0 (firstRow r) with
  | zero => rfl
  | succ n =>
    have P := (prefixLen_spec 0 (firstRow r)).1
    rw [H] at P
    obtain ⟨l,L⟩ := prefix_start n
    obtain ⟨tail,T⟩ := P
    rw [L] at T
    have eq : firstVal r=infOp 1 := by simp [firstVal,T.symm,headVal,upsilon_one]
    exact (h.ne eq).elim

private theorem tail_lt {c : IndexChain} (S : Segmented c) (C : initialSegment c.rows=(0,0))
    {r : List O} (M : r∈c.rows.tail) : headVal r < infOp 1 := by
  have P := List.pairwise_cons.1 S.2.2.2.2.1
  have D := P.1 (upsilonSeg (headVal r)) (List.mem_map_of_mem M)
  rw [C] at D
  have eq : upsilonSeg (headVal r)=(0,0) := by
    rcases Prod.Lex.toLex_le_toLex.1 D with H | ⟨h,w⟩
    · exact (not_lt_zero H).elim
    · exact Prod.ext h (Nat.le_zero.1 w)
  exact (upsilonSeg_eq_zero_iff.1 eq).trans_eq upsilon_one

private theorem head_lt (c : IndexChain) (S : Segmented c) (h : firstVal c.rows < infOp 1)
    {r : List O} (M : r∈c.rows) : headVal r < infOp 1 := by
  cases G : c.rows with
  | nil => simp [G] at M
  | cons a l =>
    rw [G,List.mem_cons] at M
    rcases M with rfl | M
    · simpa [firstVal,firstRow,G] using h
    · exact tail_lt S (initial_core h) (by simpa [G] using M)

private theorem row_bound {r : List O} (N : r.IsChain NuEdge)
    (nz : ∀ x∈r,x≠0) (h : headVal r < infOp 1) : ∀ x∈r,x < infOp 1 := by
  induction r with
  | nil => simp
  | cons a l ih =>
    have A : a < infOp 1 := h
    intro x M
    rcases List.mem_cons.1 M with rfl | M
    · exact A
    · cases l with
      | nil => simp at M
      | cons b l =>
        obtain ⟨⟨e,bd⟩,chain⟩ := List.isChain_cons_cons.1 N
        have Q : tEnd a < infOp 1 := (tEnd_le (nz a (by simp))).trans_lt A
        exact ih chain (fun y hy => nz y (List.mem_cons_of_mem _ hy))
          (bd.trans_lt (first_mu_strict e Q)) x M

theorem all_inside (c : IndexChain) (κ : KappaNuUpsilon c) (h : firstVal c.rows < infOp 1)
    (nz : c.rows≠[[0]]) : ∀ r∈c.rows, ∀ x∈r, x≠0 ∧ x < infOp 1 := by
  have Z := κ.2.1.2.2.2.1.resolve_left nz
  intro r M x H
  exact ⟨Z r M x H,row_bound (κ.1 r M).2 (Z r M) (head_lt c κ.2.1 h M) x H⟩

theorem mu_guard (c : IndexChain) (κ : KappaNuUpsilon c) (h : firstVal c.rows < infOp 1)
    (nz : c.rows≠[[0]]) : MuDefinedOnRows c.rows := by
  intro i j il ir jl jr
  have I : i-1 < c.rows.length := by omega
  have R : rowAt c.rows i=c.rows[i-1] := by simp [rowAt,List.getElem?_eq_getElem I]
  have J : j-1 < c.rows[i-1].length := by rw [R] at jr; omega
  have E : endpoint c.rows i j=tEnd (c.rows[i-1][j-1]) := by
    simp [endpoint,nth,entryAt,List.getElem?_eq_getElem I,List.getElem?_eq_getElem J]
  have ⟨P,U⟩ := all_inside c κ h nz _ (List.getElem_mem I) _ (List.getElem_mem J)
  have B : endpoint c.rows i j < infOp 1 := by rw [E]; exact (tEnd_le P).trans_lt U
  rintro ⟨a,A,H⟩
  have O : (1:O) ≤ a := one_le_iff_pos.2 A.bot_lt
  have O' := upsilon_strictMono.monotone O
  rw [upsilon_one,← H] at O'
  exact B.not_ge O'

theorem positive_first_core_termination (c : IndexChain) (κ : KappaNuUpsilon c)
    (h : firstVal c.rows < infOp 1) (nz : c.rows≠[[0]]) : Terminates c.rows := by
  let p := c.rows.dropLast
  let r := c.rows.getLast c.nonempty
  have R : c.rows=p++[r] := (List.dropLast_append_getLast c.nonempty).symm
  have M : r∈c.rows := List.getLast_mem c.nonempty
  have NN : r≠[] := c.nonemptyRow r M
  have U := all_inside c κ h nz r M
  have md := mu_guard c κ h nz
  have core := congrArg Prod.fst (initial_core h)
  cases e : r with
  | nil => exact (NN e).elim
  | cons a k =>
    cases k with
    | nil =>
      obtain ⟨az,ah⟩ := U a (by simp [e])
      exact first_singleton_termination c κ md p a (by simpa [e] using R) core az ((tEnd_le az).trans_lt ah).le
    | cons b k =>
      let t := (b::k).getLast (by simp)
      have L : b::k=(b::k).dropLast++[t] := (List.dropLast_append_getLast (by simp : b::k≠[])).symm
      let l := a::(b::k).dropLast
      let pre := l.dropLast
      let u := l.getLast (by simp [l])
      have G : r=(pre++[u,t]) := by
        rw [e,L,← List.cons_append]
        change l++[t]=_
        conv_lhs => rw [← List.dropLast_append_getLast (by simp [l] : l≠[])]
        simp [pre,u]
      have ⟨uz,uh⟩ := U u (by simp [G])
      have tz := (U t (by simp [G])).1
      exact first_wide_termination c κ md p pre u t (by simpa [G] using R) core ((tEnd_le uz).trans_lt uh) tz

def correctedRun : ℕ → Grid → Option Grid
  | 0,g => some g
  | n+1,g => (stopZero g).bind (correctedRun n)

private theorem corrected_of_run {n : ℕ} {g t : Grid} (R : run n g=some t) (T : nextRows t=none) :
    ∃ k q, correctedRun k g=some q ∧ stopZero q=none := by
  induction n generalizing g with
  | zero =>
    have E : g=t := by simpa [run] using R
    subst t
    exact ⟨0,g,rfl,by by_cases z : g=[[0]] <;> simp [stopZero,z,T]⟩
  | succ n ih =>
    by_cases z : g=[[0]]
    · exact ⟨0,g,rfl,if_pos z⟩
    · cases S : nextRows g with
      | none => simp [run,S] at R
      | some g' =>
        rw [run,S,Option.bind_some] at R
        obtain ⟨k,q,U,V⟩ := ih R
        exact ⟨k+1,q,by simpa [correctedRun,stopZero_agrees z,S] using U,V⟩

theorem first_core_termination_with_zero (c : IndexChain) (κ : KappaNuUpsilon c)
    (h : firstVal c.rows < infOp 1) : ∃ n t, correctedRun n c.rows=some t ∧ stopZero t=none := by
  by_cases z : c.rows=[[0]]
  · exact ⟨0,c.rows,rfl,if_pos z⟩
  · obtain ⟨n,t,R,T⟩ := positive_first_core_termination c κ h z
    exact corrected_of_run R T
end
end LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
open LogicUnity.CrossRepo.Wilken2021W115FirstCoreTermination
#print axioms initial_core
#print axioms all_inside
#print axioms mu_guard
#print axioms positive_first_core_termination
#print axioms first_core_termination_with_zero
