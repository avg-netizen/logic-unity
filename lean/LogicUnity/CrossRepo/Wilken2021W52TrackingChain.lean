import LogicUnity.CrossRepo.Wilken2021W51MaximalStep

namespace LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open Ordinal Order Set
open scoped Classical
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep

noncomputable section

def nextRows (r : Grid) : Option Grid :=
  let n := r.length
  (choose (rowAt r n).length (maxBase r n).value (lastEnd r n)).map (append r)

theorem nextRows_eq_ec (c : IndexChain) : nextRows c.rows = ec c := rfl

def run : ℕ → Grid → Option Grid
  | 0,r => some r
  | n+1,r => (nextRows r).bind (run n)

def Reaches (src dst : Grid) : Prop := ∃ n, run n src = some dst

private theorem nextRows_one {r s : Grid} (h : nextRows r = some s) :
    s.flatten.length = r.flatten.length + 1 := by
  unfold nextRows at h
  dsimp only at h
  generalize hx : choose (rowAt r r.length).length (maxBase r r.length).value
      (lastEnd r r.length) = x at h
  cases x with
  | none => simp at h
  | some t =>
    have e : append r t = s := by simpa using h
    rw [← e]
    by_cases hr : r=[]
    · subst r
      cases t <;> rfl
    · exact append_one hr t

theorem run_length {n : ℕ} {r s : Grid} (h : run n r = some s) :
    s.flatten.length = r.flatten.length + n := by
  induction n generalizing r with
  | zero =>
    have e : r=s := by simpa [run] using h
    simp [e]
  | succ n ih =>
    cases hr : nextRows r with
    | none => simp [run,hr] at h
    | some u =>
      have e : run n u = some s := by simpa [run,hr] using h
      rw [ih e,nextRows_one hr]
      omega

/-- For a specified destination, the reachability test requires exactly
one candidate iteration count, without invoking general termination. -/
theorem reaches_iff_run_exact (r s : Grid) :
    Reaches r s ↔ run (s.flatten.length-r.flatten.length) r = some s := by
  constructor
  · rintro ⟨n,h⟩
    have e := run_length h
    rwa [show s.flatten.length-r.flatten.length=n by omega]
  · exact fun h => ⟨_,h⟩

def BelowMu (r : Grid) (p : Pos) : Prop :=
  ∃ x y, entryAt r p.1 p.2 = some x ∧ entryAt r p.1 (p.2+1) = some y ∧
    y < segmentMu (tEnd x)

def GreatestBelowMu (r : Grid) (p : Pos) : Prop :=
  BelowMu r p ∧ ∀ q, BelowMu r q → toLex q ≤ toLex p

/-- The lexicographically last submaximal ν-step is selected before testing
χ and main-line reach. An earlier passing step cannot override it. -/
def CriticalAt (r : Grid) (p : Pos) : Prop :=
  GreatestBelowMu r p ∧
  chiExt (baseΩ (endpoint r (p.1+1) (p.2+1))) (endpoint r (p.1+1) (p.2+2)) = 1 ∧
  Reaches (indexPrefix r p.1 (p.2+1)) r

theorem critical_unique {r : Grid} {p q : Pos}
    (hp : CriticalAt r p) (hq : CriticalAt r q) : p=q :=
  toLex.injective (le_antisymm (hq.1.2 _ hp.1.1) (hp.1.2 _ hq.1.1))

def ProperPrefix (pre r : Grid) : Prop :=
  ∃ p : Pos, p ∈ dom r ∧ pre=indexPrefix r p.1 p.2 ∧ pre≠r

def TerminalGuard (r : Grid) : Prop :=
  (rowAt r r.length).length=1 →
    ∀ p, CriticalAt r p → endpoint r r.length 1 ≠ endpoint r (p.1+1) (p.2+1)

/-- Def. 3.69 as an inductive recognition judgment. Only the proper
nonempty prefixes are required as recursive premises. -/
inductive Tracking : IndexChain → Prop where
  | intro (c : IndexChain) (regular : KappaNuUpsilon c)
      (prefixes : ∀ p : IndexChain, ProperPrefix p.rows c.rows → Tracking p)
      (guard : TerminalGuard c.rows) : Tracking c

theorem tracking_iff (c : IndexChain) :
    Tracking c ↔ KappaNuUpsilon c ∧
      (∀ p : IndexChain, ProperPrefix p.rows c.rows → Tracking p) ∧ TerminalGuard c.rows := by
  constructor
  · intro h
    cases h with
    | intro _ a b g => exact ⟨a,b,g⟩
  · rintro ⟨a,b,g⟩
    exact .intro _ a b g

theorem tracking_prefix {c p : IndexChain} (h : Tracking c)
    (e : ProperPrefix p.rows c.rows) : Tracking p :=
  (tracking_iff c).1 h |>.2.1 p e

private abbrev E : O := ε_ ω
private theorem Eend : tEnd E = E :=
  tEnd_of_principal (principal_of_eps (omega0_opow_epsilon _)) (epsilon_pos _).ne'
private theorem E1 : (1:O) < E := one_lt_omega0.trans (omega0_lt_epsilon ω)
private theorem Ei : E < infOp 1 :=
  LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.eps_lt_inf ω le_rfl

theorem corrected_no_below (p : Pos) : ¬ BelowMu correctedSample p := by
  rintro ⟨x,y,hx,hy,lt⟩
  rcases p with ⟨i,j⟩
  cases i with
  | zero =>
    cases j with
    | zero =>
      have hx' : E=x := Option.some.inj hx
      have hy' : (ω:O)=y := Option.some.inj hy
      subst x
      subst y
      rw [Eend,segmentMu_one_of E1 Ei,
        LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.mu_band ω le_rfl] at lt
      exact (lt_irrefl _) lt
    | succ j =>
      have h : entryAt correctedSample 0 (j+1+1) = none := by
        change ([E,(ω:O)] : List O)[j+1+1]?=none
        exact List.getElem?_eq_none (by simp)
      rw [h] at hy
      contradiction
  | succ i =>
    cases i with
    | zero =>
      have h : entryAt correctedSample 1 (j+1) = none := by
        change ([E+1] : List O)[j+1]?=none
        exact List.getElem?_eq_none (by simp)
      rw [h] at hy
      contradiction
    | succ i =>
      have h : entryAt correctedSample (i+1+1) j = none := by
        have g : correctedSample[i+1+1]? = none := List.getElem?_eq_none (by simp [correctedSample])
        simp [entryAt,g]
      rw [h] at hx
      contradiction

theorem corrected_terminal_guard : TerminalGuard correctedSample := by
  intro _ p h
  exact (corrected_no_below p h.1.1).elim

theorem corrected_main_line_step : Reaches correctedStart.rows correctedSample := by
  refine ⟨1,?_⟩
  simp [run,nextRows_eq_ec,corrected_step]

private theorem initial_zero {r : Grid} {tail : List O} (h : firstRow r=E::tail) :
    initialSegment r=(0,0) := by
  unfold initialSegment firstVal
  rw [h]
  change ((upsilonSeg E).1,prefixLen (upsilonSeg E).1 (E::tail))=_
  rw [upsilonSeg_eq_zero_iff.2 (Ei.trans_eq upsilon_one.symm)]
  congr 1
  have f (n : ℕ) : [upsilon 1] <+: segPrefix 0 (n+1) := by
    induction n with
    | zero => simp [segPrefix]
    | succ n ih =>
      rw [segPrefix]
      obtain ⟨rest,eq⟩ := ih
      exact ⟨rest++_,by rw [← List.append_assoc,eq]⟩
  have p := (prefixLen_spec 0 (E::tail)).1
  cases e : prefixLen 0 (E::tail) with
  | zero => rfl
  | succ n =>
    rw [e] at p
    obtain ⟨u,eq⟩ := (f n).trans p
    exact False.elim ((Ei.trans_eq upsilon_one.symm).ne (List.cons.inj eq).1.symm)

private theorem unit_first {r : Grid} (seg : (initialSegment r).1=0) :
    (unit r 1).value=1 := by
  have h : ¬ (candidates r 1).Nonempty := by
    rintro ⟨b,h⟩
    have q : toLex (ofLex b) ∈ candidates r 1 := h
    obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 q
    omega
  rw [unit_virtual h,core_fallback_unit seg]

def correctedFirst : IndexChain := ⟨[[E]],by simp,by simp⟩

private theorem single_segmented {c : IndexChain} {tail : List O}
    (h : c.rows=[E::tail]) (pos : ∀ a∈tail, a≠0) : Segmented c := by
  have seg : initialSegment c.rows=(0,0) := initial_zero (by rw [h]; rfl)
  unfold Segmented
  dsimp only
  rw [seg,h]
  simp only [List.tail_cons,List.map_cons,assoc,List.map_nil,headSegments,
    List.pairwise_singleton]
  refine ⟨?_,?_,?_,?_,trivial,trivial⟩
  · rw [upsilon_zero]
    exact zero_le
  · rw [zero_add]; exact (Ei.trans_eq upsilon_one.symm).le
  · intro eq
    rw [upsilon_zero] at eq
    exact ((epsilon_pos _).ne' eq).elim
  · right
    intro row hr a ha
    have eq : row=E::tail := by simpa using hr
    rw [eq] at ha
    rcases List.mem_cons.1 ha with e | e
    · rw [e]; exact (epsilon_pos _).ne'
    · exact pos a e

private theorem correctedFirst_regular : KappaNuUpsilon correctedFirst := by
  refine ⟨?_,single_segmented rfl (by simp),?_,?_⟩
  · simp [NuRegularRows,correctedFirst]
  · intro i a b w
    have e : i=1 := by change i≤1 at b; omega
    subst i
    have notw : ¬ 1 < (rowAt correctedFirst.rows 1).length := by decide
    exact (notw w).elim
  · intro i a b
    change i<1 at b
    omega

private theorem correctedStart_regular : KappaNuUpsilon correctedStart := by
  refine ⟨?_,single_segmented rfl (by simp),?_,?_⟩
  · unfold NuRegularRows
    intro r m
    have e : r=[E,ω] := by simpa [correctedStart] using m
    subst r
    simp only [List.dropLast_cons_cons,List.dropLast_singleton,List.pairwise_singleton,
      List.isChain_cons_cons,List.isChain_singleton,and_true,true_and,NuEdge,Eend]
    refine ⟨omega0_opow_epsilon _,?_⟩
    rw [segmentMu_one_of E1 Ei,LogicUnity.CrossRepo.Wilken2021W28FirstEpsilonBand.mu_band ω le_rfl]
  · intro i a b _
    have e : i=1 := by change i≤1 at b; omega
    subst i
    rw [unit_first (congrArg Prod.fst (initial_zero (r := correctedStart.rows) rfl))]
    change 1 < tEnd E
    rw [Eend]
    exact E1
  · intro i a b
    change i<1 at b
    omega

private theorem correctedFinal_regular : KappaNuUpsilon correctedFinal := by
  have seg : initialSegment correctedFinal.rows=(0,0) := initial_zero rfl
  have hE1 : tEnd (E+1)=1 := (tEnd_add E one_ne_zero).trans tEnd_one
  have nextSeg : upsilonSeg (E+1)=(0,0) := by
    have ep : IsEps (infOp (1:O)) := opow_infOp (.inl rfl)
    have addP : IsPrincipal (· + ·) (infOp (1:O)) := principal_of_eps ep
    exact upsilonSeg_eq_zero_iff.2 ((addP Ei (lt_infOp (.inl rfl))).trans_eq upsilon_one.symm)
  have endSeg : upsilonSeg (1:O)=(0,0) :=
    upsilonSeg_eq_zero_iff.2 ((lt_infOp (.inl rfl)).trans_eq upsilon_one.symm)
  refine ⟨?_,?_,?_,?_⟩
  · intro r h
    change r ∈ [[E,ω],[E+1]] at h
    rcases List.mem_cons.1 h with e | e
    · subst r
      exact correctedStart_regular.1 _ (by simp [correctedStart])
    · have q : r=[E+1] := by simpa using e
      simp [q]
  · unfold Segmented
    dsimp only
    rw [seg]
    change upsilon 0≤E ∧ E≤upsilon (0+1) ∧
      (E=upsilon 0 → ∃ y, correctedFinal.rows=[[y]]) ∧
      (correctedFinal.rows=[[0]] ∨ ∀ row∈correctedFinal.rows, ∀ a∈row,a≠0) ∧
      ((0,0)::[upsilonSeg (E+1)]).Pairwise (fun a b => segLE b a) ∧
      ((0,0)::[upsilonSeg (tEnd (E+1))]).Pairwise (fun a b => segLE b a)
    rw [upsilon_zero,zero_add,nextSeg,hE1,endSeg]
    refine ⟨zero_le,(Ei.trans_eq upsilon_one.symm).le,fun e => ((epsilon_pos _).ne' e).elim,?_⟩
    have p : E+1 ≠ 0 := ((epsilon_pos ω).trans (lt_add_one E)).ne'
    simp [correctedFinal,correctedSample,(epsilon_pos ω).ne',segLE,p]
  · intro i a b w
    change i≤2 at b
    interval_cases i
    · rw [unit_first (congrArg Prod.fst seg)]
      change 1 < tEnd E
      rw [Eend]
      exact E1
    · have q : ¬ 1 < (rowAt correctedFinal.rows 2).length := by decide
      exact (q w).elim
  · intro i a b
    change i<2 at b
    have e : i=1 := by omega
    subst i
    exact ⟨corrected_next_cut.1,fun k _ => (corrected_next_cut.2 k).elim⟩

private theorem concrete_prefixes {p c : IndexChain}
    (h : ProperPrefix p.rows c.rows)
    (s : c.rows = correctedFirst.rows ∨ c.rows = correctedStart.rows ∨ c.rows = correctedFinal.rows) :
    p.rows=correctedFirst.rows ∧ c.rows≠correctedFirst.rows ∨
      p.rows=correctedStart.rows ∧ c.rows=correctedFinal.rows := by
  obtain ⟨⟨i,j⟩,m,e,ne⟩ := h
  change (entryAt c.rows i j).isSome=true at m
  have I : i < c.rows.length := by
    by_contra! ni
    have q : c.rows[i]?=none := List.getElem?_eq_none ni
    simp [entryAt,q] at m
  have J : j < (c.rows[i]?.getD []).length := by
    by_contra! nj
    cases F : c.rows[i]? with
    | none => simp [entryAt,F] at m
    | some row =>
      rw [F] at nj
      have q : row[j]?=none := List.getElem?_eq_none nj
      simp [entryAt,F,q] at m
  rcases s with eq|eq|eq
  · simp [eq,correctedFirst] at I
    subst i
    rw [eq] at J
    change j<1 at J
    have jz : j=0 := by omega
    subst j
    exact (ne (e.trans (by rw [eq]; rfl))).elim
  · rw [eq] at I J
    change i<1 at I
    have iz : i=0 := by omega
    subst i
    change j<2 at J
    interval_cases j
    · exact .inl ⟨e.trans (by rw [eq]; rfl),by rw [eq]; intro q; have k := congrArg (fun r : Grid => r.flatten.length) q; simp [correctedFirst,correctedStart] at k⟩
    · exact (ne (e.trans (by rw [eq]; rfl))).elim
  · rw [eq] at I J
    change i<2 at I
    interval_cases i
    · change j<2 at J
      interval_cases j
      · exact .inl ⟨e.trans (by rw [eq]; rfl),by rw [eq]; intro q; have k := congrArg (fun r : Grid => r.flatten.length) q; simp [correctedFirst,correctedFinal,correctedSample] at k⟩
      · exact .inr ⟨e.trans (by rw [eq]; rfl),eq⟩
    · change j<1 at J
      have jz : j=0 := by omega
      subst j
      exact (ne (e.trans (by rw [eq]; rfl))).elim

private theorem chain_eq {a b : IndexChain} (h : a.rows=b.rows) : a=b := by
  cases a
  cases b
  cases h
  rfl

theorem corrected_is_tracking : Tracking correctedFinal := by
  have first : Tracking correctedFirst := by
    refine .intro _ correctedFirst_regular ?_ ?_
    · intro p h
      rcases concrete_prefixes h (Or.inl rfl) with ⟨_,n⟩ | ⟨_,n⟩
      · exact (n rfl).elim
      · have bad : correctedFirst.rows ≠ correctedFinal.rows := by
          intro q
          have k := congrArg (fun r : Grid => r.flatten.length) q
          simp [correctedFirst,correctedFinal,correctedSample] at k
        exact (bad n).elim
    · intro _ p h
      have e : ¬ BelowMu correctedFirst.rows p := by
        rintro ⟨x,y,_,hy,_⟩
        rcases p with ⟨i,j⟩
        cases i with
        | zero =>
          have z : entryAt correctedFirst.rows 0 (j+1)=none := by
            change ([E] : List O)[j+1]?=none
            exact List.getElem?_eq_none (by simp)
          rw [z] at hy
          contradiction
        | succ i =>
          have z : correctedFirst.rows[i+1]? = none := List.getElem?_eq_none (by simp [correctedFirst])
          simp [entryAt,z] at hy
      exact (e h.1.1).elim
  have start : Tracking correctedStart := by
    refine .intro _ correctedStart_regular ?_ ?_
    · intro p h
      rcases concrete_prefixes h (Or.inr (Or.inl rfl)) with ⟨a,_⟩ | ⟨_,n⟩
      · rwa [chain_eq a]
      · have bad : correctedStart.rows ≠ correctedFinal.rows := by
          intro q
          have k := congrArg (fun r : Grid => r.flatten.length) q
          simp [correctedStart,correctedFinal,correctedSample] at k
        exact (bad n).elim
    · intro z
      have q : (rowAt correctedStart.rows correctedStart.rows.length).length≠1 := by decide
      exact (q z).elim
  refine .intro _ correctedFinal_regular ?_ corrected_terminal_guard
  intro p h
  rcases concrete_prefixes h (Or.inr (Or.inr rfl)) with ⟨a,_⟩ | ⟨a,_⟩
  · rwa [chain_eq a]
  · rwa [chain_eq a]

end
end LogicUnity.CrossRepo.Wilken2021W52TrackingChain

open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
#print axioms run_length
#print axioms reaches_iff_run_exact
#print axioms critical_unique
#print axioms tracking_iff
#print axioms tracking_prefix
#print axioms corrected_no_below
#print axioms corrected_terminal_guard
#print axioms corrected_main_line_step
#print axioms corrected_is_tracking
