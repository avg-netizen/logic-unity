import LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa
import LogicUnity.CrossRepo.Wilken2021W63TrackingDepth

namespace LogicUnity.CrossRepo.Wilken2021W70Q2TrackingCutoff
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W67Q2ArithmeticFixture
open LogicUnity.CrossRepo.Wilken2021W69LocalMultipleKappa

noncomputable section

private theorem D0 : 0< D := zero_lt_one.trans D_one
private theorem w20 : 0< w2 := opow_pos _ omega0_pos
private theorem Dend : tEnd D=D :=
  tEnd_of_principal (principal_of_eps D_eps) D0.ne'
private theorem w2end : tEnd w2=w2 := tEnd_of_principal (isPrincipal_add_omega0_opow _) w20.ne'
private theorem Dmu : segmentMu D=w2 := (segmentMu_one_of D_one D_inside).trans mu_D

def first : IndexChain := ⟨[[D]],by simp,by simp⟩
def anchor : IndexChain := ⟨[[D,w2]],by simp,by simp⟩
def multiple (n : ℕ) : O := D*((n+1:ℕ):O)
def branch (n : ℕ) : IndexChain := ⟨[[D,w2],[multiple n]],by simp,by simp⟩

private theorem multiple_pos (n : ℕ) : 0< multiple n :=
  mul_pos D0 (by exact_mod_cast Nat.zero_lt_succ n)

private theorem multiple_end (n : ℕ) : tEnd (multiple n)=D := by
  refine tEnd_eq (principal_of_eps D_eps) D0.ne' (c := n) ?_
  change D*((n+1:ℕ):O)=D*((n:O)+1)
  rw [Nat.cast_succ]

private theorem twoD_eq : D+D=D*((2:ℕ):O) := by
  rw [show ((2:ℕ):O)=1+1 by norm_num,mul_add,mul_one]

private theorem multiple_core {n : ℕ} (h : n≤1) : multiple n< infOp 1 := by
  have p : IsEps (infOp (1:O)) := opow_infOp (.inl rfl)
  have b : D+D< infOp 1 := principal_of_eps p D_inside D_inside
  have le : multiple n≤ D*((2:ℕ):O) := mul_le_mul_right (by exact_mod_cast (show n+1≤2 by omega)) _
  exact (le.trans_eq twoD_eq.symm).trans_lt b

private theorem zero_seg_D : upsilonSeg D=(0,0) :=
  upsilonSeg_eq_zero_iff.2 (D_inside.trans_eq upsilon_one.symm)

private theorem zero_initial {r : Grid} {tail : List O} (h : firstRow r=D::tail) :
    initialSegment r=(0,0) := by
  unfold initialSegment firstVal
  rw [h]
  change ((upsilonSeg D).1,prefixLen (upsilonSeg D).1 (D::tail))=_
  rw [zero_seg_D]
  congr 1
  have f (n : ℕ) : [upsilon 1] <+: segPrefix 0 (n+1) := by
    induction n with
    | zero => simp [segPrefix]
    | succ n ih =>
      rw [segPrefix]
      obtain ⟨rest,eq⟩ := ih
      exact ⟨rest++_,by rw [← List.append_assoc,eq]⟩
  have p := (prefixLen_spec 0 (D::tail)).1
  cases e : prefixLen 0 (D::tail) with
  | zero => rfl
  | succ n =>
    rw [e] at p
    obtain ⟨u,eq⟩ := (f n).trans p
    exact False.elim ((D_inside.trans_eq upsilon_one.symm).ne (List.cons.inj eq).1.symm)

private theorem unit_first_one {r : Grid} (s : (initialSegment r).1=0) :
    (unit r 1).value=1 := by
  have h : ¬ (candidates r 1).Nonempty := by
    rintro ⟨b,h⟩
    have q : toLex (ofLex b)∈candidates r 1 := h
    obtain ⟨_,_,lt,_,_⟩ := candidate_exact.1 q
    omega
  rw [unit_virtual h,core_fallback_unit s]

private theorem single_segment {c : IndexChain} {t : List O}
    (h : c.rows=[D::t]) (pos : ∀ x∈t, x≠0) : Segmented c := by
  have seg : initialSegment c.rows=(0,0) := zero_initial (by rw [h]; rfl)
  unfold Segmented
  dsimp only
  rw [seg,h]
  simp only [List.tail_cons,List.map_cons,assoc,List.map_nil,headSegments,List.pairwise_singleton]
  refine ⟨?_,?_,?_,?_,trivial,trivial⟩
  · rw [upsilon_zero]; exact zero_le
  · rw [zero_add]; exact (D_inside.trans_eq upsilon_one.symm).le
  · intro e
    rw [upsilon_zero] at e
    exact (D0.ne' e).elim
  · right
    intro row hr x hx
    have rEq : row=D::t := by simpa using hr
    rw [rEq] at hx
    rcases List.mem_cons.1 hx with e|e
    · exact e.symm ▸ D0.ne'
    · exact pos x e

private theorem first_regular : KappaNuUpsilon first := by
  refine ⟨by simp [NuRegularRows,first],single_segment rfl (by simp),?_,?_⟩
  · intro i a b h
    change i≤1 at b
    have e : i=1 := by omega
    subst i
    exact ((by decide : ¬ 1<(rowAt first.rows 1).length) h).elim
  · intro i a b
    change i<1 at b
    omega

private theorem anchor_nu : NuRegularRows anchor.rows := by
  intro r h
  have eq : r=[D,w2] := by simpa [anchor] using h
  subst r
  simp [NuEdge,Dend,Dmu,D_eps]

private theorem anchor_regular : KappaNuUpsilon anchor := by
  refine ⟨anchor_nu,single_segment rfl (by simp [w20.ne']),?_,?_⟩
  · intro i a b _
    change i≤1 at b
    have e : i=1 := by omega
    subst i
    rw [unit_first_one (congrArg Prod.fst (zero_initial (r:=anchor.rows) rfl))]
    change 1< tEnd D
    rw [Dend]
    exact D_one
  · intro i a b
    change i<1 at b
    omega

theorem critical_cut (n : ℕ) :
    critical (branch n).rows 1=D+D+1 := by
  have base : (maxBase (branch n).rows 1).value=D := by
    change (baseAt (branch n).rows 1 2).value=_
    rw [base_previous_column _ _ _ (by decide : 1<2)]
    exact Dend
  have l : lastEnd (branch n).rows 1=w2 := w2end
  have lam : segmentLambda D=D+D := by rw [segmentLambda_core D_inside,baseΩ_one,lambda_D]
  unfold critical
  rw [if_neg (by change ¬ 2≤1; decide : ¬ (rowAt (branch n).rows 1).length≤1),base,l,tailCritical,Dmu,
    if_neg (lt_irrefl _),lam]

theorem exact_cut (n : ℕ) : nth (branch n).rows 2 1 < critical (branch n).rows 1 ↔ n≤1 := by
  rw [critical_cut,Order.lt_add_one_iff,twoD_eq]
  change D*((n+1:ℕ):O)≤ D*((2:ℕ):O) ↔ _
  rw [mul_le_mul_iff_of_pos_left D0]
  norm_cast
  omega

private theorem branch_regular {n : ℕ} (hn : n≤1) : KappaNuUpsilon (branch n) := by
  have seg : initialSegment (branch n).rows=(0,0) := zero_initial rfl
  have head_seg : upsilonSeg (multiple n)=(0,0) :=
    upsilonSeg_eq_zero_iff.2 ((multiple_core hn).trans_eq upsilon_one.symm)
  have l : lastEnd (branch n).rows 1=w2 := w2end
  have b : (maxBase (branch n).rows 1).value=D := by
    change (baseAt (branch n).rows 1 2).value=_
    rw [base_previous_column _ _ _ (by decide : 1<2)]
    exact Dend
  refine ⟨?_,?_,?_,?_⟩
  · intro row m
    change row ∈ [[D,w2],[multiple n]] at m
    rcases List.mem_cons.1 m with e | e
    · subst row
      exact anchor_nu _ (by simp [anchor])
    · have q : row=[multiple n] := by simpa using e
      simp [q]
  · unfold Segmented
    dsimp only
    rw [seg]
    change upsilon 0≤ D ∧ D≤ upsilon (0+1) ∧
      (D=upsilon 0 → ∃ y, (branch n).rows=[[y]]) ∧
      ((branch n).rows=[[0]] ∨ ∀ row∈(branch n).rows, ∀ x∈row,x≠0) ∧
      ((0,0)::[upsilonSeg (multiple n)]).Pairwise (fun a b => segLE b a) ∧
      ((0,0)::[upsilonSeg (tEnd (multiple n))]).Pairwise (fun a b => segLE b a)
    rw [upsilon_zero,zero_add,head_seg,multiple_end,zero_seg_D]
    refine ⟨zero_le,(D_inside.trans_eq upsilon_one.symm).le,fun e => (D0.ne' e).elim,?_⟩
    simp [branch,D0.ne',w20.ne',(multiple_pos n).ne',segLE]
  · intro i lo hi w
    change i≤2 at hi
    interval_cases i
    · rw [unit_first_one (congrArg Prod.fst seg)]
      change 1< tEnd D
      rw [Dend]
      exact D_one
    · exact ((by change ¬ 1<1; decide : ¬ 1<(rowAt (branch n).rows 2).length) w).elim
  · intro i lo hi
    change i<2 at hi
    have e : i=1 := by omega
    subst i
    refine ⟨(exact_cut _).2 hn,?_⟩
    rw [b,l]
    exact fun h => (omega2_below_D.not_gt h).elim

private theorem no_submax {g : Grid} (h : g=first.rows ∨ g=anchor.rows ∨ ∃ n, g=(branch n).rows)
    (p : ℕ × ℕ) : ¬ BelowMu g p := by
  rintro ⟨x,y,xx,yy,lt⟩
  rcases p with ⟨i,j⟩
  have I : i< g.length := by
    by_contra! h
    simp [entryAt,List.getElem?_eq_none h] at xx
  have J : j+1<(g[i]?.getD []).length := by
    by_contra! h
    cases q : g[i]? with
    | none => simp [entryAt,q] at yy
    | some row =>
      rw [q] at h
      have z : row[j+1]?=none := List.getElem?_eq_none h
      simp [entryAt,q,z] at yy
  rcases h with e|e|⟨n,e⟩
  · rw [e] at I J
    change i<1 at I
    have iz : i=0 := by omega
    subst i
    change j+1<1 at J
    omega
  · rw [e] at I J xx yy
    change i<1 at I
    have iz : i=0 := by omega
    subst i
    change j+1<2 at J
    have jz : j=0 := by omega
    subst j
    have xz : D=x := Option.some.inj xx
    have yz : w2=y := Option.some.inj yy
    rw [← xz,← yz,Dend,Dmu] at lt
    exact (lt_irrefl _) lt
  · rw [e] at I J xx yy
    change i<2 at I
    interval_cases i
    · change j+1<2 at J
      have jz : j=0 := by omega
      subst j
      have xz : D=x := Option.some.inj xx
      have yz : w2=y := Option.some.inj yy
      rw [← xz,← yz,Dend,Dmu] at lt
      exact (lt_irrefl _) lt
    · change j+1<1 at J
      omega

private theorem all_prefix_cases {g q : Grid}
    (h : g=first.rows ∨ g=anchor.rows ∨ ∃ n, g=(branch n).rows)
    (pref : ProperPrefix q g) :
    (q=first.rows ∧ g≠first.rows) ∨ (q=anchor.rows ∧ ∃ n, g=(branch n).rows) := by
  obtain ⟨⟨i,j⟩,m,e,nq⟩ := pref
  change (entryAt g i j).isSome=true at m
  have I : i< g.length := by
    by_contra! k
    simp [entryAt,List.getElem?_eq_none k] at m
  have J : j<(g[i]?.getD []).length := by
    by_contra! h
    cases qg : g[i]? with
    | none => simp [entryAt,qg] at m
    | some row =>
      rw [qg] at h
      have z : row[j]?=none := List.getElem?_eq_none h
      simp [entryAt,qg,z] at m
  rcases h with eq|eq|⟨n,eq⟩
  · rw [eq] at I J e nq
    change i<1 at I
    have iz : i=0 := by omega
    subst i
    change j<1 at J
    have jz : j=0 := by omega
    subst j
    exact (nq e).elim
  · rw [eq] at I J e nq ⊢
    change i<1 at I
    have iz : i=0 := by omega
    subst i
    change j<2 at J
    interval_cases j
    · exact .inl ⟨e,by intro h; have q := congrArg (fun r : Grid => r.flatten.length) h; simp [anchor,first] at q⟩
    · exact (nq e).elim
  · rw [eq] at I J e nq ⊢
    change i<2 at I
    interval_cases i
    · change j<2 at J
      interval_cases j
      · exact .inl ⟨e,by intro h; have q := congrArg (fun r : Grid => r.flatten.length) h; simp [first,branch] at q⟩
      · exact .inr ⟨e,n,rfl⟩
    · change j<1 at J
      have jz : j=0 := by omega
      subst j
      exact (nq e).elim

private theorem chain_eq {a b : IndexChain} (h : a.rows=b.rows) : a=b := by
  cases a
  cases b
  cases h
  rfl

private theorem guard {g : Grid}
    (h : g=first.rows ∨ g=anchor.rows ∨ ∃ n, g=(branch n).rows) : TerminalGuard g :=
  fun _ p h' => (no_submax h p h'.1.1).elim

theorem valid_first : LogicUnity.CrossRepo.Wilken2021W52TrackingChain.Tracking first := by
  refine .intro _ first_regular ?_ (guard (.inl rfl))
  intro p h
  rcases all_prefix_cases (.inl rfl) h with ⟨_,n⟩ | ⟨_,⟨n,q⟩⟩
  · exact (n rfl).elim
  · have k := congrArg List.length q
    simp [first,branch] at k

theorem valid_anchor : LogicUnity.CrossRepo.Wilken2021W52TrackingChain.Tracking anchor := by
  refine .intro _ anchor_regular ?_ (guard (.inr (.inl rfl)))
  intro p h
  rcases all_prefix_cases (.inr (.inl rfl)) h with ⟨a,_⟩ | ⟨_,⟨n,q⟩⟩
  · rw [chain_eq a]
    exact valid_first
  · have k := congrArg List.length q
    simp [anchor,branch] at k

theorem q2_tracking_iff (n : ℕ) :
    LogicUnity.CrossRepo.Wilken2021W52TrackingChain.Tracking (branch n) ↔ n≤1 := by
  constructor
  · intro h
    have Q := (tracking_iff _).1 h
    exact (exact_cut n).1 ((Q.1.2.2.2 1 le_rfl (by change 1<2; decide)).1)
  · intro h
    refine .intro _ (branch_regular h) ?_ (guard (.inr (.inr ⟨n,rfl⟩)))
    intro p q
    rcases all_prefix_cases (.inr (.inr ⟨n,rfl⟩)) q with ⟨a,_⟩ | ⟨a,_⟩
    · rw [chain_eq a]
      exact valid_first
    · rw [chain_eq a]
      exact valid_anchor

theorem q2_branch_unit (n : ℕ) :
    (unit (branch n).rows 2).address=(1,1) ∧ (unit (branch n).rows 2).value=D := by
  have head : endpoint (branch n).rows 2 1=D := multiple_end n
  have root : endpoint (branch n).rows 1 1=D := Dend
  have q0 : Eligible (branch n).rows 2 (0,0) := by
    refine ⟨[D,w2],rfl,by decide,by decide,?_⟩
    change endpoint (branch n).rows 1 1≤endpoint (branch n).rows 2 1
    rw [head,root]
  have c : (candidates (branch n).rows 2).Nonempty := ⟨_,candidate_exact.2 q0⟩
  obtain ⟨a,⟨row,h,ar,ac,_⟩,_,addr,val⟩ := unit_max c
  have az : a.1=0 := by omega
  have e : row=[D,w2] := by
    rw [az] at h
    exact (Option.some.inj h).symm
  rw [e] at ac
  have ac' : a.2+1<2 := ac
  have bz : a.2=0 := by omega
  rw [az,bz] at addr val
  exact ⟨addr,val.trans root⟩

end
end LogicUnity.CrossRepo.Wilken2021W70Q2TrackingCutoff

open LogicUnity.CrossRepo.Wilken2021W70Q2TrackingCutoff
#print axioms critical_cut
#print axioms exact_cut
#print axioms valid_first
#print axioms valid_anchor
#print axioms q2_tracking_iff
#print axioms q2_branch_unit
