import LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit

namespace LogicUnity.CrossRepo.Wilken2021W168AssociatedAddressUniqueness
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W54TrackingEvaluation
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W86CanonicalTrackingOperators
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W98RecursiveEmptyScopeKappa
open LogicUnity.CrossRepo.Wilken2021W117RetainedVirtualAnchor
open LogicUnity.CrossRepo.Wilken2021W119ActualScopeMeasure
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W165HeadKappaAgreement
open LogicUnity.CrossRepo.Wilken2021W166AssociatedSequenceRecovery
open LogicUnity.CrossRepo.Wilken2021W167StrictEpsilonExit
noncomputable section

def GoodCell (g : Grid) (p : Pos) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ g.length ∧ 1 ≤ p.2 ∧ p.2 ≤ (rowAt g p.1).length ∧
  (unit g p.1).value < endpoint g p.1 1 ∧ IsEps (endpoint g p.1 1) ∧
  1 < endpoint g p.1 p.2

def refs (g : Grid) (p : Pos) : List O := rs g p.1 p.2
def stem (g : Grid) (p : Pos) : List O := rs g p.1 (p.2-1)
def valueOf (g : Grid) (p : Pos) : O := endpoint g p.1 p.2

theorem refs_snoc {g : Grid} {p : Pos} (P : GoodCell g p) :
    refs g p=stem g p++[valueOf g p] := rs_append P.1 P.2.2.1 P.2.2.2.1

theorem nonfinal_good {c : IndexChain} (G : GuardedRegular c) {i j : ℕ}
    (il : 1 ≤ i) (ih : i ≤ c.rows.length) (jl : 1 ≤ j) (jh : j < (rowAt c.rows i).length) :
    GoodCell c.rows (i,j) := by
  have x := (edge_current G.1.1 il ih jl jh).1
  have h := (edge_current G.1.1 il ih le_rfl (by omega : 1 < (rowAt c.rows i).length)).1
  exact ⟨il,ih,jl,jh.le,G.1.2.2.1 i il ih (by omega),h,one_lt_of_eps x⟩

private theorem rs_base (g : Grid) {i : ℕ} (I : 1 ≤ i) (j : ℕ) :
    rs g i j=rs g i 0++rowRefs g i j := by
  by_cases E : (unit g i).address.2=0
  · rw [rs_virtual _ I j E,rs_virtual _ I 0 E]; simp [rowRefs]
  · rw [rs_named _ I j E,rs_named _ I 0 E]; simp [rowRefs]

theorem head_mem_refs {g : Grid} {i j : ℕ} (il : 1 ≤ i) (jl : 1 ≤ j)
    (jh : j ≤ (rowAt g i).length) : endpoint g i 1∈rs g i j := by
  rw [rs_base _ il]
  apply List.mem_append_right
  unfold rowRefs endpoint
  rw [Wilken2021W131NuRegularityPreservation.nth_head]
  cases R : rowAt g i with
  | nil => rw [R] at jh; simp at jh; omega
  | cons x r =>
    cases j with
    | zero => omega
    | succ j => simp [headVal]

inductive Parent (g : Grid) (p : Pos) : Prop
  | column (h : 1 < p.2) : Parent g p
  | named (h : p.2=1) (q : Pos) (Q : Eligible g p.1 q)
      (address : (unit g p.1).address=(q.1+1,q.2+1))
      (unitValue : (unit g p.1).value=endpoint g (q.1+1) (q.2+1))
      (maximal : ∀ b, Eligible g p.1 b → toLex b ≤ toLex q) : Parent g p
  | virtual (h : p.2=1) (V : ∀ b, ¬ Eligible g p.1 b)
      (R : ∀ x∈stem g p,x∈range upsilon) : Parent g p

theorem parent_view (g : Grid) (p : Pos) (P : GoodCell g p) : Parent g p := by
  by_cases col : 1 < p.2
  · exact .column col
  have eq : p.2=1 := by have := P.2.2.1; omega
  by_cases H : (candidates g p.1).Nonempty
  · obtain ⟨q,Q,Max,E,V⟩ := unit_max H
    exact .named eq q Q E V Max
  · have no : ∀ b, ¬ Eligible g p.1 b := fun b B => H ⟨_,candidate_exact.2 B⟩
    let z := p.1-1
    have zi : z+1=p.1 := by have := P.1; dsimp [z]; omega
    have U : ∀ x∈rs g p.1 0,x∈range upsilon := by
      rw [← zi]
      have V : rs g (z+1) 0=virtualAt g z := by
        rw [rs_virtual _ (by omega) 0]
        · simp [rowRefs,virtualAt]
        · rw [zi,unit_virtual H]; exact fallback_zero_column _ _
      rw [V]
      exact virtual_roots _ _
    exact .virtual eq no (by simpa [stem,eq] using U)

theorem named_parent_data {c : IndexChain} (G : GuardedRegular c) {p q : Pos}
    (P : GoodCell c.rows p) (eq : p.2=1) (Q : Eligible c.rows p.1 q)
    (A : (unit c.rows p.1).address=(q.1+1,q.2+1)) :
    GoodCell c.rows (q.1+1,q.2+1) ∧ stem c.rows p=refs c.rows (q.1+1,q.2+1) := by
  obtain ⟨r,R,I,J,_⟩ := Q
  have row : rowAt c.rows (q.1+1)=r := by simp [rowAt,R]
  refine ⟨nonfinal_good G (by omega) (I.le.trans P.2.1) (by omega) (row.symm ▸ J),?_⟩
  unfold stem refs
  rw [eq,rs_named _ P.1 0 (by simp [A]),A]
  simp [rowRefs]

private theorem endpoint_le_next_or_wide {c : IndexChain} (G : GuardedRegular c)
    {i k : ℕ} (il : 1 ≤ i) (ik : i ≤ k) (kh : k ≤ c.rows.length) :
    endpoint c.rows k 1 ≤ endpoint c.rows i 1 ∨
      ∃ h, i≤h ∧ h<k ∧ 1 < (rowAt c.rows h).length ∧ endpoint c.rows h 1≤endpoint c.rows i 1 := by
  induction k,ik using Nat.le_induction with
  | base => exact .inl le_rfl
  | succ k ik ih =>
    rcases ih (k.le_succ.trans kh) with H | ⟨h,ih,hl,hw,he⟩
    · by_cases W : 1 < (rowAt c.rows k).length
      · exact .inr ⟨k,ik,k.lt_succ_self,W,H⟩
      · exact .inl ((singleton_endpoint_nonincrease G.1.1 G.1.2.2 (il.trans ik)
          (k.lt_succ_self.trans_le kh) (le_of_not_gt W)).trans H)
    · exact .inr ⟨h,ih,hl.trans k.lt_succ_self,hw,he⟩

private theorem wide_is_candidate {g : Grid} {i k : ℕ} (il : 1 ≤ i) (ik : i < k) (kh : k ≤ g.length)
    (W : 1 < (rowAt g i).length) (E : endpoint g i 1≤endpoint g k 1) :
    Eligible g k (i-1,0) := by
  have R := row_lookup il (ik.le.trans kh)
  have S : i-1+1=i := by omega
  exact ⟨_,R,by simpa [S] using ik,W,by simpa [S] using E⟩

private theorem later_eligible_after_exit {c : IndexChain} (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {i k : ℕ} (il : 1 ≤ i) (ik : i < k) (kh : k ≤ c.rows.length)
    (ep : IsEps (lastEnd c.rows i)) (up : (maxBase c.rows i).value < lastEnd c.rows i)
    (same : endpoint c.rows k 1=lastEnd c.rows i) :
    ∃ b, Eligible c.rows k b ∧ i≤b.1 := by
  have D := actual_epsilon_exit G nz il (ik.trans_le kh) ep up
  rcases endpoint_le_next_or_wide G (i := i+1) (k := k) (by omega) (by omega) kh with d | ⟨h,ih,hk,W,Q⟩
  · exact ((d.trans_lt D).ne same).elim
  · have H := wide_is_candidate (by omega : 1 ≤ h) hk kh W ((Q.trans D.le).trans_eq same.symm)
    exact ⟨_,H,by omega⟩

private theorem later_eligible_same_head {c : IndexChain} (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {i k : ℕ} (ik : i < k) (kh : k ≤ c.rows.length) (P : GoodCell c.rows (i,1))
    (same : endpoint c.rows k 1=endpoint c.rows i 1) :
    ∃ b, Eligible c.rows k b ∧ i≤b.1+1 := by
  by_cases W : 1 < (rowAt c.rows i).length
  · exact ⟨_,wide_is_candidate P.1 ik kh W same.ge,by have := P.1; omega⟩
  · have R : rowAt c.rows i∈c.rows := List.mem_of_getElem? (row_lookup P.1 P.2.1)
    have rn := c.nonemptyRow _ R
    have one : (rowAt c.rows i).length=1 := by have l := List.length_pos_iff.2 rn; omega
    obtain ⟨u,q,H⟩ := List.exists_cons_of_ne_nil rn
    have e : q=[] := by rw [H] at one; simpa using one
    have b : lastEnd c.rows i=endpoint c.rows i 1 := by
      unfold lastEnd endpoint
      rw [Wilken2021W131NuRegularityPreservation.nth_head,H,e]
      rfl
    have A : (maxBase c.rows i).value=(unit c.rows i).value := by change (baseAt c.rows i (rowAt c.rows i).length).value=_; rw [one]; rfl
    obtain ⟨t,T,U⟩ := later_eligible_after_exit G nz P.1 ik kh (b.symm ▸ P.2.2.2.2.2.1)
      (by rw [A,b]; exact P.2.2.2.2.1) (same.trans b.symm)
    exact ⟨t,T,by omega⟩

private theorem make_eligible {g : Grid} {p : Pos} {k : ℕ} (P : GoodCell g p)
    (nf : p.2 < (rowAt g p.1).length) (order : p.1 < k)
    (v : valueOf g p ≤ endpoint g k 1) :
    Eligible g k (p.1-1,p.2-1) := by
  have A : p.1-1+1=p.1 := by have := P.1; omega
  have B : p.2-1+1=p.2 := by have := P.2.2.1; omega
  exact ⟨_,row_lookup P.1 P.2.1,by simpa [A] using order,by simpa [B] using nf,
    by simpa [A,B,valueOf] using v⟩

private theorem selected_base_upper {c : IndexChain} (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {p : Pos} (P : GoodCell c.rows p) :
    ∀ x∈rs c.rows p.1 0, x≤(unit c.rows p.1).value := by
  obtain ⟨l,L,A⟩ := ((refs_admissibility c G.1 G.2.1 p.1 P.1 P.2.1).1).1
  have Q := good_regular c G.1 nz
  have R : rowAt c.rows p.1∈c.rows := List.mem_of_getElem? (row_lookup P.1 P.2.1)
  have b : 1 ≤ (rowAt c.rows p.1).length := P.2.2.1.trans P.2.2.2.1
  have M : nth c.rows p.1 1∈rowAt c.rows p.1 := by
    rw [nth_current P.1 P.2.1 le_rfl b]; exact List.getElem_mem _
  have ct : endpoint c.rows p.1 1 < ω₁ :=
    (tEnd_le (Q.pos _ R _ M)).trans_lt (G.2.2 _ R _ M)
  have le := unit_le_head G T nz (i := p.1-1) (by have := P.2.1; have := P.1; omega)
  have E : p.1-1+1=p.1 := by have := P.1; omega
  rw [E] at le
  obtain ⟨D,s,K,V,B,_⟩ := realize_anchor L A (le.trans_lt ct)
  intro x xm
  exact (fullrefs_le_base K (V.symm ▸ xm)).trans_eq B

private theorem stem_root_bound {c : IndexChain} (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {p : Pos} (P : GoodCell c.rows p) (one : p.2=1) :
    ∀ x∈stem c.rows p,x < valueOf c.rows p := by
  intro x xm
  have m : x∈rs c.rows p.1 0 := by simpa [stem,one] using xm
  exact ((selected_base_upper G T nz P x m).trans_lt P.2.2.2.2.1).trans_eq
    (by simp [valueOf,one])

private theorem later_eligible_same_endpoint {c : IndexChain} (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {p q : Pos} (P : GoodCell c.rows p) (Q : GoodCell c.rows q) (less : p.1 < q.1)
    (col : 1 < p.2) (head : q.2=1) (values : valueOf c.rows p=valueOf c.rows q)
    (ep : IsEps (valueOf c.rows p))
    (above : endpoint c.rows p.1 (p.2-1) < valueOf c.rows p) :
    ∃ b, Eligible c.rows q.1 b ∧ toLex (p.1-1,p.2-2) < toLex b := by
  have xq : endpoint c.rows q.1 1=valueOf c.rows p := by simpa [valueOf,head] using values.symm
  by_cases nf : p.2 < (rowAt c.rows p.1).length
  · refine ⟨_,make_eligible P nf less xq.ge,Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl,?_⟩)⟩
    change p.2-2<p.2-1
    omega
  · have last : p.2=(rowAt c.rows p.1).length := le_antisymm P.2.2.2.1 (le_of_not_gt nf)
    have W : 1 < (rowAt c.rows p.1).length := col.trans_eq last
    have end_eq : lastEnd c.rows p.1=valueOf c.rows p := by
      unfold lastEnd valueOf endpoint
      rw [nth_current P.1 P.2.1 P.2.2.1 P.2.2.2.1,List.getLastD_eq_getLast?,
        List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (zero_lt_one.trans W)),List.getLast_eq_getElem]
      congr 1
      simp only [Option.getD_some]
      congr 1
      exact (congrArg (fun n : ℕ => n-1) last).symm
    have A : (maxBase c.rows p.1).value=endpoint c.rows p.1 (p.2-1) := by
      change (baseAt c.rows p.1 (rowAt c.rows p.1).length).value=_
      rw [base_previous_column _ _ _ W,← last]
    obtain ⟨b,B,D⟩ := later_eligible_after_exit G nz P.1 less Q.2.1
      (end_eq.symm ▸ ep) (by rw [A,end_eq]; exact above) (xq.trans end_eq.symm)
    exact ⟨b,B,Prod.Lex.toLex_lt_toLex.2 (.inl (by have := P.1; omega))⟩

def NamedData (g : Grid) (p a : Pos) : Prop :=
  GoodCell g a ∧ a.2 < (rowAt g a.1).length ∧ stem g p=refs g a ∧
    ((1 < p.2 ∧ a=(p.1,p.2-1)) ∨
     (p.2=1 ∧ a.1 < p.1 ∧ valueOf g a=(unit g p.1).value ∧
       ∀ b, Eligible g p.1 b → toLex b ≤ toLex (a.1-1,a.2-1)))

def VirtualData (g : Grid) (p : Pos) : Prop :=
  p.2=1 ∧ (∀ b, ¬ Eligible g p.1 b) ∧ ∀ x∈stem g p,x∈range upsilon

theorem parent_data (c : IndexChain) (G : GuardedRegular c) {p : Pos} (P : GoodCell c.rows p) :
    (∃ a, NamedData c.rows p a) ∨ VirtualData c.rows p := by
  rcases parent_view c.rows p P with col | ⟨eq,q,Q,A,B,Max⟩ | ⟨eq,V,R⟩
  · have nf : p.2-1 < (rowAt c.rows p.1).length := by have := P.2.2.2.1; omega
    exact .inl ⟨(p.1,p.2-1),nonfinal_good G P.1 P.2.1 (by omega) nf,nf,rfl,.inl ⟨col,rfl⟩⟩
  · obtain ⟨N,E⟩ := named_parent_data G P eq Q A
    have Q₀ := Q
    obtain ⟨r,R,I,J,H⟩ := Q
    have nf : q.2+1 < (rowAt c.rows (q.1+1)).length := by simp [rowAt,R,J]
    exact .inl ⟨(q.1+1,q.2+1),N,nf,E,.inr ⟨eq,I,B.symm,by simpa using Max⟩⟩
  · exact .inr ⟨eq,V,R⟩

private theorem parent_length {g : Grid} {p a : Pos} (P : GoodCell g p) (A : NamedData g p a) :
    (refs g a).length < (refs g p).length := by
  rw [refs_snoc P,A.2.2.1,List.length_append,List.length_singleton]
  omega

private theorem length_same_row {g : Grid} {p q : Pos} (P : GoodCell g p) (Q : GoodCell g q)
    (e : p.1=q.1) (E : refs g p=refs g q) : p.2=q.2 := by
  unfold refs at E
  rw [rs_base _ P.1,rs_base _ Q.1,e] at E
  have h := congrArg List.length E
  simp only [List.length_append,rowRefs,List.length_map,List.length_take] at h
  have pp := P.2.2.2.1
  rw [e] at pp
  rw [min_eq_left pp,min_eq_left Q.2.2.2.1] at h
  omega

private theorem virtual_earlier_named_later_absurd {c : IndexChain} (G : GuardedRegular c)
    (nz : c.rows≠[[0]]) {p q b : Pos} (P : GoodCell c.rows p) (Q : GoodCell c.rows q)
    (less : p.1 < q.1) (V : VirtualData c.rows p) (B : NamedData c.rows q b)
    (same : valueOf c.rows p=valueOf c.rows q) (E : stem c.rows p=stem c.rows q) :
    False := by
  have R : stem c.rows p=refs c.rows b := E.trans B.2.2.1
  rcases lt_trichotomy b.1 p.1 with lo | eq | hi
  · rcases B.2.2.2 with ⟨_,bq⟩ | ⟨qh,bq,bv,_⟩
    · have a := congrArg Prod.fst bq
      simp at a
      omega
    · apply V.2.1 (b.1-1,b.2-1)
      apply make_eligible B.1 B.2.1 lo
      have bound := Q.2.2.2.2.1.le
      rw [← bv] at bound
      exact bound.trans_eq (by simpa [valueOf,V.1,qh] using same.symm)
  · have se : stem c.rows p=rs c.rows p.1 0 := by simp [stem,V.1]
    unfold refs at R
    rw [se,rs_base _ B.1.1,eq] at R
    have h := congrArg List.length R
    have L : (rowRefs c.rows p.1 b.2).length=b.2 := by
      have u := B.1.2.2.2.1
      rw [eq] at u
      simp [rowRefs,min_eq_left u]
    rw [List.length_append,L] at h
    have := B.1.2.2.1
    omega
  · have bh := head_mem_refs (g := c.rows) B.1.1 B.1.2.2.1 B.1.2.2.2.1
    have nr := later_wide_head_nonroot c G.1 G.2.1 nz (i := b.1)
      (P.1.trans_lt hi) B.1.2.1 (B.1.2.2.1.trans_lt B.2.1)
    exact nr (V.2.2 _ (R.symm ▸ bh))

private theorem named_earlier_virtual_later_absurd {c : IndexChain} (G : GuardedRegular c)
    (T : Tracking c) (nz : c.rows≠[[0]]) {p q a : Pos} (P : GoodCell c.rows p) (Q : GoodCell c.rows q)
    (less : p.1 < q.1) (A : NamedData c.rows p a) (V : VirtualData c.rows q)
    (same : valueOf c.rows p=valueOf c.rows q) (E : stem c.rows p=stem c.rows q) :
    False := by
  have m : valueOf c.rows a∈refs c.rows a := by rw [refs_snoc A.1]; simp
  have am : valueOf c.rows a∈stem c.rows q := (A.2.2.1.symm.trans E) ▸ m
  have ax := stem_root_bound G T nz Q V.1 _ am
  rcases A.2.2.2 with ⟨col,ac⟩ | ⟨one,_,_,_⟩
  · exact V.2.1 (a.1-1,a.2-1) (make_eligible A.1 A.2.1 (by rw [ac]; exact less)
      (by simpa [valueOf,V.1] using ax.le))
  · obtain ⟨b,B,_⟩ := later_eligible_same_head G nz less Q.2.1 (by simpa [GoodCell,one] using P)
      (by simpa [valueOf,V.1,one] using same.symm)
    exact V.2.1 _ B

private theorem same_named_parent_absurd {c : IndexChain} (G : GuardedRegular c) (nz : c.rows≠[[0]])
    {p q a : Pos} (P : GoodCell c.rows p) (Q : GoodCell c.rows q) (less : p.1 < q.1)
    (A : NamedData c.rows p a) (B : NamedData c.rows q a) (same : valueOf c.rows p=valueOf c.rows q) :
    False := by
  have a_le : a.1 ≤ p.1 := by
    rcases A.2.2.2 with ⟨_,ac⟩ | ⟨_,r,_,_⟩
    · exact (congrArg Prod.fst ac).le
    · exact r.le
  rcases B.2.2.2 with ⟨_,bc⟩ | ⟨qh,_,bv,Max⟩
  · have e := congrArg Prod.fst bc
    simp at e
    omega
  · rcases A.2.2.2 with ⟨col,ac⟩ | ⟨ph,pb,_,_⟩
    · have bx : valueOf c.rows a < valueOf c.rows q := by
        rw [bv,valueOf,qh]; exact Q.2.2.2.2.1
      have ep : IsEps (valueOf c.rows p) := by rw [same,valueOf,qh]; exact Q.2.2.2.2.2.1
      have above : endpoint c.rows p.1 (p.2-1) < valueOf c.rows p := by
        rw [same]; simpa [ac,valueOf] using bx
      obtain ⟨w,W,U⟩ := later_eligible_same_endpoint G nz P Q less col qh same ep above
      have V := Max w W
      rw [ac] at V
      have eq : p.2-1-1=p.2-2 := by omega
      exact U.not_ge (by simpa only [eq] using V)
    · obtain ⟨w,W,U⟩ := later_eligible_same_head G nz less Q.2.1 (by simpa [GoodCell,ph] using P)
        (by simpa [valueOf,ph,qh] using same.symm)
      have m : toLex (a.1-1,a.2-1) < toLex w := Prod.Lex.toLex_lt_toLex.2 (.inl (by have := A.1.1; omega))
      exact m.not_ge (Max w W)

theorem associated_refs_unique (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {p q : Pos} (P : GoodCell c.rows p) (Q : GoodCell c.rows q)
    (E : refs c.rows p=refs c.rows q) : p=q := by
  have aux (n : ℕ) : ∀ (p q : Pos), (refs c.rows p).length=n → GoodCell c.rows p → GoodCell c.rows q →
      refs c.rows p=refs c.rows q → p=q := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p q pn P Q E
      have orient (u v : Pos) (un : (refs c.rows u).length=n) (U : GoodCell c.rows u)
          (V : GoodCell c.rows v) (lt : u.1 < v.1) (e : refs c.rows u=refs c.rows v) : False := by
        rw [refs_snoc U,refs_snoc V] at e
        obtain ⟨se,val⟩ := List.append_singleton_inj.1 e
        rcases parent_data c G U with ⟨a,A⟩ | A <;> rcases parent_data c G V with ⟨b,B⟩ | B
        · have refs_eq := A.2.2.1.symm.trans (se.trans B.2.2.1)
          have L := parent_length U A
          rw [un] at L
          have eq := ih _ L a b rfl A.1 B.1 refs_eq
          exact same_named_parent_absurd G nz U V lt A (eq.symm ▸ B) val
        · exact named_earlier_virtual_later_absurd G T nz U V lt A B val se
        · exact virtual_earlier_named_later_absurd G nz U V lt A B val se
        · obtain ⟨b,B',_⟩ := later_eligible_same_head G nz lt V.2.1 (by simpa [GoodCell,A.1] using U)
            (by simpa [valueOf,A.1,B.1] using val.symm)
          exact B.2.1 b B'
      rcases lt_trichotomy p.1 q.1 with h | h | h
      · exact (orient p q pn P Q h E).elim
      · exact Prod.ext h (length_same_row P Q h E)
      · exact (orient q p ((congrArg List.length E).symm.trans pn) Q P h E.symm).elim
  exact aux _ p q rfl P Q E

theorem associated_sequence_unique (c : IndexChain) (G : GuardedRegular c) (T : Tracking c)
    (nz : c.rows≠[[0]]) {p q : Pos} (P : GoodCell c.rows p) (Q : GoodCell c.rows q)
    (E : tsExt (tailValue fixedOps c.rows p.1 p.2)=tsExt (tailValue fixedOps c.rows q.1 q.2)) :
    p=q := by
  have recover (a : Pos) (A : GoodCell c.rows a) :
      tsExt (tailValue fixedOps c.rows a.1 a.2)=refs c.rows a := by
    by_cases h : a.2=1
    · have row : a.1-1+1=a.1 := by have := A.1; omega
      have e := recover_head_sequence c G T nz (i := a.1-1)
        (by have := A.1; have := A.2.1; omega) (by rw [row]; exact .inr ⟨A.2.2.2.2.1,A.2.2.2.2.2.1⟩)
      simpa [row,refs,h] using e
    · have J : a.2-1+1=a.2 := by have := A.2.2.1; omega
      have e := recover_nu_sequence c G nz A.1 A.2.1 (j := a.2-1) (by have := A.2.2.1; omega)
        (by have := A.2.2.2.1; omega) (by rw [J]; exact A.2.2.2.2.2.2)
      simpa [J,refs] using e
  exact associated_refs_unique c G T nz P Q ((recover p P).symm.trans (E.trans (recover q Q)))

#print axioms associated_refs_unique
#print axioms associated_sequence_unique
end
end LogicUnity.CrossRepo.Wilken2021W168AssociatedAddressUniqueness
