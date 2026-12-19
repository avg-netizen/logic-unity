import LogicUnity.CrossRepo.DotWilkenBridgeSmallUnitScope
import LogicUnity.CrossRepo.Wilken2021W74UnusedReferenceErasure
import LogicUnity.CrossRepo.Wilken2021W197PublicScopeProjection
import LogicUnity.CrossRepo.Wilken2021W191NuTerminalFactor

namespace LogicUnity.CrossRepo.DotWilkenBridgeUnitOneKappa
open Ordinal Wilken2021
open scoped Classical Ordinal
open Wilken2021W48IndexSegmentation Wilken2021W49UnitsBases Wilken2021W50CriticalKappa
open Wilken2021W53EvaluationReferences Wilken2021W54TrackingEvaluation
open Wilken2021W45FirstSegmentKappaDepth
open DotWilkenBridgeLaterRows
noncomputable section

private theorem row_lookup {g : Grid} {i : ℕ} (P : 1 ≤ i) (I : i ≤ g.length) :
    g[i-1]?=some (rowAt g i) := by
  simp [rowAt,List.getElem?_eq_getElem (by omega : i-1 < g.length)]

private theorem rs_at_nonfinal {g : Grid} (seg : (initialSegment g).1=0) :
    ∀ i, 1 ≤ i → i ≤ g.length → ∀ j, j < (rowAt g i).length →
      ∀ t∈rs g i j, ∃ k l, 1 ≤ k ∧ k ≤ i ∧ 1 ≤ l ∧
        l < (rowAt g k).length ∧ t=endpoint g k l := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i IH =>
    intro P I j J t T
    have orig (H : t∈rowRefs g i j) :
        ∃ k l, 1 ≤ k ∧ k ≤ i ∧ 1 ≤ l ∧
          l < (rowAt g k).length ∧ t=endpoint g k l := by
      obtain ⟨x,X,E⟩ := List.mem_map.1 H
      obtain ⟨l,L,V⟩ := List.getElem_of_mem X
      have n : l < (rowAt g i).length := by simp at L; omega
      refine ⟨i,l+1,P,le_rfl,by omega,by simp at L; omega,?_⟩
      rw [endpoint,nth,entryAt,row_lookup P I,show l+1-1=l by omega]
      simp only [Option.bind_some,List.getElem?_eq_getElem n,Option.getD_some]
      rw [List.getElem_take] at V
      exact E.symm.trans (congrArg tEnd V.symm)
    by_cases U : (unit g i).address.2=0
    · rw [rs_virtual g P j U] at T
      simp only [virtualRefs,core_no_segment_marks seg,List.find?_nil,List.nil_append] at T
      exact orig T
    · rw [rs_named g P j U] at T
      rcases List.mem_append.1 T with T|T
      · have ne : (candidates g i).Nonempty := by
          by_contra h
          exact U (by rw [unit_virtual h,core_fallback_unit seg])
        obtain ⟨q,⟨row,R,A,B,_⟩,_,adr,_⟩ := unit_max ne
        rw [adr] at T
        have W : rowAt g (q.1+1)=row := by simp [rowAt,R]
        obtain ⟨k,l,K1,K2,L1,L2,eq⟩ := IH (q.1+1) A (by omega) (by omega) (q.2+1)
          (W.symm ▸ B) t T
        exact ⟨k,l,K1,K2.trans A.le,L1,L2,eq⟩
      · exact orig T

private theorem ref_first_aux {g : Grid} (rows : ∀ row∈g, row≠[]) :
    ∀ i, 1 ≤ i → i ≤ g.length+1 → i > 1 →
      ref g i 1=(1,0) ∨ ∃ k l, ref g i 1=(k,l) ∧ 1 ≤ k ∧ k < i ∧ 1 ≤ l ∧
        l < (rowAt g k).length := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i IH =>
    intro P I G
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
    have E : 2+n=n+2 := by omega
    simp only [E] at I ⊢
    have L := row_lookup (g:=g) (i:=n+1) (by omega) (by omega)
    have R := rows _ (List.mem_of_getElem? L)
    have w : 1 ≤ (rowAt g (n+1)).length := List.length_pos_iff.2 R
    by_cases W : (rowAt g (n+1)).length=1
    · rw [ref_skips_singleton g W]
      cases n with
      | zero => exact Or.inl rfl
      | succ n =>
        rcases IH (n+1+1) (by omega) (by omega) (by omega) (by omega) with z|⟨k,l,F,K,H,J,M⟩
        · exact Or.inl z
        · exact Or.inr ⟨k,l,F,K,by omega,J,M⟩
    · right
      refine ⟨n+1,(rowAt g (n+1)).length-1,?_,by omega,by omega,by omega,by omega⟩
      rw [ref,if_pos le_rfl]
      cases n with
      | zero => rfl
      | succ n => simp [ref,show ¬(rowAt g (n+1+1)).length ≤ 1 by omega]

theorem unit_one_incoming_refs_above {c : IndexChain} {i : ℕ}
    (N : NuRegularRows c.rows) (seg : (initialSegment c.rows).1=0)
    (P : 1 ≤ i) (I : i ≤ c.rows.length) (U : (unit c.rows i).value=1) :
    ∀ t∈ers c.rows i 1, endpoint c.rows i 1 < t := by
  intro t T
  by_cases G : 1 < i
  · rcases ref_first_aux c.nonemptyRow i P (by omega) G with E|⟨k,l,E,A,B,C,D⟩
    · simp [ers,E] at T
    · have z : ((k,l):ℕ×ℕ)≠(1,0) := by
        intro h
        have b := congrArg Prod.snd h
        simp at b
        omega
      rw [ers,E,if_neg z] at T
      obtain ⟨u,v,u1,uk,v1,vL,T⟩ := rs_at_nonfinal seg k A (by omega) l D t T
      rw [T]
      by_contra! le
      apply unit_one_excludes_any_eligible N U (u-1,v-1)
      have q : (u-1+1)=u := by omega
      have f : (v-1+1)=v := by omega
      exact ⟨rowAt c.rows u,row_lookup u1 (by omega),by simp [q]; omega,
        by simp [f]; exact vL,by simpa [q,f] using le⟩
  · have e : i=1 := by omega
    subst i
    simp [ers,ref] at T

private theorem fold_refs (r : Stack) (s : List O) :
    (s.foldl Stack.push r).refs=r.refs++s := by
  induction s generalizing r with
  | nil => simp
  | cons a s IH => simp [IH,Stack.refs,List.append_assoc]

private theorem erase_to_unit (r : Stack) (x : O) (L : r.Legal) (C : x ≤ r.cap)
    (I : x < infOp r.base) (A : ∀ b∈r.refs, x < b) :
    kappaDepth ⟨r,x,L,C,I⟩=global x (I.trans_eq (r.shared_inf L)) := by
  induction r with
  | unit => rfl
  | push r a IH =>
    have xa : x < a := A a (by simp [Stack.refs])
    have lc : x ≤ r.cap := xa.le.trans L.2.2.2.2.2
    have ii : x < infOp r.base := xa.trans L.2.2.2.1
    have rem : ∀ b∈r.refs, x < b := by
      intro b B
      apply A
      simp [Stack.refs,B]
    exact (Wilken2021W74UnusedReferenceErasure.erase_above x ⟨.push r a,x,L,C,I⟩
      ⟨r,x,L.1,lc,ii⟩ a rfl rfl rfl xa).trans (IH L.1 lc ii rem)

theorem core_pair_erase_strictly_larger_refs {r : List O} {x : O}
    (S : CoreKappaScope r x) (A : ∀ b∈r, x < b) :
    corePair r x=corePair [] x := by
  have i := S.2.2.trans_eq ((stackOf r).shared_inf S.1)
  have B : CoreKappaScope [] x := ⟨trivial,i.le,i⟩
  rw [corePair,dif_pos S,corePair,dif_pos B]
  apply erase_to_unit
  simpa [stackOf,fold_refs,Stack.refs] using A

theorem unit_one_tail_is_global {c : IndexChain} {i : ℕ}
    (N : NuRegularRows c.rows) (seg : (initialSegment c.rows).1=0)
    (P : 1 ≤ i) (I : i ≤ c.rows.length) (U : (unit c.rows i).value=1)
    (S : CoreKappaScope (ers c.rows i 1) (endpoint c.rows i 1)) :
    tailValue coreOps c.rows i 1=coreOps.kappa [] (endpoint c.rows i 1) := by
  simp only [tailValue,evalArgument]
  exact congrArg Prod.fst (core_pair_erase_strictly_larger_refs S
    (unit_one_incoming_refs_above N seg P I U))

open Wilken2021W87CheckedTrackingOperands
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W130CountableMaxplusExistence (GuardedRegular)
open Wilken2021W187ProperPrefixComparison (countable_operands)
open Wilken2021W188KappaTerminalFactor (actual_head_value_terminal)
open Wilken2021W197PublicScopeProjection (public_pair_agrees_on_effective_refs effectiveRefs)

theorem repaired_unit_one_tail_is_global {c : IndexChain} {i : ℕ}
    (G : GuardedRegular c) (seg : (initialSegment c.rows).1=0)
    (P : 1 ≤ i) (I : i ≤ c.rows.length) (U : (unit c.rows i).value=1) :
    tailValue fixedOps c.rows i 1=fixedOps.kappa [] (endpoint c.rows i 1) := by
  let t := endpoint c.rows i 1
  have le : t ≤ nth c.rows i 1 := by
    change tEnd (nth c.rows i 1) ≤ _
    by_cases Z : nth c.rows i 1=0
    · have e : tEnd (0:O)=0 := by
        have no : ¬∃ a b, IsLastSplit a b (0:O) := by
          rintro ⟨a,b,H⟩
          have h : b≤a+b := le_add_self
          rw [← H.1] at h
          exact H.2.2.1 (le_antisymm h zero_le)
        simp [tEnd,lastSplit,no]
      rw [Z,e]
    · exact tEnd_le Z
  have ct := countable_operands c G
  have C : t < ω₁ := le.trans_lt (ct i 1 P I le_rfl
    (List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem? (row_lookup P I)))))
  have V := valid_head G.1 G.2.1 ct P I le
  have E : effectiveRefs (ers c.rows i 1) t=effectiveRefs [] t := by
    change List.filter _ _=[]
    apply List.filter_eq_nil_iff.2
    intro b B
    have L := unit_one_incoming_refs_above G.1.1 seg P I U b B
    change t < b at L
    simp [L.not_ge]
  change (trackingPair (ers c.rows i 1) t).1=(trackingPair [] t).1
  exact congrArg Prod.fst (public_pair_agrees_on_effective_refs V (.inl ⟨rfl,C⟩) E)

theorem repaired_unit_one_head_terminal {c : IndexChain} {i : ℕ}
    (G : GuardedRegular c) (nz : c.rows≠[[0]]) (seg : (initialSegment c.rows).1=0)
    (P : 1 ≤ i) (I : i ≤ c.rows.length) (U : (unit c.rows i).value=1) :
    tEnd (valueAt fixedOps c.rows i 1)=fixedOps.kappa [] (endpoint c.rows i 1) :=
  (actual_head_value_terminal c G nz P I).trans (repaired_unit_one_tail_is_global G seg P I U)

open Wilken2021W52TrackingChain (Tracking)
open Wilken2021W169NuBaseFloor (nonfinal_tail_is_eval)
open Wilken2021W186StrictNuLower (operator_nu_strict_base)
open Wilken2021W180PositiveKappa (tracking_kappa_positive)

private theorem head_nonzero {c : IndexChain} {i : ℕ}
    (G : GuardedRegular c) (nz : c.rows≠[[0]]) (P : 1 ≤ i) (I : i ≤ c.rows.length) :
    valueAt fixedOps c.rows i 1≠0 := by
  have R := List.mem_of_getElem? (row_lookup P I)
  have j := List.length_pos_iff.2 (c.nonemptyRow _ R)
  have n := (Wilken2021W125MaximalHistoryInvariant.good_regular c G.1 nz).pos _ R _
    (Wilken2021W187ProperPrefixComparison.actual_operand_mem c P I le_rfl j)
  have V := valid_head G.1 G.2.1 (countable_operands c G) P I le_rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [valueAt]
  exact ((tracking_kappa_positive V n).trans_le le_add_self).ne'

private theorem split_end {x : O} (N : x≠0) : ∃ p, x=p+tEnd x := by
  obtain ⟨d,D⟩ := exists_eq_tEnd_mul N
  exact ⟨tEnd x*d,D.trans (by rw [mul_add,mul_one])⟩

/-- The one-cell evaluated prefix really ends in the global κ of its
associated index, not merely in the κ of an unidentified stack. -/
theorem repaired_unit_one_head_suffix {c : IndexChain} {i : ℕ}
    (G : GuardedRegular c) (nz : c.rows≠[[0]]) (seg : (initialSegment c.rows).1=0)
    (P : 1 ≤ i) (I : i ≤ c.rows.length) (U : (unit c.rows i).value=1) :
    ∃ p, valueAt fixedOps c.rows i 1=p+fixedOps.kappa [] (endpoint c.rows i 1) := by
  obtain ⟨p,Q⟩ := split_end (head_nonzero G nz P I)
  exact ⟨p,Q.trans (congrArg (p+·) (repaired_unit_one_head_terminal G nz seg P I U))⟩

/-- The ν-column can retain its entire ν value as additive suffix, not
just the terminal principal factor. Unit one identifies the first
summand with the global κ, via the previous result. -/
theorem repaired_pair_nu_suffix {c : IndexChain} {i : ℕ}
    (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]]) (P : 1 ≤ i)
    (I : i ≤ c.rows.length) (W : 1 < (rowAt c.rows i).length) :
    ∃ p, valueAt fixedOps c.rows i 2=p+indexValue fixedOps c.rows i 2 ∧
      0 < indexValue fixedOps c.rows i 2 := by
  obtain ⟨p,Q⟩ := split_end (head_nonzero G nz P I)
  rw [actual_head_value_terminal c G nz P I] at Q
  have V := valid_tail_nu G.1 G.2.1 (countable_operands c G) P I
    (by decide : 1 ≤ (1:ℕ)) W le_rfl
  have R := List.mem_of_getElem? (row_lookup P I)
  have n := (Wilken2021W125MaximalHistoryInvariant.good_regular c G.1 nz).pos _ R _
    (Wilken2021W187ProperPrefixComparison.actual_operand_mem c P I (j:=2) (by decide) (by omega))
  have H := nonfinal_tail_is_eval c G T nz P I (by decide : 1 ≤ (1:ℕ)) W
  rw [←ers_row_entry _ P (by decide : 1 ≤ (1:ℕ))] at H
  have pos : tailValue fixedOps c.rows i 1 < indexValue fixedOps c.rows i 2 := by
    rw [H]
    exact operator_nu_strict_base V n
  refine ⟨p,?_,(zero_le.trans_lt pos)⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  rw [valueAt,Q,add_assoc,Ordinal.add_sub_cancel_of_le pos.le]

/-- After the strict upper bound for the suffix is known, no embedding
or ordinal subtraction premise is needed to exclude a grid multiple. -/
theorem repaired_pair_nongrid_of_nu_bound {c : IndexChain} {i : ℕ} {a : O}
    (G : GuardedRegular c) (T : Tracking c) (nz : c.rows≠[[0]]) (P : 1 ≤ i)
    (I : i ≤ c.rows.length) (W : 1 < (rowAt c.rows i).length)
    (A : IsAddPrincipal a) (L : indexValue fixedOps c.rows i 2<a) :
    ¬ a∣valueAt fixedOps c.rows i 2 := by
  obtain ⟨p,Q,H⟩ := repaired_pair_nu_suffix G T nz P I W
  rw [Q]
  exact DotWilkenBridgePaperEnumeration.nongrid_of_positive_small_suffix A.1 A.2.bot_lt H L

#print axioms repaired_pair_nongrid_of_nu_bound
#print axioms repaired_unit_one_head_suffix
#print axioms repaired_pair_nu_suffix
#print axioms repaired_unit_one_head_terminal
#print axioms unit_one_tail_is_global
#print axioms unit_one_incoming_refs_above
end
end LogicUnity.CrossRepo.DotWilkenBridgeUnitOneKappa
