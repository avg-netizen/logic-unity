import LogicUnity.CrossRepo.DotConeDescent
import LogicUnity.CrossRepo.RawAncestrySignatures

namespace LogicUnity.CrossRepo.DotConeDescent
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawStableFrontier RawStableCopy RawAncestrySignatures
open RawMacroLeaves Gain2StrictPrefix RawCallOrder NormalizedCoverings
open scoped Ordinal

private abbrev O' := Ordinal.{0}

/-- A literal paid root in the active suffix; indices are one-based. -/
def LeafFrom (a : ℕ) (q : Pat) : Prop :=
  ∃ k, a≤k ∧ k≤q.length ∧ q[k-1]? = some (nodeRow 0 k)

theorem leafFrom_mono {a p q} (pQ : p<+:q) (h : LeafFrom a p) : LeafFrom a q := by
  obtain ⟨k,i,j,u⟩ := h
  refine ⟨k,i,j.trans pQ.length_le,?_⟩
  have hl : k-1<p.length := List.getElem?_eq_some_iff.mp u |>.1
  have e : p[k-1]'hl = q[k-1]'(hl.trans_le pQ.length_le) := pQ.getElem hl
  have r : p[k-1]'hl = nodeRow 0 k := Option.some.inj (by simpa only [List.getElem?_eq_getElem hl] using u)
  exact List.getElem?_eq_some_iff.2 ⟨hl.trans_le pQ.length_le,e.symm.trans r⟩

theorem affine_copy_leaf {P Q : Pat} (V : Valid P) {a : ℕ}
    (lo : 3≤a) (W : LeafFrom a P) (E : Estep a P=some Q) :
    ∃ k, P.length<k ∧ k≤Q.length ∧ Q[k-1]?=some (nodeRow 0 k) := by
  obtain ⟨j,aj,jl,hj⟩ := W
  let d := (P.drop (a-1)).length
  let k := j+d
  have de : d=P.length+1-a := by simp [d]; omega
  have gt : P.length<k := by dsimp [k]; omega
  have eq := affine_Estep V (a:=a) (by omega) (aj.trans jl)
  change Estep a P=some (P++(P.drop (a-1)).map (mapRow (sh a d))) at eq
  have EQ : Q=P++(P.drop (a-1)).map (mapRow (sh a d)) := Option.some.inj (E.symm.trans eq)
  have fit : k≤Q.length := by rw [EQ]; simp only [List.length_append,List.length_map]; omega
  have ix : a-1+(k-1-P.length)=j-1 := by dsimp [k]; omega
  have row_eq : mapRow (sh a d) (nodeRow 0 j)=nodeRow 0 k := by
    have j1 : ¬ j+1<a := by omega
    simp [mapRow,nodeRow,sh,k,show 0<a by omega,show 1<a by omega,show 2<a by omega,
      Nat.not_lt_of_ge aj,j1] <;> omega
  refine ⟨k,gt,fit,?_⟩
  rw [EQ,List.getElem?_append_right (by omega),List.getElem?_map,List.getElem?_drop,ix,hj]
  simp [row_eq]

theorem prefix_leaf_credit {P Q : Pat} {a b : O'}
    (V : Valid Q) (S : Stable Q) (r : HasRankRaw P a) (t : HasRankRaw Q b)
    (pQ : P<+:Q) (len : 2≤P.length) {k : ℕ}
    (l : P.length<k) (m : k≤Q.length)
    (h : Q[k-1]?=some (nodeRow 0 k)) : a+1≤b := by
  let R := Q.take k
  let X := Q.take (k-1)
  have XQ : X<+:Q := List.take_prefix _ _
  have RQ : R<+:Q := List.take_prefix _ _
  have Xl : X.length=k-1 := by
    have h : k-1≤Q.length := by omega
    simp [X,Nat.min_eq_left h]
  have concat : R=X++[nodeRow 0 k] := by
    have z : k-1<Q.length := by omega
    have q : Q[k-1]'z = nodeRow 0 k := Option.some.inj (by simpa only [List.getElem?_eq_getElem z] using h)
    change Q.take k = _
    conv_lhs => rw [show k=(k-1)+1 by omega,List.take_succ_eq_append_getElem (h:=z),q]
  have bX : base<+:X := List.prefix_of_prefix_length_le V.starts XQ (by
    rw [Xl]; change 2≤k-1;omega)
  have ⟨Y,y⟩ := bX
  have tag : Raw.case R=.successor := by rw [concat,←y,case_node]; simp
  have Xdrop : R.dropLast=X := by rw [concat,List.dropLast_concat]
  obtain ⟨γ,γb,ρ⟩ := prefix_rank_le V S t RQ (by
    change 2≤(Q.take k).length
    rw [List.length_take,Nat.min_eq_left m];omega)
  have Pcut : P<+:X := List.prefix_of_prefix_length_le pQ XQ (by rw [Xl];omega)
  cases ρ with
  | zero c | del c _ | trans c _ _ | lim _ _ c _ _ => rw [tag] at c; cases c
  | succ c r' =>
    have xrank := Xdrop ▸ r'
    have le := prefix_rank_mono V S XQ (by rw [Xl];omega) t xrank
    have aγ := prefix_rank_mono (V.prefix bX XQ) (stable_prefix V S XQ) Pcut len xrank r
    exact (add_le_add aγ le_rfl).trans γb

theorem Estep_leaf_credit {P Q : Pat} {a b : O'} {u : ℕ} (V : Valid P) (S : Stable P)
    (r : HasRankRaw P a) (t : HasRankRaw Q b) (lo : 3≤u) (W : LeafFrom u P)
    (E : Estep u P=some Q) : a+1≤b := by
  obtain ⟨k,l,m,e⟩ := affine_copy_leaf V lo W E
  have pr : P<+:Q := by
    unfold Estep at E
    simpa using (copied_prefix E)
  have fit : u≤P.length := by obtain ⟨_,x,y,_⟩ := W; omega
  obtain ⟨Q',Ex,VQ',_⟩ := estep_total V (by omega : 0<u) fit
  have VQ := (Option.some.inj (Ex.symm.trans E)) ▸ VQ'
  have SQ := Estep_stable V S (by omega : 0<u) fit E
  exact prefix_leaf_credit VQ SQ r t pr V.base_len l m e


def anchor (p : Pat) : ℕ := fromEnd (p.getLast?.getD ([],0)).1 3

theorem E_adjacent_copy {P Q R : Pat} {m : ℕ}
    (h : E P m=some Q) (k : E P (m+1)=some R) :
    Estep (anchor P) Q=some R := by
  rw [E_add P m 1,h,Option.bind_some] at k
  change (Estep (anchor P) Q).bind (Eiter (anchor P) 0)=some R at k
  cases e : Estep (anchor P) Q with
  | none => simp [e] at k
  | some V => simpa [e,Eiter] using k

/-- A single literal paid root in the copied source interval supplies
an unbounded finite credit, not just strictness of the next edge. -/
theorem E_omega_gap_of_leaf {P Q : Pat} {i : ℕ} {a b : O'}
    (V : Valid P) (S : Stable P) (tag : Raw.case P=.limit)
    (lo : 3≤anchor P) (leaf : LeafFrom (anchor P) P.dropLast)
    (ep : E P (i+1)=some Q) (hp : HasRankRaw P a) (hq : HasRankRaw Q b) :
    b+ω≤a := by
  cases hp with
  | zero c | del c _ | succ c _ | trans c _ _ => rw [tag] at c; cases c
  | lim f qs _ e rs =>
    have eQ : qs i=Q := Option.some.inj ((e i).symm.trans ep)
    have eq : b=f i := hasRankRaw_unique hq (eQ ▸ rs i)
    have step (m : ℕ) : f m+1≤f (m+1) := by
      have r : rawStep P m=some (qs m) := by simp only [rawStep,tag,e m]
      exact Estep_leaf_credit (raw_call_valid V r) (raw_stable V S ⟨m,r⟩)
        (rs m) (rs (m+1)) lo (leafFrom_mono (E_prefix (e m)) leaf)
        (E_adjacent_copy (e m) (e (m+1)))
    have many (k : ℕ) : f i+(k:O')≤f (i+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,←add_assoc]
        exact (add_le_add ih le_rfl).trans (step (i+k))
    rw [eq,←iSup_natCast,Ordinal.add_iSup]
    exact Ordinal.iSup_le fun k=>(many k).trans (Ordinal.le_iSup f (i+k))

#print axioms affine_copy_leaf
#print axioms Estep_leaf_credit
#print axioms E_omega_gap_of_leaf
end LogicUnity.CrossRepo.DotConeDescent

