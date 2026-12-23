import LogicUnity.CrossRepo.DotCrossRootMJunkCompletion
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootMJunk
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootZeroOne
open scoped Ordinal

theorem optMap_none_iff {α β : Type} (f : α → Option β) (L : List α) :
    optMap f L=none ↔ ∃ x ∈ L,f x=none := by
  induction L with
  | nil=>simp [optMap]
  | cons x L ih=>
    cases e : f x <;> cases g : optMap f L <;>
      simp [optMap,e,g,←ih,List.mem_cons]

theorem ap_zero_defined {i : ℕ} {t : Row×ℕ} (v : RowAt i t) (pos : 0 < cutLo t) :
    ∃ x,apEntry t.1 t.2 0=some x := by
  by_cases h : 0 < t.1.headD 0
  · exact ⟨0,by rw [apEntry,if_neg (by omega),if_pos h]⟩
  have hh : t.1.headD 0=0 := by omega
  have m : 0 ∈ t.1 := by
    cases e : t.1 with
    | nil=>have q:=v.nontrivial;simp [e] at q
    | cons x L=>simp [e] at hh;simp [e,hh]
  refine ⟨t.1.getD (t.1.idxOf 0+t.2) 0,?_⟩
  have p : 0 < fromEnd t.1 (t.2+2) := pos
  rw [apEntry,if_neg (by omega),if_neg (by rw [hh];omega),if_pos p,if_pos m]

theorem remap_junk_defined {i j : ℕ} {t : Row×ℕ} (v : RowAt i t) (pos : 0 < cutLo t)
    (lo : cutLo t ≤ j) (hi : j < cutHi t) : remap t (junkRow j)≠none := by
  obtain ⟨x,e⟩ := ap_zero_defined v pos
  have c := ap_affine_at v lo (by omega : j ≤ cutHi t)
  have d := ap_affine_at v (by omega : cutLo t ≤ j+1) (by omega : j+1 ≤ cutHi t)
  unfold remap ap junkRow
  rw [if_neg (by change ¬(t.1.length < t.2+2 ∨ cutLo t=0);have:=v.step_fits;omega)]
  simp [optMap,e,c,d]

theorem junkChunk_defined {f : ℕ → ℕ} (inc : StrictMono f) (z : f 0=0)
    {i j : ℕ} {t : Row×ℕ} (v : RowAt i t) (pos : 0 < cutLo t) (lo : cutLo t ≤ j) (hi : j < cutHi t) :
    optMap (remap (padRow f i t)) (junkChunk f j)≠none := by
  intro e
  obtain ⟨r,m,err⟩ := (optMap_none_iff _ _).mp e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  have q := List.mem_range'.mp hx
  have fl := inc.monotone lo
  have fr := inc (show j < j+1 by omega)
  have fb := inc.monotone (show j+1 ≤ cutHi t by omega)
  have vv := padRow_valid inc v
  have fp : 0 < cutLo (padRow f i t) := by rw [pad_cutLo v,←z];exact inc pos
  exact remap_junk_defined vv fp (by rw [pad_cutLo v];omega) (by rw [pad_cutHi v];omega) err

theorem padFrom_copy_none {f : ℕ → ℕ} (inc : StrictMono f) (z : f 0=0)
    {i j : ℕ} {t : Row×ℕ} (v : RowAt i t) (pos : 0 < cutLo t)
    (R : Pat) (rows : RowsFrom j R) (lo : cutLo t ≤ j) (hi : j+R.length ≤ cutHi t)
    (roof : cutHi t ≤ i) :
    optMap (remap (padRow f i t)) (padFrom f j R)=none ↔ optMap (remap t) R=none := by
  induction R generalizing j with
  | nil=>simp [padFrom,optMap]
  | cons s R ih=>
    have vs := rowsFrom_head rows
    have nxt := rowsFrom_tail rows
    have hj : j < cutHi t := by simp at hi;omega
    have dj := junkChunk_defined inc z v pos lo hj
    rw [padFrom,optMap_append_law]
    unfold liveChunk
    simp only [optMap,pad_remap inc v vs pos lo hj (by omega)]
    have recur := ih nxt (by omega) (by simp at hi;omega)
    cases e : remap t s <;> cases q : optMap (remap (padRow f i t)) (junkChunk f j) <;>
      cases a : optMap (remap t) R <;> cases b : optMap (remap (padRow f i t)) (padFrom f (j+1) R) <;>
      simp_all

theorem pad_copied_none {f : ℕ → ℕ} (h : PadMap f) {U : Pat} {t : Row×ℕ}
    (u : Valid U) (v : Valid (U++[t])) :
    copied (padFrom f 1 U++[padRow f (U.length+1) t])=none ↔ copied (U++[t])=none := by
  let i := U.length+1
  let U' := padFrom f 1 U
  have vt := rowAt_last v
  have vu' := padMap_valid h u
  have ln : U'.length+1=f i := by
    unfold U' i
    rw [padFrom_len h.1,padMap_one h,show 1+U.length=U.length+1 by omega]
    have q := h.1.monotone (show 1 ≤ U.length+1 by omega)
    rw [padMap_one h] at q;omega
  have vt' : RowAt (U'.length+1) (padRow f i t) := ln.symm ▸ padRow_valid h.1 vt
  have vv' := valid_snoc vu' vt'
  by_cases pos : 0 < cutLo t
  · have pos' : 0 < cutLo (padRow f i t) := by rw [pad_cutLo vt,←padMap_zero h];exact h.1 pos
    rw [copy_span v pos u.base_len,copy_span vv' pos' vu'.base_len,pad_span h.1 (padMap_one h) vt pos]
    simp only [Option.map_eq_none_iff]
    have hi : cutHi t ≤ i := cutHi_le_own vt
    have ss : cutLo t+(spanRows U t).length ≤ cutHi t := by
      unfold spanRows
      have q:=cutLo_ltHi vt
      simp only [List.length_take,List.length_drop];omega
    exact padFrom_copy_none h.1 (padMap_zero h) vt pos _ (rows_span u pos hi) le_rfl ss hi
  · have cut : cutLo t=0 := by omega
    have cut' : cutLo (padRow f i t)=0 := by rw [pad_cutLo vt,cut,padMap_zero h]
    have k : copied (U++[t])=none := by
      rw [copied_concat (by have:=u.base_len;omega)]
      obtain ⟨s,l⟩ := t
      unfold copiedWith
      rw [if_pos (Or.inr (by change cutLo (s,l) < 1;omega))]
    have k' : copied (U'++[padRow f i t])=none := by
      rw [copied_concat (by have q : 2≤U'.length := vu'.base_len;omega)]
      change copiedWith _ (padRow f i t).1 (padRow f i t).2=_
      unfold copiedWith
      rw [if_pos (Or.inr (by change cutLo (padRow f i t) < 1;omega))]
    rw [k,k']

theorem map_injective_lists {f : ℕ → ℕ} (h : Function.Injective f) : Function.Injective (List.map f) := by
  intro R
  induction R with
  | nil=>intro S e;cases S <;> simp_all
  | cons x R ih=>
    intro S e
    cases S with
    | nil=>simp at e
    | cons y S=>
      simp only [List.map_cons,List.cons.injEq] at e
      rw [h e.1,ih e.2]

theorem pad_header_iff {f : ℕ → ℕ} (h : PadMap f) {r : Row×ℕ} {i : ℕ}
    (lo : 4 ≤ r.1.length) :
    (padRow f i r).1.take 3=[0,1,2] ↔ r.1.take 3=[0,1,2] := by
  have fit : 3 ≤ r.1.dropLast.length := by simp [List.length_dropLast];omega
  have ta : r.1.dropLast.take 3=r.1.take 3 := by
    have e := row_split (s:=r.1) (by intro e;simp [e] at lo)
    conv_rhs => rw [←e,List.take_append_of_le_length fit]
  unfold padRow padEntries
  rw [List.take_append_of_le_length (by simpa using fit),←List.map_take,ta]
  have e : ([0,1,2]:Row).map f=[0,1,2] := by simp [padMap_zero h,padMap_one h,padMap_two h]
  constructor
  · intro m
    rw [←e] at m
    exact map_injective_lists h.1.injective m
  · intro m
    rw [m,e]

theorem pad_kind {f : ℕ → ℕ} (h : PadMap f) {U : Pat} {t : Row×ℕ}
    (u : Valid U) (v : Valid (U++[t])) :
    Raw.kind (padFrom f 1 U++[padRow f (U.length+1) t])=Raw.kind (U++[t]) := by
  have vu' := padMap_valid h u
  have vt := rowAt_last v
  have ln := pad_len (s:=t.1) (by have:=vt.nontrivial;omega) f (U.length+1)
  rw [kind_concat (by have:=vu'.base_len;omega),kind_concat (by have:=u.base_len;omega)]
  obtain ⟨s,l⟩ := t
  by_cases sz : 4 ≤ s.length
  · have eq := pad_header_iff h (r:=(s,l)) (i:=U.length+1) sz
    change (if (padRow f (U.length+1) (s,l)).1.take 3=[0,1,2] ∧ (padRow f (U.length+1) (s,l)).1.length=6 ∧ l=3 then Case.limit
      else if (padRow f (U.length+1) (s,l)).1.take 3=[0,1,2] ∧ (padRow f (U.length+1) (s,l)).1.length=5 then Case.successor else Case.M)=_
    rw [show (padRow f (U.length+1) (s,l)).1.length=s.length from ln]
    simp only [eq]
  · have ll : (padRow f (U.length+1) (s,l)).1.length=s.length := ln
    have n5 : s.length≠5 := by omega
    have n6 : s.length≠6 := by omega
    simp [ll,n5,n6]

theorem pad_case {f : ℕ → ℕ} (h : PadMap f) {U : Pat} {t : Row×ℕ}
    (u : Valid U) (v : Valid (U++[t])) :
    Raw.case (padFrom f 1 U++[padRow f (U.length+1) t])=Raw.case (U++[t]) := by
  have vu' := padMap_valid h u
  unfold Raw.case
  rw [if_neg (show (padFrom f 1 U++[padRow f (U.length+1) t]).length≠2 by have:=vu'.base_len;simp;omega),
    if_neg (show (U++[t]).length≠2 by have:=u.base_len;simp;omega)]
  simp only [pad_copied_none h u v,pad_kind h u v]

#print axioms pad_copied_none
#print axioms pad_case
end LogicUnity.CrossRepo.DotCrossRootMJunk
