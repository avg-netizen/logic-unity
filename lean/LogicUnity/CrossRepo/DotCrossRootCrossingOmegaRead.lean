import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaReach
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint OmegaLinedSeeds
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

def readNode (r : Row×ℕ) : ℕ := if r.1.length=5 then 0 else fromEnd r.1 3
theorem readNode_node (p j : ℕ) : readNode (nodeRow p j)=p := by
  by_cases z : p=0 <;> simp [readNode,nodeRow,z,fromEnd]

theorem Flat.unique {P : Pat} {k n : ℕ} (a : Flat P k) (b : Flat P n) : k=n := by
  have v := Flat.valid Flat.root
  have s := Flat.stable Flat.root
  have r : HasRankRaw base 0 := .zero (by decide)
  have e := hasRankRaw_unique (shadow_rank a v s r) (shadow_rank b v s r)
  simp only [zero_add] at e
  have z : k+3=n+3 := by exact_mod_cast e
  omega

def readFlat : ℕ→Pat→Option ℕ
  | 0,_=>none
  | fuel+1,P=>
    if patternSyntax P=true ∧ stableOK P=true then
      if P=base then some 0
      else
        let U := P.dropLast
        let r := P.getLastD ([],0)
        if P=U++[nodeRow (readNode r) (U.length+1)] then
          (readFlat fuel U).map (·+1)
        else if P=U++[r] ∧ patternSyntax U=true ∧ 2≤cutLo r ∧ Raw.case P=.M then
          (copied P).bind (readFlat fuel)
        else none
    else none

theorem readFlat_sound : ∀ f {P k},readFlat f P=some k→Flat P k
  | 0,_,_,h=>by cases h
  | f+1,P,k,h=>by
    unfold readFlat at h
    split at h
    swap;· contradiction
    next good =>
      have v := valid_iff_syntax.mpr good.1
      have s := (stableOK_iff v).mp good.2
      split at h
      next z =>
        obtain rfl := Option.some.inj h
        exact z.symm ▸ Flat.root
      next nz =>
        dsimp only at h
        split at h
        next eq =>
          obtain ⟨j,e,rfl⟩ := Option.map_eq_some_iff.mp h
          exact eq.symm ▸ Flat.node (readFlat_sound f e) (eq ▸ v) (eq ▸ s)
        next no =>
          split at h
          next ok =>
            obtain ⟨eq,syn,lo,cl⟩ := ok
            obtain ⟨Q,e,h⟩ := Option.bind_eq_some_iff.mp h
            exact eq.symm ▸ Flat.move (readFlat_sound f h) (valid_iff_syntax.mpr syn)
              (eq ▸ v) (eq ▸ s) lo (eq ▸ cl) (eq ▸ e)
          next => contradiction

theorem node_case_ne_M {P : Pat} (v : Valid P) (p j : ℕ) :
    Raw.case (P++[nodeRow p j])≠.M := by
  obtain ⟨D,e⟩ := v.starts
  rw [←e,case_node]
  split <;> decide

theorem readFlat_settles {P : Pat} {k : ℕ} (f : Flat P k) :
    ∃ N,∀ n,N≤n→ readFlat n P=some k := by
  induction f with
  | root => exact ⟨1,fun n h=>by obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0);rfl⟩
  | @node P p k fp v s ih =>
    obtain ⟨N,done⟩ := ih
    refine ⟨N+1,fun n hi=>?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    unfold readFlat
    rw [if_pos ⟨valid_iff_syntax.mp v,(stableOK_iff v).mpr s⟩,
      if_neg (by intro e;have z := congrArg List.length e;have :=fp.valid.base_len;simp [base] at z;omega),
      List.dropLast_concat,List.getLastD_eq_getLast?,List.getLast?_concat,Option.getD_some]
    simp [readNode_node,done m (by omega)]
  | @move P Q r k fq vp v s lo cl c ih =>
    obtain ⟨N,done⟩ := ih
    refine ⟨N+1,fun n hi=>?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    unfold readFlat
    rw [if_pos ⟨valid_iff_syntax.mp v,(stableOK_iff v).mpr s⟩,
      if_neg (by intro e;have z := congrArg List.length e;have :=vp.base_len;simp [base] at z;omega),
      List.dropLast_concat,List.getLastD_eq_getLast?,List.getLast?_concat,Option.getD_some]
    have no : P++[r]≠P++[nodeRow (readNode r) (P.length+1)] := by
      intro e
      rw [e] at cl
      exact node_case_ne_M vp _ _ cl
    rw [if_neg no,if_pos ⟨rfl,valid_iff_syntax.mp vp,lo,cl⟩,c,Option.bind_some,done m (by omega)]

/-- A literal macro avoids expanding the entire repeated shadow when
the last three rows are the crossing close constructor. The fallback
remains complete over the operational flat certificate. -/
def readFast : ℕ→Pat→Option ℕ
  | 0,P=>readFlat 0 P
  | fuel+1,P=>
    let H := P.take (P.length-3)
    let U := P.dropLast
    let r := P.getLastD ([],0)
    let shortcut := if P=close H then (readFast fuel H).map fun k=>k+k+3 else
      if patternSyntax P=true ∧ stableOK P=true ∧ P=U++[nodeRow (readNode r) (U.length+1)] then
        (readFast fuel U).map (·+1) else none
    shortcut.orElse fun _=>readFlat (fuel+1) P

theorem readFast_sound : ∀ n {P k},readFast n P=some k→Flat P k
  | 0,_,_,h=>readFlat_sound 0 h
  | n+1,P,k,h=>by
    unfold readFast at h
    dsimp only at h
    rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
    · split at h
      next e =>
        obtain ⟨j,r,rfl⟩ := Option.map_eq_some_iff.mp h
        exact e.symm ▸ flat_close (readFast_sound n r)
      next =>
        split at h
        next ok =>
          obtain ⟨syn,st,e⟩ := ok
          have v := valid_iff_syntax.mpr syn
          obtain ⟨j,r,rfl⟩ := Option.map_eq_some_iff.mp h
          exact e.symm ▸ Flat.node (readFast_sound n r) (e ▸ v) (e ▸ (stableOK_iff v).mp st)
        next=>contradiction
    · exact readFlat_sound (n+1) h

theorem readFast_settles {P : Pat} {k : ℕ} (f : Flat P k) :
    ∃ N,∀ n,N≤n→ readFast n P=some k := by
  obtain ⟨N,h⟩ := readFlat_settles f
  refine ⟨N+1,fun n hn=>?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have q : (readFast (m+1) P).isSome=true := by
    unfold readFast
    dsimp only
    generalize (if P=close (P.take (P.length-3)) then (readFast m (P.take (P.length-3))).map (fun k=>k+k+3) else if patternSyntax P=true ∧ stableOK P=true ∧ P=P.dropLast++[nodeRow (readNode (P.getLastD ([],0))) (P.dropLast.length+1)] then (readFast m P.dropLast).map (·+1) else none) = opt
    cases opt <;> simp [h (m+1) (by omega)]
  obtain ⟨j,r⟩ := Option.isSome_iff_exists.mp q
  rw [r,Flat.unique (readFast_sound _ r) f]

/-- Fast macro fuel grows with the number of symbolic closings,
not the number of rows in their actual execution cones. -/
theorem readFast_close {H : Pat} {k n : ℕ} (f : Flat H k)
    (r : readFast n H=some k) : readFast (n+1) (close H)=some (k+k+3) := by
  unfold readFast
  have e : (close H).take ((close H).length-3)=H := by rw [close_block];simp [block]
  dsimp only
  rw [e,if_pos rfl,r]
  rfl

#print axioms readFlat_sound
#print axioms readFlat_settles
#print axioms readFast_sound
#print axioms readFast_settles
#print axioms readFast_close
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
