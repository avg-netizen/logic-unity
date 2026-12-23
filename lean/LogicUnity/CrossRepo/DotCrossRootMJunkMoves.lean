import LogicUnity.CrossRepo.DotCrossRootMJunkCase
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
private abbrev O := Ordinal.{0}

theorem grow_row_valid {a i : ℕ} (lt : a < i) : RowAt i (grow a i) := by
  change RowAt i ([a,i,i+1],1)
  refine ⟨?_,by simp,rfl,rfl,by simp [StepAllowed]⟩
  simp [Increasing,List.pairwise_cons,lt,show a < i+1 by omega]

theorem pad_grow (f : ℕ → ℕ) (a i : ℕ) :
    padRow f i (grow a i)=grow (f a) (f i) := rfl

theorem pad_Estep {f : ℕ → ℕ} (h : PadMap f) {U Q : Pat} (v : Valid U)
    {a : ℕ} (pos : 0 < a) (fit : a ≤ U.length) (e : Estep a U=some Q) :
    ∃ g,PadMap g ∧ g a=f a ∧ Estep (f a) (padFrom f 1 U)=some (padFrom g 1 Q) := by
  let i := U.length+1
  let t := grow a i
  have vt := valid_snoc v (grow_row_valid (i:=i) (a:=a) (by dsimp [i];omega))
  have q := pad_copied h.1 (padMap_zero h) (padMap_one h) (padMap_two h) (padMap_three h)
    v vt (by change 0 < a;exact pos)
  change copied (U++[t])=some Q at e
  rw [e] at q
  let g := copyEmbedding f a i
  refine ⟨g,padMap_copy h (by have:=v.base_len;dsimp [i];omega),
    copyEmbedding_old (by dsimp [i];omega),?_⟩
  have ln : (padFrom f 1 U).length+1=f i := by
    rw [padFrom_len h.1,padMap_one h,show 1+U.length=i by dsimp [i];omega]
    have b:=h.1.monotone (show 1 ≤ i by dsimp [i];omega)
    rw [padMap_one h] at b;omega
  change copied (padFrom f 1 U++[grow (f a) ((padFrom f 1 U).length+1)])=_
  rw [ln,←pad_grow]
  exact q

theorem Estep_preserves {U Q : Pat} (v : Valid U) {a : ℕ} (pos : 0 < a) (fit : a ≤ U.length)
    (e : Estep a U=some Q) : Valid Q ∧ a ≤ Q.length := by
  let t := grow a (U.length+1)
  have vt := valid_snoc v (grow_row_valid (a:=a) (i:=U.length+1) (by omega))
  change copied (U++[t])=some Q at e
  have q := copied_valid vt e
  have cp := copy_span vt (show 0 < cutLo t from pos) v.base_len
  rw [e] at cp
  obtain ⟨C,_,z⟩ := Option.map_eq_some_iff.mp cp.symm
  exact ⟨q,by rw [←z];simp;omega⟩

theorem pad_Eiter {f : ℕ → ℕ} (h : PadMap f) {U Q : Pat} (v : Valid U)
    {a : ℕ} (pos : 0 < a) (fit : a ≤ U.length) (n : ℕ) (e : Eiter a n U=some Q) :
    ∃ g,PadMap g ∧ g a=f a ∧ Eiter (f a) n (padFrom f 1 U)=some (padFrom g 1 Q) := by
  induction n generalizing f U Q with
  | zero=>
    simp [Eiter] at e
    subst Q
    exact ⟨f,h,rfl,rfl⟩
  | succ n ih=>
    rw [Eiter] at e
    cases p : Estep a U with
    | none=>simp [p] at e
    | some C=>
      have q : Eiter a n C=some Q := by simpa [p] using e
      obtain ⟨g,hg,ga,eg⟩ := pad_Estep h v pos fit p
      obtain ⟨vc,fitc⟩ := Estep_preserves v pos fit p
      obtain ⟨k,hk,ka,ek⟩ := ih hg vc fitc q
      refine ⟨k,hk,ka.trans ga,?_⟩
      rw [Eiter,eg,←ga]
      exact ek

theorem E_append_tag (U : Pat) (t : Row×ℕ) (n : ℕ) :
    E (U++[t]) n=Eiter (fromEnd t.1 3) n U := by
  simp [E,List.getLast?_concat,List.dropLast_concat]

theorem pad_E {f : ℕ → ℕ} (h : PadMap f) {U Q : Pat} {t : Row×ℕ}
    (vu : Valid U) (v : Valid (U++[t])) (pos : 0 < fromEnd t.1 3) (n : ℕ) (e : E (U++[t]) n=some Q) :
    ∃ g,PadMap g ∧ E (padFrom f 1 U++[padRow f (U.length+1) t]) n=some (padFrom g 1 Q) := by
  have vt := rowAt_last v
  have q := fromEnd_strict vt.increasing (by decide : 0 < 2) (by decide : 2 < 3) vt.nontrivial
  rw [vt.own] at q
  have fit : fromEnd t.1 3 ≤ U.length := by omega
  rw [E_append_tag] at e
  obtain ⟨g,hg,_,eg⟩ := pad_Eiter h vu pos fit n e
  refine ⟨g,hg,?_⟩
  rw [E_append_tag]
  change Eiter (fromEnd (padEntries f (U.length+1) t.1) 3) n (padFrom f 1 U)=_
  rw [pad_fromEnd (by decide) vt.nontrivial]
  exact eg

theorem junk_del_case {P : Pat} (len : 2 ≤ P.length) (i : ℕ) :
    Raw.case (P++[junkRow i])=.del := by
  rw [Raw.case,if_neg (by simp;omega),copied_concat (by omega)]
  unfold copiedWith junkRow
  rfl

theorem junk_suffix_rank {P J : Pat} (len : 2 ≤ P.length)
    (g : ∀r ∈ J,∃ i,r=junkRow i) (x : O) :
    HasRankRaw (P++J) x↔HasRankRaw P x := by
  induction J using List.reverseRecOn with
  | nil=>simp
  | append_singleton D t ih=>
    obtain ⟨i,e⟩ := g t (by simp)
    subst t
    rw [←List.append_assoc,rank_del_iff (junk_del_case (by simp;omega) i),List.dropLast_concat]
    exact ih (fun r m=>g r (List.mem_append_left _ m))

theorem pad_snoc_rank {f : ℕ → ℕ} (h : PadMap f) {U : Pat} (u : Valid U)
    (t : Row×ℕ) (x : O) :
    HasRankRaw (padFrom f 1 (U++[t])) x ↔
      HasRankRaw (padFrom f 1 U++[padRow f (U.length+1) t]) x := by
  rw [padFrom_append,show 1+U.length=U.length+1 by omega]
  simp only [padFrom,List.append_nil,liveChunk]
  rw [show padRow f (U.length+1) t::junkChunk f (U.length+1)=[padRow f (U.length+1) t]++junkChunk f (U.length+1) from rfl,←List.append_assoc]
  have q := padMap_valid h u
  exact junk_suffix_rank (by have:=q.base_len;simp;omega)
    (fun r m=>by obtain ⟨i,_,e⟩ := List.mem_map.mp m;exact ⟨i,e.symm⟩) x

#print axioms pad_Eiter
#print axioms pad_E
#print axioms pad_snoc_rank
end LogicUnity.CrossRepo.DotCrossRootMJunk
