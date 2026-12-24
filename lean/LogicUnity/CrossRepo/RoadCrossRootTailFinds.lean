import LogicUnity.CrossRepo.RoadCrossRootTailComp
import LogicUnity.CrossRepo.RoadCrossRootNamesOrdE
import LogicUnity.CrossRepo.DotCrossRootUnstableOmegaMoves
import LogicUnity.CrossRepo.AppReverseF
import LogicUnity.CrossRepo.ClaudeRank2Sum
import LogicUnity.CrossRepo.RoadCrossRootOpsCountClosed
/-!
# CROSS-ROOT: tails of rows (h,j,·,·)/1, 5: from a tape of `OrdG` a tape of `OrdE` of the same rank, by one program

`SR P Q`: `Q` is in `OrdE` and has the rank of `P`; it is stable if `P` is, and its rows after the base are isolated if those of `P` are. The last two are needed since sums and products of tapes ask for them.

* `op_leaf`, `op_add`, `op_times`, `op_back`: the leaves and the three operations on whole tapes satisfy the condition of N:names-more-classes (`OpOk`) for `SR`.
* **`finds_ordG`**: `Finds OrdG OrdE`: one partial recursive function gives for every tape of `OrdG` a tape of `OrdE` of the same rank. No hypothesis.
* **`ordG_iff`**: `Names OrdG ↔ Names OrdE`; `ordG_iff'`: `↔ NamesC ∧ JumpP`.
* `stand_in`: the stand-in of a block alone, as a computable search that is never wrong.
-/
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawLiteralReach LogicUnity.CrossRepo.RawStableFrontier
open LogicUnity.Lanes.AstraA2
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.CrossRepo.RoadCrossRoot.Open
open LogicUnity.CrossRepo.RoadCrossRoot.Joint (JointInput)
open LogicUnity.CrossRepo.RoadCrossRoot.More (OpOk Finds)
open LogicUnity.CrossRepo.RoadCrossRoot.NOrdE (JumpP one_mem two_mem)
open OmegaLinedSeeds (patternSyntax)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (unLift unLift_lift childOf childOf_iff)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
namespace Tail
open StandIns
variable {P Q U V W D E : Pat} {x y : O}

/-- `Q` stands for `P`. -/
def SR (P Q : Pat) : Prop := OutsideFour.OrdE Q ∧ (∃ x, HasRankRaw P x ∧ HasRankRaw Q x) ∧ (Stable P → Stable Q) ∧ (Isolated (P.drop 2) → Isolated (Q.drop 2))
theorem SR.refl (h : OutsideFour.OrdE P) : SR P P := ⟨h,let ⟨x,r,_⟩ := OutsideFour.OrdE.low h; ⟨x,r,r⟩,id,id⟩

theorem linked_iso (h : Linked U) : Isolated ((stem++U).drop 2) := by
  intro r m
  rcases List.mem_cons.mp (show r ∈ nodeRow 0 3 :: U from m) with rfl|m
  · exact .root (z:=[3,4]) rfl (by intro z hz; simp at hz; omega)
  · exact (h r m).shell
theorem SR.block (h : St (.bl U) (.bl V)) : SR (stem++U) (stem++V) := by
  obtain ⟨e,x,H,b⟩ := h.good
  exact ⟨e.ordE,⟨x,H.rank,b.rank⟩,fun _ => b.root.stable,fun _ => linked_iso b.linked⟩

theorem base_tape : OutsideFour.OrdE base := .pure (valid_iff_syntax.mpr (by decide)) (show RawNodeProjection.skeleton base = base by decide)
theorem SR.add (vP : Valid U) (vD : Valid (base++D)) (sU : Stable U) (d : Isolated D) (h : SR U V) (k : SR (base++D) W) : SR (inflate U D) (inflate V (W.drop 2)) := by
  obtain ⟨hV,⟨x,r,r'⟩,sV,iV⟩ := h
  obtain ⟨hW,⟨y,q,q'⟩,sW,iW⟩ := k
  have e := peel hW.valid
  have dW : Isolated (W.drop 2) := iW d
  have hW' := e.symm ▸ hW
  have q2 := e.symm ▸ q'
  refine ⟨.add hV hW' (sV sU) dW,⟨x+y,add_isolated vP sU vD d r q,add_isolated hV.valid (sV sU) hW'.valid dW r' q2⟩,fun s => ?_,fun i => ?_⟩
  · have := sW (Count.stable_part vP vD d s)
    exact RawStableCopy.stable_after_copy (P:=base) hW'.valid (e.symm ▸ this) hV.valid.starts (sV sU)
  · have p := peel vP
    have p' := peel hV.valid
    rw [← p,ClaudeRank2Sum.inflate_base] at i
    rw [← p',ClaudeRank2Sum.inflate_base]
    have i1 : Isolated (U.drop 2) := fun r m => i r (show r ∈ U.drop 2 ++ Lift _ _ from List.mem_append_left _ m)
    intro r m
    rcases List.mem_append.mp (show r ∈ V.drop 2 ++ Lift _ _ from m) with m|m
    · exact iV i1 r m
    · exact ClaudeRank2Sum.lift_isolated dW _ r m

def timesS (W : Pat) : Pat := if W.drop 2 = [] then base else omegaPointer (W.drop 2)
theorem SR.times (vD : Valid (base++D)) (s : Stable (base++D)) (d : Isolated D) (l : 0 < D.length) (k : SR (base++D) W) : SR (omegaPointer D) (timesS W) := by
  obtain ⟨hW,⟨y,q,q'⟩,sW,iW⟩ := k
  have e := peel hW.valid
  have r := omega_pointer_rank l vD s d q
  unfold timesS
  split
  next z =>
    rw [z] at e
    subst e
    have : y = 0 := hasRankRaw_unique q' (.zero (by decide))
    subst this
    rw [zero_mul] at r
    exact ⟨base_tape,⟨0,r,.zero (by decide)⟩,fun _ => stable_of_local (by decide),fun _ r m => by cases m⟩
  next z =>
    have hW' := e.symm ▸ hW
    have q2 := e.symm ▸ q'
    have sW' : Stable (base++W.drop 2) := by rw [e]; exact sW s
    have dW : Isolated (W.drop 2) := iW d
    have l' := List.length_pos_iff.mpr z
    refine ⟨.times hW' sW' dW l',⟨y*ω,r,omega_pointer_rank l' hW'.valid sW' dW q2⟩,fun _ => ClaudeRank2Linked.stable_snoc sW' (by simp [suitable,nodeRow]),fun _ r m => ?_⟩
    rcases List.mem_append.mp (show r ∈ W.drop 2 ++ [nodeRow 3 ((base++W.drop 2).length+1)] from m) with m|m
    · exact dW r m
    · rw [List.mem_singleton.mp m]
      exact .node (z:=[3,_,_]) rfl (by intro z hz; simp [base] at hz; omega)

def backS (P W : Pat) : Pat := if Raw.case P = .successor then AppReverseF.succExt W else W
theorem dead_not (h : D = []) : Raw.case (base++D) = .zero := by rw [h]; decide
theorem SR.back (v : Valid P) (w : Unary P Q) (k : SR Q W) : SR P (backS P W) := by
  obtain ⟨hW,⟨y,q,q'⟩,sW,iW⟩ := k
  have st : rawStep P 0 = some Q := Joint.unary_step w
  have s1 : Stable P → Stable Q := fun s => raw_stable v s ⟨0,st⟩
  have i1 : Isolated (P.drop 2) → Isolated (Q.drop 2) := fun i => by
    have p := peel v
    by_cases ne : P.drop 2 = []
    · exfalso
      have := dead_not ne
      rw [p] at this
      rcases w with ⟨c,_⟩|⟨c,_⟩|⟨c,_⟩ <;> rw [this] at c <;> cases c
    rw [← p] at st v
    obtain ⟨E,rfl,i⟩ := DotCrossRootUnstableOmegaGain.suffix_context v i ne st
    exact i
  have r := unary_rank w q
  unfold backS
  split
  next c =>
    rw [if_pos c] at r
    have vW := hW.valid
    have cs := AppReverseF.succExt_case vW
    have dl : (AppReverseF.succExt W).dropLast = W := by unfold AppReverseF.succExt; rw [List.dropLast_concat]
    have two : 2 ≤ W.length := vW.base_len
    refine ⟨.back hW (AppReverseF.succExt_valid vW) (.inr (.inr ⟨cs,dl⟩)),⟨y+1,r,.succ cs (by rw [dl]; exact q')⟩,fun s => ?_,fun i => ?_⟩
    · have e : AppReverseF.succExt W = W ++ Above.leaf.map (mapRow (sh (base.length+1) (W.length-base.length))) := by
        unfold AppReverseF.succExt Above.leaf
        congr 1
        have e1 : sh (base.length+1) (W.length-base.length) 3 = W.length+1 := by unfold sh; rw [if_neg (by decide)]; show 3+(W.length-2) = _; omega
        have e2 : sh (base.length+1) (W.length-base.length) 4 = W.length+1+1 := by unfold sh; rw [if_neg (by decide)]; show 4+(W.length-2) = _; omega
        have e3 : ∀ k < 3, sh (base.length+1) (W.length-base.length) k = k := fun k l => by unfold sh; rw [if_pos (show k < base.length+1 from l)]
        simp [mapRow,nodeRow,e1,e2,e3]
      rw [e]
      exact RawStableCopy.stable_after_copy (P:=base) (B:=Above.leaf) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) vW.starts (sW (s1 s))
    · intro r m
      have e : (AppReverseF.succExt W).drop 2 = W.drop 2 ++ [nodeRow 0 (W.length+1)] := by unfold AppReverseF.succExt; rw [List.drop_append_of_le_length two]
      rw [e] at m
      rcases List.mem_append.mp m with m|m
      · exact iW (i1 i) r m
      · rw [List.mem_singleton.mp m]
        exact .root (z:=[_,_]) rfl (by intro z hz; simp at hz; omega)
  next c =>
    rw [if_neg c] at r
    exact ⟨hW,⟨y,r,q'⟩,fun s => sW (s1 s),fun i => iW (i1 i)⟩

/-! ## As operations -/
open More (Right)

/-- **The stand-in of a block as a computable search**: it is never wrong, and it finds one for every block of the class. -/
theorem stand_in : Right (fun U V => St (.bl U) (.bl V)) BlkG := by
  have c : Computable₂ fun k U => (blk Wide.blkAQ k U).bind id := Computable.option_bind blk_computable Computable.snd.to₂
  refine ⟨_,c,fun k U V h => ?_,fun U h => ?_⟩
  · obtain ⟨a,e,rfl⟩ := Option.bind_eq_some_iff.mp h
    exact (yes_right (fun _ => Wide.blkA_iff) k).1 e
  · obtain ⟨V,h⟩ := h
    obtain ⟨_,x,H,_⟩ := h.good
    obtain ⟨N,d⟩ := blk_halts (lf:=Wide.blkAQ) ((ranked_iff_acc H.valid).mpr ((ranked_iff_acc H.valid).mp ⟨x,H.rank⟩))
    obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp (d N le_rfl)
    refine ⟨N,?_⟩
    rw [e]
    cases a with
    | none => exact absurd e (no_right (fun _ => Wide.blkA_iff) h N)
    | some W => rfl
theorem right_ordE_self : Right SR OutsideFour.OrdE := by
  refine ⟨fun k P => bif decide (OrdETest.inE k P = some true) then some P else none,?_,fun k P Q h => ?_,fun P h => ?_⟩
  · have t : Computable fun p : ℕ × Pat => decide (OrdETest.inE p.1 p.2 = some true) := by
      have k : Computable fun r : Option Bool => decide (r = some true) := Computable.of_eq (Primrec.dom_finite _).to_comp fun _ => rfl
      exact k.comp inE_computable
    exact Computable.cond t (Computable.option_some.comp .snd) (Computable.const none)
  · by_cases t : OrdETest.inE k P = some true
    · simp only [t,decide_true,cond_true,Option.some.injEq] at h
      exact h ▸ SR.refl (OrdETest.inE_yes t)
    · simp [t] at h
  · obtain ⟨x,r,_⟩ := OutsideFour.OrdE.low h
    obtain ⟨N,d⟩ := OrdETest.inE_halts h.valid ⟨x,r⟩
    obtain ⟨a,e⟩ := Option.isSome_iff_exists.mp (d N le_rfl)
    cases a with
    | true => exact ⟨N,by simp [e]⟩
    | false => exact absurd h (OrdETest.inE_no e)
theorem right_blkG : Right SR fun P => ∃ U, P = stem++U ∧ BlkG U := by
  obtain ⟨p,c,s,t⟩ := stand_in
  have cond : Computable fun q : ℕ × Pat => decide (q.2 = stem ++ q.2.drop 3) := by comp
  have drop : Computable fun q : ℕ × Pat => q.2.drop 3 := by comp
  have put : Computable fun V : Pat => stem ++ V := by comp
  refine ⟨fun k P => bif decide (P = stem ++ P.drop 3) then (p k (P.drop 3)).map (fun V => stem ++ V) else none,
    Computable.cond cond (Computable.option_map (c.comp .fst drop) (put.comp .snd).to₂) (Computable.const none),fun k P Q e => ?_,?_⟩
  · dsimp only at e
    by_cases q : P = stem ++ P.drop 3
    · rw [decide_eq_true q] at e
      obtain ⟨V,e1,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [q]; exact .block (s _ _ _ e1)
    · rw [decide_eq_false q] at e; cases e
  · rintro _ ⟨U,rfl,b⟩
    obtain ⟨k,e⟩ := t U b
    exact ⟨k,by dsimp only; rw [show (stem++U).drop 3 = U from rfl,decide_eq_true rfl]; simpa using e⟩

def AddD (P : Pat) (ps : List Pat) : Prop := ∃ U D, ps = [U,base++D] ∧ P = inflate U D ∧ Valid U ∧ Valid (base++D) ∧ Stable U ∧ Isolated D
def TimesD (P : Pat) (ps : List Pat) : Prop := ∃ D, ps = [base++D] ∧ P = omegaPointer D ∧ Valid (base++D) ∧ Stable (base++D) ∧ Isolated D ∧ 0 < D.length
def BackD (P : Pat) (ps : List Pat) : Prop := ∃ Q, ps = [Q] ∧ Valid P ∧ Unary P Q

def cutAdd (q : ℕ × Pat) : Option (List Pat) :=
  if q.2 = inflate (q.2.take q.1) (unLift (q.1-2) (q.2.drop q.1)) ∧ patternSyntax (q.2.take q.1) = true ∧ patternSyntax (base++unLift (q.1-2) (q.2.drop q.1)) = true ∧
    stableOK (q.2.take q.1) = true ∧ isolatedOK (unLift (q.1-2) (q.2.drop q.1)) = true then some [q.2.take q.1,base++unLift (q.1-2) (q.2.drop q.1)] else none
def cutTimes (q : ℕ × Pat) : Option (List Pat) :=
  if q.2 = omegaPointer (q.2.dropLast.drop 2) ∧ patternSyntax (base++q.2.dropLast.drop 2) = true ∧ stableOK (base++q.2.dropLast.drop 2) = true ∧
    isolatedOK (q.2.dropLast.drop 2) = true ∧ 0 < (q.2.dropLast.drop 2).length then some [base++q.2.dropLast.drop 2] else none
def cutBack (q : ℕ × Pat) : Option (List Pat) := if patternSyntax q.2 = true then (childOf q.2).map fun Q => [Q] else none
theorem cutAdd_c : Computable cutAdd := by unfold cutAdd; comp
theorem cutTimes_c : Computable cutTimes := by unfold cutTimes; comp
theorem cutBack_c : Computable cutBack := by unfold cutBack; comp

theorem op_add : OpOk SR AddD := by
  have g : Computable fun q : Pat × List Pat => inflate ((q.2[0]?).getD []) (((q.2[1]?).getD []).drop 2) := by comp
  refine .of_parts cutAdd_c g (fun c P ps bs e k => ?_) fun P ps ⟨U,D,h,e,vU,vD,s,d⟩ => ?_
  · unfold cutAdd at e
    split at e
    swap; · cases e
    next t =>
    cases e
    obtain ⟨t0,t1,t2,t3,t4⟩ := t
    have vU := valid_iff_syntax.mpr t1
    cases k with
    | cons k0 k => cases k with
      | cons k1 k => cases k; dsimp only at t0 ⊢; rw [t0]; exact .add vU (valid_iff_syntax.mpr t2) ((stableOK_iff vU).mp t3) (isolatedOK_iff.mp t4) k0 k1
  · subst h e
    refine ⟨U.length,?_⟩
    have a : (inflate U D).take U.length = U := by unfold inflate; rw [List.take_left]
    have b : unLift (U.length-2) ((inflate U D).drop U.length) = D := by unfold inflate; rw [List.drop_left,unLift_lift]
    unfold cutAdd
    simp only [a,b]
    rw [if_pos ⟨trivial,valid_iff_syntax.mp vU,valid_iff_syntax.mp vD,(stableOK_iff vU).mpr s,isolatedOK_iff.mpr d⟩]
theorem op_times : OpOk SR TimesD := by
  have g : Computable fun q : Pat × List Pat => timesS ((q.2[0]?).getD []) := by unfold timesS; comp
  refine .of_parts cutTimes_c g (fun c P ps bs e k => ?_) fun P ps ⟨D,h,e,v,s,d,l⟩ => ?_
  · unfold cutTimes at e
    split at e
    swap; · cases e
    next t =>
    cases e
    obtain ⟨t0,t1,t2,t3,t4⟩ := t
    have v := valid_iff_syntax.mpr t1
    cases k with
    | cons k0 k => cases k; dsimp only at t0 ⊢; rw [t0]; exact .times v ((stableOK_iff v).mp t2) (isolatedOK_iff.mp t3) t4 k0
  · subst h e
    refine ⟨0,?_⟩
    have a : (omegaPointer D).dropLast.drop 2 = D := by unfold omegaPointer; rw [List.dropLast_concat]; rfl
    unfold cutTimes
    simp only [a]
    rw [if_pos ⟨trivial,valid_iff_syntax.mp v,(stableOK_iff v).mpr s,isolatedOK_iff.mpr d,l⟩]
theorem op_back : OpOk SR BackD := by
  have g : Computable fun q : Pat × List Pat => backS q.1 ((q.2[0]?).getD []) := by unfold backS AppReverseF.succExt; comp
  refine .of_parts cutBack_c g (fun c P ps bs e k => ?_) fun P ps ⟨Q,h,v,w⟩ => ?_
  · unfold cutBack at e
    split at e
    swap; · cases e
    next t =>
    obtain ⟨Q,q,rfl⟩ := Option.map_eq_some_iff.mp e
    cases k with
    | cons k0 k => cases k; exact .back (valid_iff_syntax.mpr t) (childOf_iff.mp q) k0
  · subst h
    refine ⟨0,?_⟩
    unfold cutBack
    rw [if_pos (valid_iff_syntax.mp v),childOf_iff.mpr w]; rfl

/-- The leaves and the operations together. -/
def DG (P : Pat) (ps : List Pat) : Prop := ((ps = [] ∧ (OutsideFour.OrdE P ∨ ∃ U, P = stem++U ∧ BlkG U)) ∨ AddD P ps) ∨ TimesD P ps ∨ BackD P ps
theorem ordG_cls (h : OrdG P) : More.Cls DG P := by
  have nil : ∀ {P : Pat}, OutsideFour.OrdE P → More.Cls DG P := fun h => .mk (ps:=[]) (.inl (.inl ⟨rfl,.inl h⟩)) fun _ m => by cases m
  induction h with
  | mixed r => exact nil (.mixed r)
  | path r => exact nil (.path r)
  | pure v q => exact nil (.pure v q)
  | block p => exact nil (.block p)
  | extra v k =>
    rcases k with k|k
    · exact nil (.extra v (.inl k))
    · exact .mk (ps:=[]) (.inl (.inl ⟨rfl,.inr k⟩)) fun _ m => by cases m
  | add u v s d iu iv => exact .mk (.inl (.inr ⟨_,_,rfl,rfl,u.valid,v.valid,s,d⟩)) (two_mem iu iv)
  | times u s d l iu => exact .mk (.inr (.inl ⟨_,rfl,rfl,u.valid,s,d,l⟩)) (one_mem iu)
  | back q v w iq => exact .mk (.inr (.inr ⟨_,rfl,v,w⟩)) (one_mem iq)
theorem right_ordG : Right SR OrdG :=
  (((right_ordE_self.or right_blkG).leaf.or op_add).or (op_times.or op_back)).cls.mono fun _ h => ordG_cls h
/-- **From a tape of `OrdG` a tape of `OrdE` with the same rank, by one program**, for tapes of any size and with no hypothesis. -/
theorem finds_ordG : Finds OrdG OutsideFour.OrdE := by
  obtain ⟨f,c,s,d⟩ := right_ordG.named
  refine ⟨f,c,fun P x h _ r _ => ?_⟩
  obtain ⟨Q,m⟩ := Part.dom_iff_mem.mp (d P h)
  obtain ⟨e,⟨y,q,q'⟩,_⟩ := s P Q m
  exact ⟨Q,m,e,e.valid,hasRankRaw_unique q r ▸ q'⟩
/-- **Names for `OrdG` are the same question as names for `OrdE`.** -/
theorem ordG_iff : Names OrdG ↔ Names OutsideFour.OrdE := ⟨fun h => h.mono fun _ => toG,fun h => finds_ordG.names h⟩
theorem ordG_iff' : Names OrdG ↔ NamesC ∧ JumpP := ordG_iff.trans NOrdE.ordE_iff

end Tail
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.finds_ordG
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.ordG_iff'
