import LogicUnity.CrossRepo.CodexCrossRootWeakIndex

/-!
# CROSS-ROOT. Reflecting rank from any placed right factor

Under an arbitrary pivot a call on the right is still a literal call on
the whole. The only exceptions are the empty word and a return to 3.
In the latter case reflection follows from the prefix and the law for
multiplication by omega. Both exceptional calls strictly lower rank.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

open Back (Pre)
theorem pre_left (v : Pre (V++D)) : Pre V :=
  ⟨(Linked.cat.mp v.linked).1,Count.valid_left v.valid,Count.stable_left v.valid v.stable⟩

theorem pre_layer (u : Pre U) (v : Pre V) (p : ℕ) : Pre (layer p U V) := by
  refine ⟨Linked.cat.mpr ⟨u.linked,v.linked.place p U.length⟩,?_,?_⟩ <;> rw [as_layer]
  · exact lay_valid u.valid v.valid
  · exact lay_stable v.valid v.stable v.linked u.stable

theorem pre_step (v : Pre V) (l : Linked W) (e : rawStep (stem++V) m = some (stem++W)) :
    Pre W := ⟨l,raw_call_valid v.valid e,raw_stable v.valid v.stable ⟨_,e⟩⟩

theorem weak_pre (v : Weak V y) : Pre V := ⟨v.linked,v.valid,v.stable⟩

theorem pre_prefix (u : Pre (U++V)) (r : Ranked (stem++(U++V))) (v : V ≠ []) :
    Below (stem++(U++V)) (stem++U) := by
  have s := RawStablePrefixAccess.complete_prefix_reached u.valid u.stable r
    (show 2 ≤ (stem++U).length by simp; omega) (by simp)
  rw [←List.append_assoc,List.take_left,List.append_assoc] at s
  rcases reaches_head s with e|⟨m,Q,a,b⟩
  · have := congrArg List.length e
    simp at this
    contradiction
  exact ⟨Q,m,a,b⟩

theorem weak_prefix (u : Weak (U++V) x) :
    ∃ y, Weak U y ∧ y ≤ x := by
  have p := pre_left (weak_pre u)
  by_cases v : V = []
  · subst V; exact ⟨_,by simpa using u,le_rfl⟩
  obtain ⟨Q,m,a,b⟩ := pre_prefix (weak_pre u) ⟨_,u.rank⟩ v
  obtain ⟨y,l,r⟩ := reach_rank (b.tail ⟨m,a⟩) u.rank
  exact ⟨_,⟨p.linked,p.valid,p.stable,r⟩,l⟩

def First (V : Pat) : Prop := V = [] ∨ ∃ D, V = D++[nodeRow 3 (slot D)]

theorem layer_call (u : Pre U) (v : Pre V) (f : ¬ First V)
    (e : rawStep (stem++V) m = some Q) (p : ℕ) :
    ∃ W, Q = stem++W ∧ Pre W ∧
      rawStep (stem++layer p U V) m = some (stem++layer p U W) := by
  obtain ⟨D,t,rfl⟩ := (nil_or_last V).resolve_left fun h => f (.inl h)
  have q := v.valid
  rw [←List.append_assoc] at q
  rw [as_layer]
  rcases Form.view (rowAt_last q) (v.linked t (by simp)) with hi|⟨r,lo,fit,rfl⟩
  · obtain ⟨tag,g⟩ := active_tags (pivot:=p) u.valid q hi
    rw [←List.append_assoc,rawStep,tag] at e
    rw [rawStep,g]
    by_cases n : (body D t).isNone = true
    · rw [if_pos n] at e ⊢
      have h : m = 0 ∧ stem++D = Q := by simpa [List.dropLast_concat] using e
      refine ⟨D,h.2.symm,pre_left v,?_⟩
      simp [h.1,lay_snoc,as_layer]
    rw [if_neg n] at e ⊢
    obtain ⟨out,l,r,b⟩ := active_moves_at_cut (pivot:=p) u.valid u.stable q (pre_left v).linked hi
    have h : m = 0 ∧ M (stem++D++[t]) = some Q := by simpa using e
    obtain ⟨W,rfl,d,k⟩ := same_of_map l r b Q h.2
    refine ⟨W,rfl,pre_step v k (m:=m) ?_,?_⟩
    · rw [←List.append_assoc,rawStep,tag,if_neg n]; exact e
    · simp [h.1,d,as_layer]
  have big : 4 ≤ (stem++D).length+1 := by simp
  have lt : 4 ≤ r := by
    have ne : 3 ≠ r := by
      rintro rfl
      exact f (.inr ⟨D,by rw [StandIns.slot_eq']⟩)
    omega
  obtain ⟨a,b⟩ := node_tags (pivot:=p) (U:=U) (D:=D) lo big
  have H : Product.Same p U (E (stem++(D++[nodeRow r ((stem++D).length+1)])) (m+1))
      (E (lay p U (D++[nodeRow r ((stem++D).length+1)])) (m+1)) := by
    rw [← List.append_assoc,lay_node _ _ lo big,raised _ _ lt,expand_node (by omega),expand_node (by omega)]
    obtain ⟨out,g,h,k⟩ := iterate_at_cut (pivot:=p) u.valid (pre_left v).valid (pre_left v).linked lt fit (m+1)
    exact same_of_map g h k
  obtain ⟨W,rfl,d,k⟩ := H Q (by simpa only [rawStep,a] using e)
  exact ⟨_,rfl,pre_step v k e,by simpa only [rawStep,b,as_layer] using d⟩

theorem acc_single {α : Type} {r : α → α → Prop} {a : α} (h : Acc (Relation.TransGen r) a) :
    Acc r a := by
  induction h with
  | intro a _ ih => exact Acc.intro a fun b e => ih _ (.single e)

theorem layer_right_ranked (u : Pre U) (v : Pre V) (r : Ranked (stem++layer p U V)) :
    Ranked (stem++V) := by
  suffices H : ∀ P, Acc (Relation.TransGen (StepR rawStep)) P →
      ∀ V, P = stem++layer p U V → Pre V → Ranked (stem++V) from
    H _ ((ranked_iff_acc (pre_layer u v p).valid).mp r).transGen V rfl v
  intro P ac
  induction ac with
  | intro P pred ih =>
  rintro V rfl v
  by_cases f : First V
  · rcases f with rfl | ⟨D,rfl⟩
    · exact ⟨_,StandIns.stem_rank⟩
    have h := pre_layer u v p
    have head := h.valid
    have s := h.stable
    have acc : Acc (StepR rawStep) (stem++layer p U (D++[nodeRow 3 (slot D)])) := by
      exact acc_single (.intro _ pred)
    have e := RawStablePrefixAccess.complete_proper_prefix_strict head s
      ((ranked_iff_acc head).mpr acc) (show 2 ≤ (stem++layer p U D).length by simp; omega)
      (by simp [layer,relabel])
    have sn : stem++layer p U (D++[nodeRow 3 (slot D)]) =
        stem++layer p U D ++ [mapRow (jump p U.length) (nodeRow 3 (slot D))] := by
      rw [as_layer,lay_snoc,as_layer]
    rw [sn,List.take_left,←sn] at e
    obtain ⟨y,z⟩ := ih _ e D rfl (pre_left v)
    have w : Weak D y := ⟨(pre_left v).linked,(pre_left v).valid,(pre_left v).stable,z⟩
    exact ⟨_,w.first.rank⟩
  apply (ranked_iff_acc v.valid).mpr
  refine Acc.intro _ ?_
  rintro Q ⟨m,e⟩
  obtain ⟨W,rfl,w,d⟩ := layer_call u v f e p
  exact (ranked_iff_acc w.valid).mp (ih _ (.single ⟨_,d⟩) W rfl w)


theorem first_strict (v : Weak V y) (f : First V) (e : rawStep (stem++V) m = some Q)
    (r : HasRankRaw Q x) : x < y := by
  rcases f with rfl | ⟨D,rfl⟩
  · rw [hasRankRaw_unique v.rank StandIns.stem_rank]
    have h : Raw.case stem = .successor := by decide
    have a : m = 0 ∧ (stem++([] : Pat)).dropLast = Q := by simpa [rawStep,h] using e
    obtain rfl := a.2
    rw [hasRankRaw_unique r (.zero (by decide))]
    exact zero_lt_one
  obtain ⟨c,w,_⟩ := v.prefix
  rw [hasRankRaw_unique v.rank w.first.rank]
  have j : base ++ (Above.leaf++D) = stem++D := (List.append_assoc ..).symm
  have l : 0 < (Above.leaf++D).length := by simp [Above.leaf]
  have d : Valid (base++(Above.leaf++D)) := j ▸ w.valid
  have s : Stable (base++(Above.leaf++D)) := j ▸ w.stable
  have i : Isolated (Above.leaf++D) :=
    isolated_append leaf_solid.iso (fun t m => (w.linked t m).shell)
  have t : HasRankRaw (base++(Above.leaf++D)) c := j ▸ w.rank
  have p : stem++(D++[nodeRow 3 (slot D)]) = omegaPointer (Above.leaf++D) := by
    rw [omegaPointer,j,StandIns.slot_eq',List.append_assoc]
  rw [p,rawStep,show Raw.case (omegaPointer (Above.leaf++D)) = .limit from case_node _ 3 _] at e
  have q : E (omegaPointer (Above.leaf++D)) (m+1) = some Q := e
  rw [omega_children l d] at q
  obtain rfl := Option.some.inj q
  rw [hasRankRaw_unique r (repeated_isolated d s i t _).2.2]
  exact (isNormal_mul_right w.pos).strictMono (natCast_lt_omega0 _)

end LogicUnity.CrossRepo.CodexCrossRoot

