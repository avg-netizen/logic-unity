import LogicUnity.CrossRepo.RoadCrossRootLeafNav

/-!
# CROSS-ROOT: a fuel bound for the digits of a named tape

`digitsOf` finds the digits of an ordinal `x` by a descent in the cone of a chain root. If `x` is
the rank of a tape `X` of that cone, then every tape at which the descent makes a call has at
most `X.length+2` rows (`short_state`), and every index it searches for is at most `X.length+1`
(`dstep_enough`). The tapes are different, so `tapeFuel X.length` is enough: `digitsOf_enough`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open RawFrozenSuffixCopy RawTransientClosure RawReplicaSweep
open LogicUnity.Lanes.AstraA6.BlockAmplification RawIsolatedProduct
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q R C X W D : Pat} {x v b y c a : O} {n m : ℕ}
variable {s t : DState} {lt : List Step → Bool} {r : Digits × List Step}

theorem firstOk_less {p : ℕ → Bool} : ∀ {f f' m r : ℕ}, firstOk p f m = some r → r < m+f' →
    firstOk p f' m = some r
  | 0,_,_,_,h,_ => by cases h
  | f+1,f',m,r,h,l => by
    have a := (firstOk_some h).1
    obtain ⟨f',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f' ≠ 0)
    rw [firstOk] at h ⊢
    split_ifs at h ⊢
    · exact h
    · exact firstOk_less h (by omega)

/-- The least hit is at most any hit. -/
theorem firstOk_hit {p : ℕ → Bool} {f k r : ℕ} (h : firstOk p f 0 = some r) (e : p k = true) :
    firstOk p (k+1) 0 = some r := by
  refine firstOk_less h ?_
  by_contra l
  have := (firstOk_some h).2.2 k (Nat.zero_le _) (by omega)
  rw [e] at this; cases this

theorem pre_rank (h : Root P) (pre : Q <+: P) (two : 2 ≤ Q.length) (r : HasRankRaw P a)
    (q : HasRankRaw Q c) : c ≤ a := by
  obtain ⟨y,le,ry⟩ := reach_rank (reach_pre h pre two) r
  exact (hasRankRaw_unique q ry).le.trans le

/-! ## What a state knows about the target -/

theorem DGood.sees (g : Jumps T F) (h : DGood T n x s v b y) (w : Reaches (family T n) X)
    (rx : HasRankRaw X x) : Reaches (tapeOf s.pre s.block) X ∧ tapeOf s.pre s.block ≠ X := by
  have l : x < v+b := by rw [h.value]; exact (add_lt_add_iff_left v).mpr h.room
  have R := (rootAt g n).1
  refine ⟨linear (root_acc R) R w (cwalk_reach R h.walk) rx h.rank l,fun e => ?_⟩
  exact l.ne (hasRankRaw_unique rx (e ▸ h.rank))

theorem ask_tape (o : Oracle T n x lt) {ss : List Step} (w : cwalk (family T n) ss = some Q)
    (r : HasRankRaw Q c) : lt ss = true ↔ x < c := o ss c ⟨Q,w,r⟩

/-- **No shorter prefix is above the target: then the tape is short.** -/
theorem short_state (g : Jumps T F) (o : Oracle T n x lt) (h : DGood T n x s v b y)
    (w : Reaches (family T n) X) (rx : HasRankRaw X x)
    (no : firstOk (fun m => lt (cutWalk s m)) s.block.length 0 = none) :
    (tapeOf s.pre s.block).length ≤ X.length+2 := by
  by_contra l
  have hP := h.root g
  obtain ⟨wX,_⟩ := h.sees g w rx
  have two := (hP.reached wX).valid.base_len
  have len := tape_len s.pre s.block
  generalize hp : tapeOf s.pre s.block = P at *
  have l1 : (P.take (X.length+1)).length = X.length+1 := List.length_take_of_le (by omega)
  have l2 : (P.take (X.length+2)).length = X.length+2 := List.length_take_of_le (by omega)
  have w1 := over_pre hP (List.take_prefix (X.length+1) P) (by omega) wX
  have r1 := reach_pre hP (List.take_prefix (X.length+1) P) (by omega)
  have r2 := reach_pre hP (List.take_prefix (X.length+2) P) (by omega)
  have h2 := hP.reached r2
  obtain ⟨c1,k1⟩ := (hP.reached r1).ranked
  obtain ⟨c2,k2⟩ := h2.ranked
  have gap := prefix_gap h2.valid h2.stable h2.free k2 k1
    (List.take_prefix_take_left (Nat.le_succ _)) (by omega) (by omega)
  obtain ⟨x',le,rx'⟩ := reach_rank w1 k1
  rw [← hasRankRaw_unique rx rx'] at le
  have up : x < c2 := (Order.lt_add_one_iff.mpr le).trans_le gap
  rcases Nat.lt_or_ge (X.length+2) (3+(sumRows s.pre).length) with q|q
  · have pre : base ++ sumRows s.pre <+: P := hp ▸ tape_start s.pre s.block
    have e : (base ++ sumRows s.pre).length = 2+(sumRows s.pre).length := by
      rw [List.length_append]; rfl
    have pr := List.prefix_of_prefix_length_le (List.take_prefix (X.length+2) P) pre (by omega)
    have := pre_rank (hP.reached (reach_pre hP pre (by omega))) pr (by omega) h.fits.body.rank k2
    have vx : v ≤ x := by rw [h.value]; exact le_self_add
    exact absurd up (not_lt.mpr (this.trans vx))
  · have cw : cwalk (family T n) (cutWalk s (X.length+2-(3+(sumRows s.pre).length))) =
        some (P.take (X.length+2)) := by
      refine walk_snoc (hp ▸ h.walk) (cut_iff.mpr ⟨by omega,by omega,?_⟩)
      congr 1; omega
    have := firstOk_none no (Nat.zero_le _)
      (by omega : X.length+2-(3+(sumRows s.pre).length) < 0+s.block.length)
    rw [(ask_tape o cw k2).mpr up] at this
    cases this

/-! ## The searches -/

theorem test_calls (g : Jumps T F) (o : Oracle T n x lt) (h : DGood T n x s v b y)
    (w : Reaches (family T n) X) (rx : HasRankRaw X x)
    (tag : Raw.case (tapeOf s.pre s.block) = .limit) :
    lt (s.walk ++ [.call (X.length+1)]) = true := by
  have hP := h.root g
  obtain ⟨wX,ne⟩ := h.sees g w rx
  obtain ⟨A,eA,lA⟩ := some_child hP.valid tag X.length
  obtain ⟨B,eB,_⟩ := some_child hP.valid tag (X.length+1)
  have two := hP.valid.base_len
  have hA := hP.child eA
  have hB := hP.child eB
  have wA := over_child hP eA (List.prefix_refl A) (by omega) wX ne
  obtain ⟨a,ra⟩ := hA.ranked
  obtain ⟨b,rb⟩ := hB.ranked
  have ll : A.length < B.length := longer hP.valid tag (m:=X.length+1)
    (by simpa [rawStep,tag] using eA) (by simpa [rawStep,tag] using eB)
  have gap := prefix_gap hB.valid hB.stable hB.free rb ra (child_prefix eA eB (Nat.le_succ _))
    hA.valid.base_len ll
  obtain ⟨x',le,rx'⟩ := reach_rank wA ra
  rw [← hasRankRaw_unique rx rx'] at le
  exact (ask_tape o (walk_snoc (s:=.call (X.length+1)) h.walk eB) rb).mpr ((Order.lt_add_one_iff.mpr le).trans_le gap)

theorem test_copies (g : Jumps T F) (o : Oracle T n x lt) (h : DGood T n x s v b y)
    (w : Reaches (family T n) X) (rx : HasRankRaw X x) (e : s.block = initial D)
    (k : Block D c) : lt (copyWalk s D (X.length+1)) = true := by
  have hP := h.root g
  obtain ⟨wX,ne⟩ := h.sees g w rx
  have rk : ∀ j, HasRankRaw (tapeOf (s.pre++[(D,j+1)]) D) (v+c*((j+2:ℕ):O)) := fun j => by
    rw [tape_copy_two]
    exact (h.fits.body.sum ((Body.ofBlock k).reps (j+2))).rank
  have cw := h.copy e k X.length
  rw [copyWalk,cwalk_append,h.walk,Option.bind_some] at cw
  obtain ⟨B,eB,cw⟩ := Option.bind_eq_some_iff.mp cw
  obtain ⟨Q,eQ,cw⟩ := Option.bind_eq_some_iff.mp cw
  obtain rfl := Option.some.inj cw
  obtain ⟨_,_,tk⟩ := cut_iff.mp eQ
  have len : X.length < (tapeOf (s.pre++[(D,X.length+1)]) D).length := by
    rw [tape_copy_two,List.length_append,stack_len,RawTransientClosure.copies_len]
    have : X.length+2 ≤ (Above.leaf++D).length*(X.length+2) :=
      Nat.le_mul_of_pos_left _ (by simp [Above.leaf])
    omega
  have wQ := over_child hP eB (tk ▸ List.take_prefix _ B) len wX ne
  obtain ⟨x',le,rx'⟩ := reach_rank wQ (rk _)
  rw [← hasRankRaw_unique rx rx'] at le
  refine (ask_tape o (h.copy e k _) (rk _)).mpr (le.trans_lt ((add_lt_add_iff_left v).mpr ?_))
  exact (mul_lt_mul_iff_right₀ k.positive).mpr (by exact_mod_cast Nat.lt_succ_self _)

/-- **A step needs no more budget than `X.length+2`.** -/
theorem dstep_enough (g : Jumps T F) (o : Oracle T n x lt) (h : DGood T n x s v b y)
    (w : Reaches (family T n) X) (rx : HasRankRaw X x) {f : ℕ} {z}
    (e : dstep lt f s = some z) : dstep lt (X.length+2) s = some z := by
  have nx := (dstep_spec g o h).1 _ _ e
  unfold dstep at e ⊢
  split at e
  next c => rw [if_pos c]; exact e
  next c0 =>
    rw [if_neg c0]
    split at e
    next m q => exact e
    next q =>
      split at e
      next c => rw [if_pos c]; exact e
      next cM =>
        rw [if_neg cM]
        split at e
        next c =>
          rw [if_pos c]
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp e
          obtain ⟨d,k,_⟩ := (c ▸ h.block : Block (initial s.block.dropLast) b).prefix
          rw [firstOk_hit hj (test_copies g o h w rx c k)]; rfl
        next c =>
          rw [if_neg c]
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp e
          have small : firstOk (fun i => lt (s.walk ++ [.call i])) (X.length+2) 0 = some j := by
            by_cases l : j < X.length+2
            · exact firstOk_less hj (by omega)
            obtain ⟨⟨_,_,_,i⟩,_⟩ := nx
            have wt := i.walk
            dsimp only at wt
            rw [cwalk_append,h.walk,Option.bind_some] at wt
            obtain ⟨B,eB,_⟩ := Option.bind_eq_some_iff.mp wt
            have eB : rawStep (tapeOf s.pre s.block) j = some B := eB
            have tag : Raw.case (tapeOf s.pre s.block) = .limit := by
              cases t : Raw.case (tapeOf s.pre s.block) with
              | limit => rfl
              | zero => simp [rawStep,t] at eB
              | del | successor | M => simp [rawStep,t,show j ≠ 0 by omega] at eB
            exact firstOk_hit hj (test_calls g o h w rx tag)
          rw [small]; rfl

/-! ## The loop -/

/-- After a cut no further cut is possible. -/
theorem cut_once (o : Oracle T n x lt) (h : DGood T n x s v b y)
    (e : firstOk (fun m => lt (cutWalk s m)) s.block.length 0 = some m)
    (i : Inv T n x ⟨cutWalk s m,s.pre,s.block.take m⟩) :
    firstOk (fun j => lt (cutWalk ⟨cutWalk s m,s.pre,s.block.take m⟩ j)) (s.block.take m).length 0
      = none := by
  obtain ⟨_,_,_,i⟩ := i
  have ml := firstOk_lt e
  cases q : firstOk (fun j => lt (cutWalk ⟨cutWalk s m,s.pre,s.block.take m⟩ j))
    (s.block.take m).length 0 with
  | none => rfl
  | some j =>
    have jl := firstOk_lt q
    have yes := (firstOk_some q).2.1
    have jm : j < m := by rw [List.length_take] at jl; omega
    have no := (firstOk_some e).2.2 j (Nat.zero_le _) jm
    obtain ⟨c,kc,_,wc⟩ := h.cut (m:=j) (by omega)
    obtain ⟨_,_,_,wd⟩ := i.cut (m:=j) (jl.trans_eq (Nat.zero_add _))
    dsimp only at wd yes no
    rw [List.take_take,Nat.min_eq_left jm.le] at wd
    have rc : HasRankRaw (tapeOf s.pre (s.block.take j)) (v+c) :=
      (h.fits.body.sum (Body.ofBlock kc)).rank
    rw [(ask_tape o wc rc).mpr ((ask_tape o wd rc).mp yes)] at no
    cases no

theorem dloop_list (g : Jumps T F) (o : Oracle T n x lt) (w : Reaches (family T n) X)
    (rx : HasRankRaw X x) {B : ℕ} : ∀ (f : ℕ) {s : DState}, Inv T n x s →
    dloop lt B f s = some r → ∃ ps : List Pat, ps.Nodup ∧
      (∀ R ∈ ps, Valid R ∧ R.length ≤ X.length+2 ∧ Reaches (tapeOf s.pre s.block) R) ∧
      dloop lt (X.length+2) (2*ps.length+2) s = some r ∧
      (firstOk (fun m => lt (cutWalk s m)) s.block.length 0 = none →
        dloop lt (X.length+2) (2*ps.length+1) s = some r)
  | 0,_,_,h => by cases h
  | f+1,s,⟨v,b,y,i⟩,h => by
    rw [dloop] at h
    obtain ⟨z,e,k⟩ := Option.bind_eq_some_iff.mp h
    have nx := (dstep_spec g o i).1 _ _ e
    have e' := dstep_enough g o i w rx e
    cases z with
    | inr r' =>
      obtain rfl := Option.some.inj k
      have go : ∀ k, dloop lt (X.length+2) (k+1) s = some r' := fun k => by
        rw [dloop,e']; rfl
      exact ⟨[],List.nodup_nil,fun _ m => (List.not_mem_nil m).elim,go _,fun _ => go _⟩
    | inl t =>
      have go : ∀ k, dloop lt (X.length+2) (k+1) s = dloop lt (X.length+2) k t := fun k => by
        rw [dloop,e']; rfl
      obtain ⟨ps,nd,all,run,run'⟩ := dloop_list g o w rx f nx.1 k
      have wt := nx.2.to_reflTransGen
      cases q : firstOk (fun m => lt (cutWalk s m)) s.block.length 0 with
      | some m =>
        have ne : s.block ≠ [] := by
          intro c; rw [c] at q; cases q
        have et : t = ⟨cutWalk s m,s.pre,s.block.take m⟩ := by
          have : dstep lt B s = some (.inl ⟨cutWalk s m,s.pre,s.block.take m⟩) := by
            rw [dstep,if_neg ne,q]
          rw [e] at this
          exact Sum.inl.inj (Option.some.inj this)
        subst et
        refine ⟨ps,nd,fun S m => ⟨(all S m).1,(all S m).2.1,?_⟩,?_,fun c => by cases c⟩
        · exact Relation.ReflTransGen.trans (all S m).2.2 wt
        · rw [go]; exact run' (cut_once o i q nx.1)
      | none =>
        have short := short_state g o i w rx q
        have hP := i.root g
        have fin : dloop lt (X.length+2) (2*(tapeOf s.pre s.block::ps).length+1) s = some r := by
          rw [go,List.length_cons]; exact run
        refine ⟨tapeOf s.pre s.block::ps,List.nodup_cons.mpr ⟨fun m => ?_,nd⟩,fun S m => ?_,
          ?_,fun _ => fin⟩
        · refine acc_loop (root_acc hP) ?_
          exact Relation.TransGen.trans_right (all _ m).2.2 nx.2
        · rcases List.mem_cons.mp m with rfl|m
          · exact ⟨hP.valid,short,Reaches.refl _⟩
          · exact ⟨(all S m).1,(all S m).2.1,Relation.ReflTransGen.trans (all S m).2.2 wt⟩
        · rw [go,List.length_cons]
          exact dloop_more run
where
  dloop_more {B k : ℕ} {t : DState} (h : dloop lt B (2*k+2) t = some r) :
      dloop lt B (2*(k+1)+1) t = some r := dloop_next _ h
  dloop_next {B : ℕ} : ∀ (k : ℕ) {t : DState}, dloop lt B k t = some r →
      dloop lt B (k+1) t = some r
    | 0,_,h => by cases h
    | k+1,t,h => by
      rw [dloop] at h ⊢
      obtain ⟨z,e,h⟩ := Option.bind_eq_some_iff.mp h
      rw [e,Option.bind_some]
      cases z with
      | inl t => exact dloop_next k h
      | inr r => exact h

theorem dloop_add {B k k' : ℕ} (l : k ≤ k') (h : dloop lt B k t = some r) :
    dloop lt B k' t = some r := by
  induction l with
  | refl => exact h
  | step _ ih => exact dloop_list.dloop_next _ ih

theorem dloop_wide {B B' : ℕ} (l : B ≤ B') : ∀ (k : ℕ) {t : DState}, dloop lt B k t = some r →
    dloop lt B' k t = some r
  | 0,_,h => by cases h
  | k+1,t,h => by
    rw [dloop] at h ⊢
    obtain ⟨z,e,h⟩ := Option.bind_eq_some_iff.mp h
    have e' : dstep lt B' t = some z := by
      unfold dstep at e ⊢
      split at e
      next c => rw [if_pos c]; exact e
      next c =>
        rw [if_neg c]
        split at e
        next => exact e
        next =>
          split at e
          next c => rw [if_pos c]; exact e
          next c =>
            rw [if_neg c]
            split at e
            next c =>
              rw [if_pos c]
              obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp e
              rw [firstOk_less hj (by have := firstOk_lt hj; omega)]; rfl
            next c =>
              rw [if_neg c]
              obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp e
              rw [firstOk_less hj (by have := firstOk_lt hj; omega)]; rfl
    rw [e',Option.bind_some]
    cases z with
    | inl t => exact dloop_wide l k h
    | inr r => exact h

/-- **The digits of the rank of a tape `X` are found with `tapeFuel X.length`**, by every oracle. -/
theorem digitsAt_enough (g : Jumps T F) (o : Oracle T n x lt) (w : Reaches (family T n) X)
    (rx : HasRankRaw X x) (l : x < ceilingAt (stage F n)) :
    ∃ r, digitsAt T n lt (tapeFuel X.length) = some r := by
  obtain ⟨N,r,h⟩ := digitsAt_halts g o l
  obtain ⟨ps,nd,all,run,_⟩ := dloop_list g o w rx _ (start_inv g l) (h N le_rfl)
  have c := nodup_valid_length_le nd fun R m => ⟨(all R m).1,(all R m).2.1⟩
  exact ⟨r,dloop_add (by unfold tapeFuel; omega) (dloop_wide (by unfold tapeFuel; omega) _ run)⟩

theorem digitsOf_enough (g : Jumps T F) {i : CutAddr} (e : cwalk (family T i.1) i.2 = some X)
    (rx : HasRankRaw X x) (l : i.1 < n) :
    ∃ r, digitsOf T n (tapeFuel X.length) i = some r := by
  have d : denotesE T i x := ⟨X,e,rx⟩
  have w := cwalk_reach (rootAt g i.1).1 e
  exact digitsAt_enough g (nameOracle_spec g d n)
    ((reach_pre (rootAt g n).1 (ordered l.le) (rootAt g i.1).1.valid.base_len).trans w) rx
    (below_root g d l)

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsOf_enough
