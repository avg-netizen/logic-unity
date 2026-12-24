import LogicUnity.CrossRepo.RoadRankThreeLeft
/-!
# Doubling at width 5

* `double`: let U be a valid stable tape whose rows after the first have length ≠ 3, and n its next address. The run of U(0,1,2,n,n+1)/2(2,n,n+1,n+2)/1 passes U with the linked copy
  of U above it. So the rank of the longer tape, if it has one, is at least twice that of U (`double_rank`), if the linked copy of U has a rank.
* `chainTape k`: k copies of the rows (0,1,2,n,n+1)/2(2,n,n+1,n+2)/1(0,1,2,n+1,n+2,n+3)/3, one after the other. They and their linked copies have ranks.
* `above_ge_chain`: the rank of S(2,3,4,5)(2,3,4,5,6) is at least that of each of them. So it is at least `nativeStartSup * ω` (`above_large`),
  and `nativeStartSup * ω + ω ≤ narrowSup 5` (`five_double`).
-/
namespace LogicUnity.CrossRepo.RoadRank.ThreeLeft
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawStableFrontier RawCallOrder RawFrozenSuffixCopy
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open ClaudeRank2Linked ClaudeRank2Sum
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param (Orbit.read)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch)

variable {U : Pat} {n k : ℕ}

/-! ## One call -/

/-- The rows after one call of the pair. -/
private theorem pair_call (v : Valid (U ++ [([0,1,2,n,n+1],2),([2,n,n+1,n+2],1)])) (s : Stable (U ++ [([0,1,2,n,n+1],2)])) (e : U.length+1 = n) (h : 3 ≤ n) :
    Raw.case (U ++ [([0,1,2,n,n+1],2),([2,n,n+1,n+2],1)]) = .M ∧ M (U ++ [([0,1,2,n,n+1],2),([2,n,n+1,n+2],1)]) =
      some (U ++ [([0,1,2,n,n+1],2),([0,1,2,n,n+1,n+2],3)] ++ [([0,1,2,n,n+1,n+2,n+3],3)]) := by
  have b : Stages.block [0,1] 2 n 0 0 = [([0,1,2,n,n+1],2)] := by simp [Stages.block,Stages.evens,Stages.cap,Stages.pairs,List.range'_succ]
  have g := RoadRank.LinkFrame.grow_tail (H := U) (W := []) (N := [0,1]) (b := 2) (c := n) (j := 0) (n := n+1) e rfl (by simp) (by omega) h (fun _ h => (List.not_mem_nil h).elim) (by simp)
    (by rw [b]; simpa [Stages.pair] using v) (by rw [b]; simpa using s)
  rw [b] at g
  simpa [Stages.pair,Stages.block,Stages.evens,Stages.cap,Stages.pairs,Stages.face,List.range'_succ] using g

/-- One more call copies U from its second row on: this is the linked copy of U above U. -/
private theorem copy_call (u : Valid U) (e : U.length+1 = n) (h : 3 ≤ n) (len : ∀ r ∈ U.drop 1, r.1.length ≠ 3) :
    copied (U ++ [([0,1,2,n,n+1],2),([0,1,2,n,n+1,n+2],3)] ++ [([0,1,2,n,n+1,n+2,n+3],3)]) = some (inflate U (body U)) := by
  obtain ⟨B,hB⟩ := u.starts
  have shape : U = ([0,1,2],1) :: U.drop 1 := by rw [← hB]; rfl
  have q : ((U ++ [([0,1,2,n,n+1],2),([0,1,2,n,n+1,n+2],3)] ++ [([0,1,2,n,n+1,n+2,n+3],3)]).drop 1).take (n-2) = U.drop 1 := by
    rw [List.append_assoc,List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega),List.take_of_length_le (by simp; omega)]
  have m : optMap (fun r : Row×ℕ => (ap r.1 [0,1,2,n,n+1,n+2,n+3] 3).map (fun s => (s,r.2))) (U.drop 1) = some ((U.drop 1).map (mapRow (·+n))) := by
    apply optMap_eq_map
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop hr)
    have : ap U[i].1 [0,1,2,n,n+1,n+2,n+3] 3 = some (U[i].1.map (·+n)) := by
      unfold ap
      rw [if_neg (by simp [fromEnd])]
      apply optMap_eq_map
      intro x hx
      have := (u.rows i hi).entry_le hx
      have e1 : fromEnd [0,1,2,n,n+1,n+2,n+3] (3+1) = n := rfl
      have e2 : fromEnd [0,1,2,n,n+1,n+2,n+3] (3+2) = 2 := rfl
      have e3 : fromEnd [0,1,2,n,n+1,n+2,n+3] 2 = n+2 := rfl
      unfold apEntry
      rw [e1,e2,e3,if_neg (by omega),List.headD_cons,if_neg (by omega)]
      by_cases a : x < 2
      · rw [if_pos a]
        interval_cases x
        · simp
        · simp [Nat.add_comm]
      · rw [if_neg a]; congr 1; omega
    rw [this]; rfl
  rw [copied_concat (by simp)]
  unfold copiedWith
  change (if _ then none else Option.map _ (optMap _ (((U ++ [([0,1,2,n,n+1],2),([0,1,2,n,n+1,n+2],3)] ++ [([0,1,2,n,n+1,n+2,n+3],3)]).drop 1).take (n-2)))) = _
  rw [q,if_neg (by simp [fromEnd]),List.dropLast_concat,m,Option.map_some]
  congr 1
  have dn : U.length-2 = n-3 := by omega
  have tail : (U.drop 1).map (mapRow (·+n)) = Lift (n-3) ((U.drop 1).map la) := by
    rw [Lift,List.map_map]
    apply List.map_congr_left
    intro r hr
    rw [Function.comp_apply,la_long (len r hr)]
    simp only [mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,sh,up]
    split_ifs <;> omega
  have head : body U = [([0,1,2,3,4],2),([0,1,2,3,4,5],3)] ++ (U.drop 1).map la := by
    conv_lhs => rw [shape]
    rfl
  rw [inflate,dn,head,tail,List.append_assoc]
  congr 1
  simp only [Lift,List.map_append]
  congr 1
  simp [mapRow,sh]
  omega

/-- **The run of U(0,1,2,n,n+1)/2(2,n,n+1,n+2)/1 passes U with its linked copy above it.** -/
theorem double (u : Valid U) (su : Stable U) (e : U.length+1 = n) (len : ∀ r ∈ U.drop 1, r.1.length ≠ 3)
    (v : Valid (U ++ [([0,1,2,n,n+1],2),([2,n,n+1,n+2],1)])) (s : Stable (U ++ [([0,1,2,n,n+1],2)])) :
    Ge (U ++ [([0,1,2,n,n+1],2),([2,n,n+1,n+2],1)]) (inflate U (body U)) := by
  have h : 3 ≤ n := by have := u.base_len; omega
  obtain ⟨c,m⟩ := pair_call v s e h
  have v' := M_valid v m
  have cp := copy_call u e h len
  have st : Stable (inflate U (body U)) := stable_after_copy (by rw [← lam_body]; exact lam_valid u) (by rw [← lam_body]; exact lam_stable u su) u.starts su
  have k : Raw.case (U ++ [([0,1,2,n,n+1],2),([0,1,2,n,n+1,n+2],3)] ++ [([0,1,2,n,n+1,n+2,n+3],3)]) = .M := by
    unfold Raw.case
    rw [if_neg (by simp),if_neg (by rw [cp]; simp),kind_concat (by simp)]
    simp
  have m' : M (U ++ [([0,1,2,n,n+1],2),([0,1,2,n,n+1,n+2],3)] ++ [([0,1,2,n,n+1,n+2,n+3],3)]) = some (inflate U (body U)) := by
    rw [M_eq,cp,Option.map_some,finish_stable st]
  have one : Ge (U ++ [([0,1,2,n,n+1],2),([2,n,n+1,n+2],1)]) (U ++ [([0,1,2,n,n+1],2),([0,1,2,n,n+1,n+2],3)] ++ [([0,1,2,n,n+1,n+2,n+3],3)]) :=
    Ge.call ⟨0,by simp only [rawStep,c]; simpa using m⟩
  exact one.trans (Ge.call ⟨0,by simp only [rawStep,k]; simpa using m'⟩)

/-- The rank is at least twice that of U, if the linked copy of U has a rank. -/
theorem double_rank {a t : Ordinal.{0}} (u : Valid U) (su : Stable U) (e : U.length+1 = n) (len : ∀ r ∈ U.drop 1, r.1.length ≠ 3)
    (v : Valid (U ++ [([0,1,2,n,n+1],2),([2,n,n+1,n+2],1)])) (s : Stable (U ++ [([0,1,2,n,n+1],2)]))
    (r : HasRankRaw U a) (l : Ranked (lam U)) (q : HasRankRaw (U ++ [([0,1,2,n,n+1],2),([2,n,n+1,n+2],1)]) t) : a+a ≤ t := by
  obtain ⟨c,l⟩ := l
  obtain ⟨_,_,z,le⟩ := sum_tape u su r u su r l
  obtain ⟨b,bt,w⟩ := double u su e len v s t q
  exact le.trans (hasRankRaw_unique w z ▸ bt)

/-! ## The tapes with k copies -/

/-- The rows (0,1,2,3,4)/2(2,3,4,5)/1(0,1,2,4,5,6)/3 of `AboveStarts.floor`. -/
def unitRows : Pat := [([0,1,2,3,4],2),([2,3,4,5],1),([0,1,2,4,5,6],3)]

/-- The base and k copies of these rows. -/
def chainTape (k : ℕ) : Pat := base ++ RawTransientClosure.copies 3 unitRows k

theorem chain_one : chainTape 1 = AboveStarts.floor := by decide

theorem chain_len (k : ℕ) : (chainTape k).length+1 = 3*k+3 := by
  rw [chainTape,List.length_append,RawTransientClosure.copies_len]; simp [base,unitRows]; omega

theorem chain_succ (k : ℕ) : chainTape (k+1) = chainTape k ++ [([0,1,2,3*k+3,3*k+3+1],2),([2,3*k+3,3*k+3+1,3*k+3+2],1)] ++
    [([0,1,2,3*k+3+1,3*k+3+2,3*k+3+3],3)] := by
  rw [chainTape,RawTransientClosure.copies,chainTape,List.append_assoc,List.append_assoc]
  congr 2
  simp [unitRows,mapRow,sh]
  omega

/-- S(2,3,4,5)(0,1,2,4,5,6)/3(0,1,2,3,6,7)/3. -/
def limitTape : Pat := AboveStarts.floor ++ [([0,1,2,3,6,7],3)]

theorem limit_calls : Branch limitTape (fun m => chainTape (2^(m+1))) :=
  Orbit.read (D := unitRows) (U := base) (b := 3) (i := 6) (by decide) (by decide)
    (show Valid (base ++ (unitRows ++ [LogicUnity.Lanes.AstraA7.Resumption.pt 3 6])) from valid_iff_syntax.mpr (by decide))

theorem limit_valid : Valid limitTape := valid_iff_syntax.mpr (by decide)
theorem limit_stable : Stable limitTape := stable_of_local (by decide)

theorem chain_prefix {k m : ℕ} (h : k ≤ m) : chainTape k <+: chainTape m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m _ ih => exact ih.trans (by rw [chain_succ,List.append_assoc]; exact List.prefix_append ..)

theorem chain_good (k : ℕ) : Valid (chainTape k) ∧ Stable (chainTape k) := by
  obtain ⟨v,s⟩ := limit_calls.post limit_valid limit_stable k
  have p : chainTape k <+: chainTape (2^(k+1)) := chain_prefix (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))).le
  exact ⟨v.prefix (List.prefix_append ..) p,stable_prefix v s p⟩

theorem chain_rows (k : ℕ) : ∀ r ∈ (chainTape k).drop 1, r.1.length ≠ 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have l := chain_len k
    rw [chain_succ,List.append_assoc,List.drop_append_of_le_length (by omega)]
    intro r h
    rcases List.mem_append.mp h with h | h
    · exact ih r h
    · simp at h; rcases h with rfl | rfl | rfl <;> simp

/-! ## They lie below S(2,3,4,5)(2,3,4,5,6) -/

theorem step_ge {P Q : Pat} (m l : ℕ) (h : rawStep P m = some Q) (v : Valid Q) (s : Stable Q) (two : 2 ≤ l) (fit : l ≤ Q.length) : Ge P (Q.take l) :=
  (Ge.call ⟨m,h⟩).trans (Ge.pre v s (by rw [List.length_take]; omega) (List.take_prefix ..))

open AboveStarts in
theorem above_ge_limit : Ge above limitTape := by
  have a : Ge above (floor ++ [([0,1,2,3,4,5,6,7],4)]) := step_ge 0 6
    (Q := floor ++ [([0,1,2,3,4,5,6,7],4),([0,1,2,3,4,5,6,7,8],4)]) (by decide) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide)
  have b : Ge (floor ++ [([0,1,2,3,4,5,6,7],4)]) (floor ++ [([4,5,6,7],1)]) := step_ge 0 6
    (Q := floor ++ [([4,5,6,7],1)]) (by decide) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide)
  have c : Ge (floor ++ [([4,5,6,7],1)]) (floor ++ [([0,1,2,5,6,7],3)]) := step_ge 0 6
    (Q := floor ++ [([0,1,2,5,6,7],3)]) (by decide) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide)
  have d : Ge (floor ++ [([0,1,2,5,6,7],3)]) (floor ++ [([0,1,2,4,6,7],3)]) := step_ge 0 6 (Q := floor ++ [([0,1,2,4,6,7],3)])
    (RawTransientClosure.node_step (Y := floor) (a := 5) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) 0)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide)
  have e : Ge (floor ++ [([0,1,2,4,6,7],3)]) (floor ++ [([2,3,6,7],1)]) := step_ge 0 6 (Q := floor ++ [([2,3,6,7],1),([0,1,2,6,7,8],3)])
    (RawTransientClosure.node_step (Y := floor) (a := 4) (valid_iff_syntax.mpr (by decide)) (by decide) (by decide) 0)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide)
  have f : Ge (floor ++ [([2,3,6,7],1)]) (floor ++ [([0,1,2,3,6,7],3)]) := step_ge 0 6
    (Q := floor ++ [([0,1,2,3,6,7],3),([0,1,2,3,6,7,8],3),([3,6,8,9],1),([0,1,3,8,9,10],3)]) (by decide)
    (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (by decide) (by decide)
  exact a.trans (b.trans (c.trans (d.trans (e.trans f))))

theorem ge_trans {P Q : Pat} (h : Relation.TransGen (StepR rawStep) Q P) : Ge P Q := by
  induction h with
  | single h => exact Ge.call h
  | tail _ h ih => exact (Ge.call h).trans ih

theorem above_ge_chain (k : ℕ) : Ge AboveStarts.above (chainTape k) := by
  exact above_ge_limit.trans ((ge_trans (limit_calls.call k)).trans (Ge.pre (chain_good _).1 (chain_good _).2 (by have := chain_len k; omega)
    (chain_prefix (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))).le)))

end LogicUnity.CrossRepo.RoadRank.ThreeLeft

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank RoadRank.ThreeLeft

/-- The linked copy has a rank too. -/
theorem lam_of_nested {A : Pat} (q : Nested A) (len : ∀ r ∈ A, r.1.length ≠ 3) (v : Valid (firstRow ++ A)) (s : Stable (firstRow ++ A)) :
    Ranked (ClaudeRank2Linked.lam (firstRow ++ A)) := by
  have r0 : rooted 1 .start [3] ([Stages.pair 0 1 2] ++ proposedStage .start [] 3 0) :=
    ⟨by decide,by simp,_,_,rfl,rfl,⟨rfl,(seed .start).anchor⟩,zero_native_frame .start [] 3,block_root_head ..⟩
  have la : A.map ClaudeRank2Linked.la = tr (·+3) A :=
    List.map_congr_left fun r h => ClaudeRank2Linked.la_long (len r h)
  have eq : firstRow ++ ([Stages.pair 0 1 2] ++ proposedStage .start [] 3 0 ++ (pt 3 4 :: tr (·+3) A)) = ClaudeRank2Linked.lam (firstRow ++ A) := by
    rw [ClaudeRank2Linked.lam_append,la]; rfl
  have r := (show Ready .start _ from (rooted_receive r0 (List.mem_cons_self ..) (j := 4) rfl (nested_block q)).get.ready)
    (eq ▸ ClaudeRank2Linked.lam_valid v) (eq ▸ ClaudeRank2Linked.lam_stable v s)
  rwa [eq] at r

/-- The rows of `chainTape k` after the first. -/
def chainTail (k : ℕ) : Pat := ([0,1,2,3],1) :: RawTransientClosure.copies 3 unitRows k

theorem chain_eq (k : ℕ) : chainTape k = firstRow ++ chainTail k := rfl

theorem chainTail_len (k : ℕ) : (chainTail k).length = 3*k+1 := by
  simp [chainTail,RawTransientClosure.copies_len,unitRows]

theorem chain_sound (d : Deck) (k : ℕ) : AnchorRich (.up d) (tr (toSite d) (chainTail k)) := by
  induction k with
  | zero =>
    have e : tr (toSite d) (chainTail 0) = [Stages.pair d.h d.b d.c] := by
      have e0 : toSite d 0 = d.h := rfl
      have e1 : toSite d 1 = d.b := rfl
      simp [chainTail,RawTransientClosure.copies,tr,mapRow,Stages.pair,e0,e1,site_up d 2 le_rfl,site_up d 3 (by omega)]
    rw [e]
    exact (seed_rooted d).2
  | succ k ih =>
    have lt : d.c < d.c+(3*k+1) := by omega
    have fr := unit_frame d [] (d.c+(3*k+1)) le_rfl lt [1]
    have e : tr (toSite d) (chainTail (k+1)) = tr (toSite d) (chainTail k) ++ (rootAt d [] (d.c+(3*k+1)) ++ units ⟨d,d.c,le_rfl⟩ (d.c+(3*k+1)) (d.c+(3*k+1)+(0+1)) [1]) := by
      have h := chain_succ k
      rw [chain_eq,chain_eq,List.append_assoc,List.append_assoc] at h
      rw [List.append_cancel_left h,tr_add]
      congr 1
    rw [e]
    exact (rooted_usable 0).rich ((rooted_usable 0).close fr (by rw [tr_len,chainTail_len]; rfl) ⟨rfl,ih⟩)

theorem chainTail_rows (k : ℕ) : ∀ r ∈ chainTail k, r.1.length ≠ 3 := chain_rows k

theorem chain_ranked (k : ℕ) : Ranked (chainTape k) := by
  obtain ⟨v,s⟩ := chain_good k
  exact start_of_nested (fun d _ => (chain_sound d k).get) (chainTail_rows k) v s

theorem chain_lam (k : ℕ) : Ranked (ClaudeRank2Linked.lam (chainTape k)) := by
  obtain ⟨v,s⟩ := chain_good k
  exact lam_of_nested (fun d _ => (chain_sound d k).get) (chainTail_rows k) v s

open GeminiRankWidthFiveCompression (nativeStartSup)

/-- k+1 copies: the rank is at least `nativeStartSup * (k+1)`. -/
theorem chain_large (k : ℕ) : ∃ a, HasRankRaw (chainTape (k+1)) a ∧ nativeStartSup * ((k+1 : ℕ) : Ordinal.{0}) ≤ a := by
  induction k with
  | zero => exact ⟨_,by rw [chain_one]; exact AboveStarts.floor_rank,by simp⟩
  | succ k ih =>
    obtain ⟨a,r,h⟩ := ih
    obtain ⟨t,q⟩ := chain_ranked (k+1+1)
    refine ⟨t,q,?_⟩
    obtain ⟨v,s⟩ := chain_good (k+1)
    obtain ⟨v',s'⟩ := chain_good (k+1+1)
    have e := chain_succ (k+1)
    have p : chainTape (k+1) ++ [([0,1,2,3*(k+1)+3,3*(k+1)+3+1],2),([2,3*(k+1)+3,3*(k+1)+3+1,3*(k+1)+3+2],1)] <+: chainTape (k+1+1) := by
      rw [e]; exact List.prefix_append ..
    have len := chain_len (k+1)
    have p1 : chainTape (k+1) ++ [([0,1,2,3*(k+1)+3,3*(k+1)+3+1],2)] <+: chainTape (k+1+1) := by
      rw [e,List.append_assoc]; exact (List.prefix_append_right_inj _).mpr ⟨_,rfl⟩
    obtain ⟨b,bt,w⟩ := ClaudeRank2Linked.Ge.pre v' s' (by simp) p t q
    have two := double_rank v s len (chain_rows _) (v'.prefix (v.starts.trans (List.prefix_append ..)) p) (stable_prefix v' s' p1) r (chain_lam _) w
    have one : nativeStartSup ≤ a := by
      refine le_trans ?_ h
      calc nativeStartSup = nativeStartSup * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_right (by exact_mod_cast Nat.le_add_left 1 k) _
    calc nativeStartSup * ((k+1+1 : ℕ) : Ordinal.{0}) = nativeStartSup * ((k+1 : ℕ) : Ordinal.{0}) + nativeStartSup := by
          rw [Nat.cast_succ (k+1),mul_add,mul_one]
      _ ≤ a + a := add_le_add h one
      _ ≤ t := two.trans bt

/-- **The rank of S(2,3,4,5)(2,3,4,5,6) is at least `nativeStartSup * ω`.** -/
theorem above_large {a : Ordinal.{0}} (r : HasRankRaw AboveStarts.above a) : nativeStartSup * Ordinal.omega0 ≤ a := by
  rw [Ordinal.mul_le_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
  intro b lt
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp lt
  obtain ⟨t,q,h⟩ := chain_large n
  obtain ⟨c,ca,w⟩ := above_ge_chain (n+1) a r
  refine le_trans (le_trans (mul_le_mul_right (by exact_mod_cast Nat.le_succ n) _) h) ?_
  exact hasRankRaw_unique w q ▸ ca

/-- **At width 5 the supremum is at least `nativeStartSup * ω + ω`.** -/
theorem five_double : nativeStartSup * Ordinal.omega0 + Ordinal.omega0 ≤ RoadRankC.narrowSup 5 := by
  obtain ⟨a,r⟩ := above_ranked
  exact (add_le_add_left (above_large r) _).trans
    (GeminiRankWidthFiveCompression.narrowRanks_add_omega_le le_rfl ⟨_,AboveStarts.above_valid,AboveStarts.above_stable,by decide,r⟩)

#print axioms ThreeLeft.double
#print axioms above_large
#print axioms five_double
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
