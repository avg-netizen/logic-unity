import LogicUnity.CrossRepo.RoadCrossRootWalkTrans
import LogicUnity.CrossRepo.RoadCrossRootWalkLess

/-!
# CROSS-ROOT: the Mixed compiler without scans over path codes

Parallel copies of the programs of A-R2407–A-R2409 that call `lessTrial` or `pick`
(`debit`, `spend`, `pass`, `afterScan`, `runScan`, `runMove`, `earlier`, `chooseBase`,
`record`, `writeExpr`, `writeSum`), with `lessTrial` replaced by `lessC` (the navigator in
both directions) and `pick` replaced by `pickR`. The copies carry the suffix `R`. Their
specifications are the original statements; the proofs are the original proofs with
`less_yes`, `less_no`, `pick_sound`, `pick_total` replaced by `lessC_yes`, `lessC_no`,
`pickR_sound`, `pickR_total`. Nothing in the original modules is changed.

* `pickR f fuel`: the first small code (a syntactic code of a block, `smallAt`) with exponent
  note `f` whose block is named by the navigator from the seed tape. `pickR_sound`,
  `pickR_mono`, `pickR_total`, `pickR_unique`. No path code is formed.
* `write_specR`: the copy of `write_spec`.
* `transMixedR`: `describe`, then `writeExprR`, then the navigator from the root of the last
  stage. `transMixedR_sound`, `transMixedR_mono`, `transMixedR_described`,
  `transMixedR_total`, `transMixedR_domain`; `transMixedR_agrees`: it names the same tape as
  `transMixedC` and denotes the same ordinal as `transMixed`.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## The choice of a small block, without path codes -/

section Pick

variable {f : NONote} {fuel fuel' c : ℕ} {X Y : Pat}

/-- The block of the small code `c` has exponent note `f` and is named by the navigator from
the seed tape. -/
def smallTestR (f : NONote) (fuel c : ℕ) : Bool :=
  decide ((smallAt c).2 = f) && (nav fuel (stem++factorRows) (stem++(smallAt c).1)).isSome

/-- The first small code below `fuel` that passes the test. -/
def pickR (f : NONote) (fuel : ℕ) : Option Pat :=
  ((List.range fuel).find? (smallTestR f fuel)).map fun c => (smallAt c).1

/-- A block in place below a block, with its initial node, is the child of a successor call
that the navigator finds. -/
theorem initial_nav {U B : Pat} {a b : O} (hB : Block B b) (hU : Block U a)
    (d : InPlace B (Calc.initial U)) :
    ∃ Q, Reaches (stem++B) Q ∧ Raw.case Q = .successor ∧ Q.dropLast = stem++U ∧
      ∃ k ms, nav k (stem++B) (stem++U) = some ms := by
  have h0 := hB.root
  have rI := d.reaches hB
  have hI := h0.reached rI
  obtain ⟨z,rz⟩ := hI.ranked
  have pre : stem++U <+: stem++Calc.initial U :=
    (List.prefix_append_right_inj _).mpr (List.prefix_append ..)
  obtain ⟨ys,k⟩ := prefix_named rz hI hU.rank pre (by rw [stem_len]; omega)
    (by rw [stem_len,stem_len,Calc.initial,List.length_append,List.length_singleton]; omega)
  obtain ⟨Q,wq,cq,dq⟩ := childAt_iff.mp k
  have r := rI.trans (walk_reach wq)
  have t := nav_complete cq (raw_calls_accessible hB.rank).transGen h0 r
  rw [dq] at t
  exact ⟨Q,r,cq,dq,t⟩

theorem smallTestR_sound (h : smallTestR f fuel c = true) :
    Block (smallAt c).1 ((ω:O)^f.repr) ∧ InPlace factorRows (Calc.initial (smallAt c).1) := by
  obtain ⟨e,s⟩ := Bool.and_eq_true_iff.mp h
  have e := of_decide_eq_true e
  have v := small_desc c
  unfold Describes at v
  rw [e] at v
  obtain ⟨ms,hm⟩ := Option.isSome_iff_exists.mp s
  obtain ⟨Q,w,cq,dq⟩ := nav_sound _ hm
  have h0 := factor_block.root
  have rq := cwalk_reach h0 w
  obtain ⟨xs,wx⟩ := cwalk_walk h0 w
  have rX : HasRankRaw Q.dropLast ((ω:O)^f.repr) := by rw [dq]; exact v.rank
  have nm : Names (stem++factorRows) xs ((ω:O)^f.repr) := ⟨Q,wx,cq,rX⟩
  obtain ⟨U,bU,dU⟩ := carries factor_block (nm.lt factor_block.rank)
  obtain ⟨Q',rq',cq',dq',_⟩ := initial_nav factor_block bU dU
  have rU : HasRankRaw Q'.dropLast ((ω:O)^f.repr) := by rw [dq']; exact bU.rank
  have u := child_unique h0 rq rq' cq cq' rX rU
  have eq : (smallAt c).1 = U := List.append_cancel_left (dq.symm.trans (u.trans dq'))
  exact ⟨v,eq ▸ dU⟩

theorem pickR_sound (q : pickR f fuel = some X) :
    Block X ((ω:O)^f.repr) ∧ InPlace factorRows (Calc.initial X) := by
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp q
  exact smallTestR_sound (List.find?_some h)

theorem pickR_unique (h : pickR f fuel = some X) (t : pickR f fuel' = some Y) : X = Y := by
  obtain ⟨p,d⟩ := pickR_sound h
  obtain ⟨q,e⟩ := pickR_sound t
  exact initial_unique factor_block p q d e

theorem smallTestR_mono (l : fuel ≤ fuel') (h : smallTestR f fuel c = true) :
    smallTestR f fuel' c = true := by
  obtain ⟨e,s⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ms,hm⟩ := Option.isSome_iff_exists.mp s
  exact Bool.and_eq_true_iff.mpr ⟨e,by rw [nav_mono l hm]; rfl⟩

theorem pickR_of_test (h : smallTestR f fuel c = true) (l : c < fuel) :
    ∃ X, pickR f fuel = some X := by
  have s : ((List.range fuel).find? (smallTestR f fuel)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨c,List.mem_range.mpr l,h⟩
  obtain ⟨c',e⟩ := Option.isSome_iff_exists.mp s
  exact ⟨_,by rw [pickR,e]; rfl⟩

theorem pickR_mono (l : fuel ≤ fuel') (h : pickR f fuel = some X) : pickR f fuel' = some X := by
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
  have lt := List.mem_range.mp (List.mem_of_find?_eq_some hc)
  obtain ⟨Y,e⟩ := pickR_of_test (smallTestR_mono l (List.find?_some hc)) (lt.trans_le l)
  rw [e,pickR_unique e h]

theorem pickR_total (f : NONote) : ∃ fuel X, pickR f fuel = some X := by
  obtain ⟨c,e,d⟩ := small_available f
  have v := small_desc c
  unfold Describes at v
  obtain ⟨_,_,_,_,k,ms,hm⟩ := initial_nav factor_block v d
  have t : smallTestR f (max k (c+1)) c = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true e,by rw [nav_mono (le_max_left _ _) hm]; rfl⟩
  obtain ⟨X,q⟩ := pickR_of_test t (by omega)
  exact ⟨_,X,q⟩

end Pick

/-! ## The copies -/

section FromRemainder

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

def debitR (U : Pat) : List Pat → Trial (Option (List Pat))
  | [] => ret none
  | X::xs => if U=X then ret (some xs) else
    (lessC X U).thenDo fun done=>ret (if done then none else some (X::xs))

theorem debit_stopR (d : Amount E xs x) (h : Block E z) (p : Here E U a) (l : x<a) :
    Hits (debitR U xs) none := by
  cases d with
  | nil => exact ret_hits _
  | @cons X x xs y v r w =>
    have b : x<a := le_self_add.trans_lt l
    have ne : U≠X := by rintro rfl; exact b.ne (hasRankRaw_unique v.block.rank p.block.rank)
    rw [debitR,if_neg ne]
    exact (lessC_yes h v p b).next (ret_hits _)

theorem debit_stepR (d : Amount E xs x) (h : Block E z) (p : Here E U a) (l : a≤x) :
    ∃ ys y, Hits (debitR U xs) (some ys) ∧ Amount E ys y ∧ a+y=x := by
  cases d with
  | nil => exact (p.block.positive.not_ge l).elim
  | @cons X x xs y v r w =>
    have b : a≤x := le_of_not_gt fun c=>l.not_gt (w.trans_le (block_omega v.block p.block c))
    rcases b.eq_or_lt with rfl|k
    · rw [debitR,if_pos (p.same h v)]
      exact ⟨_,_,ret_hits _,r,rfl⟩
    have ne : U≠X := by rintro rfl; exact k.ne (hasRankRaw_unique p.block.rank v.block.rank)
    rw [debitR,if_neg ne]
    refine ⟨_,_,(lessC_no h v p k.le).next (ret_hits _),.cons v r w,?_⟩
    obtain ⟨ξ,rfl⟩ := (RankLinked.ofBlock v.block).power
    rw [←add_assoc,add_omega0_opow k]

end FromRemainder

section FromLoop

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

def spendStepR (T : ℕ → Pat) (state : Pat × List Pat) : Trial (Sum Pat (Pat × List Pat)) :=
  (debitR state.1 state.2).thenDo fun ans =>
    match ans with
    | none => ret (.inl (emitDigits T state.1 (collectDigits state.2)))
    | some ys => ret (.inr (state.1++feed T (slot state.1),ys))

def spendR (T : ℕ → Pat) (U : Pat) (xs : List Pat) := Trial.cycle (spendStepR T) (U,xs)

theorem spend_boundR (h : Block E r₀) (s : Advances T F) (e : EpsilonRange F)
    (u : Repeats E (feed T) U (F α)) (d : Amount E xs x) (l : x<F (walkIndex F α n)) :
    ∃ Y, Hits (spendR T U xs) Y ∧ Spare E T Y (F (α+x)) := by
  induction n generalizing U α xs x with
  | zero =>
    have q := u.now.here s.toSegment.feed
    refine ⟨_,Trial.stop ?_,u.now.feed_emit s e (d.fits h q l)⟩
    exact (debit_stopR d h q l).next (ret_hits _)
  | succ n ih =>
    have q := u.now.here s.toSegment.feed
    rcases lt_or_ge x (F α) with b|b
    · refine ⟨_,Trial.stop ?_,u.now.feed_emit s e (d.fits h q b)⟩
      exact (debit_stopR d h q b).next (ret_hits _)
    obtain ⟨ys,y,c,f,rfl⟩ := debit_stepR d h q b
    have t := u.tail s.toSegment.feed (s.feed_rank u.block u.len) (e _)
    rw [walkIndex,Function.iterate_succ_apply] at l
    obtain ⟨Y,w,r⟩ := ih t f (le_add_self.trans_lt l)
    rw [←add_assoc]
    exact ⟨Y,Trial.more (step:=spendStepR T) ((c.next (ret_hits _))) w,r⟩

end FromLoop

section FromFeedback

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

theorem spend_totalR (h : Block E r₀) (s : Advances T F) (e : EpsilonRange F)
    (u : Spare E (upgrade T) U (F α)) (d : Amount E xs x)
    (l : ∀ t, F α < t → F t=t → x<t) :
    ∃ Y, Hits (spendR T U xs) Y ∧ Spare E T Y (F (α+x)) := by
  obtain ⟨a,b⟩ := walk_ceiling s.normal e α
  obtain ⟨n,r⟩ := Ordinal.lt_iSup_iff.mp (l _ a b)
  exact spend_boundR h s e (u.repeats s.toSegment.feed (s.feed_rank u.block u.len)) d
    (n:=n) (r.trans_le s.normal.strictMono.le_apply)

theorem spend_fixedR (h : Block E r₀) (s : Advances T F) (e : EpsilonRange F)
    (u : Spare E (upgrade T) U z) (d : Amount E xs x) (f : F z=z)
    (b : z≤x) (l : ∀ t, z<t → F t=t → x<t) :
    ∃ Y, Hits ((debitR U xs).thenDo fun c=>spendR T U (c.getD [])) Y ∧ Spare E T Y (F x) := by
  have t : Spare E (upgrade T) U (F z) := f.symm ▸ u
  obtain ⟨ys,y,c,r,hx⟩ := debit_stepR d h (u.here s.toSegment.feed.cap) b
  obtain ⟨Y,w,p⟩ := spend_totalR h s e t r
    (fun j k v=>(le_add_self.trans_eq hx).trans_lt (l _ (f ▸ k) v))
  rw [hx] at p
  exact ⟨Y,c.next w,p⟩

end FromFeedback

section FromPass

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

def passStepR (T : ℕ → Pat) (V U : Pat) : Trial (Sum (Pat × Bool) Pat) :=
  if U=V then ret (.inl (U++T (slot U),true))
  else (lessC V U).thenDo fun done=>
    if done then ret (.inl (U,false)) else ret (.inr (U++T (slot U)))

def passR (T : ℕ → Pat) (V U : Pat) := Trial.cycle (passStepR T V) U

theorem pass_boundR (h : Block E r₀) (v : Here E V a) (u : Repeats E T U z)
    (s : Stride T G) (l : a<G^[n] z) :
    ∃ Y y d, Hits (passR T V U) (Y,d) ∧ Repeats E T Y y ∧ a<y ∧ StopAt G z a y d := by
  induction n generalizing z U with
  | zero =>
    have q : a<z := l
    have ne : U≠V := by rintro rfl;exact q.ne (hasRankRaw_unique v.block.rank u.block.rank)
    refine ⟨_,_,false,Trial.stop ?_,u,q,.inl ⟨q,rfl,rfl⟩⟩
    rw [passStepR,if_neg ne]
    exact (lessC_yes h v (u.now.here s.toSegment) q).next (ret_hits _)
  | succ n ih =>
    have b := u.now.here s.toSegment
    have p := u.tail s.toSegment (s.take u.toBase) (s.eps _)
    rcases lt_trichotomy a z with k|rfl|k
    · have ne : U≠V := by rintro rfl;exact k.ne (hasRankRaw_unique v.block.rank u.block.rank)
      refine ⟨_,_,false,Trial.stop ?_,u,k,.inl ⟨k,rfl,rfl⟩⟩
      rw [passStepR,if_neg ne]
      exact (lessC_yes h v b k).next (ret_hits _)
    · refine ⟨_,_,true,Trial.stop ?_,p,s.more _,.inr ⟨_,le_rfl,le_rfl,rfl,iff_of_true rfl rfl⟩⟩
      rw [passStepR,if_pos (b.same h v)]
      exact ret_hits _
    have ne : U≠V := by rintro rfl;exact k.ne (hasRankRaw_unique u.block.rank v.block.rank)
    rw [Function.iterate_succ_apply] at l
    obtain ⟨Y,y,d,h₁,h₂,h₃,h₄⟩ := ih p l
    refine ⟨Y,y,d,Trial.more (step:=passStepR T V) (u:=U++T (slot U)) ?_ h₁,h₂,h₃,h₄.earlier s k⟩
    rw [passStepR,if_neg ne]
    exact (lessC_no h v b k.le).next (ret_hits _)

end FromPass

section FromThresholds

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

theorem axis_passR (h : Block E r₀) (g : Jumps T F) (v : Here E V a)
    (u : Spare E (largeRows T) U z) (l : Bounds F a b x z) (k : z≤a) (q : 1<b) :
    ∃ Y y d, Hits (passR (movePosition T) V U) (Y,d) ∧
      Spare E (capStep (scanAt T V)) Y y ∧ z≤y ∧ a<y ∧ y<nextOf (level a F b) a := by
  have s := axis_stride g
  have t := u.repeats s.toSegment (s.take u.toBase)
  have r := (next_spec g.large.normal z).1
  have f := l.position _ r.1 r.2
  rw [largeOn,←(by_position g.normal g.eps).ascend_sup (fun _=>g.eps.atLevel g.normal _ _)] at f
  obtain ⟨n,c⟩ := Ordinal.lt_iSup_iff.mp f
  obtain ⟨Y,y,d,w,p,i,j⟩ := pass_boundR h v t s (n:=2^(n+1)) c
  refine ⟨Y,y,d,w,p.now.axis_to_scan g v.block (v.below h (p.now.here s.toSegment) i),
    j.ge s,i,?_⟩
  rcases j with ⟨a,_,_⟩|⟨_,_,r,rfl,_⟩
  · exact (k.not_gt a).elim
  exact window_lo g.normal g.eps r q

theorem scan_passR (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Here E W b)
    (u : Spare E (capStep (scanAt T V)) U z) (l : Bounds F a b x z) (k : a<z) :
    ∃ Y y d, Hits (passR (scanAt T V) W U) (Y,d) ∧
      Spare E (upgrade (writeAtPair T V W)) Y y ∧ z≤y ∧ b<y ∧ StopAt (sliding a F) z b y d := by
  have s := scan_stride g v
  have t := u.repeats s.toSegment (s.take u.toBase)
  have r := (next_spec (level_normal g.normal g.eps (a+1) 1) z).1
  have m : Diag a F (nextOf (firstLevel F (a+1)) z)=nextOf (firstLevel F (a+1)) z :=
    ((first_mem g.normal (g.eps.pos 0)).mp r.2).2 _ (lt_add_one _)
  have f := l.coeff _ r.1 (k.trans r.1) m
  change b < nextOf (firstLevel F (a+1)) z at f
  rw [←sliding_sup g.normal g.eps] at f
  obtain ⟨n,c⟩ := Ordinal.lt_iSup_iff.mp f
  obtain ⟨Y,y,d,o,p,i,j⟩ := pass_boundR h w t s (n:=2^(n+1)) c
  exact ⟨Y,y,d,o,p.now.scan_to_feedback g v w.block (w.below h (p.now.here s.toSegment) i),
    j.ge s,i,j⟩

end FromThresholds

section FromWindowSpend

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

def afterScanR (T : ℕ → Pat) (V W : Pat) (xs : List Pat) (res : Pat × Bool) :=
  spendR (writeAtPair T V W) res.1 (if res.2 then xs else padded xs)

theorem free_spendR (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Block W b)
    (u : Spare E (upgrade (writeAtPair T V W)) U z) (d : Amount E xs x)
    (l : Bounds F a b x z) (sz : x=0 ∨ ω≤x) (ka : a<z) (kb : b<z)
    (hi : z<nextOf (level a F b) a) :
    ∃ Y, Hits (afterScanR T V W xs (U,false)) Y ∧
      Spare E (writeAtPair T V W) Y (sectionAfter F a b x) := by
  let H := sectionAfter F a b
  have s := free_advances g v w u.eps ka.le hi
  have e := pre_eps u.eps (section_eps g a b)
  have start : Spare E (upgrade (writeAtPair T V W)) U (pre z H 0) := by
    rw [pre_zero];exact u
  have q := padded_cost (u.here s.toSegment.feed.cap) u.factor d sz
  obtain ⟨Y,r,p⟩ := spend_totalR h s e start q (by
    intro t k f
    rw [pre_zero] at k
    apply one_add_lt_eps _ (l.amount t k (ka.trans k) (kb.trans k)
      (pre_fixed (section_eps g a b) k f))
    exact (congrArg (fun y:O=>(ω:O)^y) f).symm.trans ((e t).trans f))
  rw [zero_add,pre_add] at p
  exact ⟨Y,r,p⟩

theorem exact_spendR (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Block W b)
    (u : Spare E (upgrade (writeAtPair T V W)) U z) (d : Amount E xs x)
    (l : Bounds F a b x z) (ka : a<z) (kb : b<z)
    (st : sectionAfter F a b α=z) (eq : α+x=x) :
    ∃ Y, Hits (afterScanR T V W xs (U,true)) Y ∧
      Spare E (writeAtPair T V W) Y (sectionAfter F a b x) := by
  have start : Spare E (upgrade (writeAtPair T V W)) U (sectionAfter F a b α) := st.symm ▸ u
  obtain ⟨Y,r,p⟩ := spend_totalR h (section_advances g v w) (section_eps g a b) start d (by
    intro t k f
    rw [st] at k
    exact l.amount t k (ka.trans k) (kb.trans k) f)
  rw [eq] at p
  exact ⟨Y,r,p⟩

end FromWindowSpend

section FromReader

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

def runScanR (T : ℕ → Pat) (U V W : Pat) (xs : List Pat) :=
  (passR (scanAt T V) W U).thenDo (afterScanR T V W xs)

theorem run_scanR (h : Block E r₀) (g : Jumps T F) (v : Block V a) (w : Here E W b)
    (u : Spare E (capStep (scanAt T V)) U z) (d : Amount E xs x)
    (l : Bounds F a b x z) (sz : x=0 ∨ ω≤x) (ka : a<z)
    (k : b<sectionAfter F a b x) (hi : z≤b ∨ z<nextOf (level a F b) a) :
    ∃ Y, Hits (runScanR T U V W xs) Y ∧ Spare E (writeAtPair T V W) Y (sectionAfter F a b x) := by
  obtain ⟨P,y,j,t,r,m,q,c⟩ := scan_passR h g v w u l ka
  have m₁ := ka.trans_le m
  have m₂ := l.up m
  cases j with
  | false =>
    have y₀ : y<nextOf (level a F b) a := by
      rcases c with ⟨i,rfl,_⟩|⟨p,_,s,rfl,e⟩
      · exact hi.resolve_left i.not_ge
      have o : p<b := s.lt_of_ne fun r=>Bool.false_ne_true (e.mpr r)
      exact next_below g.normal g.eps o (o.trans_le (reach_coeff g.normal g.eps
        (next_spec (level_normal g.normal g.eps _ _) _).1.2))
    obtain ⟨Y,f,o⟩ := free_spendR h g v w.block r d m₂ sz m₁ q y₀
    exact ⟨Y,t.next f,o⟩
  | true =>
    rcases c with ⟨_,_,e⟩|⟨p,i,_,rfl,e⟩
    · contradiction
    have t₀ := e.mp rfl
    subst p
    obtain ⟨α,f,o⟩ := scan_tie g (ka.trans_le i) k sz
    obtain ⟨Y,r',j⟩ := exact_spendR h g v w.block r d m₂ m₁ q f o
    exact ⟨Y,t.next r',j⟩

end FromReader

section FromOrigin

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}

def runMoveR (T : ℕ → Pat) (U V W : Pat) (xs : List Pat) : Trial Pat :=
  (lessC V U).thenDo fun past =>
    if past then (lessC W U).thenDo fun high=>
      if high then (debitR U xs).thenDo fun c=>spendR (writeAtPair T V W) U (c.getD [])
      else runScanR T U V W xs
    else (passR (movePosition T) V U).thenDo fun r=>runScanR T r.1 V W xs

theorem run_moveR (h : Block E r₀) (g : Jumps T F) (v : Here E V a) (w : Here E W b)
    (u : Origin E T F U V W z a b) (d : Amount E xs x) (l : Bounds F a b x z)
    (sz : x=0 ∨ ω≤x) (bc : 1<b) (k : b<sectionAfter F a b x) (lo : z<sectionAfter F a b x) :
    ∃ Y, Hits (runMoveR T U V W xs) Y ∧ Spare E (writeAtPair T V W) Y (sectionAfter F a b x) := by
  rcases lt_or_ge a z with m|m
  · have r := lessC_yes h v u.here m
    rcases lt_or_ge b z with p|p
    · obtain ⟨s,e⟩ := u.fixed m p
      have lt := (section_normal g.normal g.eps a b).strictMono.lt_iff_lt.mp (e.trans_lt lo)
      obtain ⟨Y,c,q⟩ := spend_fixedR h (section_advances g v.block w.block) (section_eps g a b)
        s d e lt.le (fun t j=>l.amount t j (m.trans j) (p.trans j))
      refine ⟨Y,r.next ?_,q⟩
      exact (lessC_yes h w u.here p).next c
    obtain ⟨Y,c,q⟩ := run_scanR h g v.block w (u.read m p) d l sz m k (.inl p)
    refine ⟨Y,r.next ?_,q⟩
    exact (lessC_no h w u.here p).next c
  obtain ⟨P,y,j,c,s,p,i,o⟩ := axis_passR h g v (u.axis m) l m bc
  obtain ⟨Y,r,q⟩ := run_scanR h g v.block w s d (l.up p) sz i k (.inr o)
  refine ⟨Y,(lessC_no h v u.here m).next ?_,q⟩
  exact c.next r

end FromOrigin

section FromSelect

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}

def earlierR (i : ℕ) (V W : Pat) (r : Line) : Trial Bool :=
  if i=r.idx then
    if V=r.left then lessC W r.right else lessC V r.left
  else ret (decide (i<r.idx))

theorem earlier_exactR (h : Block E r₀) (v : Here E V a) (w : Here E W b)
    (l : Logged E T F entry a' b' y) (i : ℕ) :
    ∃ d, Hits (earlierR i V W entry) d ∧ (d=true ↔ Higher i a b entry.idx a' b') := by
  unfold earlierR Higher
  by_cases e : i=entry.idx
  · subst i
    rw [if_pos rfl]
    rcases lt_trichotomy a a' with k|rfl|k
    · have ne : V≠entry.left := by rintro rfl;exact k.ne (hasRankRaw_unique v.block.rank l.left.block.rank)
      rw [if_neg ne]
      exact ⟨_,lessC_yes h v l.left k,by simp [k]⟩
    · rw [if_pos (v.same h l.left)]
      rcases lt_or_ge b b' with k|k
      · exact ⟨_,lessC_yes h w l.right k,by simp [k]⟩
      exact ⟨_,lessC_no h w l.right k,by simp [k.not_gt]⟩
    have ne : V≠entry.left := by rintro rfl;exact k.ne (hasRankRaw_unique l.left.block.rank v.block.rank)
    rw [if_neg ne]
    exact ⟨_,lessC_no h v l.left k.le,by simp [k.not_gt,k.ne']⟩
  rw [if_neg e]
  exact ⟨_,ret_hits _,by simp [e]⟩

def chooseBaseR (i : ℕ) (V W : Pat) : List Line → Trial Pat
  | [] => ret factorRows
  | r::rs => (chooseBaseR i V W rs).thenDo fun X=>
    (earlierR i V W r).thenDo fun d=>
      if d then (lessC X r.body).thenDo fun e=>ret (if e then r.body else X)
      else ret X

theorem choose_specR (h : Block E r₀) (g : Jumps T F) (v : Here E V a) (w : Here E W b)
    (root : Spare E (largeRows (lifted T i)) factorRows coreBound)
    (seed : coreBound≤a) (lt : a<y) (u : beforeMove E T F log₁ y) :
    ∃ U z, Hits (chooseBaseR i V W log₁) U ∧ Origin E (lifted T i) (stage F i) U V W z a b ∧
      coreBound≤z ∧ z<y ∧ dominates E T F i a b z log₁ := by
  induction log₁ with
  | nil =>
    exact ⟨_,_,ret_hits _,from_axis h (support g i) v w root
      (fun r=>(seed.not_gt r).elim),le_rfl,seed.trans_lt lt,by simp [dominates]⟩
  | cons r rs ih =>
    obtain ⟨U,z,k,p,s,j,m⟩ := ih (fun e t=>u _ (List.mem_cons_of_mem _ t))
    obtain ⟨l,q,t,f,b₀⟩ := u r List.mem_cons_self
    obtain ⟨d,w₁,o⟩ := earlier_exactR h v w f i
    rw [chooseBaseR]
    cases d with
    | false =>
      refine ⟨U,z,k.next (w₁.next (ret_hits _)),p,s,j,m.extend f le_rfl ?_⟩
      intro a;cases o.mpr a
    | true =>
      rcases lt_or_ge z t with n|n
      · refine ⟨_,_,k.next (w₁.next ?_),f.origin g h v w (o.mp rfl),s.trans n.le,b₀,
          m.extend f n.le (fun _=>le_rfl)⟩
        exact (lessC_yes h p.here (f.here g) n).next (ret_hits _)
      refine ⟨U,z,k.next (w₁.next ?_),p,s,j,m.extend f le_rfl (fun _=>n)⟩
      exact (lessC_no h p.here (f.here g) n).next (ret_hits _)

end FromSelect

section FromAmounts

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {u₁ : Result} {v₁ : Letters}

theorem letterR (p : Recorded E T F i u₁ x) (k : pickR f fuel=some Y) :
    Here E (product u₁.1 Y) ((ω:O)^(x+f.repr)) := by
  obtain ⟨b,d⟩ := pickR_sound k
  rw [opow_add,p.eps]
  exact ⟨p.block.mul b,p.readyAt.trans (ready_factor p.block p.front (.pre p.factor d))⟩

theorem moreR (p : Recorded E T F i u₁ (u.val F)) (k : pickR f fuel=some Y)
    (q : Written E T F i v₁ (cnfVal F s)) (d : cnfSorted F ((some u,f)::s)) :
    Written E T F i (putLetter u₁ Y v₁) (cnfVal F ((some u,f)::s)) := by
  have m := cnfVal_lt_opow_succ F (α:=optExp F (some u) f) d le_rfl
  rw [opow_add_one,cnfVal_cons] at m
  rw [cnfVal_cons]
  refine ⟨.cons (letterR p k) q.cost m,.inr ?_,p.past.digit q.past p.eps f⟩
  apply le_trans _ le_self_add
  unfold optExp
  exact p.large.trans (p.eps.symm.trans_le (opow_le_opow_right omega0_pos le_self_add))

end FromAmounts

section FromRecord

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}

def recordR (T : ℕ → Pat) (i : ℕ) (u v : Result) (r : Letters) : Trial Result :=
  let log := u.2++v.2++r.2
  (chooseBaseR i u.1 v.1 log).thenDo fun U=>
    (runMoveR (lifted T i) U u.1 v.1 r.1).thenDo fun Y=>
      ret (Y,⟨i,u.1,v.1,Y⟩::log)

theorem record_hitsR (g : Jumps T F) (u₁ : Recorded (ceilingRows T n) T F i r₁ (u.val F))
    (v₁ : Recorded (ceilingRows T n) T F i r₂ (v.val F))
    (s₁ : Written (ceilingRows T n) T F i r₃ (cnfVal F s))
    (p : Proper F i u v s) (l : i≤n) (j₀ : j ≤ i) :
    ∃ out, Hits (recordR T i r₁ r₂ r₃) out ∧
      Recorded (ceilingRows T n) T F j out (headVal F i u v s) := by
  have h : Block (ceilingRows T n) (ceilingAt (stage F n)) := ceiling_block (support g n)
  have t := head_data g i u v s
  have m := ((u₁.past.earlier t.1).merge (v₁.past.earlier p.coeff)).merge
    (s₁.past.earlier p.last)
  obtain ⟨U,z,k,o,c,d,a⟩ := choose_specR h g u₁.here v₁.here (root_spare g l)
    (u.val_ge_coreBound g) t.1 m
  have b := u₁.past.bounds g v₁.past s₁.past c a (v.val_pos g)
  have q := support g i
  obtain ⟨Y,r,y⟩ := run_moveR h q u₁.here v₁.here o s₁.cost b s₁.sz
    (strong.trans_le (v.val_ge_coreBound g)) p.coeff d
  let entry : Line := ⟨i,r₁.1,r₂.1,Y⟩
  have f : Logged (ceilingRows T n) T F entry (u.val F) (v.val F) (headVal F i u v s) :=
    ⟨u₁.here,v₁.here,y,t.2,v.val_pos g,t.1,p.coeff⟩
  have h₁ := History.move g u₁.past v₁.past s₁.past f p.last
  refine ⟨(Y,entry::(r₁.2++r₂.2++r₃.2)),k.next (r.next (ret_hits _)),
    y.toBase,y.free.trans (.pre ?_ (.refl _)),h₁.weaken j₀⟩
  exact ready_prefix (linked_level u₁.block v₁.block q).toSegment y.len

end FromRecord

section FromAllMixed

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}
variable {f : NONote} {fuel fuel' : ℕ} {ds : Digits}
variable {u v e : Expr} {s t₀ : Cnf} {S : ℕ → Pat}
open Mixed.Normal
variable {p q : Mixed} {kids : Fin d → Mixed} {w : Word}
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
variable {E : Pat} {r : Ordering} {c : O}
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial
variable {r₀ : O} {Y₀ : Pat} {Z₀ : Pat} {R₀ : ℕ → Pat}
variable {xs ys : List Pat}
variable {a' b' y' z' : O}
variable {entry : Line} {log₁ log₂ log₃ : List Line}
variable {r₁ r₂ : Result} {r₃ : Letters}
variable {ij kl : ℕ × ℕ}

def smallTrialR (f : NONote) : Trial Pat := ⟨pickR f,fun l h=>pickR_mono l h⟩

mutual
  def writeExprR (T : ℕ → Pat) : Expr → Trial Result
    | .seed => ret (factorRows,[])
    | .move i u v s => (writeExprR T u).thenDo fun a=>
        (writeExprR T v).thenDo fun b=>
          (writeSumR T s).thenDo (recordR T i a b)
  def writeSumR (T : ℕ → Pat) : Cnf → Trial Letters
    | [] => ret ([],[])
    | (none,_)::_ => Trial.fail _
    | (some u,f)::s => (writeExprR T u).thenDo fun a=>
        (smallTrialR f).thenDo fun Y=>
          (writeSumR T s).thenDo fun t=>ret (putLetter a Y t)
end

theorem write_spec_auxR (g : Jumps T F) (n m : ℕ) :
    (∀ i (u : Expr), u.wt<m → lastStage u≤n → Printable i u → Clean F u →
      ∃ r, Hits (writeExprR T u) r ∧ Recorded (ceilingRows T n) T F i r (u.val F)) ∧
    (∀ i (s : Cnf), cnfWt s<m → lastSum s≤n → PrintableSum i s → CleanSum F s →
      cnfSorted F s → ∃ r, Hits (writeSumR T s) r ∧
        Written (ceilingRows T n) T F i r (cnfVal F s)) := by
  induction m with
  | zero => exact ⟨fun _ _ l=>(Nat.not_lt_zero _ l).elim,fun _ _ l=>(Nat.not_lt_zero _ l).elim⟩
  | succ m ih =>
    obtain ⟨p,q⟩ := ih
    constructor
    · intro i u l a b c
      cases u with
      | seed =>
        rw [writeExprR]
        exact ⟨_,ret_hits _,recorded_seed g i n⟩
      | move j u v s =>
        rw [Expr.wt] at l
        simp only [lastStage,max_le_iff] at a
        obtain ⟨d,o,e,f⟩ := b
        obtain ⟨r,w,y,t,z⟩ := c
        obtain ⟨A,h₁,g₁⟩ := p j u (by omega) a.2.1 o w
        obtain ⟨B,h₂,g₂⟩ := p j v (by omega) a.2.2.1 e y
        obtain ⟨C,h₃,g₃⟩ := q j s (by omega) a.2.2.2 f t z
        obtain ⟨Y,R,F₁⟩ := record_hitsR g g₁ g₂ g₃ r a.1 d
        rw [writeExprR]
        exact ⟨Y,h₁.next (h₂.next (h₃.next R)),F₁⟩
    intro i s l a b c d
    rcases s with _|⟨⟨_|u,f⟩,s⟩
    · rw [writeSumR];exact ⟨_,ret_hits _,Written.nil⟩
    · contradiction
    rw [cnfWt] at l
    rw [lastSum,max_le_iff] at a
    obtain ⟨U,g₁,h₁⟩ := p i u (by omega) a.1 b.1 c.1
    obtain ⟨k,Y,r⟩ := pickR_total f
    have h : Hits (smallTrialR f) Y := ⟨k,r⟩
    obtain ⟨S,g₂,h₂⟩ := q i s (by omega) a.2 b.2 c.2 (cnfSorted_tail d)
    rw [writeSumR]
    exact ⟨_,g₁.next (h.next (g₂.next (ret_hits _))),moreR h₁ r h₂ d⟩

theorem write_specR (g : Jumps T F) (p : Printable i u) (d : Clean F u) :
    ∃ r, Hits (writeExprR T u) r ∧ Recorded (ceilingRows T (lastStage u)) T F i r (u.val F) :=
  (write_spec_auxR g (lastStage u) (u.wt+1)).1 i u (by omega) le_rfl p d

end FromAllMixed
/-! ## The translator -/

section Translator

variable {T : ℕ → Pat} {F : O → O} {P : Pat} {fuel : ℕ} {u : Expr} {p : Mixed}
open Mixed.Normal

/-- **The Mixed translator without scans over path codes.** Input: a raw tape alone. -/
def transMixedR (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (Mixed.Normal.describe (T 5) P).bind fun u =>
    ((writeExprR T u).run fuel).bind fun r =>
      (nameFor T fuel (lastStage u) (stem ++ r.1)).map fun ms => (lastStage u,ms)

theorem transMixedR_sound (g : Jumps T F) {i : CutAddr} (k : transMixedR T fuel P = some i) :
    acceptsC T i = true ∧ Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesC T i x ∧ x < height F := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
  obtain ⟨v,rp,d,_⟩ := Mixed.Normal.describe_in g r
  obtain ⟨out',hit,rc⟩ := write_specR g (described_printable g r) d
  obtain rfl : out' = out := hit.unique ⟨fuel,w⟩
  obtain ⟨acc,_,x,rx,dx,lt⟩ := nameCut_sound g (nameFor_sound hn)
  rw [hasRankRaw_unique rx rc.block.rank] at dx lt
  exact ⟨acc,v,_,rp,dx,lt⟩

theorem transMixedR_mono {fuel' : ℕ} {i : CutAddr} (l : fuel ≤ fuel')
    (k : transMixedR T fuel P = some i) : transMixedR T fuel' P = some i := by
  obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp k
  obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
  rw [transMixedR,r,Option.bind_some,(writeExprR T u).stays l w,Option.bind_some,
    nameFor_mono l hn]
  rfl

theorem transMixedR_described (g : Jumps T F) (k : Mixed.Normal.describe (T 5) P = some u) :
    ∃ fuel ms, transMixedR T fuel P = some (lastStage u,ms) ∧
      denotesC T (lastStage u,ms) (u.val F) := by
  obtain ⟨_,_,d,_⟩ := Mixed.Normal.describe_in g k
  obtain ⟨out,⟨f1,w⟩,rc⟩ := write_specR g (described_printable g k) d
  obtain ⟨c,_,z⟩ := atRoot_hits g rc.here
  obtain ⟨f2,ms,hn,hc⟩ := nameFor_complete g z
  refine ⟨max f1 f2,ms,?_,?_⟩
  · rw [transMixedR,k,Option.bind_some,(writeExprR T u).stays (le_max_left f1 f2) w,
      Option.bind_some,nameFor_mono (le_max_right f1 f2) hn]
    rfl
  · obtain ⟨_,_,x,rx,dx,_⟩ := nameCut_sound g hc
    rwa [hasRankRaw_unique rx rc.block.rank] at dx

/-- **Total on the legal Mixed terms.** -/
theorem transMixedR_total (g : Jumps T F) (v : p.legal) :
    ∃ fuel ms, transMixedR T fuel (p.tape T) = some (lastStage (form p),ms) ∧
      denotesC T (lastStage (form p),ms) (p.rank F) := by
  obtain ⟨k,ms,c,d⟩ := transMixedR_described g (describe_out g v)
  rw [(form_data g p).2.2] at d
  exact ⟨k,ms,c,d⟩

theorem transMixedR_domain (g : Jumps T F) :
    (∃ fuel i, transMixedR T fuel P = some i) ↔
      (Mixed.Normal.describe (T 5) P).isSome = true := by
  constructor
  · rintro ⟨_,_,k⟩
    obtain ⟨u,r,_⟩ := Option.bind_eq_some_iff.mp k
    exact Option.isSome_iff_exists.mpr ⟨u,r⟩
  intro k
  obtain ⟨u,r⟩ := Option.isSome_iff_exists.mp k
  obtain ⟨n,ms,c,_⟩ := transMixedR_described g r
  exact ⟨n,_,c⟩

/-- **Agreement.** Whatever `transMixedR`, `transMixedC` and `transMixed` return on one tape:
the two names with cuts are in the same root and name the same tape, and all three denote
the rank of the tape. -/
theorem transMixedR_agrees (g : Jumps T F) {f₁ f₂ f₃ : ℕ} {i j : CutAddr} {ij : ℕ × ℕ}
    (a : transMixedR T f₁ P = some i) (b : transMixedC T f₂ P = some j)
    (c : transMixed T f₃ P = some ij) :
    i.1 = j.1 ∧ nameCut T i = nameCut T j ∧
      ∃ x, HasRankRaw P x ∧ denotesC T i x ∧ denotesC T j x ∧ denotes T ij x := by
  obtain ⟨_,_,x,rx,dx,_⟩ := transMixedR_sound g a
  obtain ⟨_,_,y,ry,dy,_⟩ := transMixedC_sound g b
  obtain ⟨_,_,z,rz,dz,_⟩ := transMixed_sound g c
  obtain rfl := hasRankRaw_unique rx ry
  obtain rfl := hasRankRaw_unique rx rz
  have e : i.1 = j.1 := by
    obtain ⟨u,r,m⟩ := Option.bind_eq_some_iff.mp a
    obtain ⟨out,w,m2⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨ms,hn,rfl⟩ := Option.map_eq_some_iff.mp m2
    obtain ⟨u',r',m'⟩ := Option.bind_eq_some_iff.mp b
    obtain ⟨out',w',m2'⟩ := Option.bind_eq_some_iff.mp m'
    obtain ⟨ms',hn',rfl⟩ := Option.map_eq_some_iff.mp m2'
    obtain rfl : u = u' := Option.some.inj (r.symm.trans r')
    rfl
  exact ⟨e,name_unique g e dx dy,x,rx,dx,dy,dz⟩

end Translator

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickR_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pickR_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.debit_stopR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.debit_stepR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.spend_boundR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.spend_totalR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.spend_fixedR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.pass_boundR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.axis_passR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.scan_passR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.free_spendR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.exact_spendR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.run_scanR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.run_moveR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.earlier_exactR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.choose_specR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.letterR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.moreR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.record_hitsR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.write_specR
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_described
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_total
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_domain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.transMixedR_agrees
