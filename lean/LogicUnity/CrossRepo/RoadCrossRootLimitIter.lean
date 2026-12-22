import LogicUnity.CrossRepo.RoadCrossRootLimitForm

/-!
# CROSS-ROOT: the classification of valid limit tapes, and the iteration law

* `valid_limit_row`, `limit_split`, `limit_classified`: a valid limit tape ends with
  `nodeRow p (length)`, `3 ≤ p < length`; it is an ω-pointer tape, or `stem ++ closeAt U S`,
  or does not start with `stem`; and it is a composite input, or in `Covered3`, or in
  `Residue`.
* `iter_close`: the closing row over a segment whose effect on bases is a rank operation `f`
  has rank the supremum of the iterates of `f`.
* `segment_two`, `two_close`, `twice_close`: two steps in the segment; the same step twice.
* `iter_least`: the supremum of the iterates is the least ordinal above the base rank closed
  under the operation. `twice_law`, `all_law4`: the repeated step in the program.
* `dom_sup`, `two_jump`: when the second step's points are points of the first, the closing
  row over the two steps has the rank of the closing row over the second step alone.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-! ## The last row of a valid limit tape -/

theorem valid_limit_row {P : Pat} (v : Valid P) (h : Raw.case P = .limit) :
    ∃ (D : Pat) (p : ℕ), P = D ++ [nodeRow p (D.length+1)] ∧ 3 ≤ p ∧ p ≤ D.length := by
  obtain ⟨D,p,q,w,rfl⟩ := limit_last h
  have r := v.rows D.length (by simp)
  have e : (D ++ [(([0,1,2,p,q,w] : Row),3)])[D.length]'(by simp) = ([0,1,2,p,q,w],3) := by simp
  rw [e] at r
  have own := r.own
  have nx := r.next
  have inc := r.increasing
  simp [fromEnd] at own nx
  simp [RawOrderedCopy.Increasing] at inc
  subst own nx
  refine ⟨D,p,?_,by omega,by omega⟩
  have p0 : p ≠ 0 := by omega
  simp [nodeRow,p0]

/-- **The case split.** -/
theorem limit_split {P : Pat} (v : Valid P) (h : Raw.case P = .limit) :
    (∃ D, P = omegaPointer D) ∨ (∃ U S, P = stem ++ closeAt U S) ∨
      (¬ stem <+: P ∧ ∃ (D : Pat) (p : ℕ), 4 ≤ p ∧ P = D ++ [nodeRow p (D.length+1)]) := by
  obtain ⟨D,p,rfl,lo,hi⟩ := valid_limit_row v h
  by_cases p3 : p = 3
  · subst p3
    left
    rcases List.prefix_or_prefix_of_prefix v.starts (List.prefix_append D _) with b|b
    · obtain ⟨D',rfl⟩ := b
      exact ⟨D',rfl⟩
    · have := b.length_le
      have : base.length = 2 := rfl
      omega
  · by_cases st : stem <+: D ++ [nodeRow p (D.length+1)]
    · right
      left
      rcases List.prefix_or_prefix_of_prefix st (List.prefix_append D _) with b|b
      · obtain ⟨R,rfl⟩ := b
        have sl : stem.length = 3 := rfl
        have e : (stem ++ R).length + 1 = slot R := by
          rw [slot_eq,List.length_append]
          omega
        rw [e,List.append_assoc]
        have hi' : p ≤ slot R := by
          rw [← e]
          omega
        exact ⟨_,_,close_form R (by omega) hi'⟩
      · have := b.length_le
        have : stem.length = 3 := rfl
        omega
    · exact .inr (.inr ⟨st,D,p,by omega,rfl⟩)

/-- **The residue**: not pure, and an ω-pointer tape that fails a side condition of `times`,
or a closing row outside `Covered3` that is not a composite input, or a tape that does not
start with `stem`, has pointer at least 4 and is not a composite input. -/
def Residue (P : Pat) : Prop :=
  ¬ RawNodeProjection.Pure P ∧
  ((∃ D, P = omegaPointer D ∧
      ¬ (CompositeInput (base ++ D) ∧ Stable (base ++ D) ∧ Isolated D ∧ 0 < D.length)) ∨
    ((∃ U S, P = stem ++ closeAt U S) ∧ ¬ Covered3 P ∧ ¬ CompositeInput P) ∨
    (¬ stem <+: P ∧ (∃ (D : Pat) (p : ℕ), 4 ≤ p ∧ P = D ++ [nodeRow p (D.length+1)]) ∧
      ¬ CompositeInput P))

/-- **The classification of valid limit tapes.** -/
theorem limit_classified {P : Pat} (v : Valid P) (h : Raw.case P = .limit) :
    CompositeInput P ∨ Covered3 P ∨ Residue P := by
  by_cases q : RawNodeProjection.Pure P
  · exact .inl (.pure v q)
  by_cases c : CompositeInput P
  · exact .inl c
  by_cases k : Covered3 P
  · exact .inr (.inl k)
  refine .inr (.inr ⟨q,?_⟩)
  rcases limit_split v h with ⟨D,rfl⟩|cl|⟨st,sh⟩
  · refine .inl ⟨D,rfl,fun ⟨u,s,i,l⟩ => c (.times u s i l)⟩
  · exact .inr (.inl ⟨cl,k,c⟩)
  · exact .inr (.inr ⟨st,sh,c⟩)

/-! ## The iteration law -/

variable {S S' : ℕ → Pat} {f f' : O → O} {C : Pat → O → Prop} {U : Pat} {z : O}

theorem sup_sub {g : ℕ → O} (hg : Monotone g) (φ : ℕ → ℕ) (hφ : ∀ n, n ≤ φ n) :
    (⨆ m, g (φ m)) = ⨆ n, g n :=
  le_antisymm (Ordinal.iSup_le fun m => Ordinal.le_iSup g (φ m))
    (Ordinal.iSup_le fun n => (hg (hφ n)).trans (Ordinal.le_iSup (fun m => g (φ m)) n))

/-- **The iteration law.** If on a class of bases the segment sends a base of rank z to a
base of rank `f z`, the closing row has rank the supremum of the iterates of `f` at z. -/
theorem iter_close (sg : Segment S) (blk : ∀ ⦃U z⦄, C U z → Block U z ∧ 0 < U.length)
    (step : ∀ ⦃U z⦄, C U z → C (U ++ S (slot U)) (f z))
    (infl : ∀ n, f^[n] z ≤ f^[n+1] z) (h : C U z) :
    Block (closeAt U (S (slot U))) (⨆ n : ℕ, f^[n] z) := by
  have l := (blk h).2
  have seq : ∀ n, C (Product.sequence U (S (slot U)) n) (f^[n] z) := by
    intro n
    induction n with
    | zero =>
      rw [sequence_zero]
      exact h
    | succ n ih =>
      rw [sg.repeat_step l n,Function.iterate_succ_apply']
      exact step ih
  have h1 := (blk (step h)).1
  have c := Block.close h1 (sg.pos (slot_gt l)) (g:=fun m => f^[2^(m+1)] z)
    fun m => (blk (seq (2^(m+1)))).1
  rwa [sup_sub (g:=fun n => f^[n] z) (monotone_nat_of_le_succ infl) (fun m => 2^(m+1))
    (fun m => (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)))] at c

/-- Two steps, one after the other. -/
def two (S S' : ℕ → Pat) (j : ℕ) : Pat := S j ++ S' (j + (S j).length)

theorem segment_two (sg : Segment S) (sg' : Segment S') : Segment (two S S') := by
  constructor
  · intro j h
    obtain ⟨R,e⟩ := sg.head j h
    exact ⟨R ++ S' (j + (S j).length),by unfold Calc.two; rw [e]; rfl⟩
  · intro j h c hc cj d
    have e1 := sg.shift j h c hc cj d
    have len : (S (j+d)).length = (S j).length := by rw [← e1,lift_len]
    unfold Calc.two
    rw [len,liftAt,List.map_append]
    change liftAt c d (S j) ++ liftAt c d (S' (j + (S j).length)) = _
    rw [e1,sg'.shift (j + (S j).length) (by omega) c hc (by omega) d]
    congr 2
    omega

theorem two_at (U : Pat) :
    U ++ two S S' (slot U) = (U ++ S (slot U)) ++ S' (slot (U ++ S (slot U))) := by
  unfold two
  rw [slot_add,List.append_assoc]

/-- **Two steps in the segment**: the supremum of the iterates of the composite operation. -/
theorem two_close (sg : Segment S) (sg' : Segment S')
    (blk : ∀ ⦃U z⦄, C U z → Block U z ∧ 0 < U.length)
    (step : ∀ ⦃U z⦄, C U z → C (U ++ S (slot U)) (f z))
    (step' : ∀ ⦃U z⦄, C U z → C (U ++ S' (slot U)) (f' z))
    (infl : ∀ n, (f' ∘ f)^[n] z ≤ (f' ∘ f)^[n+1] z) (h : C U z) :
    Block (closeAt U (two S S' (slot U))) (⨆ n : ℕ, (f' ∘ f)^[n] z) :=
  iter_close (segment_two sg sg') blk (fun U z k => by rw [two_at]; exact step' (step k)) infl h

/-- **The same step twice** has the rank of the single-step closing row. -/
theorem twice_close (sg : Segment S) (blk : ∀ ⦃U z⦄, C U z → Block U z ∧ 0 < U.length)
    (step : ∀ ⦃U z⦄, C U z → C (U ++ S (slot U)) (f z))
    (infl : ∀ n, f^[n] z ≤ f^[n+1] z) (h : C U z) :
    Block (closeAt U (two S S (slot U))) (⨆ n : ℕ, f^[n] z) := by
  have mono := monotone_nat_of_le_succ infl
  have ev : ∀ n, (f ∘ f)^[n] z = f^[2*n] z := fun n => by
    rw [Function.iterate_mul]
    rfl
  have c := two_close sg sg blk step step (fun n => by
    rw [ev,ev]
    exact mono (by omega)) h
  have e : (⨆ n : ℕ, (f ∘ f)^[n] z) = ⨆ n : ℕ, f^[n] z := by
    rw [show (fun n : ℕ => (f ∘ f)^[n] z) = fun n => f^[2*n] z from funext ev]
    exact sup_sub (g:=fun n => f^[n] z) mono (fun n => 2*n) (fun n => by omega)
  rwa [e] at c

/-- If the second operation dominates the first, the composite has the same iterates' supremum
as the second alone. -/
theorem dom_sup (mono' : Monotone f') (infl : ∀ u, u ≤ f u) (infl' : ∀ u, u ≤ f' u)
    (dom : ∀ u, f u ≤ f' u) (z : O) :
    (⨆ n : ℕ, (f' ∘ f)^[n] z) = ⨆ n : ℕ, f'^[n] z := by
  have m' : Monotone (fun n : ℕ => f'^[n] z) :=
    monotone_nat_of_le_succ fun n => by
      rw [Function.iterate_succ_apply']
      exact infl' _
  have sand : ∀ n, f'^[n] z ≤ (f' ∘ f)^[n] z ∧ (f' ∘ f)^[n] z ≤ f'^[2*n] z := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
        show 2*(n+1) = 2*n+1+1 by omega,Function.iterate_succ_apply',
        Function.iterate_succ_apply']
      exact ⟨mono' (ih.1.trans (infl _)),mono' ((dom _).trans (mono' ih.2))⟩
  exact le_antisymm
    (Ordinal.iSup_le fun n => (sand n).2.trans (Ordinal.le_iSup (fun n => f'^[n] z) (2*n)))
    (Ordinal.iSup_le fun n => (sand n).1.trans (Ordinal.le_iSup (fun n => (f' ∘ f)^[n] z) n))

/-! ## Jumping steps as instances -/

/-- The class of bases for jumping steps. -/
def EpsBase (U : Pat) (z : O) : Prop := Block U z ∧ (ω:O)^z = z ∧ 0 < U.length

theorem jump_step {L : ℕ → Pat} {G : O → O} (j : Jumps L G) ⦃U : Pat⦄ ⦃z : O⦄
    (k : EpsBase U z) : EpsBase (U ++ L (slot U)) (nextOf G z) := by
  obtain ⟨x,hx⟩ := (next_spec j.normal z).1.2
  refine ⟨j.step k.1 k.2.1 k.2.2,?_,?_⟩
  · rw [← hx]
    exact j.eps x
  · rw [List.length_append]
    exact Nat.lt_of_lt_of_le k.2.2 (Nat.le_add_right _ _)

theorem next_infl {G : O → O} (nG : IsNormal G) (u : O) : u ≤ nextOf G u :=
  (next_spec nG u).1.1.le

theorem next_mono {G : O → O} (nG : IsNormal G) : Monotone (nextOf G) := fun u v l =>
  (next_spec nG u).2 ⟨l.trans_lt (next_spec nG v).1.1,(next_spec nG v).1.2⟩

/-- The jump law as an instance of the iteration law. -/
theorem jump_iter {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (k : EpsBase U z) :
    Block (closeAt U (L (slot U))) (⨆ n : ℕ, (nextOf G)^[n] z) :=
  iter_close j.toSegment (fun _ _ k => ⟨k.1,k.2.2⟩) (jump_step j)
    (fun n => by rw [Function.iterate_succ_apply']; exact next_infl j.normal _) k

/-- **Two different jumping steps, the points of the second among the points of the first**:
the closing row over the pair has the rank of the closing row over the second step alone. -/
theorem two_jump {L L' : ℕ → Pat} {G G' : O → O} (j : Jumps L G) (j' : Jumps L' G')
    (sub : Set.range G' ⊆ Set.range G) (k : EpsBase U z) :
    Block (closeAt U (two L L' (slot U))) (G' (offset G' z + ω)) := by
  have c := two_close j.toSegment j'.toSegment (fun _ _ k => ⟨k.1,k.2.2⟩) (jump_step j)
    (jump_step j') (fun n => by
      rw [Function.iterate_succ_apply']
      exact (next_infl j.normal _).trans (next_infl j'.normal _)) k
  have dom : ∀ u, nextOf G u ≤ nextOf G' u := fun u =>
    (next_spec j.normal u).2 ⟨(next_spec j'.normal u).1.1,sub (next_spec j'.normal u).1.2⟩
  rw [dom_sup (next_mono j'.normal) (next_infl j.normal) (next_infl j'.normal) dom z,
    hasRankRaw_unique (jump_iter j' k).rank (jump_close j' k.1 k.2.1 k.2.2).rank] at c
  exact c

/-- The same jumping step twice. -/
theorem twice_jump {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (k : EpsBase U z) :
    Block (closeAt U (two L L (slot U))) (G (offset G z + ω)) := by
  have c := twice_close j.toSegment (fun _ _ k => ⟨k.1,k.2.2⟩) (jump_step j)
    (fun n => by rw [Function.iterate_succ_apply']; exact next_infl j.normal _) k
  rwa [hasRankRaw_unique (jump_iter j k).rank (jump_close j k.1 k.2.1 k.2.2).rank] at c

/-- **The supremum of the iterates, named**: it is the least ordinal above z that is closed
under the operation. For two jumping steps this is the least ordinal above z closed under
both next-point maps, that is, the least common limit of points of the two functions. -/
theorem iter_least (mono : Monotone f) (infl : ∀ u, u < f u) (z : O) :
    IsLeast {y | z < y ∧ ∀ u < y, f u < y} (⨆ n : ℕ, f^[n] z) := by
  have up : ∀ n, f^[n] z < f^[n+1] z := fun n => by
    rw [Function.iterate_succ_apply']
    exact infl _
  refine ⟨⟨(up 0).trans_le (Ordinal.le_iSup (fun n => f^[n] z) 1),fun u hu => ?_⟩,?_⟩
  · obtain ⟨n,hn⟩ := (Ordinal.lt_iSup_iff).mp hu
    have x : f u ≤ f^[n+1] z := by
      rw [Function.iterate_succ_apply']
      exact mono hn.le
    exact (x.trans_lt (up (n+1))).trans_le (Ordinal.le_iSup (fun n => f^[n] z) (n+1+1))
  · rintro y ⟨zy,cl⟩
    refine Ordinal.iSup_le fun n => ?_
    have all : ∀ n, f^[n] z < y := by
      intro n
      induction n with
      | zero => exact zy
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact cl _ ih
    exact (all n).le

/-! ## The repeated step in the program -/

def twiceTry (P : Pat) (p q : Src) (fu : ℕ) : Option Pat :=
  if p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ goodBase (baseOf P) fu = true ∧
      P = stem ++ closeAt (baseOf P) (two (gStep p q) (gStep p q) (slot (baseOf P))) then
    some (closingTape (baseOf P) (Src.im4 epsStep p) (Src.im4 epsStep q))
  else none

def twiceTwin (P : Pat) (n : ℕ) : Option Pat :=
  firstSome (fun c => twiceTry P (Src.ofNat c.unpair.1 c.unpair.1)
    (Src.ofNat c.unpair.2.unpair.1 c.unpair.2.unpair.1) c.unpair.2.unpair.2) n

/-- Reduce the repeated step to the single step, then run the general program. -/
def twiceCode : LimitCode := fun P n s => (twiceTwin P n).bind fun Q => closeG Q n s

/-- Closing rows over the same inscribed step taken twice, whose single-step closing row is
in the class of the general program. -/
def TwiceClosing (P : Pat) : Prop := ∃ n Q, twiceTwin P n = some Q ∧ ClosingG Q

theorem twiceTry_same {P Q : Pat} {p q : Src} {fu : ℕ} {x : O}
    (h : twiceTry P p q fu = some Q) (tg : Target P x) : Target Q x := by
  have g := epsilon_jump
  unfold twiceTry at h
  by_cases cond : p.lv4.isSome = true ∧ q.lv4.isSome = true ∧ goodBase (baseOf P) fu = true ∧
      P = stem ++ closeAt (baseOf P) (two (gStep p q) (gStep p q) (slot (baseOf P)))
  swap
  · rw [if_neg cond] at h
    cases h
  rw [if_pos cond] at h
  obtain ⟨lp,lq,gb,eP⟩ := cond
  obtain ⟨hV,_⟩ := src_base lp
  obtain ⟨hW,_⟩ := src_base lq
  obtain ⟨z,hU,eU,lU⟩ := goodBase_sound gb
  have j := linked_level hV hW g
  have r2 : HasRankRaw (stem ++ closeAt (baseOf P)
      (two (gStep p q) (gStep p q) (slot (baseOf P)))) _ := (twice_jump j ⟨hU,eU,lU⟩).rank
  rw [← eP] at r2
  have c1 := jump_close j hU eU lU
  rw [← Option.some.inj h,hasRankRaw_unique tg.2.1 r2]
  exact ⟨c1.root.valid,c1.rank,hasRankRaw_unique tg.2.1 r2 ▸ tg.2.2⟩

theorem twice_law : LimitLawOn TwiceClosing twiceCode := by
  constructor
  · intro P x tg _ n s i _ h
    obtain ⟨Q,hQ,hi⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc⟩ := firstSome_some hQ
    exact closeG_safe (twiceTry_same hc tg) hi
  · rintro P x _ _ ⟨n0,Q,hQ,K⟩
    obtain ⟨k₀,w⟩ := closeG_solves K
    refine ⟨max n0 k₀,fun n hn s _ _ => ?_⟩
    have e : twiceTwin P n = some Q := firstSome_mono (le_of_max_le_left hn) hQ
    unfold twiceCode
    rw [e]
    exact w n (le_of_max_le_right hn) s

/-- The combined program of this round and its class. -/
def allCode4 : LimitCode := orCode allCode twiceCode

def Covered4 (P : Pat) : Prop := Covered3 P ∨ TwiceClosing P

theorem all_law4 : LimitLawOn Covered4 allCode4 := all_law.or twice_law

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.valid_limit_row
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limit_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.limit_classified
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.iter_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.two_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.twice_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.dom_sup
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jump_iter
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.two_jump
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.twice_jump
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.iter_least
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.twice_law
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.all_law4
