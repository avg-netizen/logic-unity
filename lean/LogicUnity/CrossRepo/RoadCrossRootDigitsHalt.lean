import LogicUnity.CrossRepo.RoadCrossRootDigitsOf

/-!
# CROSS-ROOT: one step of the digit descent, halting, and the main theorem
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

variable {T : ℕ → Pat} {F : O → O} {P Q U V W X D B : Pat} {a b c v x y : O}
variable {n : ℕ} {ss : List Step} {pre ds : Digits} {lt : List Step → Bool} {s t : DState}

/-- What a result means. -/
structure Found (T : ℕ → Pat) (n : ℕ) (x : O) (r : Digits × List Step) : Prop where
  fits : Fits (ceilingRows T n) r.1 x
  pos : NonemptyDigits r.1
  walk : cwalk (family T n) r.2 = some (base ++ sumRows r.1)

/-- A state that satisfies the invariant for some values. -/
def Inv (T : ℕ → Pat) (n : ℕ) (x : O) (s : DState) : Prop := ∃ v b y, DGood T n x s v b y

/-- What a step from `s` may return. -/
def Next (T : ℕ → Pat) (n : ℕ) (x : O) (s : DState) : DState ⊕ (Digits × List Step) → Prop
  | .inl t => Inv T n x t ∧
      Relation.TransGen (StepR rawStep) (tapeOf t.pre t.block) (tapeOf s.pre s.block)
  | .inr r => Found T n x r

theorem lower (h : DGood T n x s v b y) (w : Reaches (tapeOf s.pre s.block) P)
    (r : HasRankRaw P a) (l : a < v+b) :
    Relation.TransGen (StepR rawStep) P (tapeOf s.pre s.block) := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp w with e|e
  · exact (l.ne (hasRankRaw_unique r (e ▸ h.rank))).elim
  · exact e

theorem call_lower (h : DGood T n x s v b y) {i : ℕ}
    (e : rawStep (stem++s.block) i = some (stem++W)) :
    Relation.TransGen (StepR rawStep) (tapeOf s.pre W) (tapeOf s.pre s.block) := by
  have B := h.fits.body
  have L := Body.ofBlock h.block
  have e' : rawStep (base++(Above.leaf++s.block)) i = some (base++(Above.leaf++W)) := by
    simpa only [stem,List.append_assoc] using e
  obtain ⟨Z,z,q,_⟩ := lift_call B.valid B.stable L.valid L.isolated e'
  obtain rfl := List.append_cancel_left z
  refine .single ⟨i,?_⟩
  rw [tapeOf,tapeOf,stack_eq,stack_eq]
  exact q

/-- The prefixes of the block are reached by cuts. -/
theorem DGood.cut (h : DGood T n x s v b y) {m : ℕ} (l : m < s.block.length) :
    ∃ c, Block (s.block.take m) c ∧ InPlace s.block (s.block.take m) ∧
      cwalk (family T n) (cutWalk s m) = some (tapeOf s.pre (s.block.take m)) := by
  have p : s.block.take m <+: s.block := List.take_prefix m _
  have ip : InPlace s.block (s.block.take m) := .pre p (.refl _)
  obtain ⟨_,c,k⟩ := ip.under (pivot:=0) unit h.block (by rw [lay_nil]; exact h.block.root)
  refine ⟨c,k,ip,walk_snoc h.walk (cut_prefix (tape_prefix _ p) ?_ (by omega) ?_)⟩
  · rw [tape_len,List.length_take]; omega
  · rw [tape_len]; omega

/-- **One step.** With enough budget it returns one fixed result, which keeps the invariant on
a lower tape or ends with the digits; and with any budget a result is of that kind. -/
theorem dstep_spec (g : Jumps T F) (o : Oracle T n x lt) (h : DGood T n x s v b y) :
    (∀ f r, dstep lt f s = some r → Next T n x s r) ∧
    ∃ N r, ∀ f, N ≤ f → dstep lt f s = some r := by
  rcases nil_or_last s.block with nil|⟨D,t,last⟩
  · have st : ∀ f, dstep lt f s =
        some (.inr (s.pre,s.walk ++ [.cut (2+(sumRows s.pre).length)])) :=
      fun f => by rw [dstep,if_pos nil]
    refine ⟨fun f r e => ?_,0,_,fun f _ => st f⟩
    rw [st] at e
    obtain rfl := Option.some.inj e
    have one : b = 1 := by
      have r := h.block.rank
      rw [nil] at r
      exact hasRankRaw_unique r Product.unit.rank
    have y0 : y = 0 := Order.lt_one_iff.mp (one ▸ h.room)
    have xv : x = v := by rw [h.value,y0,add_zero]
    refine ⟨xv ▸ h.fits,h.pos,walk_snoc h.walk (cut_prefix (tape_start _ _) ?_ (by omega) ?_)⟩
    · rw [List.length_append]; rfl
    · rw [tape_len]; omega
  have ne : s.block ≠ [] := by rw [last]; simp
  cases fc : firstOk (fun m => lt (cutWalk s m)) s.block.length 0 with
  | some m =>
    have st : ∀ f, dstep lt f s = some (.inl ⟨cutWalk s m,s.pre,s.block.take m⟩) := fun f => by
      rw [dstep,if_neg ne,fc]
    refine ⟨fun f r e => ?_,0,_,fun f _ => st f⟩
    rw [st] at e
    obtain rfl := Option.some.inj e
    have ml : m < s.block.length := by have := firstOk_lt fc; omega
    obtain ⟨c,kc,ip,wc⟩ := h.cut ml
    have yc := (h.ask o kc wc).mp (firstOk_some fc).2.1
    refine ⟨⟨v,c,y,h.descend ip kc yc wc⟩,?_⟩
    have re := reach_pre (h.root g) (tape_prefix s.pre (List.take_prefix m s.block))
      (by rw [tape_len]; omega)
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp re with e|e
    · have := congrArg List.length e
      rw [tape_len,tape_len,List.length_take] at this
      omega
    · exact e
  | none =>
    have k := h.block
    have v0 : Valid (stem++D++[t]) := by
      have := k.root.valid
      rwa [last,←List.append_assoc] at this
    rw [last] at k
    obtain ⟨d,kD,rD⟩ := k.prefix
    rcases Form.view (i:=slot D) (RawAffineTransient.rowAt_last v0) (k.linked t (by simp))
        with hi|⟨p,lo,fit,rfl⟩
    · -- a transient call
      obtain ⟨tag,_,run⟩ := upper_calls (pivot:=0) unit k hi
      obtain ⟨c,e,q⟩ := rank_m tag k.rank
      obtain ⟨W,rfl,_,l⟩ := run c e
      have step : rawStep (stem++s.block) 0 = some (stem++W) := by
        rw [last]; simpa [rawStep,tag] using e
      have st : ∀ f, dstep lt f s = some (.inl ⟨s.walk++[.call 0],s.pre,W⟩) := fun f => by
        rw [dstep,if_neg ne,fc]; dsimp only; rw [if_pos (by rw [last]; exact tag),rows_eq step]
      refine ⟨fun f r e' => ?_,0,_,fun f _ => st f⟩
      rw [st] at e'
      obtain rfl := Option.some.inj e'
      have kW : Block W b := ⟨l,h.block.root.child step,q⟩
      exact ⟨⟨v,b,y,h.descend (by rw [last]; exact .upper hi e (.refl _)) kW h.room (h.call step)⟩,
        call_lower h step⟩
    have big : 4 ≤ slot D := by rw [slot_eq]; omega
    have tag := (node_tags (pivot:=0) (U:=[]) (D:=D) (p:=p) (i:=slot D) lo big).1
    have tag' : Raw.case (stem++s.block) = .limit := by rw [last]; exact tag
    have nM : ¬ Raw.case (stem++s.block) = .M := by rw [tag']; decide
    have dl : s.block.dropLast = D := by rw [last]; simp
    rcases lo.eq_or_lt with rfl|lo4
    · -- an initial node
      have ini : s.block = initial D := last
      have bd : b = d*ω := hasRankRaw_unique k.rank kD.first.rank
      have dpos := kD.positive
      have ge : d ≤ y := by
        have ld : D.length < s.block.length := by rw [last]; simp
        obtain ⟨c,kc,_,wc⟩ := h.cut ld
        have tk : s.block.take D.length = D := by rw [last]; simp
        rw [tk] at kc wc
        obtain rfl := hasRankRaw_unique kc.rank kD.rank
        refine not_lt.mp fun l => ?_
        have := firstOk_none fc (Nat.zero_le _) (by omega : D.length < 0+s.block.length)
        rw [(h.ask o kc wc).mpr l] at this
        cases this
      -- a new digit
      let q : ℕ → Bool := fun j => lt (copyWalk s D j)
      have test : ∀ j, q j = true ↔ y < d*((j+2:ℕ):O) := by
        intro j
        have cw := h.copy ini kD j
        have r : HasRankRaw (tapeOf (s.pre++[(D,j+1)]) D) (v+d*((j+2:ℕ):O)) := by
          rw [tape_copy_two]
          exact (h.fits.body.sum ((Body.ofBlock kD).reps (j+2))).rank
        show lt _ = true ↔ _
        refine (o _ _ ⟨_,cw,r⟩).trans ?_
        rw [h.value]
        exact add_lt_add_iff_left v
      have st : ∀ f, dstep lt f s = (firstOk q f 0).map fun j =>
          .inl ⟨copyWalk s D j,s.pre ++ [(D,j+1)],D⟩ := fun f => by
        rw [dstep,if_neg ne,fc]; dsimp only; rw [if_neg nM,dl,if_pos ini]
      constructor
      · intro f r e
        rw [st] at e
        obtain ⟨j,fj,rfl⟩ := Option.map_eq_some_iff.mp e
        obtain ⟨_,ok,least⟩ := firstOk_some fj
        have up := (test j).mp ok
        have dn : d*((j+1:ℕ):O) ≤ y := by
          cases j with
          | zero => simpa using ge
          | succ j =>
            refine not_lt.mp fun l => ?_
            have := least j (Nat.zero_le _) (Nat.lt_succ_self j)
            rw [(test j).mpr l] at this
            cases this
        have sp : d*((j+1:ℕ):O)+(y-d*((j+1:ℕ):O)) = y := Ordinal.add_sub_cancel_of_le dn
        have rm : y-d*((j+1:ℕ):O) < d := by
          have : d*((j+1:ℕ):O)+(y-d*((j+1:ℕ):O)) < d*((j+1:ℕ):O)+d := by
            rw [sp,←mul_add_one,←Nat.cast_succ]; exact up
          exact (add_lt_add_iff_left _).mp this
        refine ⟨⟨v+d*((j+1:ℕ):O),d,y-d*((j+1:ℕ):O),h.copy ini kD j,kD,?_,rm,?_,?_⟩,?_⟩
        · rw [add_assoc,sp,h.value]
        · intro ds z fz
          have := h.chain ((D,j+1)::ds) (d*((j+1:ℕ):O)+z) (by
            rw [ini]; exact .cons kD (.refl _) fz)
          simpa only [List.append_assoc,List.singleton_append,add_assoc] using this
        · intro p m
          rcases List.mem_append.mp m with m|m
          · exact h.pos p m
          · rw [List.mem_singleton.mp m]; exact Nat.succ_pos j
        · have cw := h.copy ini kD j
          have r : HasRankRaw (tapeOf (s.pre++[(D,j+1)]) D) (v+d*((j+2:ℕ):O)) := by
            rw [tape_copy_two]
            exact (h.fits.body.sum ((Body.ofBlock kD).reps (j+2))).rank
          have re : Reaches (tapeOf s.pre s.block) (tapeOf (s.pre++[(D,j+1)]) D) := by
            have a := h.walk
            rw [copyWalk,cwalk_append,a,Option.bind_some] at cw
            exact cwalk_reach (h.root g) cw
          refine lower h re r ((add_lt_add_iff_left v).mpr ?_)
          rw [bd]
          exact (isNormal_mul_right dpos).strictMono (natCast_lt_omega0 _)
      · have lim : y < d*ω := bd ▸ h.room
        obtain ⟨c,cl,yc⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp lim
        obtain ⟨m,rfl⟩ := Ordinal.lt_omega0.mp cl
        have hit : q (0+m) = true := by
          rw [Nat.zero_add,test]
          exact yc.trans_le (mul_le_mul_right (by exact_mod_cast (by omega : m ≤ m+2)) d)
        obtain ⟨r,hr⟩ := firstOk_total hit
        exact ⟨m+1,_,fun f l => by rw [st,hr f (by omega)]; rfl⟩
    -- a later node
    have nini : ¬ s.block = initial D := by
      intro e
      rw [last] at e
      have := List.append_cancel_left e
      simp only [nodeRow,if_neg (show p≠0 by omega),List.cons.injEq] at this
      simp at this
      omega
    obtain ⟨f0,N,bf,e,rk⟩ := rank_lim tag k.rank
    have child : ∀ i, ∃ W, rawStep (stem++s.block) i = some (stem++W) ∧ Block W (f0 i) ∧
        InPlace s.block W := by
      intro i
      have run := later_calls (pivot:=0) unit kD.root.valid kD.linked lo4 fit big (i+1)
      obtain ⟨W,y',_,link⟩ := run _ (e i)
      have he := (e i).trans (congrArg some y')
      have step : rawStep (stem++s.block) i = some (stem++W) := by
        rw [last]; simpa only [rawStep,tag] using he
      exact ⟨W,step,⟨link,h.block.root.child step,y' ▸ rk i⟩,by
        rw [last]; exact .node lo4 fit he (.refl _)⟩
    let q : ℕ → Bool := fun i => lt (s.walk ++ [.call i])
    have test : ∀ i, q i = true ↔ y < f0 i := by
      intro i
      obtain ⟨W,step,kW,_⟩ := child i
      exact h.ask o kW (h.call step)
    have st : ∀ f, dstep lt f s = (firstOk q f 0).map fun i =>
        .inl ⟨s.walk ++ [.call i],s.pre,childRows s.block i⟩ := fun f => by
      rw [dstep,if_neg ne,fc]; dsimp only; rw [if_neg nM,dl,if_neg nini]
    constructor
    · intro f r e'
      rw [st] at e'
      obtain ⟨i,fi,rfl⟩ := Option.map_eq_some_iff.mp e'
      obtain ⟨W,step,kW,ip⟩ := child i
      rw [rows_eq step]
      exact ⟨⟨v,_,y,h.descend ip kW ((test i).mp (firstOk_some fi).2.1) (h.call step)⟩,
        call_lower h step⟩
    · obtain ⟨m,lm⟩ := Ordinal.lt_iSup_iff.mp (bf ▸ h.room)
      obtain ⟨r,hr⟩ := firstOk_total (p:=q) (k:=m) (m:=0) (by rw [Nat.zero_add]; exact (test m).mpr lm)
      exact ⟨m+1,_,fun f l => by rw [st,hr f (by omega)]; rfl⟩

/-! ## The loop -/

theorem dloop_sound (g : Jumps T F) (o : Oracle T n x lt) {b : ℕ} : ∀ (f : ℕ) {s : DState}
    {r : Digits × List Step}, Inv T n x s → dloop lt b f s = some r → Found T n x r
  | 0,_,_,_,h => by cases h
  | f+1,s,r,⟨_,_,_,i⟩,h => by
    rw [dloop] at h
    obtain ⟨z,e,k⟩ := Option.bind_eq_some_iff.mp h
    have nx := (dstep_spec g o i).1 _ _ e
    cases z with
    | inl t => exact dloop_sound g o f nx.1 k
    | inr r' => obtain rfl := Option.some.inj k; exact nx

theorem dloop_halts (g : Jumps T F) (o : Oracle T n x lt) :
    ∀ {P : Pat}, Acc (Relation.TransGen (StepR rawStep)) P → ∀ {s : DState},
      tapeOf s.pre s.block = P → Inv T n x s →
      ∃ N r, ∀ b f, N ≤ b → N ≤ f → dloop lt b f s = some r := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    rintro s rfl ⟨_,_,_,i⟩
    obtain ⟨sound,M,z,hz⟩ := dstep_spec g o i
    have nx := sound _ _ (hz M le_rfl)
    cases z with
    | inr r =>
      refine ⟨M+1,r,fun b f lb lf => ?_⟩
      obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
      rw [dloop,hz b (by omega)]; rfl
    | inl t =>
      obtain ⟨K,r,hr⟩ := ih _ nx.2 rfl nx.1
      refine ⟨max M K+1,r,fun b f lb lf => ?_⟩
      obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
      rw [dloop,hz b (by omega)]
      exact hr b f (by omega) (by omega)

/-! ## The main theorem -/

/-- **The digits of the ordinal decided by an oracle**, at root `n`. -/
def digitsAt (T : ℕ → Pat) (n : ℕ) (lt : List Step → Bool) (fuel : ℕ) :
    Option (Digits × List Step) :=
  dloop lt fuel fuel ⟨[],[],ceilingRows T n⟩

theorem start_inv (g : Jumps T F) (l : x < ceilingAt (stage F n)) :
    Inv T n x ⟨[],[],ceilingRows T n⟩ := by
  refine ⟨0,_,x,?_,ceiling_block (support g n),(zero_add x).symm,l,fun ds z f => ?_,?_⟩
  · show some (family T n) = some (tapeOf [] (ceilingRows T n))
    rw [tapeOf,sumRows,stack_nil,←List.append_assoc]
    rfl
  · rwa [List.nil_append,zero_add]
  · intro p m; cases m

/-- **Soundness.** Whatever is returned is a digit list of `x` in the root block, with a walk
to its literal tape. -/
theorem digitsAt_sound (g : Jumps T F) (o : Oracle T n x lt) (l : x < ceilingAt (stage F n))
    {fuel : ℕ} {r : Digits × List Step} (h : digitsAt T n lt fuel = some r) : Found T n x r :=
  dloop_sound g o _ (start_inv g l) h

/-- **Halting.** Every ordinal below the rank of the root gets its digits, and all large
budgets give the same result. -/
theorem digitsAt_halts (g : Jumps T F) (o : Oracle T n x lt) (l : x < ceilingAt (stage F n)) :
    ∃ N r, ∀ fuel, N ≤ fuel → digitsAt T n lt fuel = some r := by
  have R := (rootAt g n).1
  obtain ⟨_,rk⟩ := R.ranked
  obtain ⟨N,r,h⟩ := dloop_halts g o (P:=tapeOf [] (ceilingRows T n)) (by
    have : tapeOf [] (ceilingRows T n) = family T n := by
      rw [tapeOf,sumRows,stack_nil,←List.append_assoc]; rfl
    rw [this]
    exact (raw_calls_accessible rk).transGen) (s:=⟨[],[],ceilingRows T n⟩) rfl (start_inv g l)
  exact ⟨N,r,fun f k => h f f k k⟩

/-- The walk returned is a name of `x`. -/
theorem Found.name {r : Digits × List Step} (h : Found T n x r) : denotesE T (n,r.2) x :=
  ⟨_,h.walk,h.fits.body.rank⟩

/-- The oracle of a name. -/
def nameOracle (T : ℕ → Pat) (i : CutAddr) (n : ℕ) (ss : List Step) : Bool := ltE T i (n,ss)

theorem nameOracle_spec (g : Jumps T F) {i : CutAddr} (d : denotesE T i x) (n : ℕ) :
    Oracle T n x (nameOracle T i n) := fun _ _ e => comparisonE g d e

/-- **The digits of a name**, at root `n`. -/
def digitsOf (T : ℕ → Pat) (n fuel : ℕ) (i : CutAddr) : Option (Digits × List Step) :=
  digitsAt T n (nameOracle T i n) fuel

theorem digitsOf_sound (g : Jumps T F) {i : CutAddr} (d : denotesE T i x)
    (l : x < ceilingAt (stage F n)) {fuel : ℕ} {r : Digits × List Step}
    (h : digitsOf T n fuel i = some r) : Found T n x r :=
  digitsAt_sound g (nameOracle_spec g d n) l h

theorem digitsOf_halts (g : Jumps T F) {i : CutAddr} (d : denotesE T i x)
    (l : x < ceilingAt (stage F n)) :
    ∃ N r, ∀ fuel, N ≤ fuel → digitsOf T n fuel i = some r :=
  digitsAt_halts g (nameOracle_spec g d n) l

/-- A name with root `m` denotes an ordinal below the rank of every later root. -/
theorem below_root (g : Jumps T F) {i : CutAddr} (d : denotesE T i x) (l : i.1 < n) :
    x < ceilingAt (stage F n) := by
  obtain ⟨xs,w⟩ := CResult.expand (rootAt g i.1).1 d
  exact (w.le (rootAt g i.1).2).trans_lt (ceiling_strict g l)

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsAt_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsAt_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsOf_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.digitsOf_halts
