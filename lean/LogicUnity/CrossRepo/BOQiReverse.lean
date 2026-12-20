import LogicUnity.CrossRepo.BOQiReverseTransfer
import LogicUnity.CrossRepo.BOGainMultiplication
import LogicUnity.CrossRepo.BOQiFloorEnvelope

/-! The reverse comparison inside Qi's hierarchy.

Write ρ_n(x)=f(Floor.bare n,x) and z_n(x)=f(compact n,x). The literal
chain that proves gain(n)·ω ≤ gain(n+1) in `BOGainMultiplication`
ends, one first-child expansion later, at the inflation of
compact(n) by the same transplanted suffix whose inflation of
bare(n) is the home of bare(n+1). Monotonicity in the frozen base then
gives the stage-wise law ρ_n ≤ z_n (n ≥ 1), so the two families
interleave:

    ρ_n ≤ z_n < ρ_(n+1) ≤ z_(n+1).

Consequences, with k=2^m: z_k(m) < f(p_BO,m) ≤ z_(k+1)(m), and

    gainTwo^[2^m-1](f(gainLimit,m)) ≤ f(p_BO,m) < f(gainLimit,m+1)   (m ≥ 2).

No fixed number of gain-two iterations at the same input suffices. -/
namespace LogicUnity.CrossRepo.BOQiReverse

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawStableFrontier RawCallOrder RawMacroLeaves RawLiteralReach
open RawStablePrefixAccess RawRankCutCertificates RawAncestrySignatures
open BlockAmplification RawReplicaSweep RawFrozenSuffixCopy RawIsolatedProduct BOGainLimit
open BOGainMultiplication QiEvaluator BOQiReverseTransfer
open BOQiGrowth BOQiGrowthHierarchy BOQiFloorEnvelope

/-! ## The compact chain, numerically -/

private def stem3' : Pat := base++[rt 3]
private def rootPart' (n : ℕ) := compact n++[rooted (atCut n)]

private theorem stem4_eq : stem4=stem3'++[pt 3 4] := rfl

private theorem compact_seam' (n : ℕ) :
    compact n=stem3'++[pt 3 4]++[stub 5]++pairs 6 n := by
  simp only [compact,BOGainLimit.seed,stem3',stub,List.append_assoc,List.cons_append,List.nil_append]

private theorem cut_ge (n : ℕ) : 6≤atCut n := by
  simp only [atCut,compact_seam',List.length_append,List.length_singleton,stem3',
    show base.length=2 from rfl]
  omega

private theorem next_eq (n : ℕ) :
    compact (n+1)=rootPart' n++[([5,atCut n,atCut n+1,atCut n+2],1)] := by
  have e : atCut n=6+2*n := by
    simp only [atCut,compact,BOGainLimit.seed,List.length_append,List.length_cons,List.length_nil]
    have l (m : ℕ) : (pairs 6 m).length=2*m := by
      induction m with
      | zero => rfl
      | succ m ih => simp [pairs,BOGainLimit.pair,ih];omega
    rw [l]
    change base.length+3+2*n+1=6+2*n
    rw [show base.length=2 from rfl];omega
  simp only [compact,pairs,BOGainLimit.pair,rootPart',e,List.append_assoc,List.cons_append,List.nil_append]

private theorem part_case (n : ℕ) {a : ℕ} (ha : 0<a) : Raw.case (part n a)=.limit := by
  obtain ⟨D,d⟩ := (compact_valid n).starts
  unfold part
  rw [←d,case_node,if_neg (by omega)]

private theorem root_copy (n : ℕ) :
    copied (rootPart' n)=some (part n 5) := by
  let j := atCut n
  let D := [stub 5]++pairs 6 n
  have ge := cut_ge n
  have old : compact n=stem3'++[pt 3 4]++D := by
    simp only [compact_seam',D,List.append_assoc]
  have cp : optMap (remap (rooted j)) [pt 3 4]=some [pt 5 j] := by
    simp [optMap,remap,ap,apEntry,fromEnd,List.getD,rooted,pt]
  unfold rootPart' part
  rw [old]
  change copied (stem3'++[pt 3 4]++D++[rooted j])=
    some (stem3'++[pt 3 4]++D++[pt 5 j])
  exact copied_block (pre:=stem3') (blk:=[pt 3 4]) (mid:=D) (t:=(rooted j).1) (l:=2)
    (by change 4≤5;decide) rfl rfl (by simp [stem3',base];omega) cp

private theorem part_stable (n a : ℕ) (ha : 0<a) : Stable (part n a) :=
  stable_append_unsuitable (compact_stable n) (by simp [nodeRow,show a≠0 by omega,suitable])

private theorem root_move (n : ℕ) :
    Raw.case (rootPart' n)=.M ∧ M (rootPart' n)=some (part n 5) := by
  have cp := root_copy n
  have ge := cut_ge n
  have c : Raw.case (rootPart' n)=.M := by
    rw [Raw.case,if_neg (by simp only [rootPart',List.length_append,List.length_singleton];dsimp [atCut] at ge;omega),
      cp,if_neg (by simp)]
    unfold rootPart' rooted
    rw [kind_concat (by dsimp [atCut] at ge;omega)]
    simp
  exact ⟨c,M_of_triv cp (by simpa only [List.append_nil] using part_stable n 5 (by decide) [])⟩

private theorem part_E1 (n : ℕ) {a : ℕ} (lo : 0<a) (hi : a<atCut n) :
    E (part n a) 1=some (compact n++tr (sh a (atCut n-a)) ((compact n).drop (a-1))) := by
  have p : a≤(compact n).length := by dsimp [atCut] at hi;omega
  have e := affine_Estep (compact_valid n) lo p
  unfold part E
  simp only [List.getLast?_concat,List.dropLast_concat,nodeRow,if_neg (show a≠0 by omega),
    List.length_cons,List.length_nil,fromEnd,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,
    show 6-3=3 by decide,Option.getD_some,Eiter]
  change ((Estep a (compact n)).bind some)=_
  dsimp only at e
  rw [e,Option.bind_some]
  have sz : ((compact n).drop (a-1)).length=atCut n-a := by
    rw [List.length_drop]
    dsimp [atCut]
    omega
  rw [sz]
  rfl

private theorem first_open_prefix (n : ℕ) :
    ∃ Q,E (part n 5) 1=some Q ∧ (compact n++[stub (atCut n)])<+:Q := by
  have ge := cut_ge n
  have e := part_E1 n (by decide : 0<5) (by omega : 5<atCut n)
  refine ⟨_,e,?_⟩
  have tail : (compact n).drop (5-1)=[stub 5]++pairs 6 n := by
    rw [compact_seam',List.append_assoc,List.append_assoc]
    change (stem4++([stub 5]++pairs 6 n)).drop stem4.length=_
    exact List.drop_left
  rw [tail,tr_add]
  have move : tr (sh 5 (atCut n-5)) [stub 5]=[stub (atCut n)] := by
    simp [tr,stub,mapRow,sh]
    omega
  rw [move,←List.append_assoc]
  exact List.prefix_append ..

private theorem bridge_move (n : ℕ) :
    ∃ Q,Raw.case (compact n++[stub (atCut n)])=.M ∧
      M (compact n++[stub (atCut n)])=some Q ∧ part n 4<+:Q := by
  have e : compact n=stem4++([stub 5]++pairs 6 n) := by
    rw [compact_seam',stem4_eq,List.append_assoc,List.append_assoc]
  have f := bridge_move_at (T:=[stub 5]++pairs 6 n) (e ▸ compact_valid n) (e ▸ compact_stable n)
  dsimp only at f
  simpa only [part,atCut,←e] using f

private theorem second_open_prefix (n : ℕ) :
    ∃ Q,E (part n 4) 1=some Q ∧ part n 3<+:Q := by
  have ge := cut_ge n
  have e := part_E1 n (by decide : 0<4) (by omega : 4<atCut n)
  refine ⟨_,e,?_⟩
  have tail : (compact n).drop (4-1)=[pt 3 4]++([stub 5]++pairs 6 n) := by
    simp only [compact_seam',List.append_assoc]
    change (stem3'++([pt 3 4]++([stub 5]++pairs 6 n))).drop stem3'.length=_
    exact List.drop_left
  rw [tail,tr_add]
  have move : tr (sh 4 (atCut n-4)) [pt 3 4]=[pt 3 (atCut n)] := by
    simp [tr,pt,mapRow,sh]
    omega
  rw [move,←List.append_assoc]
  exact List.prefix_append ..

/-- The first expansion of the ω-pointer over compact(n) is literally
the inflation of compact(n) by the transplanted bare(n). -/
theorem ribbon_child_is_inflation (n : ℕ) :
    E (part n 3) 1=some (inflate (compact n) (BOErasedGain.transplanted (Floor.bare n))) := by
  have ge := cut_ge n
  rw [part_E1 n (by decide : 0<3) (by omega : 3<atCut n)]
  have d : (compact n).drop (3-1)=BOErasedGain.transplanted (Floor.bare n) := by
    rw [←compact_eq n]
    change (base++_).drop base.length=_
    exact List.drop_left
  have s : atCut n-3=(compact n).length-2 := by dsimp [atCut];omega
  rw [d,s]
  rfl

private theorem len_two {P D : Pat} (v : Valid P) : 2≤(P++D).length := by
  have := v.base_len
  simp only [List.length_append]
  omega

/-- Numerically, compact(n+1) dominates the inflation of compact(n) by
the transplanted bare(n), at every input. Seven literal calls: prefix,
M, E(·,1), prefix, M, prefix, E(·,1), prefix, E(·,1). -/
theorem compact_dom (n : ℕ) :
    Dom (inflate (compact n) (BOErasedGain.transplanted (Floor.bare n))) (compact (n+1)) := by
  have v := compact_valid (n+1)
  have s := compact_stable (n+1)
  have keep : rootPart' n<+:compact (n+1) := by rw [next_eq n];exact List.prefix_append ..
  have d1 : Dom (rootPart' n) (compact (n+1)) := dom_prefix v s keep (len_two (compact_valid n))
  have d2 : Dom (part n 5) (rootPart' n) := dom_M d1.1 d1.2.1 (root_move n).1 (root_move n).2
  obtain ⟨Q,eQ,preQ⟩ := first_open_prefix n
  have d3 : Dom Q (part n 5) := dom_E1 d2.1 d2.2.1 (part_case n (by decide)) eQ
  have d4 : Dom (compact n++[stub (atCut n)]) Q := dom_prefix d3.1 d3.2.1 preQ (len_two (compact_valid n))
  obtain ⟨S,cS,mS,preS⟩ := bridge_move n
  have d5 : Dom S (compact n++[stub (atCut n)]) := dom_M d4.1 d4.2.1 cS mS
  have d6 : Dom (part n 4) S := dom_prefix d5.1 d5.2.1 preS (len_two (compact_valid n))
  obtain ⟨T,eT,preT⟩ := second_open_prefix n
  have d7 : Dom T (part n 4) := dom_E1 d6.1 d6.2.1 (part_case n (by decide)) eT
  have d8 : Dom (part n 3) T := dom_prefix d7.1 d7.2.1 preT (len_two (compact_valid n))
  have d9 := dom_E1 d8.1 d8.2.1 (part_case n (by decide)) (ribbon_child_is_inflation n)
  exact d9.trans (d8.trans (d7.trans (d6.trans (d5.trans (d4.trans (d3.trans (d2.trans d1)))))))

/-! ## The bare stage as an inflation -/

private theorem bare_pair_tag (n : ℕ) : Raw.case (Floor.bare (n+1+1))=.M := by
  let P := Floor.bare (n+1)
  let h := 5+2*n
  let t : Row×ℕ := ([2,h,h+1,h+2],1)
  have eq : Floor.bare (n+1+1)=(P++[nodeRow 0 h])++[t] := by
    rw [Two.bare_step n,List.append_assoc]
    rfl
  have v := (Two.bare_under (n+1+1)).2.1
  rw [eq] at v ⊢
  have below := v.dropLast (by simp; have := (Two.bare_under (n+1)).2.1.base_len; change 2≤P.length at this; omega)
  refine Two.can_move (rowAt_last v) (show 2≤cutLo t from by simp [t,cutLo,fromEnd,h]; omega)
    (by simpa using below) ?_
  intro no
  have mv := (Two.bare_call n).2
  rw [eq,M,no] at mv
  contradiction

private theorem seat_pair (n : ℕ) :
    Raw.case (Two.top (Floor.bare (n+1)) (5+2*n))=.M ∧
    M (Two.top (Floor.bare (n+1)) (5+2*n))=some (Two.home (Floor.bare (n+1)) (5+2*n)) := by
  let P := Floor.bare (n+1)
  let h := 5+2*n
  have ad : P.length+1=h := (Two.bare_call n).1
  have mv := (Two.bare_call n).2
  have v₀ := (Two.bare_under (n+1+1)).2.1
  have s₀ := (Two.bare_under (n+1+1)).2.2
  have v := M_valid v₀ mv
  have s := raw_stable v₀ s₀ (show StepR rawStep _ _ from
    ⟨0,by simpa [rawStep,bare_pair_tag n] using mv⟩)
  have sz : (Two.seat P h).length+1=h+2 := by simp [Two.seat];omega
  have pre : P<+:Two.seat P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have shape : largeCap h (h+1)=largeCap h (h+1) ∧ h=h ∧ h+2=h+1+1 :=
    ⟨rfl,rfl,rfl⟩
  exact big_copy ad pre sz v s (Or.inl shape)

/-- The concrete first step: bare(1) reaches the compact seed in two M moves. -/
private def bare1Mid : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([0,1,2,3,4,5,6],3)]

private theorem bare1_case : Raw.case (Floor.bare 1)=.M := by decide
private theorem bare1_M : M (Floor.bare 1)=some bare1Mid := by decide
private theorem mid_case : Raw.case bare1Mid=.M := by decide
private theorem mid_M : M bare1Mid=some (compact 0) := by decide
private theorem seed_inflation :
    inflate (Floor.bare 0) (BOErasedGain.transplanted (Floor.bare 0))=compact 0 := by decide

/-- The two literal M calls, including the intermediate state. -/
theorem bare_home_moves (n : ℕ) :
    ∃ Q, Raw.case (Floor.bare (n+1)) = .M ∧ M (Floor.bare (n+1)) = some Q ∧
      Raw.case Q = .M ∧
      M Q = some (inflate (Floor.bare n) (BOErasedGain.transplanted (Floor.bare n))) := by
  cases n with
  | zero =>
    rw [seed_inflation]
    exact ⟨bare1Mid,bare1_case,bare1_M,mid_case,mid_M⟩
  | succ k =>
    have home := BOErasedGain.home_inflate (Two.bare_under (k+1)).2.1
    rw [(Two.bare_call k).1] at home
    rw [←home]
    exact ⟨_,bare_pair_tag k,(Two.bare_call k).2,seat_pair k⟩

/-- Each new stage computes the inflation of its predecessor by its own
transplanted copy. -/
theorem bare_home_iff (n : ℕ) {x y : ℕ} :
    Computes (Floor.bare (n+1)) x y ↔
      Computes (inflate (Floor.bare n) (BOErasedGain.transplanted (Floor.bare n))) x y := by
  obtain ⟨_,c,f,d,g⟩ := bare_home_moves n
  exact (comp_M_iff c f).trans (comp_M_iff d g)

/-! ## The stage-wise law ρ_n ≤ z_n -/

private theorem compact_total (k : ℕ) : ∀ x>0, ∃ y, Computes (compact (k+1)) x y :=
  computes_of_rank (compact_rank k)

private theorem compact_prefix' {a b : ℕ} (le : a≤b) : compact a <+: compact b := by
  induction le with
  | refl => exact List.prefix_rfl
  | step h ih =>
    exact ih.trans (by simp only [compact,BOGainLimit.pairs,←List.append_assoc];exact List.prefix_append ..)

/-- **Stage-wise reverse law.** For every n ≥ 1 and every input, the
bare BO stage is numerically at most the compact stage of the same
index: ρ_n(x) ≤ z_n(x). -/
theorem bare_le_compact (n : ℕ) : ∀ {x y z : ℕ},
    Computes (Floor.bare (n+1)) x y → Computes (compact (n+1)) x z → y≤z := by
  induction n with
  | zero =>
    intro x y z b c
    have s : Computes (compact 0) x y := seed_inflation ▸ (bare_home_iff 0).mp b
    obtain ⟨w,hw,le,_⟩ := c.prefix_input_down (compact_valid 1) (compact_stable 1)
      (compact_prefix' (by decide)) (compact_valid 0).base_len s.positive.1 le_rfl
    exact (s.functional hw) ▸ le
  | succ k ih =>
    intro x y z b c
    let D := BOErasedGain.transplanted (Floor.bare (k+1))
    have home : Computes (inflate (Floor.bare (k+1)) D) x y := (bare_home_iff (k+1)).mp b
    have dom := compact_dom (k+1)
    have acc : Acc (StepR rawStep) (compact (k+1)) :=
      (ranked_iff_acc (compact_valid _)).mp ⟨_,compact_rank k⟩
    have leaf : ∀ x>0, 0≤x → ∀ y, Computes (Floor.bare (k+1)) x y →
        ∃ y', Computes (compact (k+1)) x y' ∧ y≤y' := by
      intro x xp _ y r
      obtain ⟨y',r'⟩ := compact_total k x xp
      exact ⟨y',r',ih r r'⟩
    obtain ⟨v',run',le⟩ := transfer 0 (Two.bare_under (k+1)).2.1 (Two.bare_under (k+1)).2.2
      (compact_valid _) (compact_stable _) (compact_total k) leaf acc D (compact_eq (k+1)).symm
      (compact_valid _) (compact_stable _) (BOErasedGain.transplanted_isolated _)
      dom.1 dom.2.1 x y (Nat.zero_le _) home
    obtain ⟨w,hw,lw⟩ := dom.2.2 x z c
    exact le.trans ((run'.functional hw) ▸ lw)

/-- The two stage families interleave at every input:
ρ_(n+1) ≤ z_(n+1) < ρ_(n+2) ≤ z_(n+2). The strict middle step is
`BOQiGrowth.bare_compact_amplifies` (Dot). -/
theorem interleave (n : ℕ) {x a b c d : ℕ} (r1 : Computes (Floor.bare (n+1)) x a)
    (r2 : Computes (compact (n+1)) x b) (r3 : Computes (Floor.bare (n+2)) x c)
    (r4 : Computes (compact (n+2)) x d) : a≤b ∧ b<c ∧ c≤d := by
  refine ⟨bare_le_compact n r1 r2,?_,bare_le_compact (n+1) r3 r4⟩
  obtain ⟨y,ry,amp⟩ := bare_compact_amplifies n r2
  have e : y=c := ry.functional r3
  have bp := r2.positive.2
  have : b<amplify b := by
    unfold amplify
    have : 2≤2^b := by
      calc 2=2^1 := by norm_num
        _ ≤ 2^b := Nat.pow_le_pow_right (by decide) bp
    nlinarith
  exact this.trans_le (e ▸ amp)

/-! ## p_BO between consecutive compact stages and consecutive gainLimit inputs -/

/-- Same input, one compact stage later: f(p_BO,m) ≤ z_(2^m+1)(m). -/
theorem bo_le_next_compact {m b z : ℕ} (bo : Computes Named.bo m b)
    (c : Computes (compact (2^m+1)) m z) : b≤z :=
  bare_le_compact (2^m) (bo_is_bare bo) c

/-- **Upper bound.** f(p_BO,m) < f(gainLimit,m+1): c=1, G=id. -/
theorem bo_lt_gainLimit_succ {m b z : ℕ} (bo : Computes Named.bo m b)
    (small : Computes gainLimit (m+1) z) : b<z := by
  have hm := bo.positive.1
  have c : Computes (compact (2^(m+1))) (m+1) z :=
    (comp_limit_iff compact_limit_tag (expand_gain_limit (m+1))).mp small
  have pre : compact (2^m+1) <+: compact (2^(m+1)) := by
    apply compact_prefix'
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  obtain ⟨w,hw,_,lt⟩ := c.prefix_input_down (compact_valid _) (compact_stable _) pre
    (compact_valid _).base_len hm (Nat.le_succ m)
  exact (bo_le_next_compact bo hw).trans_lt (lt (Nat.lt_succ_self m))

/-- Same-input sandwich between consecutive compact stages, k=2^m:
amplify(z_k(m)) ≤ f(p_BO,m) ≤ z_(k+1)(m). -/
theorem bo_between_compact_stages {m b z z' : ℕ} (bo : Computes Named.bo m b)
    (small : Computes gainLimit m z) (next : Computes (compact (2^m+1)) m z') :
    amplify z≤b ∧ b≤z' :=
  ⟨bo_amplifies_compact bo small,bo_le_next_compact bo next⟩

/-- **Two-sided pin** in terms of gainLimit alone (m ≥ 2):
gainTwo^[2^m-1](f(gainLimit,m)) ≤ f(p_BO,m) < f(gainLimit,m+1). -/
theorem bo_pinned {m b z z' : ℕ} (hm : 2≤m) (bo : Computes Named.bo m b)
    (small : Computes gainLimit m z) (large : Computes gainLimit (m+1) z') :
    iter gainTwo (2^m-1) z≤b ∧ b<z' :=
  ⟨bo_iterates_gainTwo hm bo small,bo_lt_gainLimit_succ bo large⟩

/-- Same input: the five-row floor is below the compact gain limit,
f(Floor.F,m) ≤ f(gainLimit,m). -/
theorem floor_le_gainLimit {m a z : ℕ} (floor : Computes Floor.F m a)
    (small : Computes gainLimit m z) : a≤z := by
  have e : 2^m-1+1=2^m := by have := Nat.two_pow_pos m; omega
  have fb : Computes (Floor.bare (2^m-1+1)) m a := e.symm ▸ floor_is_bare floor
  have c : Computes (compact (2^m-1+1)) m z :=
    e.symm ▸ (comp_limit_iff compact_limit_tag (expand_gain_limit m)).mp small
  exact bare_le_compact (2^m-1) fb c

/-- **Four-way interleaving at shift one** (m>0):
f(Floor.F,m) ≤ f(gainLimit,m) < f(p_BO,m) < f(Floor.F,m+1) ≤ f(gainLimit,m+1).
Both rank-equal limits sandwich p_BO with input shift exactly one. -/
theorem interleave_limits {m a z b a' z' : ℕ} (floor : Computes Floor.F m a)
    (small : Computes gainLimit m z) (bo : Computes Named.bo m b)
    (floor' : Computes Floor.F (m+1) a') (small' : Computes gainLimit (m+1) z') :
    a≤z ∧ z<b ∧ b<a' ∧ a'≤z' := by
  refine ⟨floor_le_gainLimit floor small,?_,bo_below_floor_next_input bo floor',
    floor_le_gainLimit floor' small'⟩
  have zp := small.positive.2
  have : z<amplify z := by
    unfold amplify
    have : 2≤2^z := by
      calc 2=2^1 := by norm_num
        _ ≤ 2^z := Nat.pow_le_pow_right (by decide) zp
    nlinarith
  exact this.trans_le (bo_amplifies_compact bo small)

theorem gainTwo_wide (x : ℕ) : x≤gainTwo x := by
  by_cases xp : 0<x
  · exact (run_gainTwo xp).input_lt_output.le
  · have e : x=0 := by omega
    simp [e,gainTwo]

theorem gainTwo_grows {x : ℕ} (xp : 0<x) : x<gainTwo x :=
  (run_gainTwo xp).input_lt_output

/-- **No bounded same-input G.** For every fixed c, once 2^m > c+1,
c gain-two iterations of f(gainLimit,m) stay strictly below f(p_BO,m).
So the input shift in `bo_lt_gainLimit_succ` cannot be traded for a
bounded number of gain-two iterations. -/
theorem no_bounded_gainTwo_iterate (c : ℕ) {m b z : ℕ} (hm : 2≤m) (big : c+1<2^m)
    (bo : Computes Named.bo m b) (small : Computes gainLimit m z) :
    iter gainTwo c z < b := by
  have zp := small.positive.2
  have pos : 0 < iter gainTwo c z :=
    zp.trans_le (iter_count_mono gainTwo_wide z (Nat.zero_le c))
  have one : iter gainTwo c z < iter gainTwo (c+1) z := by
    rw [iter_succ]
    exact gainTwo_grows pos
  exact one.trans_le ((iter_count_mono gainTwo_wide z (by omega : c+1≤2^m-1)).trans
    (bo_iterates_gainTwo hm bo small))

#print axioms compact_dom
#print axioms bare_home_moves
#print axioms bare_home_iff
#print axioms bare_le_compact
#print axioms interleave
#print axioms bo_le_next_compact
#print axioms bo_lt_gainLimit_succ
#print axioms bo_between_compact_stages
#print axioms bo_pinned
#print axioms no_bounded_gainTwo_iterate
#print axioms floor_le_gainLimit
#print axioms interleave_limits
end LogicUnity.CrossRepo.BOQiReverse
