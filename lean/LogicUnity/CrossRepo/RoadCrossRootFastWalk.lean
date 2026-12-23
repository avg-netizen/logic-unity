import LogicUnity.CrossRepo.RoadCrossRootFastCone
import LogicUnity.CrossRepo.RoadCrossRootFastAll

/-!
# CROSS-ROOT: the navigator and the descent take polynomially many steps

`navC`, `dloopC`: the two loops with the number of their steps. `navC_steps`: from a chain root the
navigator makes at most `2*(X.length+3)^3+2` steps, for every tape `X`, reached or not.
`dloopC_steps`: the descent to the rank of a tape `X` of the cone makes at most
`4*(X.length+4)^5+2` steps, from a state with the invariant `Inv` and with an oracle for the rank. `totalW_calls`: the reader with these steps.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo pathLeaf readName)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape (Lawful cone_lawful mem_next mem_next2 next2_length next_length nodup_le)

variable {P Q R X U : Pat} {T : ℕ → Pat} {n B : ℕ} {x : O} {lt : List Step → Bool} {r : Digits × List Step}

/-! ## The navigator -/

/-- The step of `navQ`. -/
def navS (f : ℕ) (P X : Pat) : Option Step :=
  if lcp P X = X.length then some (Step.cut X.length)
  else if lcp P X + 1 < P.length then some (.cut (lcp P X + 1))
  else (pickQ P X (f+1)).map .call

/-- `navQ` with the number of its steps. -/
def navC : ℕ → Pat → Pat → Option (List Step) × ℕ
  | 0,P,X => (if P = X then some [] else none,0)
  | f+1,P,X => if P = X then (some [],0) else match navS f P X with
    | none => (none,0)
    | some s => match cstep P s with
      | none => (none,1)
      | some R => let r := navC f R X; (r.1.map (s::·),r.2+1)

theorem navC_eq : ∀ (f : ℕ) (P X : Pat), (navC f P X).1 = navQ f P X
  | 0,_,_ => rfl
  | f+1,P,X => by
    rw [navC,navQ]
    split
    · rfl
    change _ = (navS f P X).bind _
    cases navS f P X with
    | none => rfl
    | some s =>
      dsimp only [Option.bind_some]
      cases cstep P s with
      | none => rfl
      | some R => dsimp only [Option.bind_some]; rw [navC_eq f R X]

theorem navC_length : ∀ (f : ℕ) {P X : Pat} {ms : List Step}, navQ f P X = some ms → (navC f P X).2 = ms.length
  | 0,P,X,ms,h => by
    rw [navQ] at h
    split at h
    · obtain rfl := Option.some.inj h; rfl
    · cases h
  | f+1,P,X,ms,h => by
    rw [← navC_eq] at h
    rw [navC] at h ⊢
    split at h
    next c => rw [if_pos c]; obtain rfl := Option.some.inj h; rfl
    next c =>
    rw [if_neg c]
    cases e : navS f P X with
    | none => rw [e] at h; cases h
    | some s =>
      rw [e] at h
      dsimp only at h ⊢
      cases e' : cstep P s with
      | none => rw [e'] at h; cases h
      | some R =>
        rw [e'] at h
        dsimp only at h ⊢
        obtain ⟨ns,h',rfl⟩ := Option.map_eq_some_iff.mp h
        rw [navC_eq] at h'
        rw [navC_length f h']; rfl

/-- The tapes at which the run calls are different, and agree with the target except for their last row. -/
theorem navC_list (X : Pat) : ∀ (f : ℕ) {P : Pat}, Root P → ∃ ps : List Pat, ps.Nodup ∧
    (∀ R ∈ ps, Reaches P R ∧ R.length ≤ lcp R X+1) ∧ (navC f P X).2 ≤ 2*ps.length+2 ∧
      (P.length ≤ lcp P X+1 → (navC f P X).2 ≤ 2*ps.length+1)
  | 0,_,_ => ⟨[],List.nodup_nil,fun _ m => (List.not_mem_nil m).elim,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | f+1,P,h => by
    have triv : (navC (f+1) P X).2 ≤ 1 → ∃ ps : List Pat, ps.Nodup ∧
        (∀ R ∈ ps, Reaches P R ∧ R.length ≤ lcp R X+1) ∧ (navC (f+1) P X).2 ≤ 2*ps.length+2 ∧
          (P.length ≤ lcp P X+1 → (navC (f+1) P X).2 ≤ 2*ps.length+1) := fun l =>
      ⟨[],List.nodup_nil,fun _ m => (List.not_mem_nil m).elim,by simp only [List.length_nil]; omega,
        fun _ => by simp only [List.length_nil]; omega⟩
    by_cases dn : P = X
    · refine triv ?_; rw [navC,if_pos dn]; exact Nat.zero_le _
    cases hs : navS f P X with
    | none => refine triv ?_; rw [navC,if_neg dn,hs]; exact Nat.zero_le _
    | some s =>
    cases hR : cstep P s with
    | none => refine triv ?_; rw [navC,if_neg dn,hs]; dsimp only; rw [hR]
    | some R =>
    have val : (navC (f+1) P X).2 = (navC f R X).2+1 := by rw [navC,if_neg dn,hs]; dsimp only; rw [hR]
    have rR := cstep_root h hR
    have wR := cstep_reach h hR
    have tR := cstep_low h hR
    obtain ⟨ps,nd,all,b1,b2⟩ := navC_list X f rR
    unfold navS at hs
    split_ifs at hs with c1 c2
    · obtain rfl := Option.some.inj hs
      obtain ⟨_,_,tk⟩ := cut_iff.mp hR
      have RX : R = X := by
        have := lcp_take P X
        rw [c1,List.take_length] at this
        rw [← tk]; exact this
      refine triv ?_
      have : (navC f R X).2 = 0 := by cases f with
        | zero => rfl
        | succ f => rw [navC,if_pos RX]
      omega
    · obtain rfl := Option.some.inj hs
      obtain ⟨_,_,tk⟩ := cut_iff.mp hR
      refine ⟨ps,nd,fun S m => ⟨wR.trans (all S m).1,(all S m).2⟩,?_,fun l => by omega⟩
      have := b2 (by rw [← tk,lcp_cut P X c2,List.length_take]; omega)
      omega
    · refine ⟨P::ps,List.nodup_cons.mpr ⟨fun m => ?_,nd⟩,fun S m => ?_,?_,fun _ => ?_⟩
      · refine acc_loop (root_acc h) ?_
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp (all P m).1 with q|q
        · rw [q] at tR; exact tR
        · exact q.trans tR
      · rcases List.mem_cons.mp m with rfl|m
        · exact ⟨Reaches.refl _,by omega⟩
        · exact ⟨wR.trans (all S m).1,(all S m).2⟩
      · rw [List.length_cons]; omega
      · rw [List.length_cons]; omega

/-- **From a chain root the navigator makes at most `2*(rows+3)^3+2` steps**, to every tape, and also if it does not arrive. -/
theorem navC_steps (f n : ℕ) (X : Pat) : (navC f (famF n) X).2 ≤ 2*(X.length+3)^3+2 := by
  rw [famF_eq]
  have h := (rootAt epsilon_jump n).1
  obtain ⟨ps,nd,all,b,_⟩ := navC_list X f h
  have := (nodup_le nd fun R m => mem_next (cone_lawful (all R m).1) (fun e => by
    have := (h.reached (all R m).1).valid.base_len
    rw [e] at this; cases this) (all R m).2).trans (next_length X)
  omega

/-- **The walk that `navQ` finds has at most `2*(rows+3)^3+2` steps.** -/
theorem navQ_steps {f n : ℕ} {X : Pat} {ms : List Step} (h : navQ f (famF n) X = some ms) :
    ms.length ≤ 2*(X.length+3)^3+2 := navC_length f h ▸ navC_steps f n X

/-- The fuel of a run: its steps, and the bound for the index of a call. -/
theorem navT_fuel : ∀ (f : ℕ) {P X : Pat} {ms : List Step}, Root P → navT f P X = some ms →
    navT (ms.length+X.length+1) P X = some ms
  | f,P,X,ms,h,e => by
    by_cases dn : P = X
    · have st : ∀ k, navT k P X = some [] := fun k => by cases k <;> rw [navT,if_pos dn]
      rw [st] at e ⊢; exact e
    cases f with
    | zero => rw [navT,if_neg dn] at e; cases e
    | succ f =>
    rw [navT,if_neg dn] at e
    obtain ⟨s,hs,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨R,hR,e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨ns,e',rfl⟩ := Option.map_eq_some_iff.mp e
    have ih := navT_fuel f (cstep_root h hR) e'
    have hs' : navTStep (ns.length+X.length+1+1) P X = some s := by
      unfold navTStep at hs ⊢
      split_ifs at hs ⊢
      · exact hs
      · exact hs
      · obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp hs
        have := pickT_le h.valid hm
        rw [pickT_less hm (by omega)]; rfl
    rw [show (s::ns).length+X.length+1 = (ns.length+X.length+1)+1 by rw [List.length_cons]; omega,navT,if_neg dn,hs',
      Option.bind_some,hR,Option.bind_some,ih]; rfl

/-- **A polynomial fuel is enough for the navigator.** -/
theorem navQ_fuel {f n : ℕ} {X : Pat} {ms : List Step} (h : navQ f (famF n) X = some ms) :
    navQ (2*(X.length+3)^3+X.length+3) (famF n) X = some ms := by
  have l := navQ_steps h
  rw [famF_eq] at h ⊢
  have hP := (rootAt epsilon_jump n).1
  rw [navQ_eq _ hP] at h ⊢
  have := navT_fuel f hP h
  have mono : ∀ k, navT (ms.length+X.length+1+k) (family epsStep n) X = some ms := fun k => by
    induction k with
    | zero => exact this
    | succ k ih => exact navT_mono (Nat.le_succ _) ih
  rw [show 2*(X.length+3)^3+X.length+3 = ms.length+X.length+1+(2*(X.length+3)^3+2-ms.length) by omega]
  exact mono _

/-! ## The descent -/

/-- `dloop` with the number of its steps. -/
def dloopC (lt : List Step → Bool) (b : ℕ) : ℕ → DState → Option (Digits × List Step) × ℕ
  | 0,_ => (none,0)
  | f+1,s => match dstep lt b s with
    | none => (none,1)
    | some (.inl t) => let r := dloopC lt b f t; (r.1,r.2+1)
    | some (.inr r) => (some r,1)

theorem dloopC_eq : ∀ (f : ℕ) (s : DState), (dloopC lt B f s).1 = dloop lt B f s
  | 0,_ => rfl
  | f+1,s => by
    rw [dloopC,dloop]
    rcases dstep lt B s with _|⟨t|r⟩
    · rfl
    · exact dloopC_eq f t
    · rfl

/-- The steps of a run are enough fuel for it. -/
theorem dloopC_run : ∀ (f : ℕ) {s : DState}, dloop lt B f s = some r → dloop lt B (dloopC lt B f s).2 s = some r
  | 0,_,h => by cases h
  | f+1,s,h => by
    rw [dloop] at h
    rw [dloopC]
    rcases e : dstep lt B s with _|⟨t|r'⟩
    · rw [e] at h; cases h
    · rw [e] at h
      dsimp only
      rw [dloop,e]
      exact dloopC_run f h
    · rw [e] at h
      dsimp only
      rw [dloop,e]; exact h

variable {F : O → O} {s : DState} {v b y c : O}

/-- **At a call the tape agrees with the target except for its last two rows.** -/
theorem near_state (g : Jumps T F) (o : Oracle T n x lt) (h : DGood T n x s v b y)
    (w : Reaches (family T n) X) (rx : HasRankRaw X x)
    (no : firstOk (fun m => lt (cutWalk s m)) s.block.length 0 = none) :
    (tapeOf s.pre s.block).length ≤ lcp (tapeOf s.pre s.block) X+2 := by
  by_contra l
  have hP := h.root g
  obtain ⟨wX,_⟩ := h.sees g w rx
  have len := Walk.tape_len s.pre s.block
  have pre0 := tape_start s.pre s.block
  generalize hp : tapeOf s.pre s.block = P at *
  have two : 2 ≤ lcp P X := by
    have a := hP.valid.starts; have b := (hP.reached wX).valid.starts
    exact le_lcp a b
  have ll := lcp_le_right P X
  generalize hk : lcp P X = k at *
  have l1 : (P.take (k+1)).length = k+1 := List.length_take_of_le (by omega)
  have l2 : (P.take (k+2)).length = k+2 := List.length_take_of_le (by omega)
  have w1 : Reaches (P.take (k+1)) X := by
    rcases reach_froz hP (List.take_prefix (k+1) P) wX with q|q
    · have := q.length_le
      exact (lcp_stop P X (by omega) (by omega) (hk ▸ q)).elim
    · exact q
  have r1 := reach_pre hP (List.take_prefix (k+1) P) (by omega)
  have r2 := reach_pre hP (List.take_prefix (k+2) P) (by omega)
  have h2 := hP.reached r2
  obtain ⟨c1,k1⟩ := (hP.reached r1).ranked
  obtain ⟨c2,k2⟩ := h2.ranked
  have gap := prefix_gap h2.valid h2.stable h2.free k2 k1
    (List.take_prefix_take_left (Nat.le_succ _)) (by omega) (by omega)
  obtain ⟨x',le,rx'⟩ := reach_rank w1 k1
  rw [← hasRankRaw_unique rx rx'] at le
  have up : x < c2 := (Order.lt_add_one_iff.mpr le).trans_le gap
  rcases Nat.lt_or_ge (k+2) (3+(sumRows s.pre).length) with q|q
  · have e : (base ++ sumRows s.pre).length = 2+(sumRows s.pre).length := by
      rw [List.length_append]; rfl
    have pr := List.prefix_of_prefix_length_le (List.take_prefix (k+2) P) pre0 (by omega)
    have := pre_rank (hP.reached (reach_pre hP pre0 (by omega))) pr (by omega) h.fits.body.rank k2
    have vx : v ≤ x := by rw [h.value]; exact le_self_add
    exact absurd up (not_lt.mpr (this.trans vx))
  · have cw : cwalk (family T n) (cutWalk s (k+2-(3+(sumRows s.pre).length))) =
        some (P.take (k+2)) := by
      refine walk_snoc (hp ▸ h.walk) (cut_iff.mpr ⟨by omega,by omega,?_⟩)
      congr 1; omega
    have := firstOk_none no (Nat.zero_le _)
      (by omega : k+2-(3+(sumRows s.pre).length) < 0+s.block.length)
    rw [(ask_tape o cw k2).mpr up] at this
    cases this

theorem dloopC_list (g : Jumps T F) (o : Oracle T n x lt) (w : Reaches (family T n) X)
    (rx : HasRankRaw X x) {B : ℕ} : ∀ (f : ℕ) {s : DState}, Inv T n x s →
    ∃ ps : List Pat, ps.Nodup ∧
      (∀ R ∈ ps, Reaches (tapeOf s.pre s.block) R ∧ R.length ≤ lcp R X+2) ∧
      (dloopC lt B f s).2 ≤ 2*ps.length+2 ∧
      (firstOk (fun m => lt (cutWalk s m)) s.block.length 0 = none → (dloopC lt B f s).2 ≤ 2*ps.length+1)
  | 0,_,_ => ⟨[],List.nodup_nil,fun _ m => (List.not_mem_nil m).elim,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | f+1,s,⟨v,b,y,i⟩ => by
    rcases e : dstep lt B s with _|⟨t|r'⟩
    · have : (dloopC lt B (f+1) s).2 = 1 := by rw [dloopC,e]
      exact ⟨[],List.nodup_nil,fun _ m => (List.not_mem_nil m).elim,by omega,fun _ => by omega⟩
    swap
    · have : (dloopC lt B (f+1) s).2 = 1 := by rw [dloopC,e]
      exact ⟨[],List.nodup_nil,fun _ m => (List.not_mem_nil m).elim,by omega,fun _ => by omega⟩
    have val : (dloopC lt B (f+1) s).2 = (dloopC lt B f t).2+1 := by rw [dloopC,e]
    have nx := (dstep_spec g o i).1 _ _ e
    obtain ⟨ps,nd,all,b1,b2⟩ := dloopC_list g o w rx (B:=B) f nx.1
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
      refine ⟨ps,nd,fun S m => ⟨Relation.ReflTransGen.trans (all S m).1 wt,(all S m).2⟩,?_,fun c => by cases c⟩
      have := b2 (cut_once o i q nx.1)
      omega
    | none =>
      have short := near_state g o i w rx q
      have hP := i.root g
      refine ⟨tapeOf s.pre s.block::ps,List.nodup_cons.mpr ⟨fun m => ?_,nd⟩,fun S m => ?_,
        by rw [List.length_cons]; omega,fun _ => by rw [List.length_cons]; omega⟩
      · refine acc_loop (root_acc hP) ?_
        exact Relation.TransGen.trans_right (all _ m).1 nx.2
      · rcases List.mem_cons.mp m with rfl|m
        · exact ⟨Reaches.refl _,short⟩
        · exact ⟨Relation.ReflTransGen.trans (all S m).1 wt,(all S m).2⟩

/-- **The descent to the rank of a tape `X` makes at most `4*(rows+4)^5+2` steps**, with every
oracle for that rank and every fuel, for `X` in the cone of the root and a state with the invariant `Inv`. -/
theorem dloopC_steps (o : Oracle epsStep n x lt) (w : Reaches (family epsStep n) X)
    (rx : HasRankRaw X x) (f : ℕ) {s : DState} (i : Inv epsStep n x s) :
    (dloopC lt B f s).2 ≤ 4*(X.length+4)^5+2 := by
  have g := epsilon_jump
  obtain ⟨ps,nd,all,b,_⟩ := dloopC_list g o w rx (B:=B) f i
  obtain ⟨_,_,_,i⟩ := i
  have hP := i.root g
  have wP := cwalk_reach (rootAt g n).1 i.walk
  have := (nodup_le nd fun R m => mem_next2 (cone_lawful (wP.trans (all R m).1))
    (hP.reached (all R m).1).valid.base_len (all R m).2).trans (next2_length X)
  omega

/-- **A polynomial fuel is enough for the descent.** -/
theorem dloop_fuel (o : Oracle epsStep n x lt) (w : Reaches (family epsStep n) X)
    (rx : HasRankRaw X x) {f : ℕ} {s : DState} (i : Inv epsStep n x s) (h : dloop lt B f s = some r) :
    dloop lt (X.length+2) (4*(X.length+4)^5+2) s = some r := by
  obtain ⟨ps,_,_,k,_⟩ := dloop_list epsilon_jump o w rx f i h
  exact dloop_add (dloopC_steps o w rx _ i) (dloopC_run _ k)

/-! ## The leaf reader with these steps -/

/-- `digF` with its steps. -/
def digC (n fuel : ℕ) (i : CutAddr) : Option (Digits × List Step) × ℕ :=
  let A := famF i.1; let B := famF n
  dloopC (fun ss => cscanE (i.2.length+ss.length) A B i.2 ss) fuel fuel ⟨[],[],ceilF n⟩
theorem digC_eq (n fuel : ℕ) (i : CutAddr) : (digC n fuel i).1 = digF n fuel i := dloopC_eq _ _

theorem digC_steps {n k : ℕ} {P : Pat} {i : CutAddr} (h : endF n P = some i) :
    (digC (i.1+1) k i).2 ≤ 4*(P.length+4)^5+2 := by
  have g := epsilon_jump
  rw [endF_eq,endpointQ_eq] at h
  obtain ⟨w,_,x,rx,d⟩ := endpointE_sound g h
  have l := below_root g d (Nat.lt_succ_self i.1)
  have o := nameOracle_spec g d (i.1+1)
  have q := dloopC_steps (B:=k) o
    ((reach_pre (rootAt g (i.1+1)).1 (ordered (Nat.le_succ _)) (rootAt g i.1).1.valid.base_len).trans (cwalk_reach (rootAt g i.1).1 w)) rx k (start_inv g l)
  unfold digC
  simp only [famF_eq,ceilF_eq]
  exact q

/-- The leaf reader `pathF`. The number counts its calls, the steps of the navigator and of the
descent, and one for every row of the tape (the search for the root). -/
def pathW (n : ℕ) (U : Pat) : Option Tm × ℕ :=
  if U.all formOK then
    let P := stem++U; let r := rootG P P.length 0; let c := navC n (famF r) P
    match c.1 with
    | some ms => let d := digC (r+1) n (r,ms); match d.1 with
      | some ((X,_)::_,_) => let e := expoT noLeaf X; (e.1,e.2.tk+1+(P.length+c.2+d.2))
      | _ => (none,1+(P.length+c.2+d.2))
    | none => (none,1+(P.length+c.2))
  else (none,1)

theorem pathW_eq (n : ℕ) (U : Pat) : (pathW n U).1 = pathQ n U := by
  rw [← pathF_eq]
  unfold pathW pathF endF
  split
  swap
  · rfl
  dsimp only
  rw [navC_eq]
  cases navQ n (famF (rootG (stem++U) (stem++U).length 0)) (stem++U) with
  | none => rfl
  | some ms =>
    dsimp only [Option.map_some]
    rw [digC_eq]
    unfold nameF
    dsimp only
    rcases digF _ n _ with _|⟨_|⟨⟨X,k⟩,ds⟩,ss⟩ <;> rfl

theorem pathW_calls (n : ℕ) (U : Pat) : (pathW n U).2 ≤ 25*(U.length+7)^5 := by
  have M7 : 7 ≤ U.length+7 := Nat.le_add_left _ _
  have lP : (stem++U).length = U.length+3 := by
    rw [List.length_append,show stem.length = 3 from rfl]; omega
  have p5 := Nat.pow_le_pow_right (show 0 < U.length+7 by omega) (show 1 ≤ 5 by omega)
  rw [Nat.pow_one] at p5
  have a := navC_steps n (rootG (stem++U) (stem++U).length 0) (stem++U)
  have a' := Nat.pow_le_pow_left (show (stem++U).length+3 ≤ U.length+7 by omega) 3
  have a'' := Nat.pow_le_pow_right (show 0 < U.length+7 by omega) (show 3 ≤ 5 by omega)
  have b' : ((stem++U).length+4)^5 = (U.length+7)^5 := by rw [lP]
  have c' := Nat.pow_le_pow_right (show 0 < U.length+7 by omega) (show 4 ≤ 5 by omega)
  have c'' := Nat.pow_le_pow_left (show U.length+3 ≤ U.length+7 by omega) 4
  have F := pathF_calls n U
  unfold pathW
  split
  swap
  · show 1 ≤ _; omega
  next ok =>
  unfold pathF at F
  rw [if_pos ok] at F
  unfold endF at F
  dsimp only at F ⊢
  generalize hr : rootG (stem++U) (stem++U).length 0 = r at *
  rw [navC_eq]
  cases e : navQ n (famF r) (stem++U) with
  | none => dsimp only; omega
  | some ms =>
    have en : endF n (stem++U) = some (r,ms) := by unfold endF; dsimp only; rw [hr,e]; rfl
    have b := digC_steps (k:=n) en
    rw [e] at F
    dsimp only [Option.map_some] at F b ⊢
    unfold nameF at F
    dsimp only at F
    rw [digC_eq]
    generalize digF (r+1) n (r,ms) = z at *
    rcases z with _|⟨_|⟨⟨X,k⟩,ds⟩,ss⟩ <;> dsimp only at F ⊢ <;> omega

/-! ## The whole reader -/

def expoW (n : ℕ) (U : Pat) : Option Tm × XT := expoT (pathW n) U
theorem expoW_eq (n : ℕ) (U : Pat) : (expoW n U).1 = (expoP n U).1 := by
  rw [expoP_eq,expoW,expoT_eq _ _ (Nat.lt_succ_self _)]
  exact congrArg (fun f => expo f (U.length+1) U) (funext (pathW_eq n))

theorem expoW_calls (n : ℕ) (U : Pat) : (expoW n U).2.tk ≤ 67*(U.length+7)^8 := by
  refine (expoT_calls _ _ (C:=25*(U.length+7)^5) fun X h => (pathW_calls n X).trans ?_).trans ?_
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h.len 7) 5)
  · have a : 2*(U.length+1)^3 ≤ 2*(U.length+7)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have l1 : 8*(U.length+1) ≤ 8*(U.length+7) := by omega
    have N0 : 0 < U.length+7 := by omega
    generalize U.length+7 = N at *
    have p1 := Nat.pow_le_pow_right N0 (show 1 ≤ 5 by omega)
    have p7 := Nat.pow_pos (n:=8) N0
    rw [Nat.pow_one] at p1
    have b : 8*(U.length+1)+25*N^5 ≤ 33*N^5 := by omega
    have c := Nat.mul_le_mul a b
    have e : 2*N^3*(33*N^5) = 66*N^8 := by ring
    omega

def leafW (n : ℕ) (U : Pat) : Option Desc :=
  ((describe (epsStep 5) (stem ++ U)).map pureD).orElse fun _ => (expoW n U).1.bind fun
      | .ep f .z => some (.low f)
      | _ => none
def blockW (n : ℕ) (X : Pat) : Option NONote := (expoW n X).1.bind toNote
theorem leafW_eq (n : ℕ) : leafW n = leafE n := by funext U; unfold leafW leafE; rw [expoW_eq]; rfl
theorem blockW_eq (n : ℕ) : blockW n = blockE n := by funext U; unfold blockW blockE; rw [expoW_eq]

/-- The reader, with the leaf readers that count the steps of their loops. -/
def runW (U : Pat) : Option Desc × Mem := readM (leafW (budget U)) (blockW (budget U)) (U.length+1) U .start
theorem runW_run (U : Pat) : runW U = runE U := by rw [runW,runE,leafW_eq,blockW_eq]
def readW (U : Pat) : Option Desc := (runW U).1
/-- **`readW` is `descT`, on every tape.** -/
theorem readW_eq (U : Pat) : readW U = descT U := by rw [readW,runW_run]; exact readD'_eq U

def costW (n : ℕ) (X : Pat) : ℕ := (expoW n X).2.tk+1
/-- The calls of the reader and of all its leaf readings, and all steps of the navigators and of the
descents in the leaf readings. -/
def totalW (U : Pat) : ℕ := let s := (runW U).2; s.tk + s.rd.cost (costW (budget U)) + s.sm.cost (costW (budget U))

/-- **A polynomial bound on the calls of the whole reader, with the steps of the two loops.** -/
theorem totalW_calls (U : Pat) : totalW U ≤ 638319*(U.length+7)^22 := by
  have hC : ∀ X : Pat, X.length ≤ U.length → costW (budget U) X ≤ 68*(U.length+7)^8 := fun X l => by
    have a := expoW_calls (budget U) X
    have b := Nat.pow_le_pow_left (Nat.add_le_add_right l 7) 8
    have c := Nat.pow_pos (n:=8) (show 0 < U.length+7 by omega)
    unfold costW
    omega
  have i0 : Mem.start.rd.cost (costW (budget U)) + Mem.start.sm.cost (costW (budget U)) ≤ 68*(U.length+7)^8*Mem.start.tk := Nat.zero_le _
  have k := (st_readM (keeps_cost hC) (lf:=leafW (budget U)) (sm:=blockW (budget U)) (U.length+1) U le_rfl .start i0).2
  have c : (runW U).2.tk ≤ 9251*(U.length+1)^14 := by rw [runW_run,runE_run]; exact readD_calls U
  change (runW U).2.rd.cost _+(runW U).2.sm.cost _ ≤ 68*(U.length+7)^8*(runW U).2.tk at k
  have p := Nat.pow_le_pow_left (show U.length+1 ≤ U.length+7 by omega) 14
  unfold totalW
  dsimp only
  generalize (runW U).2 = s at *
  have N0 : 0 < U.length+7 := by omega
  generalize U.length+7 = N at *
  have c' : s.tk ≤ 9251*N^14 := c.trans (Nat.mul_le_mul_left _ p)
  have m := Nat.mul_le_mul_left (68*N^8) c'
  have e : 68*N^8*(9251*N^14) = 629068*N^22 := by ring
  have q := Nat.pow_le_pow_right N0 (show 14 ≤ 22 by omega)
  omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.navC_steps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.dloopC_steps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.totalW_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.navQ_steps
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.navQ_fuel
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.dloop_fuel
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.readW_eq
