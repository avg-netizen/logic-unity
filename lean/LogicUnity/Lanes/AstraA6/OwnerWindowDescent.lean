import LogicUnity.Lanes.AstraA6.FirstChildNormalForm
import LogicUnity.Lanes.AstraA6.FirstLimitReady

/-! Reflection on the literal BO active window: a five-entry owner
followed by six-entry repeats. An arbitrary positive fundamental
index duplicates the window, and normalization removes one row
from the new active window. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA6.BlockAmplification

def windowFive (a pivot : ℕ) : Row × ℕ := ([a,a+1,a+2,pivot,pivot+1],2)
def windowSix (a pivot j : ℕ) : Row × ℕ := ([a,a+1,a+2,pivot,j,j+1],3)

/-- Width counts six-entry rows; the first five-entry row is additional. -/
def ownerWindow (a pivot width : ℕ) : Pat :=
  windowFive a pivot :: (List.range width).map (fun i => windowSix a pivot (pivot+1+i))

@[simp] theorem ownerWindow_length (a p w : ℕ) : (ownerWindow a p w).length = w+1 := by
  simp [ownerWindow]

private theorem ownerWindow_succ (a p w : ℕ) :
    ownerWindow a p (w+1) = ownerWindow a p w ++ [windowSix a p (p+1+w)] := by
  simp [ownerWindow,List.range_succ]

private theorem ownerWindow_bound (a p w : ℕ) (hp : a+2 < p) :
    ∀ r ∈ ownerWindow a p w, ∀ x ∈ r.1, x ≤ p + (ownerWindow a p w).length := by
  intro r hr x hx
  simp only [ownerWindow,List.mem_cons] at hr
  rcases hr with rfl|hr
  · simp only [windowFive,List.mem_cons,List.mem_nil_iff,or_false] at hx
    simp only [ownerWindow_length]
    rcases hx with h|h|h|h|h <;> omega
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    rw [List.mem_range] at hj
    simp only [windowSix,List.mem_cons,List.mem_nil_iff,or_false] at hx
    simp only [ownerWindow_length]
    rcases hx with h|h|h|h|h|h <;> omega

private theorem ownerWindow_shift (a p w d : ℕ) (hp : a+2 < p) :
    (ownerWindow a p w).map (mapRow (sh p d)) = ownerWindow a (p+d) w := by
  simp only [ownerWindow,List.map_cons,List.map_map]
  congr 1
  · simp [windowFive,mapRow,sh,show a<p by omega,show a+1<p by omega,hp]
    omega
  · apply List.map_congr_left
    intro i _
    simp [windowSix,mapRow,sh,show a<p by omega,show a+1<p by omega,hp,
      show ¬p + 1 + i < p by omega,show ¬p + 1 + i + 1 < p by omega]
    omega

def ownerWindows (a p w : ℕ) : ℕ → Pat
  | 0 => []
  | k+1 => ownerWindows a p w k ++ ownerWindow a (p+(w+1)*k) w

@[simp] theorem ownerWindows_length (a p w : ℕ) (k : ℕ) :
    (ownerWindows a p w k).length = (w+1)*k := by
  induction k with
  | zero => simp [ownerWindows]
  | succ k ih => simp [ownerWindows,ih,Nat.mul_succ]

/-- Fundamental replication of the full active window, including its
first five-entry row. There is no normalization in this equation. -/
theorem E_owner_windows {U : Pat} (a p w m : ℕ) (hp : a+2 < p)
    (len : U.length+1 = p) :
    E (U ++ ownerWindow a p w ++ [nodeRow p (p+w+1)]) m =
      some (U ++ ownerWindows a p w (2^m)) := by
  let B := ownerWindow a p w
  have pos : 0 < B.length := by simp [B]
  have bd := ownerWindow_bound a p w hp
  have hshape (k : ℕ) : (suffixLayout p B pos bd).blocks p k = ownerWindows a p w k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Layout.blocks,ih,ownerWindows]
      change ownerWindows a p w k ++ B.map (mapRow (sh p (p + B.length*k-p))) =
        ownerWindows a p w k ++ ownerWindow a (p+(w+1)*k) w
      simp only [B, ownerWindow_length, Nat.add_sub_cancel_left,ownerWindow_shift a p w _ hp]
  have e := E_suffix (U := U) (B:=B) len (by omega) pos bd (p+w+1) m
  rw [hshape] at e
  exact e

/-- An anchor two addresses above the owner base suffices to keep every
new five-entry row settled, through arbitrary later copies. -/
theorem stable_append_owner_window {U : Pat} (a p w : ℕ)
    (stable : Stable U) (inU : a+1 < U.length)
    (anchor : U.getD (a+1) ([],0) = ([a,a+1,a+2,a+3],1)) :
    Stable (U ++ ownerWindow a p w) := by
  intro tail r hr hr'
  rcases List.mem_append.mp hr with hU | hW
  · simpa only [List.append_assoc] using stable (ownerWindow a p w ++ tail) r hU hr'
  · simp only [ownerWindow,List.mem_cons] at hW
    rcases hW with rfl|hW
    · change Triv (U ++ ownerWindow a p w ++ tail) ([a,a+1,a+2,p,p+1],2)
      apply triv_T _ (by omega : a+1<a+2)
      rw [List.append_assoc,List.getD_append U _ ([],0) _ (by omega : a+2-1 < U.length)]
      simpa using anchor
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hW
      simp [windowSix,suitable] at hr'

theorem stable_append_owner_windows {U : Pat} (a p w k : ℕ)
    (stable : Stable U) (inU : a+1 < U.length)
    (anchor : U.getD (a+1) ([],0) = ([a,a+1,a+2,a+3],1)) :
    Stable (U ++ ownerWindows a p w k) := by
  induction k with
  | zero => simpa [ownerWindows] using stable
  | succ k ih =>
    rw [ownerWindows,← List.append_assoc]
    apply stable_append_owner_window a _ w ih
    · simp only [List.length_append,ownerWindows_length]; omega
    · rwa [List.getD_append U _ ([],0) _ inU]


/-- All addresses are within the prefix and its single forward slot. -/
def EndBound (P : Pat) : Prop :=
  ∀ r∈P, ∀ x∈r.1, x≤P.length+1

theorem ownerWindows_endBound {U : Pat} {p a : ℕ} (hb : EndBound U)
    (hU : U.length+1=p) (ap : a+2<p) (w k : ℕ) :
    EndBound (U++ownerWindows a p w k) := by
  induction k with
  | zero=>simpa [ownerWindows] using hb
  | succ k ih=>
    intro r hr x hx
    rw [ownerWindows,←List.append_assoc] at hr ⊢
    simp only [List.length_append,ownerWindow_length,ownerWindows_length]
    rcases List.mem_append.mp hr with ho|hn
    · have bound := ih r ho x hx
      simp only [List.length_append,ownerWindows_length] at bound
      omega
    · have bound := ownerWindow_bound a (p+(w+1)*k) w (by omega) r hn x hx
      simp only [ownerWindow_length] at bound
      omega

private theorem first_head_endBound (n : ℕ) : EndBound (head n) := by
  intro r hr x hx
  have Hlen := head_length n
  rw [head,List.mem_append] at hr
  rcases hr with hp|hn
  · rw [paired_history,List.mem_append] at hp
    rcases hp with hb|ht
    · simp only [base,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl <;> simp_all <;> omega
    · have h := (PairMoves.history_info n).2.2 r ht x hx
      omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl
    · simp [nodeRow] at hx; omega
    · simp [nodeRow,show (2*n+5:ℕ)≠0 by omega] at hx; omega

private theorem shifted_endBound {P : Pat} (hb : EndBound P) {c : ℕ} (n : ℕ)
    (h : (head n).length=c+1) (pos : 0<P.length) :
    EndBound (head n++(P.drop 1).map (relRow c false)) := by
  intro r hr x hx
  simp only [List.length_append,List.length_map,List.length_drop,h]
  rcases List.mem_append.mp hr with hR|hP
  · have H := first_head_endBound n r hR x hx
    rw [h] at H
    omega
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hP
    rw [relRow_false] at hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have H := hb s (List.mem_of_mem_drop hs) v hv
    omega


/-- The part of an owner-window prefix at and above the escaped pivot
is its literal anchor followed by a list of heterogeneous windows. -/
inductive OwnerSuffix (a : ℕ) : Pat → Prop
  | anchor {pre : Pat} : pre.length=a+1 →
      OwnerSuffix a (pre++[([a,a+1,a+2,a+3],1)])
  | window {P : Pat} : OwnerSuffix a P → (w : ℕ) →
      OwnerSuffix a (P++ownerWindow a (P.length+1) w)

theorem OwnerSuffix.windows {a p : ℕ} {U : Pat} (S : OwnerSuffix a U) (lu : U.length+1=p)
    (w k : ℕ) : OwnerSuffix a (U++ownerWindows a p w k) := by
  induction k with
  | zero=>simpa [ownerWindows] using S
  | succ k ih=>
    have e : (U++ownerWindows a p w k).length+1=p+(w+1)*k := by
      simp only [List.length_append,ownerWindows_length]
      omega
    simpa only [ownerWindows,←List.append_assoc,e] using (OwnerSuffix.window ih w)

structure OwnerWindowPrefix (U : Pat) (a p depth : ℕ) : Prop where
  length_eq : U.length+1 = p
  starts : ∃ xs : Pat, U = ([0,1,2],1) :: xs
  stable : Stable U
  anchor_in : a+1 < U.length
  anchor : U.getD (a+1) ([],0) = ([a,a+1,a+2,a+3],1)
  chain : TerminalOwnerChain U a depth
  endBound : EndBound U
  ownerSuffix : OwnerSuffix a U
  ownerHeadStable : Stable (U.take a)


theorem Anchored.stable_prefix_of_ready {P A : Pat} (H : Anchored P)
    (R : CompletionReady P) (pre : A<+:P) : Stable A := by
  obtain ⟨S,rfl⟩ := pre
  intro tail r hr hs
  obtain ⟨i,hi,ri⟩ := List.mem_iff_getElem.mp hr
  have get : (A++S)[i]?=some r := by
    rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,ri]
  obtain ⟨u,v,w,j,req,hvw,_,_,anchor⟩ := H r (List.mem_append_left _ hr) hs
  have rwk := (R.row get).2.2 hs
  obtain rfl := req
  have wlt : w < i + 1 := rwk.2
  have inA : w-1 < A.length := by omega
  rw [List.getD_append _ _ _ _ inA] at anchor
  apply triv_T _ hvw
  rw [List.getD_append _ _ _ _ inA,anchor]

/-- The active width decreases by precisely one, independently of the
positive fundamental index. All earlier blocks and the owner chain
are kept literally, not merely up to order type. -/
theorem owner_window_positive_step {U : Pat} {a p depth : ℕ}
    (ctx : OwnerWindowPrefix U a p depth) (w m : ℕ) :
    let t := 2^(m+1)-1
    let q := p+(w+2)*t
    let V := U ++ ownerWindows a p (w+1) t
    let P := V ++ ownerWindow a q w
    let j := q+w+1
    OwnerWindowPrefix V a q depth ∧
      E (U ++ ownerWindow a p (w+1) ++ [nodeRow p (p+w+2)]) (m+1) =
        some (P ++ [windowSix a q j]) ∧
      moves depth (P ++ [windowSix a q j]) = some (P ++ [nodeRow q j]) ∧
      Raw.case (P ++ [nodeRow q j]) = .limit := by
  dsimp only
  let t := 2^(m+1)-1
  let q := p+(w+2)*t
  let V := U ++ ownerWindows a p (w+1) t
  let P := V ++ ownerWindow a q w
  let j := q+w+1
  have plen := ctx.length_eq
  have alo := ctx.anchor_in
  have p0 : a+2 < p := by omega
  have hq : 2 ≤ q := by dsimp [q]; omega
  have powEq : (2:ℕ)^(m+1) = t+1 := by
    have pos : (0:ℕ)<2^(m+1) := by positivity
    dsimp [t]
    omega
  have vLen : V.length+1 = q := by
    simp [V,q, ownerWindows_length,Nat.add_assoc]
    omega
  have vStable : Stable V := stable_append_owner_windows a p (w+1) t ctx.stable alo ctx.anchor
  obtain ⟨xs,hxs⟩ := ctx.starts
  have rest_ne : 0 < (xs ++ ownerWindows a p (w+1) t ++ ownerWindow a q w).length := by
    simp only [List.length_append,ownerWindow_length]
    omega
  have vStarts : V = ([0,1,2],1) :: (xs ++ ownerWindows a p (w+1) t) := by
    simp [V,hxs]
  have vIn : a+1 < V.length := by dsimp [V]; simp only [List.length_append]; omega
  have vAnchor : V.getD (a+1) ([],0) = ([a,a+1,a+2,a+3],1) := by
    dsimp [V]
    rw [List.getD_append U _ ([],0) _ alo]
    exact ctx.anchor
  have vChain : TerminalOwnerChain V a depth := ctx.chain.append _
  have proofE := E_owner_windows (U:=U) a p (w+1) (m+1) p0 plen
  rw [powEq,ownerWindows] at proofE
  simp only [← List.append_assoc, show w+1+1=w+2 by omega] at proofE
  change E (U ++ ownerWindow a p (w+1) ++ [nodeRow p (p+(w+1)+1)]) (m+1) =
    some (V ++ ownerWindow a q (w+1)) at proofE
  rw [ownerWindow_succ a q w] at proofE
  have shapeE :
      E (U ++ ownerWindow a p (w+1) ++ [nodeRow p (p+w+2)]) (m+1) =
        some (P ++ [windowSix a q j]) := by
    simpa [P,V,q,j,List.append_assoc,Nat.add_assoc,show 1+w=w+1 by omega] using proofE
  have move : moves depth (P ++ [windowSix a q j]) = some (P ++ [nodeRow q j]) := by
    simpa only [windowSix,nodeRow,if_neg (show q ≠ 0 by omega)] using
      (vChain.append (ownerWindow a q w)).normalize
        (stable_append_owner_window a q w vStable vIn vAnchor)
  have kindL : Raw.case (P ++ [nodeRow q j]) = .limit := by
    have lim := shifted_successor_output_case
      (c:=q-2) (j:=j) rest_ne
    change Raw.case (([([0,1,2],1)] : Pat) ++
      (xs ++ ownerWindows a p (w+1) t ++ ownerWindow a q w) ++
      [([0,1,2,q-2+2,j,j+1],3)]) = .limit at lim
    rw [show q-2+2=q by omega] at lim
    simpa [P,vStarts,nodeRow,show q ≠ 0 by omega,List.append_assoc] using lim
  have headStable : Stable (V.take a) := by
    dsimp [V]
    rw [List.take_append_of_le_length (by omega)]
    exact ctx.ownerHeadStable
  exact ⟨⟨vLen,⟨_,vStarts⟩,vStable,vIn,vAnchor,vChain,ownerWindows_endBound ctx.endBound plen p0 (w+1) t,
    ctx.ownerSuffix.windows plen (w+1) t,headStable⟩,shapeE,move,kindL⟩

private theorem L_owner_window_anchor (n : ℕ) :
    let a := (n+1)*(n+1+4)
    ∃ xs : Pat, L (n+1) = base ++ xs ++
      [([a,a+1,a+2,a+3],1),windowFive a (a+3)] ++ tailPair a ∧
      EndBound (base ++ xs ++ [([a,a+1,a+2,a+3],1)]) := by
  induction n with
  | zero =>
    refine ⟨[([0,1,2,3,4],2),([0,1,2,3,4,5],2),([0,1,2,5,6],2),
       ([0,1,2,5,6,7],3)],by decide,?_⟩
    simp [EndBound,base]
  | succ n ih =>
    obtain ⟨xs,hxs,bd⟩ := ih
    let c := 2*(n+1)+5
    let a := (n+1)*(n+1+4)
    let S := base ++ xs ++ [([a,a+1,a+2,a+3],1)]
    let Y := PairMoves.history (n+1) ++
      [nodeRow 0 c,nodeRow c (c+1)] ++
      (([([0,1,2,3],1)] ++ xs).map (relRow c false))
    have cap : (n+2)*(n+2+4)=a+c := by dsimp [a,c]; ring
    refine ⟨Y,?_,?_⟩
    · change L (n+1) = base ++ (xs ++ [([a,a+1,a+2,a+3],1),windowFive a (a+3)]) ++ tailPair a at hxs
      rw [show n+1+1=n+2 by omega,cap,L_next,hxs,rel_base_tailPair]
      simp [Y,head,paired_history,c,windowFive,relRow_false,List.append_assoc,Nat.add_right_comm]
    · rw [show n+1+1=n+2 by omega,cap]
      have H := shifted_endBound (P:=S) (c:=c) bd (n+1)
        (by rw [head_length]) (by simp [S,base])
      have E : head (n+1) ++ (S.drop 1).map (relRow c false) =
          base ++ Y ++ [([a+c,a+c+1,a+c+2,a+c+3],1)] := by
        simp [head,paired_history,S,base,Y,c,List.append_assoc,
          Nat.add_comm,Nat.add_left_comm]
        exact ⟨by congr 1 <;> omega, by omega, by omega, by omega⟩
      rwa [E] at H

theorem TerminalOwnerChain.cut {U S : Pat} {a d : ℕ}
    (h : TerminalOwnerChain (U ++ S) a d) (inU : a < U.length) :
    TerminalOwnerChain U a d := by
  generalize pEq : U ++ S = P at h
  induction h with
  | root => exact .root
  | @link c b k lt row _ ih =>
    obtain ⟨pre,mid,hlen,e⟩ := row
    have uEq : U = (U ++ S).take U.length :=
      List.prefix_iff_eq_take.mp (List.prefix_append U S)
    have fits : (pre ++ [([b,b+1,b+2,c,c+1,c+2],3)] : Pat).length ≤ U.length := by
      simp only [List.length_append,List.length_singleton,hlen]; omega
    rw [pEq,e,List.take_append,List.take_of_length_le fits] at uEq
    exact .link lt ⟨pre,_,hlen,uEq⟩ (ih (by omega))

private theorem stable_before_nonanchors {U S : Pat} (hs : Anchored (U ++ S))
    (hS : ∀ r ∈ S, r.2 ≠ 1) : Stable U := by
  intro tail r hr su
  obtain ⟨u,v,w,j,rfl,hvw,hw,low,get⟩ := hs r (List.mem_append_left S hr) su
  have lt : w-1 < U.length := by
    by_contra! hn
    rw [List.getD_append_right _ _ _ _ hn] at get
    have inBounds : w-1-U.length < S.length := by
      simp only [List.length_append] at low
      omega
    have mem : S.getD (w-1-U.length) ([],0) ∈ S := by
      rw [List.getD_eq_getElem _ _ inBounds]
      exact List.getElem_mem _
    exact hS _ mem (congrArg Prod.snd get)
  apply triv_T _ hvw
  rw [List.getD_append U tail _ _ lt]
  rwa [List.getD_append U S _ _ lt] at get

private theorem ownerWindow_original (a k : ℕ) :
    ownerWindow a (a+3) k = [windowFive a (a+3)] ++ ownerRepeats a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ownerWindow_succ,ih,ownerRepeats,List.append_assoc]
    rfl

/-- The uniformly normalized first child is the initial case of the
active-window recurrence; its wide side has exactly (2^{m+1}) rows. -/
theorem first_limit_child_opens_window (n m : ℕ) :
    let a := (n+1)*(n+1+4)
    let p := a+3
    let w := 2^(m+1)-1
    ∃ U : Pat, OwnerWindowPrefix U a p (n+1) ∧
      E (L (n+1)) (m+1) = some (U ++ ownerWindow a p (w+1)) ∧
      moves (n+1) (U ++ ownerWindow a p (w+1)) =
        some (U ++ ownerWindow a p w ++ [nodeRow p (p+w+1)]) := by
  dsimp only
  let a := (n+1)*(n+1+4)
  let p := a+3
  let w := 2^(m+1)-1
  obtain ⟨xs,hxs,hbd⟩ := L_owner_window_anchor n
  let anchor : Row × ℕ := ([a,a+1,a+2,a+3],1)
  let U := base ++ xs ++ [anchor]
  have decomp : L (n+1) = U ++ [windowFive a p] ++ tailPair a := by
    simpa [U,a,anchor,p,List.append_assoc] using hxs
  have lenU : U.length = a+2 := by
    have lenL := L_length n
    rw [decomp] at lenL
    simp [tailPair,a] at lenL
    omega
  have UStarts : ∃ pre : Pat, U = ([0,1,2],1) :: pre := by
    refine ⟨([0,1,2,3],1) :: (xs ++ [anchor]),?_⟩
    simp [U,base,List.append_assoc]
  have stableU : Stable U := by
    apply stable_before_nonanchors (S := [windowFive a p] ++ tailPair a)
    · rw [← List.append_assoc,← decomp]; exact L_anchored n
    · intro r hr
      simp [tailPair] at hr
      rcases hr with q | q | q <;> simp [q,windowFive]
  have hAnchor : U.getD (a+1) ([],0) = anchor := by
    have len : (base ++ xs).length = a+1 := by
      simp only [U,List.length_append,List.length_singleton] at lenU ⊢
      omega
    dsimp [U]
    rw [List.getD_append_right _ _ _ _ len.le, len, Nat.sub_self]
    rfl
  have chain : TerminalOwnerChain U a (n+1) := by
    have t := L_prefix_owner_chain n
    have eq : (L (n+1)).dropLast = U ++ [windowFive a p, repeatedOwnerRow a (a+4)] := by
      rw [decomp]
      simp [List.append_assoc,tailPair,repeatedOwnerRow]
    rw [eq] at t
    exact TerminalOwnerChain.cut t (by omega)
  have wPow : (2:ℕ)^(m+1)=w+1 := by
    have pos : (0:ℕ)<2^(m+1) := by positivity
    dsimp [w]; omega
  have Eeq : E (L (n+1)) (m+1) = some (U ++ ownerWindow a p (w+1)) := by
    have len : (U ++ [windowFive a p]).length = a+3 := by simp [lenU]
    rw [decomp, E_owner_repeats a (m+1) len, wPow]
    rw [show ownerWindow a p (w+1) = _ from ownerWindow_original a (w+1)]
    rw [List.append_assoc]
  have q : p ≠ 0 := by dsimp [p]; omega
  have stepNorm := (chain.append (ownerWindow a p w)).normalize
    (a := p) (j := p+w+1)
    (stable_append_owner_window a p w stableU (by omega) hAnchor)
  have suffix : OwnerSuffix a U := by
    apply OwnerSuffix.anchor
    change (base++xs++[anchor]).length=a+2 at lenU
    rw [List.length_append,List.length_singleton] at lenU
    omega
  have headStable : Stable (U.take a) := by
    apply Anchored.stable_prefix_of_ready (L_anchored n) (L_completionReady n)
    rw [decomp,List.append_assoc]
    exact (List.take_prefix _ _).trans (List.prefix_append _ _)
  refine ⟨U,⟨by omega,UStarts,stableU,by omega,hAnchor,chain,hbd,suffix,headStable⟩,Eeq,?_⟩
  change moves (n+1) (U ++ ownerWindow a p (w+1)) =
    some (U ++ ownerWindow a p w ++ [nodeRow p (p+w+1)])
  rw [ownerWindow_succ a p w, ← List.append_assoc]
  simpa only [windowSix,nodeRow,if_neg q, show p+1+w=p+w+1 by omega] using stepNorm

private theorem copied_five_to_six {c d j : ℕ} (h : d+2<c)
    {pre mid : Pat} (hlen : pre.length=c) :
    copied (pre ++ [([d,d+1,d+2,c,c+1,c+2],3)] ++ mid ++ [windowFive c j]) =
      some (pre ++ [([d,d+1,d+2,c,c+1,c+2],3)] ++ mid ++ [windowSix d (c+2) j]) := by
  unfold windowFive windowSix
  apply copied_block (by simp) (by simp [hlen,fromEnd]) (by simp [fromEnd])
    (by simp [hlen]; omega)
  have ee : ap [d,d+1,d+2,c,c+1,c+2] [c,c+1,c+2,j,j+1] 2 =
      some [d,d+1,d+2,c+2,j,j+1] := by
    simp (disch := omega) [ap,apEntry,fromEnd,optMap,List.idxOf,List.findIdx,List.findIdx.go,
      List.getElem?_cons_zero,show d<c by omega,show d+1<c by omega,h,
      show j+(c+2)-(c+1)=j+1 by omega,
      show ¬ c+2<d by omega,show ¬ c+2≤d by omega,show ¬ c<d by omega]
  simp [optMap,ee]

private theorem transient_five_to_six {c d j : ℕ} (h : d+2<c)
    {pre mid : Pat} (hlen : pre.length=c)
    (hs : Stable (pre ++ [([d,d+1,d+2,c,c+1,c+2],3)] ++ mid)) :
    let p := pre ++ [([d,d+1,d+2,c,c+1,c+2],3)] ++ mid ++ [windowFive c j]
    let q := pre ++ [([d,d+1,d+2,c,c+1,c+2],3)] ++ mid ++ [windowSix d (c+2) j]
    Raw.case p = .M ∧ M p = some q := by
  dsimp only
  have copy := copied_five_to_six (j:=j) (mid:=mid) h hlen
  refine ⟨?_,M_of_triv copy ?_⟩
  · rw [Raw.case,if_neg (by simp [hlen]; omega),copy,if_neg (by simp),
      kind_concat (by simp [hlen]; omega)]
    simp [windowFive,show c≠0 by omega]
  · intro r hr hsu
    rcases List.mem_append.mp hr with hr|hr
    · exact hs _ r hr hsu
    · obtain rfl := List.mem_singleton.mp hr
      simp [windowSix,suitable] at hsu

/-- The first copy from a five-entry terminal preserves the length but
inserts the original owner's upper address as a new pivot. The rest
of the ordinary owner chain then normalizes the six-entry terminal. -/
theorem TerminalOwnerChain.normalize_five {P : Pat} {a k j : ℕ}
    (ch : TerminalOwnerChain P a (k+1)) (hs : Stable P) :
    moves (k+1) (P ++ [windowFive a j]) = some (P ++ [nodeRow (a+2) j]) := by
  cases ch with
  | link h row prev =>
    obtain ⟨pre,mid,hlen,e⟩ := row
    have step := transient_five_to_six (j:=j) (mid:=mid) h hlen (e ▸ hs)
    dsimp only at step
    rw [← e] at step
    have rest := prev.normalize (a:=a+2) (j:=j) hs
    simp only [windowSix] at step
    simpa only [moves,step.1,if_true,step.2,Option.bind_some,rest,nodeRow,
      if_neg (show a+2 ≠ 0 by omega)]

/-- Width one is not a successor case. Every positive child restores
the owner triple to zero and creates a new limit at pivot `a+2`. -/
theorem owner_singleton_window_boundary {U : Pat} {a p k : ℕ}
    (ctx : OwnerWindowPrefix U a p (k+1)) (m : ℕ) :
    let t := 2^(m+1)-1
    let P := U ++ ownerWindows a p 0 t
    let j := p+t
    E (U ++ ownerWindow a p 0 ++ [nodeRow p (p+1)]) (m+1) =
      some (P ++ [windowFive a j]) ∧
    moves (k+1) (P ++ [windowFive a j]) = some (P ++ [nodeRow (a+2) j]) ∧
    Raw.case (P ++ [nodeRow (a+2) j]) = .limit := by
  dsimp only
  let t := 2^(m+1)-1
  let P := U ++ ownerWindows a p 0 t
  let j := p+t
  have lenU := ctx.length_eq
  have alo := ctx.anchor_in
  have hP := stable_append_owner_windows a p 0 t ctx.stable alo ctx.anchor
  have power : (2:ℕ)^(m+1)=t+1 := by
    have pos : (0:ℕ)<2^(m+1) := by positivity
    dsimp [t]; omega
  have e := E_owner_windows (U:=U) a p 0 (m+1) (by omega) lenU
  rw [power,ownerWindows] at e
  have out : Raw.case (P ++ [nodeRow (a+2) j]) = .limit := by
    obtain ⟨xs,hxs⟩ := ctx.starts
    have rest_ne : 0 < (xs ++ ownerWindows a p 0 t).length := by
      simp [hxs] at alo
      simp only [List.length_append]
      omega
    have c := shifted_successor_output_case (c:=a) (j:=j) rest_ne
    change Raw.case (([([0,1,2],1)] : Pat) ++ (xs ++ ownerWindows a p 0 t) ++
      [([0,1,2,a+2,j,j+1],3)]) = .limit at c
    simpa [P,hxs,nodeRow,show a+2≠0 by omega] using c
  refine ⟨?_,(ctx.chain.append _).normalize_five hP,out⟩
  simpa [P,j,ownerWindow,List.append_assoc] using e

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.E_owner_windows

#print axioms LogicUnity.Lanes.AstraA6.owner_window_positive_step

#print axioms LogicUnity.Lanes.AstraA6.first_limit_child_opens_window

#print axioms LogicUnity.Lanes.AstraA6.owner_singleton_window_boundary
