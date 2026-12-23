import MixSyn

/-!
# CROSS-ROOT: an exact reader for rows over mixed words

`cands` lists the steps that occur at some position of a word. `mwd` reads a word relative to a
chosen largest step. `mixD` searches bases, largest steps and words among the pieces of the tape.
`mixD_sound`: every answer comes from a tree. `mixD_complete`: it answers on every tree whose leaf
budgets are at most `n`.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
variable {U V P Q S X A B : Pat} {D E : Desc} {i j k m n f K : ℕ} {o : Op} {c d : Cnf}
variable {u v w u' v' : Expr} {G H : O → O} {z r p α β β' : O} {L M : ℕ → Pat} {g : Pat → Option Desc}

/-! ## The sum of a word is determined by its rows -/

theorem good_unique (gc : Good c) (gd : Good d) (h : cnfVal εF c = cnfVal εF d) : c = d :=
  (unique_pair epsilon_jump (cnfWt c+1)).2 c d (Nat.lt_succ_self _) gc.clean gd.clean gc.sorted
    gd.sorted h

theorem Mid.same (j : Jumps L G) (e : (ω:O)^z = z) (a : Mid G z α r) (b : Mid G z β r) :
    α = β := by
  have m := (tail_adv j e).normal.strictMono
  have key : ∀ {α β : O}, Mid G z α r → Mid G z β r → ¬ α < β := fun a b h =>
    absurd (a.hi.trans_le ((m.monotone (Order.add_one_le_of_lt h)).trans b.lo)) (lt_irrefl _)
  exact le_antisymm (not_lt.mp (key b a)) (not_lt.mp (key a b))

/-- A block of ε rank from `z` on ends at slot `j`. -/
def At (z : O) (j : ℕ) : Prop :=
  ∃ V r, Block V r ∧ 0 < V.length ∧ slot V = j ∧ (ω:O)^r = r ∧ z ≤ r

theorem At.next (jl : Jumps L G) (h : At z j) (s : ∀ r, z ≤ r → (ω:O)^r = r → Pass G r S' β) :
    At z (j+(S' j).length) := by
  obtain ⟨V,r,b,l,rfl,e,g⟩ := h
  obtain ⟨r',b',m',g'⟩ := (s r g e).move b l (.start jl e)
  exact ⟨_,r',b',by rw [List.length_append]; omega,slot_add _ _,m'.eps,g.trans g'⟩

theorem Pass.unique (jl : Jumps L G) {S T : ℕ → Pat} (h : At z j)
    (s : ∀ r, z ≤ r → (ω:O)^r = r → Pass G r S β)
    (t : ∀ r, z ≤ r → (ω:O)^r = r → Pass G r T β') (same : S j = T j) : β = β' := by
  obtain ⟨V,r,b,l,rfl,e,g⟩ := h
  obtain ⟨r1,b1,m1,_⟩ := (s r g e).move b l (.start jl e)
  obtain ⟨r2,b2,m2,_⟩ := (t r g e).move b l (.start jl e)
  rw [← same] at b2
  rw [← hasRankRaw_unique b1.rank b2.rank] at m2
  exact add_left_cancel (m1.same jl e m2)

theorem wrd_unique (jm : Jumps M H) (h : At z j) {e e' : Wrd} (he : e.inc = some c)
    (he' : e'.inc = some d) (same : e.den M j = e'.den M j) : c = d := by
  obtain ⟨gc,pc,sp⟩ := Wrd.spec e he
  obtain ⟨gd,pd,sp'⟩ := Wrd.spec e' he'
  exact good_unique gc gd (Pass.unique jm h (fun r _ er => top_pass jm er pc sp)
    (fun r _ er => top_pass jm er pd sp') same)

/-! ## The search -/

abbrev Cand := ℕ × Expr × Expr × Pat × Pat

/-- The step read at position `t` of the word `S` at slot `j`, with parts of `a` and `b` rows. -/
def candAt (g : Pat → Option Desc) (j : ℕ) (S : Pat) (t i a b : ℕ) : Option Cand :=
  let T := lifted epsStep i (j+t)
  let R := S.drop t
  if R.take T.length = T then
    let P := unl (j+t+T.length-1) (j+t+T.length-2+2) ((R.drop (T.length+4)).take a)
    ((g P).bind asExpr).bind fun u =>
      let Q := unl (j+t+T.length-3) (j+t+T.length-4+(4+a)) ((R.drop (T.length+4+a)).take b)
      ((g Q).bind asExpr).map fun v => (i,u,v,P,Q)
  else none

def cands (g : Pat → Option Desc) (j : ℕ) (S : Pat) : List Cand :=
  (List.range S.length).flatMap fun t => (List.range S.length).flatMap fun i =>
    (List.range S.length).flatMap fun a => (List.range S.length).filterMap fun b =>
      candAt g j S t i a b

def lowHit (n : ℕ) (g : Pat → Option Desc) (D : Desc) (i : ℕ) (u v : Expr) (j : ℕ) (S : Pat)
    (x : Cand) : Bool :=
  match wd n g (stp x.1 x.2.2.2.1 x.2.2.2.2) (S.length+1) j S with
  | some c => lowOK D i u v x.1 x.2.1 x.2.2.1 c
  | none => false

/-- The test on a closing in a smaller step, from the sum of its word. -/
def capHit (D : Desc) (i : ℕ) (u v : Expr) (x : Cand) : Option Cnf → Bool
  | some c => decide (c.isEmpty = false ∧
      lowOK D i u v x.1 x.2.1 x.2.2.1 (cnfMulPow c nOne) = true)
  | none => false

def mwd (n : ℕ) (g : Pat → Option Desc) (cs : List Cand) (D : Desc) :
    ℕ → ℕ → Expr → Expr → (ℕ → Pat) → ℕ → Pat → Option Cnf
  | 0, _, _, _, _, _, _ => none
  | f+1, i, u, v, L, j, S =>
    (wd n g L (S.length+1) j S).orElse fun _ =>
    (if cs.any (lowHit n g D i u v j S) = true then some [] else none).orElse fun _ =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] ∧ (cs.any fun x => capHit D i u v x
        (mwd n g cs D f x.1 x.2.1 x.2.2.1 (stp x.1 x.2.2.2.1 x.2.2.2.2) j S.dropLast)) = true then
      some [] else none).orElse fun _ =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      (mwd n g cs D f i u v L j S.dropLast).bind fun c =>
        if c.isEmpty = true then none else some (cnfMulPow c nOne) else none).orElse fun _ =>
    (List.range S.length).findSome? fun m =>
      (mwd n g cs D f i u v L j (S.take m)).bind fun a =>
        (mwd n g cs D f i u v L (j+m) (S.drop m)).map fun b => cnfAdd a b

/-- The candidates come from trees. -/
def CandOK (n : ℕ) (x : Cand) : Prop := ∃ p q : Syn, p.At n ∧ q.At n ∧ p.rows = x.2.2.2.1 ∧
  q.rows = x.2.2.2.2 ∧ p.desc.bind asExpr = some x.2.1 ∧ q.desc.bind asExpr = some x.2.2.1

theorem candAt_ok (tg : Trees n g) {t a b : ℕ} {x : Cand} (h : candAt g j S t i a b = some x) :
    CandOK n x := by
  unfold candAt at h
  dsimp only at h
  split at h
  swap
  · cases h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨sp,ap,ep,dp⟩ := tg _ _ hp
  obtain ⟨sq,aq,eq,dq⟩ := tg _ _ hq
  exact ⟨sp,sq,ap,aq,ep,eq,by rw [dp]; exact hu,by rw [dq]; exact hv⟩

theorem cands_ok (tg : Trees n g) {x : Cand} (h : x ∈ cands g j S) : CandOK n x := by
  simp only [cands,List.mem_flatMap,List.mem_filterMap] at h
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  exact candAt_ok tg h

/-- Leaf budgets of a word. -/
def MW.At (n : ℕ) : MW → Prop
  | .top e => e.At n
  | .low _ p q e => p.At n ∧ q.At n ∧ e.At n
  | .lowCap _ p q a => p.At n ∧ q.At n ∧ a.At n
  | .cat a b => a.At n ∧ b.At n
  | .cap a => a.At n

theorem mwd_tree (tg : Trees n g) {cs : List Cand} (hc : ∀ x ∈ cs, CandOK n x) :
    ∀ f i u v L j S {c : Cnf}, mwd n g cs D f i u v L j S = some c →
      ∃ e : MW, e.At n ∧ e.den L j = S ∧ e.inc D i u v = some c
  | 0, _, _, _, _, _, _, _, h => by cases h
  | f+1, i, u, v, L, j, S, c, h => by
    rw [mwd] at h
    rcases orElse_split h with h|h
    · obtain ⟨e,a,x,y⟩ := wd_tree tg _ _ _ h
      exact ⟨.top e,a,x,y⟩
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next t =>
      obtain rfl := Option.some.inj h
      obtain ⟨x,hx,t⟩ := List.any_eq_true.mp t
      obtain ⟨p,q,ap,aq,ep,eq,dp,dq⟩ := hc x hx
      unfold lowHit at t
      split at t
      next c' hw =>
        obtain ⟨e,ae,de,ie⟩ := wd_tree tg _ _ _ hw
        refine ⟨.low x.1 p q e,⟨ap,aq,ae⟩,by rw [MW.den,ep,eq]; exact de,?_⟩
        rw [MW.inc,dp,dq,ie,Option.bind_some,Option.bind_some,Option.bind_some,if_pos t]
      next => cases t
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next t =>
      obtain rfl := Option.some.inj h
      obtain ⟨er,t⟩ := t
      obtain ⟨x,hx,t⟩ := List.any_eq_true.mp t
      obtain ⟨p,q,ap,aq,ep,eq,dp,dq⟩ := hc x hx
      cases hw : mwd n g cs D f x.1 x.2.1 x.2.2.1 (stp x.1 x.2.2.2.1 x.2.2.2.2) j S.dropLast with
      | none => rw [hw] at t; cases t
      | some c' =>
        rw [hw] at t
        have t := of_decide_eq_true t
        obtain ⟨a,aa,da,ia⟩ := mwd_tree tg hc f _ _ _ _ _ _ hw
        refine ⟨.lowCap x.1 p q a,⟨ap,aq,aa⟩,?_,?_⟩
        · rw [MW.den,ep,eq,capStep,da]; exact er.symm
        · rw [MW.inc,dp,dq,Option.bind_some,Option.bind_some,ia,Option.bind_some,if_pos t]
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next e =>
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,aw,hw,hi⟩ := mwd_tree tg hc f _ _ _ _ _ _ ha
      refine ⟨.cap w,aw,?_,by rw [MW.inc,hi]; exact h⟩
      rw [MW.den,capStep,hw]; exact e.symm
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,hx,ix⟩ := mwd_tree tg hc f _ _ _ _ _ _ ha
      obtain ⟨y,ay,hy,iy⟩ := mwd_tree tg hc f _ _ _ _ _ _ hb
      refine ⟨.cat x y,⟨ax,ay⟩,?_,by rw [MW.inc,ix,iy]; rfl⟩
      have l : (S.take m).length = m := by
        rw [List.length_take]; exact min_eq_left (List.mem_range.mp hm).le
      rw [MW.den,two,hx,l,hy,List.take_append_drop]

/-! ## Completeness -/

theorem stp_pos (i : ℕ) (P Q : Pat) (j : ℕ) : 0 < (stp i P Q j).length := by
  obtain ⟨M,_,r⟩ := inscribe_rows P Q (lifted epsStep i) j
  have := lifted_len epsStep j i
  have l2 : (epsStep j).length = 2 := rfl
  rw [stp,r,List.length_append]; omega

/-- A step that occurs in the word is among the candidates. -/
theorem cand_mem (R : Pat) (hP : (g P).bind asExpr = some u) (hQ : (g Q).bind asExpr = some v)
    (pre : A ++ stp i P Q (j+A.length) ++ R = S) : (i,u,v,P,Q) ∈ cands g j S := by
  obtain ⟨M,lM,row⟩ := inscribe_rows P Q (lifted epsStep i) (j+A.length)
  have lt := lifted_len epsStep (j+A.length) i
  have l2 : (epsStep (j+A.length)).length = 2 := rfl
  have lenS := congrArg List.length pre
  rw [stp,row] at lenS
  simp only [List.length_append,relabel_len,lM] at lenS
  simp only [cands,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  refine ⟨A.length,by omega,i,by omega,P.length,by omega,Q.length,by omega,?_⟩
  have dA : S.drop A.length = stp i P Q (j+A.length) ++ R := by
    rw [← pre,List.append_assoc,List.drop_left]
  unfold candAt
  dsimp only
  rw [dA,stp,row]
  set T := lifted epsStep i (j+A.length) with hT
  have dP : ((T ++ (M ++ (relabel (j+A.length+T.length-1) (j+A.length+T.length-2+2) P ++
      relabel (j+A.length+T.length-3) (j+A.length+T.length-4+(4+P.length)) Q)) ++ R).drop
        (T.length+4)).take P.length =
      relabel (j+A.length+T.length-1) (j+A.length+T.length-2+2) P := by
    simp only [List.append_assoc]
    rw [← List.drop_drop,List.drop_left,← lM,List.drop_left,List.take_left' (relabel_len _ _ _)]
  have dQ : ((T ++ (M ++ (relabel (j+A.length+T.length-1) (j+A.length+T.length-2+2) P ++
      relabel (j+A.length+T.length-3) (j+A.length+T.length-4+(4+P.length)) Q)) ++ R).drop
        (T.length+4+P.length)).take Q.length =
      relabel (j+A.length+T.length-3) (j+A.length+T.length-4+(4+P.length)) Q := by
    simp only [List.append_assoc]
    rw [← List.drop_drop,← List.drop_drop,List.drop_left,← lM,List.drop_left,
      List.drop_left' (relabel_len _ _ _),List.take_left' (relabel_len _ _ _)]
  rw [if_pos (by simp only [List.append_assoc]; exact List.take_left),dP,unl_relabel,hP,
    Option.bind_some,dQ,unl_relabel,hQ]
  rfl

/-- All smaller steps of the word are in the list. -/
def MW.In (cs : List Cand) : MW → Prop
  | .top _ => True
  | .low i p q _ => ∀ u v, p.desc.bind asExpr = some u → q.desc.bind asExpr = some v →
      (i,u,v,p.rows,q.rows) ∈ cs
  | .lowCap i p q a => (∀ u v, p.desc.bind asExpr = some u → q.desc.bind asExpr = some v →
      (i,u,v,p.rows,q.rows) ∈ cs) ∧ a.In cs
  | .cat a b => a.In cs ∧ b.In cs
  | .cap a => a.In cs

/-- A word with a nonzero sum contains its largest step. -/
theorem MW.has_top : ∀ (e : MW) (j : ℕ) {c : Cnf}, e.inc D i u v = some c → c.isEmpty ≠ true →
    ∃ A R, A ++ L (j+A.length) ++ R = e.den L j
  | .top e, j, _, _, _ => by
    obtain ⟨R,h⟩ := den_prefix L j e
    exact ⟨[],R,h⟩
  | .low _ p q e, _, c, h, ne => by
    obtain ⟨u',hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v',hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain rfl := Option.some.inj h
      exact absurd rfl ne
    · cases h
  | .lowCap _ p q e, _, c, h, ne => by
    obtain ⟨u',hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v',hv,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain rfl := Option.some.inj h
      exact absurd rfl ne
    · cases h
  | .cap x, j, c, h, _ => by
    obtain ⟨d,hd,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨A,R,e⟩ := x.has_top j hd ne
    exact ⟨A,R ++ [nodeRow j (j+(x.den L j).length)],by
      rw [MW.den,capStep,← List.append_assoc,e]⟩
  | .cat x y, j, c, h, ne => by
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases ea : a.isEmpty = true
    · by_cases eb : b.isEmpty = true
      · rw [List.isEmpty_iff] at ea eb
        subst ea eb
        exact absurd rfl ne
      · obtain ⟨A,R,e⟩ := y.has_top (j+(x.den L j).length) hb eb
        refine ⟨x.den L j ++ A,R,?_⟩
        rw [MW.den,two,← e,List.length_append,← add_assoc]
        simp only [List.append_assoc]
    · obtain ⟨A,R,e⟩ := x.has_top j ha ea
      exact ⟨A,R ++ y.den L (j+(x.den L j).length),by
        rw [MW.den,two,← List.append_assoc,e]⟩

theorem read_part (hg : Full n K g) {s : Syn} (a : s.At n) (l : s.rows.length < K)
    (h : s.desc.bind asExpr = some u) : (g s.rows).bind asExpr = some u := by
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  rw [hg s D a hD l]; exact h

theorem stp_parts (i : ℕ) (P Q : Pat) (j : ℕ) : P.length < (stp i P Q j).length ∧
    Q.length < (stp i P Q j).length := by
  obtain ⟨M,lM,r⟩ := inscribe_rows P Q (lifted epsStep i) j
  have h := congrArg List.length r
  simp only [List.length_append,relabel_len,lM] at h
  change (stp i P Q j).length = _ at h
  omega

theorem MW.in_cands (hg : Full n K g) (lK : S.length ≤ K) : ∀ (e : MW) (i : ℕ) (u v : Expr)
    (L : ℕ → Pat) (A R : Pat) {c : Cnf}, e.At n → e.inc D i u v = some c →
    A ++ e.den L (j+A.length) ++ R = S → e.In (cands g j S)
  | .top _, _, _, _, _, _, _, _, _, _, _ => trivial
  | .low i p q e, _, _, _, _, A, R, _, a, _, h => by
    intro u v hu hv
    obtain ⟨R',hR⟩ := den_prefix (stp i p.rows q.rows) (j+A.length) e
    rw [MW.den,← hR] at h
    have len := congrArg List.length h
    simp only [List.length_append] at len
    have ⟨l1,l2⟩ := stp_parts i p.rows q.rows (j+A.length)
    exact cand_mem (A:=A) (R' ++ R) (read_part hg a.1 (by omega) hu) (read_part hg a.2.1 (by omega) hv)
      (by rw [← h]; simp only [List.append_assoc])
  | .lowCap i p q e, _, _, _, _, A, R, _, a, hi, h => by
    obtain ⟨u',hu',hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨v',hv',hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨c',hc,hi⟩ := Option.bind_eq_some_iff.mp hi
    split at hi
    swap
    · cases hi
    next t =>
    rw [MW.den,capStep] at h
    refine ⟨?_,e.in_cands hg lK i u' v' (stp i p.rows q.rows) A
      ([nodeRow (j+A.length) (j+A.length+(e.den (stp i p.rows q.rows) (j+A.length)).length)] ++ R)
      a.2.2 hc (by rw [← h]; simp only [List.append_assoc])⟩
    intro u v hu hv
    obtain ⟨B,R',hR⟩ := e.has_top (L:=stp i p.rows q.rows) (j+A.length) hc
      (by rw [t.1]; exact Bool.false_ne_true)
    rw [← hR] at h
    have len := congrArg List.length h
    simp only [List.length_append] at len
    have ⟨l1,l2⟩ := stp_parts i p.rows q.rows (j+A.length+B.length)
    refine cand_mem (A:=A ++ B) (R' ++ ([nodeRow (j+A.length) (j+A.length+
      (B ++ stp i p.rows q.rows (j+A.length+B.length) ++ R').length)] ++ R))
      (read_part hg a.1 (by omega) hu) (read_part hg a.2.1 (by omega) hv) ?_
    rw [← h,List.length_append,← add_assoc]; simp only [List.append_assoc]
  | .cat x y, i, u, v, L, A, R, _, a, hi, h => by
    obtain ⟨_,hx,hi⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨_,hy,_⟩ := Option.map_eq_some_iff.mp hi
    rw [MW.den,two] at h
    refine ⟨x.in_cands hg lK i u v L A (y.den L (j+A.length+(x.den L (j+A.length)).length) ++ R) a.1 hx
      (by rw [← h]; simp only [List.append_assoc]),
      y.in_cands hg lK i u v L (A ++ x.den L (j+A.length)) R a.2 hy ?_⟩
    rw [List.length_append,← add_assoc,← h]
    simp only [List.append_assoc]
  | .cap x, i, u, v, L, A, R, _, a, hi, h => by
    obtain ⟨_,hx,_⟩ := Option.bind_eq_some_iff.mp hi
    rw [MW.den,capStep] at h
    exact x.in_cands hg lK i u v L A
      ([nodeRow (j+A.length) (j+A.length+(x.den L (j+A.length)).length)] ++ R) a hx
      (by rw [← h]; simp only [List.append_assoc])

theorem MW.den_pos (hL : ∀ j, 0 < (L j).length) : ∀ (e : MW) (j : ℕ), 0 < (e.den L j).length
  | .top e, j => (hL j).trans_le (den_prefix L j e).length_le
  | .low i p q e, j => (stp_pos i p.rows q.rows j).trans_le (den_prefix _ j e).length_le
  | .lowCap i p q a, j => by rw [MW.den,capStep,List.length_append]; exact Nat.succ_pos _
  | .cat a b, j => by
    rw [MW.den,two,List.length_append]; exact Nat.add_pos_left (a.den_pos hL j) _
  | .cap a, j => by rw [MW.den,capStep,List.length_append]; exact Nat.succ_pos _

/-- The read sum is the computed one. -/
theorem mwd_value (tg : Trees n g) {cs : List Cand} (hc : ∀ x ∈ cs, CandOK n x)
    (ok : D.Ok) (gu : GoodE u) (gv : GoodE v)
    (jl : Jumps L (level (u.val εF) (stage εF i) (v.val εF))) (h : At D.rank j) {e : MW}
    (he : e.inc D i u v = some c) (hr : (mwd n g cs D f i u v L j (e.den L j)).isSome = true) :
    mwd n g cs D f i u v L j (e.den L j) = some c := by
  obtain ⟨c',h'⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨e',_,de,ie⟩ := mwd_tree tg hc _ _ _ _ _ _ _ h'
  have gc := (e.spec ok gu gv jl le_rfl D.rank_eps he).1
  have gc' := (e'.spec ok gu gv jl le_rfl D.rank_eps ie).1
  rw [h',good_unique gc' gc (Pass.unique jl h (fun r a b => (e'.spec ok gu gv jl a b ie).2)
    (fun r a b => (e.spec ok gu gv jl a b he).2) de)]

theorem mwd_complete (tg : Trees n g) (hg : Full n K g) {cs : List Cand}
    (hc : ∀ x ∈ cs, CandOK n x) (ok : D.Ok) :
    ∀ (e : MW) (f i : ℕ) (u v : Expr) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, (∀ j, 0 < (L j).length) →
      GoodE u → GoodE v → Jumps L (level (u.val εF) (stage εF i) (v.val εF)) → At D.rank j →
      e.At n → e.In cs → e.inc D i u v = some c → (e.den L j).length < f →
      (e.den L j).length ≤ K → mwd n g cs D f i u v L j (e.den L j) = some c
  | e, 0, _, _, _, _, j, c, _, _, _, _, _, _, _, _, l, _ => by omega
  | .top e, f+1, i, u, v, L, j, c, hL, gu, gv, jl, h, a, _, he, _, lK => by
    refine mwd_value tg hc ok gu gv jl h he ?_
    rw [mwd]
    exact isSome_orElse' (wd_complete hL hg e j _ a (by rw [show e.inc = some c from he]; rfl)
      (Nat.lt_succ_self _) lK)
  | .low i' p q e, f+1, i, u, v, L, j, c, hL, gu, gv, jl, h, a, mem, he, _, lK => by
    refine mwd_value tg hc ok gu gv jl h he ?_
    rw [mwd]
    refine isSome_orElse (isSome_orElse' ?_)
    obtain ⟨u',hu,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨v',hv,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    swap
    · cases he
    next t =>
    rw [if_pos ?_]
    · rfl
    refine List.any_eq_true.mpr ⟨_,mem u' v' hu hv,?_⟩
    obtain ⟨c'',hw⟩ := Option.isSome_iff_exists.mp (wd_complete (stp_pos i' p.rows q.rows) hg e j
      (((MW.low i' p q e).den L j).length+1) a.2.2 (by rw [hc']; rfl) (Nat.lt_succ_self _) lK)
    obtain ⟨e',_,de,ie⟩ := wd_tree tg _ _ _ hw
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have rp := p.reads hp
    have rq := q.reads hq
    have jm := linked_level ((rp.ok.expr hu).2 ▸ rp.block) ((rq.ok.expr hv).2 ▸ rq.block)
      (support epsilon_jump i')
    obtain rfl := wrd_unique jm h hc' ie de.symm
    unfold lowHit
    have hw' : wd n g (stp i' p.rows q.rows) (((MW.low i' p q e).den L j).length+1) j
      ((MW.low i' p q e).den L j) = some c' := hw
    dsimp only
    rw [hw']
    exact t
  | .lowCap i' p q x, f+1, i, u, v, L, j, c, hL, gu, gv, jl, h, a, mem, he, l, lK => by
    refine mwd_value tg hc ok gu gv jl h he ?_
    obtain ⟨u',hu,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨v',hv,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    swap
    · cases he
    next t =>
    have mm := mem.1 u' v' hu hv
    obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
    have rp := p.reads hp
    have rq := q.reads hq
    obtain ⟨gu',eu⟩ := rp.ok.expr hu
    obtain ⟨gv',ev⟩ := rq.ok.expr hv
    have jm := linked_level (eu ▸ rp.block) (ev ▸ rq.block) (support epsilon_jump i')
    have e1 : (MW.lowCap i' p q x).den L j = x.den (stp i' p.rows q.rows) j ++
      [nodeRow j (j+(x.den (stp i' p.rows q.rows) j).length)] := rfl
    rw [e1] at l lK ⊢
    rw [List.length_append,List.length_singleton] at l lK
    rw [mwd]
    refine isSome_orElse (isSome_orElse (isSome_orElse' ?_))
    rw [List.dropLast_concat,if_pos ?_]
    · rfl
    refine ⟨rfl,List.any_eq_true.mpr ⟨_,mm,?_⟩⟩
    dsimp only
    rw [mwd_complete tg hg hc ok x f i' u' v' _ j (stp_pos i' p.rows q.rows) gu' gv' jm h a.2.2
      mem.2 hc' (by omega) (by omega)]
    exact decide_eq_true t
  | .cap x, f+1, i, u, v, L, j, c, hL, gu, gv, jl, h, a, mem, he, l, lK => by
    refine mwd_value tg hc ok gu gv jl h he ?_
    obtain ⟨d,hd,he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    have e1 : (MW.cap x).den L j = x.den L j ++ [nodeRow j (j+(x.den L j).length)] := rfl
    rw [e1] at l lK ⊢
    rw [List.length_append,List.length_singleton] at l lK
    rw [mwd]
    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse' ?_)))
    rw [List.dropLast_concat,if_pos rfl,mwd_complete tg hg hc ok x f i u v L j hL gu gv jl h a mem hd
      (by omega) (by omega),Option.bind_some,if_neg ne]
    rfl
  | .cat x y, f+1, i, u, v, L, j, c, hL, gu, gv, jl, h, a, mem, he, l, lK => by
    refine mwd_value tg hc ok gu gv jl h he ?_
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,he⟩ := Option.map_eq_some_iff.mp he
    have e1 : (MW.cat x y).den L j = x.den L j ++ y.den L (j+(x.den L j).length) := rfl
    have px := x.den_pos hL j
    have py := y.den_pos hL (j+(x.den L j).length)
    rw [e1] at l lK ⊢
    rw [List.length_append] at l lK
    rw [mwd]
    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse
      (range_hit (m:=(x.den L j).length) (by rw [List.length_append]; omega) ?_))))
    rw [List.take_left,List.drop_left,mwd_complete tg hg hc ok x f i u v L j hL gu gv jl h a.1 mem.1
      h1 (by omega) (by omega),mwd_complete tg hg hc ok y f i u v L _ hL gu gv jl
      (h.next jl fun r a b => (x.spec ok gu gv jl a b h1).2) a.2 mem.2 h2 (by omega) (by omega)]
    rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
