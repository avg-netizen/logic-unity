import LogicUnity.CrossRepo.RoadCrossRootMixSyn

/-!
# CROSS-ROOT: an exact reader for rows over mixed words

`cands` lists the steps that occur at some position of a word. `mwd` reads a word relative to a
chosen largest step. `mixD` searches bases, largest steps and words among the pieces of the tape.
`mixD_iff` (`RoadCrossRootMixJoint`): every answer comes from a tree, and it answers on every tree whose leaf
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

def Cand.key (x : Cand) : Key := (x.1,x.2.1,x.2.2.1)
def Cand.step (x : Cand) : ℕ → Pat := stp x.1 x.2.2.2.1 x.2.2.2.2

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

/-- Read a word relative to the step `k`; every step is one of `cs`. -/
def mwd (n : ℕ) (g : Pat → Option Desc) (cs : List Cand) (D : Desc) : ℕ → Key → ℕ → Pat → Option Cnf
  | 0, _, _, _ => none
  | f+1, k, j, S =>
    (cs.findSome? fun x => (wd n g x.step (S.length+1) j S).bind (absorb D k x.key)).orElse fun _ =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      cs.findSome? fun x => (mwd n g cs D f x.key j S.dropLast).bind fun c =>
        if c.isEmpty = true then none else absorb D k x.key (cnfMulPow c nOne)
      else none).orElse fun _ =>
    (List.range S.length).findSome? fun m =>
      (mwd n g cs D f k j (S.take m)).bind fun a =>
        (mwd n g cs D f k (j+m) (S.drop m)).map fun b => cnfAdd a b

/-- The candidates come from trees. -/
def CandOK (n : ℕ) (x : Cand) : Prop := ∃ p q : Syn, p.At n ∧ q.At n ∧ p.rows = x.2.2.2.1 ∧
  q.rows = x.2.2.2.2 ∧ atKey x.1 p q = some x.key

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
  refine ⟨sp,sq,ap,aq,ep,eq,?_⟩
  rw [atKey,dp,dq,Option.bind_some,hu,Option.bind_some,Option.bind_some,hv]
  rfl

theorem CandOK.jumps {x : Cand} (h : CandOK n x) : KGood x.key ∧ Jumps x.step (fn x.key) := by
  obtain ⟨p,q,_,_,ep,eq,hk⟩ := h
  have := key_jumps hk
  rwa [ep,eq] at this

theorem cands_ok (tg : Trees n g) {x : Cand} (h : x ∈ cands g j S) : CandOK n x := by
  simp only [cands,List.mem_flatMap,List.mem_filterMap] at h
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  exact candAt_ok tg h

/-- Leaf budgets of a word. -/
def MW.At (n : ℕ) : MW → Prop
  | .at _ p q e => p.At n ∧ q.At n ∧ e.At n
  | .cat a b => a.At n ∧ b.At n
  | .cap _ p q a => p.At n ∧ q.At n ∧ a.At n

theorem mwd_tree (tg : Trees n g) {cs : List Cand} (hc : ∀ x ∈ cs, CandOK n x) :
    ∀ f k j S {c : Cnf}, mwd n g cs D f k j S = some c →
      ∃ e : MW, e.At n ∧ e.den j = S ∧ e.inc D k = some c
  | 0, _, _, _, _, h => by cases h
  | f+1, k, j, S, c, h => by
    rw [mwd] at h
    rcases orElse_split h with h|h
    · obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨p,q,ap,aq,ep,eq,hk⟩ := hc x hx
      obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e,ae,de,ie⟩ := wd_tree tg _ _ _ hw
      exact ⟨.at x.1 p q e,⟨ap,aq,ae⟩,by rw [MW.den,ep,eq]; exact de,by
        rw [MW.inc,hk,ie]; exact h⟩
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next er =>
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨p,q,ap,aq,ep,eq,hk⟩ := hc x hx
      obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a,aa,da,ia⟩ := mwd_tree tg hc f _ _ _ hw
      refine ⟨.cap x.1 p q a,⟨ap,aq,aa⟩,by rw [MW.den,capStep,da]; exact er.symm,?_⟩
      rw [MW.inc,hk,Option.bind_some,ia]; exact h
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,hx,ix⟩ := mwd_tree tg hc f _ _ _ ha
      obtain ⟨y,ay,hy,iy⟩ := mwd_tree tg hc f _ _ _ hb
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

theorem MW.at_atoms : ∀ (e : MW) {x : ℕ × Syn × Syn}, e.At n → x ∈ e.atoms → x.2.1.At n ∧ x.2.2.At n
  | .at _ _ _ _, _, a, h => by obtain rfl := List.mem_singleton.mp h; exact ⟨a.1,a.2.1⟩
  | .cat x y, _, a, h => (List.mem_append.mp h).elim (x.at_atoms a.1) (y.at_atoms a.2)
  | .cap _ _ _ x, _, a, h => x.at_atoms a.2.2 h

/-- All steps of the word are in the list. -/
def MW.In (cs : List Cand) (e : MW) : Prop := ∀ x ∈ e.atoms, ∀ k, atKey x.1 x.2.1 x.2.2 = some k →
  ((k.1,k.2.1,k.2.2,x.2.1.rows,x.2.2.rows) : Cand) ∈ cs

theorem MW.in_cands (hg : Full n K g) (e : MW) (lK : (e.den j).length ≤ K) (a : e.At n) :
    e.In (cands g j (e.den j)) := by
  intro x hx k hk
  obtain ⟨A,R,h⟩ := e.occ_rows hx j
  obtain ⟨a1,a2⟩ := e.at_atoms a hx
  obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
  have len := congrArg List.length h
  simp only [List.length_append] at len
  have ⟨l1,l2⟩ := stp_parts x.1 x.2.1.rows x.2.2.rows (j+A.length)
  exact cand_mem (A:=A) R (read_part hg a1 (by omega) hu) (read_part hg a2 (by omega) hv) h

theorem MW.den_pos : ∀ (e : MW) (j : ℕ), 0 < (e.den j).length
  | .at i p q e, j => (stp_pos i p.rows q.rows j).trans_le (den_prefix _ j e).length_le
  | .cat a b, j => by
    rw [MW.den,two,List.length_append]; exact Nat.add_pos_left (a.den_pos j) _
  | .cap _ _ _ a, j => by rw [MW.den,capStep,List.length_append]; exact Nat.succ_pos _

/-- The read sum is the computed one. -/
theorem mwd_value (tg : Trees n g) {cs : List Cand} (hc : ∀ x ∈ cs, CandOK n x) (ok : D.Ok) {k : Key}
    (gk : KGood k) (jl : Jumps L (fn k)) (h : At D.rank j) {e : MW} (he : e.inc D k = some c)
    (hr : (mwd n g cs D f k j (e.den j)).isSome = true) : mwd n g cs D f k j (e.den j) = some c := by
  obtain ⟨c',h'⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨e',_,de,ie⟩ := mwd_tree tg hc _ _ _ _ h'
  have gc := (e.spec ok gk jl le_rfl D.rank_eps he).1
  have gc' := (e'.spec ok gk jl le_rfl D.rank_eps ie).1
  rw [h',good_unique gc' gc (Pass.unique jl h (fun r a b => (e'.spec ok gk jl a b ie).2)
    (fun r a b => (e.spec ok gk jl a b he).2) de)]

theorem mwd_complete (tg : Trees n g) (hg : Full n K g) {cs : List Cand}
    (hc : ∀ x ∈ cs, CandOK n x) (ok : D.Ok) :
    ∀ (e : MW) (f : ℕ) (k : Key) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, KGood k → Jumps L (fn k) →
      At D.rank j → e.At n → e.In cs → e.inc D k = some c → (e.den j).length < f →
      (e.den j).length ≤ K → mwd n g cs D f k j (e.den j) = some c
  | e, 0, _, _, _, _, _, _, _, _, _, _, l, _ => by omega
  | .at i p q e, f+1, k, L, j, c, gk, jl, h, a, mem, he, _, lK => by
    refine mwd_value tg hc ok gk jl h he ?_
    rw [mwd]
    refine isSome_orElse' ?_
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    rw [List.findSome?_isSome_iff]
    refine ⟨_,mem _ (List.mem_singleton_self _) k' hk,?_⟩
    have i1 : k'.1 = i := by
      obtain ⟨u,_,hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp hk
      rfl
    have e1 : Cand.step (k'.1,k'.2.1,k'.2.2,p.rows,q.rows) = stp i p.rows q.rows := by
      rw [← i1]; rfl
    dsimp only
    rw [e1]
    obtain ⟨c'',hw⟩ := Option.isSome_iff_exists.mp (wd_complete (stp_pos i p.rows q.rows) hg e j
      ((MW.den (.at i p q e) j).length+1) a.2.2 (by rw [hc']; rfl) (Nat.lt_succ_self _) lK)
    obtain ⟨e',_,de,ie⟩ := wd_tree tg _ _ _ hw
    obtain rfl := wrd_unique (key_jumps hk).2 h hc' ie de.symm
    have hw' : wd n g (stp i p.rows q.rows) ((MW.den (.at i p q e) j).length+1) j
      (MW.den (.at i p q e) j) = some c' := hw
    rw [hw',Option.bind_some,show Cand.key (k'.1,k'.2.1,k'.2.2,p.rows,q.rows) = k' from rfl,he]
    rfl
  | .cap i p q x, f+1, k, L, j, c, gk, jl, h, a, mem, he, l, lK => by
    refine mwd_value tg hc ok gk jl h he ?_
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    obtain ⟨g',j'⟩ := key_jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    have e1 : MW.den (.cap i p q x) j = x.den j ++ [nodeRow j (j+(x.den j).length)] := rfl
    rw [e1] at l lK ⊢
    rw [List.length_append,List.length_singleton] at l lK
    rw [mwd]
    refine isSome_orElse (isSome_orElse' ?_)
    rw [List.dropLast_concat,if_pos rfl,List.findSome?_isSome_iff]
    refine ⟨_,mem y hy k' ky,?_⟩
    rw [show Cand.key (k'.1,k'.2.1,k'.2.2,y.2.1.rows,y.2.2.rows) = k' from rfl,
      mwd_complete tg hg hc ok x f k' _ j g' j' h a.2.2 mem hc' (by omega) (by omega),
      Option.bind_some,if_neg ne,he]
    rfl
  | .cat x y, f+1, k, L, j, c, gk, jl, h, a, mem, he, l, lK => by
    refine mwd_value tg hc ok gk jl h he ?_
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,he⟩ := Option.map_eq_some_iff.mp he
    have e1 : MW.den (.cat x y) j = x.den j ++ y.den (j+(x.den j).length) := rfl
    have px := x.den_pos j
    have py := y.den_pos (j+(x.den j).length)
    rw [e1] at l lK ⊢
    rw [List.length_append] at l lK
    rw [mwd]
    refine isSome_orElse (isSome_orElse
      (range_hit (m:=(x.den j).length) (by rw [List.length_append]; omega) ?_))
    rw [List.take_left,List.drop_left,mwd_complete tg hg hc ok x f k L j gk jl h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) h1 (by omega) (by omega),
      mwd_complete tg hg hc ok y f k L _ gk jl
      (h.next jl fun r a b => (x.spec ok gk jl a b h1).2) a.2
      (fun z hz => mem z (List.mem_append_right _ hz)) h2 (by omega) (by omega)]
    rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
