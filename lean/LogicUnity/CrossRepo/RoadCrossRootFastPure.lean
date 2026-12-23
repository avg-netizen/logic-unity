import LogicUnity.CrossRepo.RoadCrossRootFastStep

/-!
# CROSS-ROOT: the reader with fewer candidates

`candV` finds at most one step at each slot, `bounds` only the parts and the letters that stand there. `bodyV` is one level of the reader
with these lists. **`bodyV_eq`**: over the exact answers it gives the exact answer.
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
open BOGainMultiplication (stub)
variable {U X P Q S R : Pat} {D E : Desc} {i j k m n a K : ℕ} {G : Pat → Option Desc} {c : Cnf} {e : Wd}

/-! ## The candidates -/

def candV (G : Pat → Option Desc) (j : ℕ) (R : Pat) : Option Cand :=
  (List.range (stepL j R/6+1)).findSome? fun i => if R.take (lifted epsStep i j).length = lifted epsStep i j then
    (List.range (stepL j R)).findSome? fun a => (stepAt j R i a).bind fun x =>
      (G x.1).bind fun E => (G x.2).bind fun F => (asExpr E).bind fun u => (asExpr F).map fun v => (i,u,v,x.1,x.2)
    else none

def candsV (G : Pat → Option Desc) (j : ℕ) (S : Pat) : List Cand :=
  (List.range S.length).flatMap fun t => (candV G (j+t) (S.drop t)).toList

def stepsV (G : Pat → Option Desc) (j : ℕ) (S : Pat) : List Cand := once [] (candsV G j S)

/-- The values of the parts are those of `G`. -/
def CandOf (G : Pat → Option Desc) (x : Cand) : Prop :=
  (G x.2.2.2.1).bind asExpr = some x.2.1 ∧ (G x.2.2.2.2).bind asExpr = some x.2.2.1

theorem candV_ok {x : Cand} (h : candV G j R = some x) : CandOf G x ∧ x.step j = R.take (stepL j R) := by
  obtain ⟨i,_,h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  obtain ⟨a,_,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨F,hF,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [stepAt_def] at hy
  dsimp only at hy
  split at hy
  swap
  · cases hy
  next q =>
  obtain rfl := Option.some.inj hy
  exact ⟨⟨by dsimp only; rw [hE]; exact hu,by dsimp only; rw [hF]; exact hv⟩,q.2.symm⟩

theorem candsV_ok {x : Cand} (h : x ∈ candsV G j S) : CandOf G x := by
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp h
  exact (candV_ok (Option.mem_toList.mp h)).1

theorem once_sub : ∀ (l : List (ℕ × Pat × Pat)) (c : List Cand), ∀ x ∈ once l c, x ∈ c
  | _, [], x, h => h
  | l, y::c, x, h => by
    rw [once] at h
    split at h
    · exact List.mem_cons_of_mem _ (once_sub _ c x h)
    · rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (once_sub _ c x h)

theorem once_len : ∀ (l : List (ℕ × Pat × Pat)) (c : List Cand), (once l c).length ≤ c.length
  | _, [] => le_rfl
  | l, y::c => by
    rw [once]
    split
    · exact (once_len _ c).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (once_len _ c)

theorem once_mem : ∀ (l : List (ℕ × Pat × Pat)) (c : List Cand), ∀ x ∈ c, (x.1,x.2.2.2) ∈ l ∨
    ∃ y ∈ once l c, (y.1,y.2.2.2) = (x.1,x.2.2.2)
  | l, y::c, x, h => by
    rw [once]
    rcases List.mem_cons.mp h with rfl|h
    · split
      · exact .inl ‹_›
      · exact .inr ⟨_,List.mem_cons_self,rfl⟩
    · split
      · exact once_mem l c x h
      · rcases once_mem ((y.1,y.2.2.2)::l) c x h with h|⟨z,m,e⟩
        · rcases List.mem_cons.mp h with h|h
          · exact .inr ⟨y,List.mem_cons_self,h.symm⟩
          · exact .inl h
        · exact .inr ⟨z,List.mem_cons_of_mem _ m,e⟩

theorem CandOf.eq {x y : Cand} (h : CandOf G x) (h' : CandOf G y) (e : (y.1,y.2.2.2) = (x.1,x.2.2.2)) : y = x := by
  obtain ⟨i,u,v,P,Q⟩ := x
  obtain ⟨i',u',v',P',Q'⟩ := y
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  obtain ⟨a,b⟩ := h
  obtain ⟨a',b'⟩ := h'
  dsimp only at a b a' b'
  rw [a] at a'; rw [b] at b'
  rw [Option.some.inj a',Option.some.inj b']

theorem stepsV_mem {x : Cand} (h : x ∈ candsV G j S) : x ∈ stepsV G j S := by
  rcases once_mem [] _ x h with h'|⟨y,m,e⟩
  · cases h'
  · rw [← (candsV_ok h).eq (candsV_ok (once_sub _ _ _ m)) e]; exact m

theorem stepsV_len : (stepsV G j S).length ≤ S.length := by
  refine (once_len _ _).trans ?_
  have : ∀ l : List ℕ, (l.flatMap fun t => (candV G (j+t) (S.drop t)).toList).length ≤ l.length := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons t l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have : (candV G (j+t) (S.drop t)).toList.length ≤ 1 := by cases candV G (j+t) (S.drop t) <;> simp
      omega
  exact (this _).trans (by rw [List.length_range])

/-- A candidate is a step of trees. -/
theorem CandOf.sp (tg : TreesT n G) {x : Cand} (h : CandOf G x) : ∃ p q : Tr, p.At n ∧ q.At n ∧ p.rows = x.2.2.2.1 ∧
    q.rows = x.2.2.2.2 ∧ (Sp.ins x.1 p q).step = x.step ∧ (Sp.ins x.1 p q).key = some (some x.key) ∧
      ∀ Y, (Sp.ins x.1 p q).has Y = SCand.has Y (some x) := by
  obtain ⟨i,u,v,P,Q⟩ := x
  obtain ⟨hu,hv⟩ := h
  dsimp only at hu hv
  obtain ⟨Dp,hp,hu⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨Dq,hq,hv⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨sp,ap,ep,dp⟩ := tg _ _ hp
  obtain ⟨sq,aq,eq,dq⟩ := tg _ _ hq
  refine ⟨sp,sq,ap,aq,ep,eq,by rw [Sp.step,ep,eq]; rfl,?_,fun Y => by rw [Sp.has,ep,eq]; rfl⟩
  rw [Sp.key,dp,dq,Option.bind_some,hu,Option.bind_some,Option.bind_some,hv]
  rfl

theorem stepsV_ok (tg : TreesT n G) : ∀ x ∈ (none :: (stepsV G j S).map some : List SCand), StepOK n x := by
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact step_none
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,q,ap,aq,_,_,a,b,c⟩ := (candsV_ok (once_sub _ _ _ hy)).sp tg
    exact ⟨_,by rw [Sp.At]; exact ⟨ap,aq⟩,a,b,c⟩

theorem lifted_eq (j : ℕ) : ∀ i, (lifted epsStep i j).length = 2+6*i
  | 0 => rfl
  | i+1 => by
    have := lifted_eq j i
    unfold lifted at this ⊢
    rw [Function.iterate_succ_apply',largeRows_len,this]; omega

/-- The step read at its own rows. -/
theorem stepAt_eq (hj : 4 < j) (h : stepL j (stp i P Q j ++ R) = (stp i P Q j).length) :
    stepAt j (stp i P Q j ++ R) i P.length = some (P,Q) ∧ (stp i P Q j).length = 6*i+6+P.length+Q.length ∧
      (stp i P Q j ++ R).take (lifted epsStep i j).length = lifted epsStep i j := by
  obtain ⟨M,lM,row⟩ := inscribe_rows P Q (lifted epsStep i) j
  have lt := lifted_eq j i
  change stp i P Q j = _ at row
  rw [stepAt_def]
  dsimp only
  rw [h]
  generalize lifted epsStep i j = T at *
  rw [show j+T.length-2+2 = j+T.length by omega,show j+T.length-4+(4+P.length) = j+T.length+P.length by omega] at row
  have len := congrArg List.length row
  simp only [List.length_append,relabel_len,lM] at len
  refine ⟨?_,by omega,?_⟩
  swap
  · rw [row,List.append_assoc]; exact List.take_left
  have d1 : (stp i P Q j ++ R).drop (T.length+4) = relabel (j+T.length-1) (j+T.length) P ++
      (relabel (j+T.length-3) (j+T.length+P.length) Q ++ R) := by
    rw [row]
    simp only [List.append_assoc]
    rw [← List.drop_drop,List.drop_left,← lM,List.drop_left]
  have d2 : (stp i P Q j ++ R).drop (T.length+4+P.length) = relabel (j+T.length-3) (j+T.length+P.length) Q ++ R := by
    rw [← List.drop_drop,d1]
    exact List.drop_left' (relabel_len _ _ _)
  have t2 : (relabel (j+T.length-3) (j+T.length+P.length) Q ++ R).take ((stp i P Q j).length-(T.length+4+P.length)) =
      relabel (j+T.length-3) (j+T.length+P.length) Q := List.take_left' (by rw [relabel_len]; omega)
  rw [d1,d2,t2,List.take_left' (relabel_len _ _ _),unl_relabel,unl_relabel,List.take_left,if_pos ⟨by omega,rfl⟩]

/-- **All steps of a word are found.** -/
theorem Wd.in_steps (tg : TreesT n G) (hg : ∀ K, FullT n K G) (hj : 4 < j) {k : SKey} (h : e.inc D k = some c) (a : e.At n) :
    e.In (none :: (stepsV G j (e.den j)).map some) := by
  intro s hs k hk
  have as := e.at_atoms a hs
  cases s with
  | eps =>
    rw [Sp.key] at hk
    obtain rfl := Option.some.inj hk
    exact ⟨none,List.mem_cons_self,by rw [Sp.step]; rfl,rfl,fun _ => rfl⟩
  | ins i p q =>
    obtain ⟨A,R,q1,q2⟩ := e.step_at h hs hj
    have hk' := hk
    rw [Sp.key] at hk
    rw [Sp.At] at as
    obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
    have dr : (e.den j).drop A.length = stp i p.rows q.rows (j+A.length) ++ R := by
      rw [← q1,List.append_assoc,List.drop_left]; rw [Sp.step]
    have stq : (Sp.ins i p q).step (j+A.length) = stp i p.rows q.rows (j+A.length) := by rw [Sp.step]
    rw [stq] at q1 q2
    rw [dr] at q2
    obtain ⟨x1,x2,x3⟩ := stepAt_eq (by omega) q2
    have gu := read_tr (hg (p.rows.length+1)) as.1 (Nat.lt_succ_self _) hu
    have gv := read_tr (hg (q.rows.length+1)) as.2 (Nat.lt_succ_self _) hv
    have some1 : (candV G (j+A.length) ((e.den j).drop A.length)).isSome = true := by
      rw [dr,candV,List.findSome?_isSome_iff]
      refine ⟨i,List.mem_range.mpr (by rw [q2]; omega),?_⟩
      rw [if_pos x3,List.findSome?_isSome_iff]
      refine ⟨p.rows.length,List.mem_range.mpr (by rw [q2]; omega),?_⟩
      obtain ⟨E,hE,hu⟩ := Option.bind_eq_some_iff.mp gu
      obtain ⟨F,hF,hv⟩ := Option.bind_eq_some_iff.mp gv
      rw [x1,Option.bind_some,hE,Option.bind_some,hF,Option.bind_some,hu,Option.bind_some,hv]; rfl
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp some1
    have ok := candV_ok hx
    have mem : x ∈ candsV G j (e.den j) := List.mem_flatMap.mpr ⟨A.length,List.mem_range.mpr (by
      have := congrArg List.length q1
      simp only [List.length_append] at this
      omega),Option.mem_toList.mpr hx⟩
    obtain ⟨p',q',_,_,ep,eq,es,ek,eh⟩ := ok.1.sp tg
    have same := (step_unique (j:=j+A.length) (by omega) ek hk').mp (by
      rw [es,ok.2,stq,dr,q2,List.take_left])
    rcases same with ⟨a,_⟩|⟨i1,p1,q3,p2,q4,a,b,c1,c2⟩
    · cases a
    cases a
    cases b
    have : x = (x.1,u,v,p.rows,q.rows) := by
      refine (ok.1.eq (y:=(x.1,u,v,p.rows,q.rows)) ⟨gu,gv⟩ ?_).symm
      dsimp only
      rw [← c1,← c2,ep,eq]
    refine ⟨some x,List.mem_cons_of_mem _ (List.mem_map_of_mem (stepsV_mem mem)),?_,?_,?_⟩
    · rw [this,Sp.step]; rfl
    · rw [this]; rfl
    · intro Y; rw [this,Sp.has]; rfl

/-! ## The parts and letters -/

theorem lettAt_eq {T : ℕ → Pat} (h : stepL j (T j ++ (relabel (j-3) (j-4+(T j).length) X ++ R)) = (T j).length)
    (p : 0 < (T j).length) : lettAt j (T j ++ (relabel (j-3) (j-4+(T j).length) X ++ R)) X.length = some X := by
  unfold lettAt
  dsimp only
  rw [h,List.drop_left,List.take_left' (relabel_len _ _ _),unl_relabel,if_pos ⟨p,rfl⟩]

theorem Wd.has_bounds {cs : List Cand} {k : SKey} (mem : e.In (none :: cs.map some)) (hj : 4 < j) (he : e.inc D k = some c)
    (hX : Headed X ∧ X ≠ []) (h : e.has X = true) : X ∈ bounds cs j (e.den j) := by
  obtain ⟨s,m,h⟩ := e.has_rows h
  obtain ⟨k',hk⟩ := e.atoms_key he s m
  obtain ⟨x,hx,ex,_,wx⟩ := mem s m k' hk
  rcases h with h|h
  · refine List.mem_append_left _ ?_
    rw [← wx] at h
    cases x with
    | none => cases h
    | some x =>
      refine List.mem_flatMap.mpr ⟨x,?_,?_⟩
      · rcases List.mem_cons.mp hx with q|q
        · cases q
        · obtain ⟨y,hy,e⟩ := List.mem_map.mp q
          rw [← Option.some.inj e]; exact hy
      rcases Bool.or_eq_true_iff.mp h with h|h
      · rw [← of_decide_eq_true h]; exact List.mem_cons_self
      · rw [← of_decide_eq_true h]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · obtain ⟨A,R,q⟩ := h j
    have ps := s.pos (j+A.length)
    have len := congrArg List.length q
    simp only [List.length_append,Product.placed,relabel_len] at len
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨A.length,List.mem_range.mpr (by omega),
      List.mem_filterMap.mpr ⟨X.length,List.mem_range.mpr (by omega),?_⟩⟩)
    rw [← q,List.append_assoc,List.drop_left,Product.placed,List.append_assoc]
    exact lettAt_eq (stepL_app s.stepM (by omega) (stop_letter (by omega) (by omega) le_rfl hX.1 _ hX.2)) ps

/-! ## One level of the reader -/

def rowV (n : ℕ) (G : Pat → Option Desc) (o : Op) (D : Desc) (j : ℕ) (S : Pat) : Option Desc :=
  let cs : List SCand := none :: (stepsV G j S).map some
  (cs.findSome? fun x => (wordT n G cs D (S.length+1) (decide (o = .opn)) none x.key j S).bind
    (finS o x.key D)).orElse fun _ =>
  (bounds (stepsV G j S) j S).eraseDups.findSome? fun X => (G X).bind fun E => (asExpr E).bind fun w =>
    if (cmpG D (pureD w) != .gt) = true then cs.findSome? fun x =>
      (if o = .opn then
        shutT n (wordT n G cs (pureD w) (S.length+1)) cs (pureD w) true (some X) x.key j S
      else wordT n G cs (pureD w) (S.length+1) false (some X) x.key j S).bind
        (finS o x.key (pureD w))
    else none

def bodyV (n : ℕ) (G : Pat → Option Desc) (U : Pat) : Option Desc :=
  (leafG n U).orElse fun _ => (srcG U).orElse fun _ =>
  (if U = innRows (U.take (U.length-3)) then
    (G (U.take (U.length-3))).map fun D => D.add [(none,omegaNote)] else none).orElse fun _ =>
  (List.range U.length).findSome? fun m => (G (U.take m)).bind fun D => [Op.opn,Op.cls,Op.inn].findSome? fun o =>
    (cutOp o m U).bind fun S => rowV n G o D (slot (U.take m)) S

theorem bodyV_tree {n : ℕ} {G : Pat → Option Desc} (ih : TreesT n G) : TreesT n (bodyV n G) := by
    intro U D h
    rw [bodyV] at h
    rcases orElse_split h with h|h
    · exact ⟨.leaf U n,by rw [Tr.At],by rw [Tr.rows],by rw [Tr.desc]; exact h⟩
    rcases orElse_split h with h|h
    · obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      next e =>
        refine ⟨.src r.1,by rw [Tr.At]; trivial,by rw [Tr.rows]; exact e.1,?_⟩
        rw [Tr.desc,if_pos e.2]; exact h
      next => cases h
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next e =>
      obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s,as,hs,hd⟩ := ih _ _ hE
      exact ⟨.stub s,by rw [Tr.At]; exact as,by rw [Tr.rows,hs]; exact e.symm,by rw [Tr.desc,hd]; rfl⟩
    obtain ⟨m,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨S,hS,h⟩ := Option.bind_eq_some_iff.mp h
    have eU := cutOp_some hS
    obtain ⟨B,aB,eB,dB⟩ := ih _ _ hE
    unfold rowV at h
    dsimp only at h
    rcases orElse_split h with h|h
    swap
    · obtain ⟨X,_,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨Dx,hX,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨le,h⟩ := want_split h
      obtain ⟨t,at',et,dt⟩ := ih _ _ hX
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,as,es,ks,_⟩ := stepsV_ok ih x hx
      obtain ⟨e,ae,de,ie,ho,we⟩ : ∃ e : Wd, e.At n ∧ e.den (slot (U.take m)) = S ∧
          e.inc (pureD w) x.key = some c ∧ (o ≠ .opn ∨ e.shut = true ∧ e.fin x.key = true) ∧
          e.has X = true := by
        split at hc
        · obtain ⟨e,ae,de,ie,fe,we,sh⟩ := shutT_tree (stepsV_ok ih) (fun q k j S c h => by
            obtain ⟨e,a,d,i,_,w⟩ := wordT_tree ih (stepsV_ok ih) _ _ _ _ _ _ h
            exact ⟨e,a,d,i,w⟩) hc
          exact ⟨e,ae,de,ie,.inr ⟨sh,fe rfl⟩,we⟩
        next ho =>
          obtain ⟨e,ae,de,ie,_,we⟩ := wordT_tree ih (stepsV_ok ih) _ _ _ _ _ _ hc
          exact ⟨e,ae,de,ie,.inl ho,we⟩
      refine ⟨.big o B t s e,by rw [Tr.At]; exact ⟨aB,at',as,ae⟩,by rw [Tr.rows,eB,de]; exact eU,?_⟩
      rw [Tr.desc,dB,dt,Option.bind_some,Option.bind_some,hw,Option.bind_some,ks,Option.bind_some,
        ie,Option.bind_some,if_pos ⟨ho,by rw [et]; exact we,le⟩]
      exact h
    obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,as,es,ks,_⟩ := stepsV_ok ih x hx
    obtain ⟨e,ae,de,ie,fe,_⟩ := wordT_tree ih (stepsV_ok ih) _ _ _ _ _ _ hc
    refine ⟨.row o B s e,by rw [Tr.At]; exact ⟨aB,as,ae⟩,by rw [Tr.rows,eB,de]; exact eU,?_⟩
    rw [Tr.desc,dB,Option.bind_some,ks,Option.bind_some,ie,Option.bind_some,if_neg ?_]
    · exact h
    · rintro ⟨ho,q⟩
      rw [fe (decide_eq_true ho)] at q
      cases q

theorem bodyV_complete {n : ℕ} {G : Pat → Option Desc} (tr : TreesT n G) (hG : ∀ K, FullT n K G) (s : Tr) (D : Desc)
    (ha : s.At n) (hd : s.desc = some D) : bodyV n G s.rows = some D := by
    suffices h : (bodyV n G s.rows).isSome = true by
      obtain ⟨D',h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨s',_,e,h'⟩ := bodyV_tree tr _ _ h
      have r := s'.reads h'
      rw [e] at r
      rw [h,r.unique (s.reads hd)]
    obtain ⟨k,hk⟩ : ∃ k, s.rows.length < k+1 := ⟨_,Nat.lt_succ_self _⟩
    have l := hk
    have ih := hG k
    rw [bodyV]
    cases s with
    | leaf U m =>
      rw [Tr.At] at ha
      rw [Tr.desc] at hd
      rw [Tr.rows]
      exact isSome_orElse' (by rw [leafG_mono ha hd]; rfl)
    | src p =>
      rw [Tr.desc] at hd
      rw [Tr.rows]
      split at hd
      next q => exact isSome_orElse (isSome_orElse' (srcG_complete q))
      next => cases hd
    | stub U =>
      rw [Tr.At] at ha
      rw [Tr.desc] at hd
      obtain ⟨E,hE,_⟩ := Option.map_eq_some_iff.mp hd
      rw [Tr.rows] at l ⊢
      have e : innRows U.rows = U.rows ++ (innRows U.rows).drop U.rows.length := by
        simp [innRows,closeAt]
      have len : (innRows U.rows).length = U.rows.length + 3 := by simp [innRows,closeAt]
      have t : (innRows U.rows).take ((innRows U.rows).length-3) = U.rows := by
        rw [len,Nat.add_sub_cancel]
        conv_lhs => rw [e]
        exact List.take_left
      refine isSome_orElse (isSome_orElse (isSome_orElse' ?_))
      rw [t,if_pos rfl,ih U E ha hE (by omega)]; rfl
    | row o U s e =>
      rw [Tr.At] at ha
      obtain ⟨aU,_,ae⟩ := ha
      rw [Tr.desc] at hd
      obtain ⟨E,hE,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨q,hq,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨c,hc,hd⟩ := Option.bind_eq_some_iff.mp hd
      split at hd
      · cases hd
      next no =>
      have ne : c.isEmpty ≠ true := by
        intro q; unfold finS at hd; rw [if_pos q] at hd; cases hd
      have rU := U.reads hE
      obtain ⟨gk,jl⟩ := s.jumps hq
      rw [Tr.rows] at l ⊢
      have lo := opRows_long o U.rows (e.den (slot U.rows))
      have pS := e.pos (slot U.rows)
      have tk : (opRows o U.rows (e.den (slot U.rows))).take U.rows.length = U.rows := by
        cases o <;> simp [opRows,closeAt]
      have all := e.in_steps (j:=slot U.rows) tr hG (slot_gt rU.len) hc ae
      obtain ⟨y,hy,ky⟩ := e.occ gk hc ne
      obtain ⟨x,hx,_,kx,_⟩ := all y hy q ky
      refine isSome_orElse (isSome_orElse (isSome_orElse (range_hit (m:=U.rows.length)
        (by omega) ?_)))
      rw [tk,ih U E aU hE (by omega),Option.bind_some,List.findSome?_isSome_iff]
      refine ⟨o,by cases o <;> simp,?_⟩
      rw [cutOp_rows,Option.bind_some,rowV]
      refine isSome_orElse' ?_
      rw [List.findSome?_isSome_iff]
      refine ⟨x,hx,?_⟩
      have fi : decide (o = .opn) = true → e.fin q = true := by
        intro ho
        cases f : e.fin q with
        | true => rfl
        | false => exact absurd ⟨of_decide_eq_true ho,f⟩ no
      rw [kx,wordT_complete tr ih (stepsV_ok tr) rU.ok e _ _ none q _ _ gk jl
        ⟨_,_,rU.block,rU.len,slot_gt rU.len,le_rfl,E.rank_eps,le_rfl⟩ ae all fi rfl hc
        (Nat.lt_succ_self _) (by omega),Option.bind_some,hd]
      rfl
    | big o U X s e =>
      rw [Tr.At] at ha
      obtain ⟨aU,aX,_,ae⟩ := ha
      rw [Tr.desc] at hd
      obtain ⟨E,hE,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨w,hw,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨q,hq,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨c,hc,hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨t,hd⟩ := (show ((o ≠ .opn ∨ e.shut = true ∧ e.fin q = true) ∧
        e.has X.rows = true ∧ (cmpG E (pureD w) != .gt) = true) ∧ _
        from by
          split at hd
          next t => exact ⟨t,hd⟩
          next => cases hd)
      obtain ⟨ho,hs,le⟩ := t
      have ne : c.isEmpty ≠ true := by
        intro q; unfold finS at hd; rw [if_pos q] at hd; cases hd
      have rU := U.reads hE
      obtain ⟨Dx,hX,hw'⟩ := Option.bind_eq_some_iff.mp hw
      have rX := X.reads hX
      obtain ⟨gw,ew⟩ := rX.ok.expr hw'
      obtain ⟨gk,jl⟩ := s.jumps hq
      rw [Tr.rows] at l ⊢
      have lo := opRows_long o U.rows (e.den (slot U.rows))
      have pS := e.pos (slot U.rows)
      have tk : (opRows o U.rows (e.den (slot U.rows))).take U.rows.length = U.rows := by
        cases o <;> simp [opRows,closeAt]
      have all := e.in_steps (j:=slot U.rows) tr hG (slot_gt rU.len) hc ae
      obtain ⟨y,hy,ky⟩ := e.occ gk hc ne
      obtain ⟨x,hx,_,kx,_⟩ := all y hy q ky
      have mb := e.has_bounds (j:=slot U.rows) all (slot_gt rU.len) hc (desc_headed hX) hs
      have lb := (Wd.has_bound (j:=slot U.rows) all hc hs).2
      obtain ⟨f,mf,rf⟩ := e.moves hc
      obtain ⟨b1,e1⟩ := mf.run rU.block rU.len E.rank_eps
      refine isSome_orElse (isSome_orElse (isSome_orElse (range_hit (m:=U.rows.length)
        (by omega) ?_)))
      rw [tk,ih U E aU hE (by omega),Option.bind_some,List.findSome?_isSome_iff]
      refine ⟨o,by cases o <;> simp,?_⟩
      rw [cutOp_rows,Option.bind_some,rowV]
      refine isSome_orElse ?_
      rw [List.findSome?_isSome_iff]
      refine ⟨X.rows,List.mem_eraseDups.mpr mb,?_⟩
      rw [ih X Dx aX hX (by omega),Option.bind_some,hw',Option.bind_some,if_pos le,List.findSome?_isSome_iff]
      refine ⟨x,hx,?_⟩
      have at' : AtT (pureD w).rank (slot U.rows) :=
        ⟨_,_,b1,by rw [List.length_append]; omega,slot_gt rU.len,by rw [slot_add]; omega,e1,by
          rw [pureD_rank,← ew]; exact rf rX.block hs _ E.rank_eps⟩
      have key : (if o = .opn then shutT n (wordT n G
          (none :: (stepsV G (slot U.rows) (e.den (slot U.rows))).map some) (pureD w)
            ((e.den (slot U.rows)).length+1))
          (none :: (stepsV G (slot U.rows) (e.den (slot U.rows))).map some) (pureD w) true
            (some X.rows) x.key (slot U.rows) (e.den (slot U.rows))
          else wordT n (G)
            (none :: (stepsV G (slot U.rows) (e.den (slot U.rows))).map some) (pureD w)
            ((e.den (slot U.rows)).length+1) false (some X.rows) x.key (slot U.rows)
            (e.den (slot U.rows))) = some c := by
        rw [kx]
        split
        next op =>
          obtain ⟨sh,fi⟩ := ho.resolve_left fun q => q op
          obtain ⟨c',h'⟩ := Option.isSome_iff_exists.mp (shutT_complete (b:=true) (K:=k) (f:=(e.den (slot U.rows)).length+1) tr (stepsV_ok tr) (pureD_ok gw)
            (fun e' => wordT_complete tr ih (stepsV_ok tr) (pureD_ok gw) e' _) e sh (q:=some X.rows)
            at' ae all (fun _ => fi) hs hc (by omega) (by omega))
          obtain ⟨e',_,de,ie,_⟩ := shutT_tree (stepsV_ok tr) (fun q k j S c h => by
            obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tr (stepsV_ok tr) _ _ _ _ _ _ h
            exact ⟨e,a,d,i,w⟩) h'
          rw [h',Wd.inc_unique (pureD_ok gw) gk jl at' hc ie de]
        next =>
          exact wordT_complete tr ih (stepsV_ok tr) (pureD_ok gw) e _ _ (some X.rows) q _ _ gk jl
            at' ae all (fun q => by cases q) hs hc (Nat.lt_succ_self _) (by omega)
      rw [key,Option.bind_some,kx,hd]
      rfl

/-- **One level over the exact answers is exact.** -/
theorem bodyV_eq (n : ℕ) (U : Pat) : bodyV n (treeD n) U = treeD n U := by
  cases h : treeD n U with
  | some D =>
    obtain ⟨s,a,rfl,q⟩ := treeD_trees n _ _ h
    exact bodyV_complete (treeD_trees n) (treeD_full n) s D a q
  | none =>
    cases h' : bodyV n (treeD n) U with
    | none => rfl
    | some D =>
      obtain ⟨s,a,rfl,q⟩ := bodyV_tree (treeD_trees n) _ _ h'
      rw [(treeD_iff n _ D).mpr ⟨s,a,rfl,q⟩] at h
      cases h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
