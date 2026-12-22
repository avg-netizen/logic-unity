import LogicUnity.CrossRepo.RoadCrossRootWalkCut

/-!
# CROSS-ROOT: names that end at any tape of a cone, and the navigator to a tape

Codex's `endpoint` (A-R2412) scans pairs of path codes: a plain walk from a chain root to
the given tape, and a name of the same value. A cone tape that is the image of a transient
call is the child of no successor call, so it has no name of the form used so far. Here a
name may end at any tape and denote its rank.

* `CResult`, `denotesE`: a walk with cuts and the rank of its end. `toE`, `denotesE_of`:
  a name with cuts ending at a successor call becomes such a name by one more call.
  `denotesE_walk`: its ordinal is at most the rank of the root; `denotesE_code` below it.
* `cdrops`, `cscanE`, `ltE`, `cmpE`; **`comparisonE`**, `cmpE_spec`: the comparison.
* `navT`: the navigator to a tape. `navT_sound`, **`navT_complete`** (from a root to every
  tape of its cone), `navT_mono`.
* `rootFor`, `cone_any`: a tape in the cone of some chain root is in the cone of the first
  chain root that has more rows than the tape. `endpointE`: one run of the navigator from
  that root. `endpointE_sound`, **`endpointE_halts`**, `endpointE_iff`: it returns exactly
  on the tapes in the cone of a chain root, as `endpoint` does, with no scan over path
  codes and no scan over roots.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack BOPath.Successor
open BOPath.Notation (pathOf number path_number number_path)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P Q N U B R X : Pat} {a b : O}
variable {s s' : Step} {ss tt : List Step} {k : ℕ}

/-! ## Names that end at any tape -/

/-- The walk with cuts exists and its end has rank `a`. -/
def CResult (P : Pat) (ss : List Step) (a : O) : Prop :=
  ∃ Q, cwalk P ss = some Q ∧ HasRankRaw Q a

/-- Denotation of a name that may end at any tape. -/
def denotesE (T : ℕ → Pat) (i : CutAddr) (a : O) : Prop := CResult (family T i.1) i.2 a

theorem CResult.nil (w : CResult P [] a) : HasRankRaw P a := by
  obtain ⟨_,e,r⟩ := w
  exact (Option.some.inj e).symm ▸ r

theorem CResult.tail (w : CResult P (s::ss) a) : ∃ Q, cstep P s = some Q ∧ CResult Q ss a := by
  obtain ⟨R,e,r⟩ := w
  obtain ⟨Q,q,f⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨Q,q,R,f,r⟩

theorem CResult.expand (h : Root P) (w : CResult P ss a) : ∃ xs, BOPath.Result P xs a := by
  obtain ⟨Q,e,r⟩ := w
  obtain ⟨xs,v⟩ := cwalk_walk h e
  exact ⟨xs,Q,v,r⟩

theorem CResult.unique (w : CResult P ss a) (v : CResult P ss b) : a = b := by
  obtain ⟨Q,e,r⟩ := w
  obtain ⟨Q',e',r'⟩ := v
  obtain rfl : Q = Q' := Option.some.inj (e.symm.trans e')
  exact hasRankRaw_unique r r'

theorem cwalk_append (P : Pat) (ss tt : List Step) :
    cwalk P (ss ++ tt) = (cwalk P ss).bind fun Q => cwalk Q tt := by
  induction ss generalizing P with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.cons_append,cwalk]
    cases cstep P s with
    | none => rfl
    | some Q => simpa using ih Q

/-- A name ending at a successor call, as a name ending at the child. -/
def toE (i : CutAddr) : CutAddr := (i.1,i.2 ++ [.call 0])

theorem denotesE_of {i : CutAddr} (d : denotesC T i a) : denotesE T (toE i) a := by
  obtain ⟨Q,w,c,r⟩ := d
  refine ⟨Q.dropLast,?_,r⟩
  rw [toE,cwalk_append,w]
  simp [cwalk,cstep,rawStep,c]

theorem denotesE_unique {i : CutAddr} (d : denotesE T i a) (e : denotesE T i b) : a = b :=
  CResult.unique d e

/-- The ordinal of such a name is at most the rank of its root, hence below the height. -/
theorem denotesE_lt (g : Jumps T F) {i : CutAddr} (d : denotesE T i a) : a < height F := by
  obtain ⟨xs,w⟩ := CResult.expand (rootAt g i.1).1 d
  have le := w.le (rootAt g i.1).2
  have lt : ceilingAt (stage F i.1) < height F := by
    rw [PointerCover.Stack.height]
    exact (ceiling_strict g (Nat.lt_succ_self i.1)).trans_le (Ordinal.le_iSup _ (i.1+1))
  exact le.trans_lt lt

/-! ## Comparison -/

/-- Does the step lower the rank strictly. -/
def strictS (P : Pat) : Step → Bool
  | .cut _ => true
  | .call _ => !decide (Raw.case P = .M)

/-- Does the walk with cuts end at a tape of smaller rank than its start. -/
def cdrops : Pat → List Step → Bool
  | _,[] => false
  | P,s::ss =>
    match cstep P s with
    | none => false
    | some R => strictS P s || cdrops R ss

theorem cdrops_iff : ∀ (ss : List Step) {P : Pat} {a b : O}, Root P → HasRankRaw P b →
    CResult P ss a → (cdrops P ss = true ↔ a < b)
  | [],P,a,b,_,r,w => by simp [cdrops,hasRankRaw_unique w.nil r]
  | s::ss,P,a,b,h,r,w => by
    obtain ⟨R,e,u⟩ := w.tail
    have hR := cstep_root h e
    obtain ⟨c,rc⟩ := hR.ranked
    obtain ⟨xs,ux⟩ := u.expand hR
    have ac : a ≤ c := ux.le rc
    have ih := cdrops_iff ss hR rc u
    rw [cdrops]
    simp only [e]
    cases s with
    | call i =>
      rcases Root.decrease h e r rc with ⟨m,_,eq⟩|⟨sc,_,eq⟩|⟨lm,le⟩
      · subst eq
        simpa [strictS,m] using ih
      · have lt : a < b := by
          rw [eq]
          exact ac.trans_lt (lt_add_one c)
        simp [strictS,sc,lt]
      · have lt : a < b :=
          ac.trans_lt ((lt_add_of_pos_right c omega0_pos).trans_le le)
        simp [strictS,lm,lt]
    | cut k =>
      obtain ⟨_,lt,rfl⟩ := cut_iff.mp e
      have gap := prefix_gap h.valid h.stable h.free r rc (List.take_prefix k P)
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
      have lt' : a < b := ac.trans_lt ((lt_add_one c).trans_le gap)
      simp [strictS,lt']

/-- The two-cursor scan on names that end at any tape. -/
def cscanE : ℕ → Pat → Pat → List Step → List Step → Bool
  | 0,P,Q,_,_ => decide (P.length < Q.length)
  | k+1,P,Q,xs,ys =>
    if P.length < Q.length then
      match ys with
      | [] => true
      | j::js => cscanE k P ((cstep Q j).getD Q) xs js
    else if Q.length < P.length then
      match xs with
      | [] => false
      | i::is => cscanE k ((cstep P i).getD P) Q is ys
    else
      match xs,ys with
      | [],_ => false
      | i::is,[] => cdrops P (i::is)
      | i::is,j::js => cscanE k ((cstep P i).getD P) ((cstep Q j).getD Q) is js

def ltE (T : ℕ → Pat) (i j : CutAddr) : Bool :=
  cscanE (i.2.length + j.2.length) (family T i.1) (family T j.1) i.2 j.2

def cmpE (T : ℕ → Pat) (i j : CutAddr) : Ordering :=
  if ltE T i j then .lt else if ltE T j i then .gt else .eq

theorem cscanE_iff : ∀ (k : ℕ) {P Q : Pat} {xs ys : List Step}, Root P → Root Q → Nested P Q →
    CResult P xs a → CResult Q ys b → xs.length + ys.length ≤ k →
    (cscanE k P Q xs ys = true ↔ a < b)
  | 0,P,Q,xs,ys,p,q,d,r,t,h => by
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs ys
    have r' := r.nil
    have t' := t.nil
    simp only [cscanE,decide_eq_true_eq]
    refine ⟨fun l => d.lt (xs:=[]) l p q ⟨P,rfl,r'⟩ t',fun l => ?_⟩
    rcases lt_trichotomy P.length Q.length with f|f|f
    · exact f
    · have e := d.equal f
      subst Q
      exact (l.ne (hasRankRaw_unique r' t')).elim
    · exact (l.asymm (d.symm.lt (xs:=[]) f q p ⟨Q,rfl,t'⟩ r')).elim
  | k+1,P,Q,xs,ys,p,q,d,r,t,h => by
    obtain ⟨xs',r'⟩ := r.expand p
    obtain ⟨ys',t'⟩ := t.expand q
    by_cases l : P.length < Q.length
    · rw [cscanE.eq_def]; dsimp only; rw [if_pos l]
      cases ys with
      | nil => exact iff_of_true rfl (d.lt l p q r' t.nil)
      | cons j js =>
        obtain ⟨R,e,u⟩ := t.tail
        simpa [e] using cscanE_iff k p (cstep_root q e) (cstep_right d l q e) r u
          (by simp at h;omega)
    rw [cscanE.eq_def]; dsimp only; rw [if_neg l]
    by_cases g : Q.length < P.length
    · rw [if_pos g]
      cases xs with
      | nil => exact iff_of_false (by simp) (d.symm.lt g q p t' r.nil).not_gt
      | cons i is =>
        obtain ⟨R,e,u⟩ := r.tail
        simpa [e] using cscanE_iff k (cstep_root p e) q (cstep_right d.symm g p e).symm u t
          (by simp at h;omega)
    rw [if_neg g]
    have eq := d.equal (by omega)
    subst Q
    cases xs with
    | nil => exact iff_of_false (by simp) (t'.le r.nil).not_gt
    | cons i is =>
      cases ys with
      | nil => exact cdrops_iff _ p t.nil r
      | cons j js =>
        obtain ⟨A,e,u⟩ := r.tail
        obtain ⟨C,f,v⟩ := t.tail
        simpa [e,f] using cscanE_iff k (cstep_root p e) (cstep_root p f) (csiblings p e f) u v
          (by simp at h;omega)

/-- **Comparison on names that end at any tape.** -/
theorem comparisonE (g : Jumps T F) {i j : CutAddr} (p : denotesE T i a) (q : denotesE T j b) :
    ltE T i j = true ↔ a < b :=
  cscanE_iff _ (rootAt g i.1).1 (rootAt g j.1).1 (nested _ _) p q le_rfl

theorem cmpE_spec (g : Jumps T F) {i j : CutAddr} (p : denotesE T i a) (q : denotesE T j b) :
    (cmpE T i j).Compares a b := by
  unfold cmpE
  by_cases h : ltE T i j = true
  · rw [if_pos h]
    exact (comparisonE g p q).mp h
  · rw [if_neg h]
    by_cases k : ltE T j i = true
    · rw [if_pos k]
      exact (comparisonE g q p).mp k
    · rw [if_neg k]
      exact le_antisymm (le_of_not_gt fun x => k ((comparisonE g q p).mpr x))
        (le_of_not_gt fun x => h ((comparisonE g p q).mpr x))

/-! ## The navigator to a tape -/

theorem lcp_take : ∀ (P X : Pat), P.take (lcp P X) = X.take (lcp P X)
  | [],_ => by simp [lcp]
  | _::_,[] => by simp [lcp]
  | x::xs,y::ys => by
    by_cases h : x = y
    · subst h
      simp [lcp,lcp_take xs ys]
    · simp [lcp,h]

/-- The least child index below `bound` whose child is not a proper prefix of `X`. -/
def pickT (P X : Pat) (bound : ℕ) : Option ℕ :=
  (List.range bound).find? fun m =>
    match rawStep P m with
    | some R => !(decide (R <+: X) && !decide (R = X))
    | none => false

/-- The step towards the tape `X`: cut to `X` if `X` is a prefix; cut to one row more than
the common prefix if the tape is longer than that; otherwise call the least child that is
not a proper prefix of `X`. -/
def navTStep (bound : ℕ) (P X : Pat) : Option Step :=
  if lcp P X = X.length then some (.cut X.length)
  else if lcp P X + 1 < P.length then some (.cut (lcp P X + 1))
  else (pickT P X bound).map .call

/-- **The navigator to a tape.** -/
def navT : ℕ → Pat → Pat → Option (List Step)
  | 0,P,X => if P = X then some [] else none
  | f+1,P,X =>
    if P = X then some [] else
      (navTStep (f+1) P X).bind fun s => (cstep P s).bind fun R => (navT f R X).map (s :: ·)

theorem navT_sound : ∀ (f : ℕ) {P : Pat} {ms : List Step}, navT f P X = some ms →
    cwalk P ms = some X
  | 0,P,ms,h => by
    rw [navT] at h
    by_cases dn : P = X
    · rw [if_pos dn] at h
      obtain rfl := Option.some.inj h
      rw [dn]
      rfl
    · rw [if_neg dn] at h
      cases h
  | f+1,P,ms,h => by
    rw [navT] at h
    by_cases dn : P = X
    · rw [if_pos dn] at h
      obtain rfl := Option.some.inj h
      rw [dn]
      rfl
    · rw [if_neg dn] at h
      obtain ⟨s,_,h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨R,e,h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ms',h4,rfl⟩ := Option.map_eq_some_iff.mp h3
      have w := navT_sound f h4
      simp [cwalk,e,w]

theorem pickT_some {bound m : ℕ} (h : pickT P X bound = some m) :
    ∃ R, rawStep P m = some R ∧ (R <+: X → R = X) := by
  have x := List.find?_some h
  cases e : rawStep P m with
  | none => simp [e] at x
  | some R =>
    refine ⟨R,rfl,fun pre => ?_⟩
    by_contra ne
    simp [e,pre,ne] at x

theorem pickT_mono {b b' m : ℕ} (l : b ≤ b') (h : pickT P X b = some m) :
    pickT P X b' = some m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold pickT at h ⊢
  rw [List.range_add,List.find?_append,h]
  rfl

theorem pickT_exists {i : ℕ} {C : Pat} (e : rawStep P i = some C) (n : C <+: X → C = X) :
    ∃ m, pickT P X (i+1) = some m ∧ m ≤ i := by
  have s : ((List.range (i+1)).find? fun m =>
      match rawStep P m with
      | some R => !(decide (R <+: X) && !decide (R = X))
      | none => false).isSome = true := by
    rw [List.find?_isSome]
    refine ⟨i,List.mem_range.mpr (Nat.lt_succ_self i),?_⟩
    by_cases pre : C <+: X
    · simp [e,n pre]
    · simp [e,pre]
  obtain ⟨m,f⟩ := Option.isSome_iff_exists.mp s
  exact ⟨m,f,Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some f))⟩

theorem navTStep_mono {b b' : ℕ} (l : b ≤ b') (h : navTStep b P X = some s) :
    navTStep b' P X = some s := by
  unfold navTStep at h ⊢
  by_cases c : lcp P X = X.length
  · rw [if_pos c] at h ⊢
    exact h
  · rw [if_neg c] at h ⊢
    by_cases d : lcp P X + 1 < P.length
    · rw [if_pos d] at h ⊢
      exact h
    · rw [if_neg d] at h ⊢
      obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [pickT_mono l hm]
      rfl

theorem navT_succ : ∀ (f : ℕ) {P : Pat} {ms : List Step}, navT f P X = some ms →
    navT (f+1) P X = some ms
  | 0,P,ms,h => by
    rw [navT] at h
    by_cases dn : P = X
    · rw [if_pos dn] at h
      rw [navT,if_pos dn]
      exact h
    · rw [if_neg dn] at h
      cases h
  | f+1,P,ms,h => by
    rw [navT] at h
    by_cases dn : P = X
    · rw [if_pos dn] at h
      rw [navT,if_pos dn]
      exact h
    · rw [if_neg dn] at h
      obtain ⟨s,hs,h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨R,e,h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ms',h4,rfl⟩ := Option.map_eq_some_iff.mp h3
      rw [navT,if_neg dn,navTStep_mono (Nat.le_succ _) hs,Option.bind_some,e,Option.bind_some,
        navT_succ f h4]
      rfl

theorem navT_mono {f f' : ℕ} {ms : List Step} (l : f ≤ f') (h : navT f P X = some ms) :
    navT f' P X = some ms := by
  induction l with
  | refl => exact h
  | step _ ih => exact navT_succ _ ih

/-- **Completeness.** From a root, the navigator reaches every tape of the cone. -/
theorem navT_complete :
    ∀ {P : Pat}, Acc (Relation.TransGen (StepR rawStep)) P → Root P → Reaches P X →
      ∃ f ms, navT f P X = some ms := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro h w
    by_cases dn : P = X
    · exact ⟨0,[],by rw [navT,if_pos dn]⟩
    have hX := h.reached w
    have key : ∃ s R b, cstep P s = some R ∧ Relation.TransGen (StepR rawStep) R P ∧
        Reaches R X ∧ ∀ b', b ≤ b' → navTStep b' P X = some s := by
      by_cases full : lcp P X = X.length
      · have tk : P.take X.length = X := by
          have e := lcp_take P X
          rw [full,List.take_length] at e
          exact e
        have lt : X.length < P.length := by
          rcases Nat.lt_or_ge X.length P.length with x|x
          · exact x
          · exact (dn (by rw [← tk,List.take_of_length_le x])).elim
        have e : cstep P (.cut X.length) = some X := cut_iff.mpr ⟨hX.valid.base_len,lt,tk⟩
        have tg : Relation.TransGen (StepR rawStep) X P := by
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp (cstep_reach h e) with x|x
          · exact (dn x).elim
          · exact x
        exact ⟨_,X,0,e,tg,Reaches.refl _,fun b' _ => by rw [navTStep,if_pos full]⟩
      by_cases long : lcp P X + 1 < P.length
      · have two : 2 ≤ lcp P X := le_lcp h.valid.starts hX.valid.starts
        have e : cstep P (.cut (lcp P X + 1)) = some (P.take (lcp P X + 1)) :=
          cut_iff.mpr ⟨by omega,long,rfl⟩
        have out : ¬ P.take (lcp P X + 1) <+: X :=
          lcp_stop P X (by omega) (lt_of_le_of_ne (lcp_le_right P X) full)
        have r1 := cstep_reach h e
        have tg : Relation.TransGen (StepR rawStep) (P.take (lcp P X + 1)) P := by
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp r1 with x|x
          · have := congrArg List.length x
            rw [List.length_take] at this
            omega
          · exact x
        refine ⟨_,_,0,e,tg,?_,fun b' _ => by rw [navTStep,if_neg full,if_pos long]⟩
        obtain ⟨xs,wx⟩ := reach_walk w
        rcases frozen h (List.take_prefix _ P) wx with pre|⟨ys,wy⟩
        · exact (out pre).elim
        · exact walk_reach wy
      · rcases reach_cases w with x|⟨C,⟨i,ei⟩,rc⟩
        · exact (dn x).elim
        have hC := h.child ei
        have outC : C <+: X → C = X := by
          intro pc
          by_contra ne
          obtain ⟨x,rx⟩ := hC.ranked
          obtain ⟨y,ry⟩ := hX.ranked
          have len : C.length < X.length := by
            rcases Nat.lt_or_ge C.length X.length with z|z
            · exact z
            · exact (ne (pc.eq_of_length_le z)).elim
          have gap := prefix_gap hX.valid hX.stable hX.free ry rx pc hC.valid.base_len len
          obtain ⟨y',le,ry'⟩ := reach_rank rc rx
          rw [hasRankRaw_unique ry ry'] at gap
          exact absurd ((lt_add_one x).trans_le gap) (not_lt.mpr le)
        obtain ⟨m,pm,le⟩ := pickT_exists ei outC
        obtain ⟨R,em,outR⟩ := pickT_some pm
        refine ⟨.call m,R,i+1,em,.single ⟨m,em⟩,?_,fun b' hb => by
          rw [navTStep,if_neg full,if_neg long,pickT_mono hb pm]; rfl⟩
        obtain ⟨xs,wx⟩ := reach_walk rc
        rcases frozen hC (child_prefix em ei le) wx with pre|⟨ys,wy⟩
        · rw [outR pre]
          exact Reaches.refl _
        · exact walk_reach wy
    obtain ⟨s,R,b,e,tg,rq,stp⟩ := key
    obtain ⟨f,ms,hn⟩ := ih R tg (cstep_root h e) rq
    refine ⟨max f b + 1,s::ms,?_⟩
    rw [navT,if_neg dn,stp _ (by omega),Option.bind_some,e,Option.bind_some,
      navT_mono (le_max_left f b) hn]
    rfl

/-! ## The endpoint program without path codes -/

/-- The first root, from `m` on and among `k+1` of them, that has more rows than `P`. -/
def rootFrom (T : ℕ → Pat) (P : Pat) : ℕ → ℕ → ℕ
  | 0,m => m
  | k+1,m => if P.length < (family T m).length then m else rootFrom T P k (m+1)

/-- The first chain root with more rows than `P`. A tape in the cone of any chain root is in
the cone of this one. -/
def rootFor (T : ℕ → Pat) (P : Pat) : ℕ := rootFrom T P P.length 0

/-- **The endpoint program.** One run of the navigator, from the first chain root that is
longer than the tape. -/
def endpointE (T : ℕ → Pat) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  (navT fuel (family T (rootFor T P)) P).map fun ms => (rootFor T P,ms)

theorem family_lt (g : Jumps T F) (m : ℕ) :
    (family T m).length < (family T (m+1)).length := by
  have pre : family T m <+: family T (m+1) := grow T m
  rcases Nat.lt_or_ge (family T m).length (family T (m+1)).length with x|x
  · exact x
  · have eq := pre.eq_of_length_le x
    have same := hasRankRaw_unique (rootAt g m).2 (eq ▸ (rootAt g (m+1)).2)
    exact absurd same (ceiling_strict g (Nat.lt_succ_self m)).ne

theorem family_len (g : Jumps T F) : ∀ m, m + 2 ≤ (family T m).length
  | 0 => (rootAt g 0).1.valid.base_len
  | m+1 => by
    have a := family_len g m
    have b := family_lt g m
    omega

theorem rootFrom_long : ∀ (k m : ℕ), P.length < (family T (m+k)).length →
    P.length < (family T (rootFrom T P k m)).length
  | 0,m,h => h
  | k+1,m,h => by
    rw [rootFrom]
    by_cases c : P.length < (family T m).length
    · rw [if_pos c]
      exact c
    · rw [if_neg c]
      exact rootFrom_long k (m+1) (by rwa [Nat.add_assoc,Nat.add_comm 1 k])

theorem rootFor_long (g : Jumps T F) (P : Pat) : P.length < (family T (rootFor T P)).length :=
  rootFrom_long P.length 0 (by
    have := family_len g (0+P.length)
    omega)

/-- A tape in the cone of a root that is shorter than the root before it is in that cone. -/
theorem cone_down (g : Jumps T F) {n : ℕ} (r : Reaches (family T (n+1)) P)
    (lt : P.length < (family T n).length) : Reaches (family T n) P := by
  obtain ⟨xs,w⟩ := reach_walk r
  rcases frozen (rootAt g (n+1)).1 (grow T n) w with pre|⟨ys,wy⟩
  · have := pre.length_le
    omega
  · exact walk_reach wy

/-- A tape in the cone of some chain root is in the cone of every chain root longer than it. -/
theorem cone_any (g : Jumps T F) {n k : ℕ} (r : Reaches (family T n) P)
    (lt : P.length < (family T k).length) : Reaches (family T k) P := by
  rcases Nat.le_total n k with h|h
  · exact (reach_pre (rootAt g k).1 (ordered h) (rootAt g n).1.valid.base_len).trans r
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    induction d with
    | zero => exact r
    | succ d ih =>
      refine ih (cone_down g r ?_) (Nat.le_add_right k d)
      have := (ordered (T:=T) (Nat.le_add_right k d)).length_le
      omega

/-- **Soundness, for every input.** A result is a walk with cuts from a chain root to the
tape; it denotes the rank of the tape. -/
theorem endpointE_sound (g : Jumps T F) {fuel : ℕ} {i : CutAddr}
    (h : endpointE T fuel P = some i) :
    cwalk (family T i.1) i.2 = some P ∧ Root P ∧ ∃ x, HasRankRaw P x ∧ denotesE T i x := by
  obtain ⟨ms,hm,rfl⟩ := Option.map_eq_some_iff.mp h
  have w := navT_sound fuel hm
  have hP := (rootAt g (rootFor T P)).1.reached (cwalk_reach (rootAt g (rootFor T P)).1 w)
  obtain ⟨x,rx⟩ := hP.ranked
  exact ⟨w,hP,x,rx,P,w,rx⟩

/-- **Totality.** It returns on every tape in the cone of a chain root. -/
theorem endpointE_halts (g : Jumps T F) {n : ℕ} (r : Reaches (family T n) P) :
    ∃ f, ∀ fuel, f ≤ fuel → (endpointE T fuel P).isSome = true := by
  have h := (rootAt g (rootFor T P)).1
  obtain ⟨x,rx⟩ := h.ranked
  obtain ⟨f,ms,hm⟩ := navT_complete (raw_calls_accessible rx).transGen h
    (cone_any g r (rootFor_long g P))
  exact ⟨f,fun fuel l => by rw [endpointE,navT_mono l hm]; rfl⟩

theorem endpointE_iff (g : Jumps T F) :
    (∃ fuel i, endpointE T fuel P = some i) ↔ ∃ n, Reaches (family T n) P := by
  constructor
  · rintro ⟨fuel,i,h⟩
    exact ⟨i.1,cwalk_reach (rootAt g i.1).1 (endpointE_sound g h).1⟩
  · rintro ⟨n,r⟩
    obtain ⟨f,h⟩ := endpointE_halts g r
    obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (h f le_rfl)
    exact ⟨f,i,e⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.denotesE_of
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.denotesE_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cdrops_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cscanE_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.comparisonE
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cmpE_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navT_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navT_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.navT_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cone_any
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.endpointE_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.endpointE_halts
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.endpointE_iff
