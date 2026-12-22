import LogicUnity.CrossRepo.RoadCrossRootWalk

/-!
# CROSS-ROOT: walks with cuts, their comparison, and the navigator

A plain walk to a prefix of a root is forced (`zero_least`) and is too long to write down.
A walk with cuts has one more kind of step: `cut k`, pass to the prefix of length `k`
(`2 ≤ k < length`). Every root reaches each such prefix (`reach_pre`), so a cut stands for
a plain walk; it is evaluated by `List.take`.

* `cstep`, `cwalk`, `nameCut`, `acceptsC`, `denotesC`: steps, walks and names with cuts.
  `nameCut_plain`: a plain walk is a walk with cuts. `nameCut_code`: every name with cuts
  names the tape of some path-code name of the same root; `denotesC_code`, `spectrumC`.
* `cscan`, `ltCut`, `cmpCut`, `comparisonC`, `cmpCut_spec`: comparison of two names with
  cuts, by the same two-cursor scan; the number of steps is at most the sum of the lengths.
* `nav`, `nameFor`: the navigator. From the current tape `P` and the target child `U`:
  stop if `P` is a successor call with child `U`; cut to one row more than the common
  prefix of `P` and `U` if `P` is longer than that; otherwise call the least child that is
  not a prefix of `U`. `nameFor_sound`: whatever it returns names `U`, for every `T`.
  `nameFor_complete`: it returns on every tape that has a path-code name.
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

variable {T : ℕ → Pat} {F : O → O} {P Q N U B R X : Pat} {xs ys : List ℕ} {a b : O}

/-- A step of a walk with cuts: a call with a child index, or a cut to a prefix length. -/
inductive Step where
  | call (i : ℕ)
  | cut (k : ℕ)
  deriving DecidableEq, Repr

/-- One step. A cut keeps the first `k` rows and must remove at least one row. -/
def cstep (P : Pat) : Step → Option Pat
  | .call i => rawStep P i
  | .cut k => if 2 ≤ k ∧ k < P.length then some (P.take k) else none

def cwalk : Pat → List Step → Option Pat
  | P,[] => some P
  | P,s::ss => (cstep P s).bind fun Q => cwalk Q ss

/-- An address with cuts: the root number and the list of steps. -/
abbrev CutAddr := ℕ × List Step

/-- The tape named: the child of the successor call at the end of the walk. -/
def nameCut (T : ℕ → Pat) (i : CutAddr) : Option Pat :=
  (cwalk (family T i.1) i.2).bind fun Q =>
    if Raw.case Q = .successor then some Q.dropLast else none

def CNames (P : Pat) (ss : List Step) (a : O) : Prop :=
  ∃ Q, cwalk P ss = some Q ∧ Raw.case Q = .successor ∧ HasRankRaw Q.dropLast a

def acceptsC (T : ℕ → Pat) (i : CutAddr) : Bool := (nameCut T i).isSome

def denotesC (T : ℕ → Pat) (i : CutAddr) (a : O) : Prop := CNames (family T i.1) i.2 a

variable {s s' : Step} {ss : List Step} {k : ℕ}

theorem cut_iff : cstep P (.cut k) = some Q ↔ 2 ≤ k ∧ k < P.length ∧ P.take k = Q := by
  simp only [cstep]
  constructor
  · intro h
    by_cases c : 2 ≤ k ∧ k < P.length
    · rw [if_pos c] at h
      exact ⟨c.1,c.2,Option.some.inj h⟩
    · rw [if_neg c] at h
      cases h
  · rintro ⟨x,y,rfl⟩
    rw [if_pos ⟨x,y⟩]

theorem cstep_reach (h : Root P) (e : cstep P s = some Q) : Reaches P Q := by
  cases s with
  | call i => exact Reaches.call ⟨i,e⟩
  | cut k =>
    obtain ⟨two,lt,rfl⟩ := cut_iff.mp e
    exact reach_pre h (List.take_prefix k P) (by rw [List.length_take]; omega)

theorem cstep_root (h : Root P) (e : cstep P s = some Q) : Root Q := h.reached (cstep_reach h e)

theorem cwalk_reach (h : Root P) (e : cwalk P ss = some Q) : Reaches P Q := by
  induction ss generalizing P with
  | nil => exact Option.some.inj e ▸ Reaches.refl _
  | cons s ss ih =>
    obtain ⟨R,x,y⟩ := Option.bind_eq_some_iff.mp e
    exact (cstep_reach h x).trans (ih (cstep_root h x) y)

/-- A walk with cuts from a root stands for a plain walk with the same end. -/
theorem cwalk_walk (h : Root P) (e : cwalk P ss = some Q) : ∃ xs, walk rawStep P xs = some Q :=
  reach_walk (cwalk_reach h e)

theorem cwalk_plain (P : Pat) (xs : List ℕ) : cwalk P (xs.map .call) = walk rawStep P xs := by
  induction xs generalizing P with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,cwalk,walk,cstep]
    cases rawStep P i with
    | none => rfl
    | some Q => simpa using ih Q

/-- A plain walk is a walk with cuts. -/
theorem nameCut_plain (T : ℕ → Pat) (n : ℕ) (xs : List ℕ) :
    nameCut T (n,xs.map .call) = nameWalk T (n,xs) := by
  simp only [nameCut,nameWalk,childAt,cwalk_plain]

theorem nameCut_iff {i : CutAddr} : nameCut T i = some U ↔
    ∃ Q, cwalk (family T i.1) i.2 = some Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U := by
  unfold nameCut
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨Q,w,h⟩
    by_cases c : Raw.case Q = .successor
    · rw [if_pos c] at h
      exact ⟨Q,w,c,Option.some.inj h⟩
    · rw [if_neg c] at h
      cases h
  · rintro ⟨Q,w,c,e⟩
    exact ⟨Q,w,by rw [if_pos c,e]⟩

/-- Every name with cuts names the tape of a plain walk of the same root. -/
theorem nameCut_walk (g : Jumps T F) {i : CutAddr} (e : nameCut T i = some U) :
    ∃ xs, nameWalk T (i.1,xs) = some U := by
  obtain ⟨Q,w,c,d⟩ := nameCut_iff.mp e
  obtain ⟨xs,v⟩ := cwalk_walk (rootAt g i.1).1 w
  exact ⟨xs,childAt_iff.mpr ⟨Q,v,c,d⟩⟩

/-- Every name with cuts names the tape of a path-code name of the same root. -/
theorem nameCut_code (g : Jumps T F) {i : CutAddr} (e : nameCut T i = some U) :
    ∃ c, nameChild T (i.1,c) = some U := by
  obtain ⟨xs,v⟩ := nameCut_walk g e
  exact ⟨number xs,by rw [← v]; exact nameChild_code T (i.1,xs)⟩

theorem CNames.expand (h : Root P) (t : CNames P ss a) : ∃ xs, Names P xs a := by
  obtain ⟨Q,w,c,r⟩ := t
  obtain ⟨xs,v⟩ := cwalk_walk h w
  exact ⟨xs,Q,v,c,r⟩

theorem CNames.tail (t : CNames P (s::ss) a) : ∃ Q, cstep P s = some Q ∧ CNames Q ss a := by
  obtain ⟨R,e,c,r⟩ := t
  obtain ⟨Q,q,f⟩ := Option.bind_eq_some_iff.mp e
  exact ⟨Q,q,R,f,c,r⟩

theorem denotesC_plain (T : ℕ → Pat) (n : ℕ) (xs : List ℕ) (a : O) :
    denotesC T (n,xs.map .call) a ↔ denotesW T (n,xs) a := by
  simp only [denotesC,denotesW,CNames,Names,cwalk_plain]

/-- The ordinal of a name with cuts is the ordinal of a path-code name of the same root. -/
theorem denotesC_code (g : Jumps T F) {i : CutAddr} (d : denotesC T i a) :
    ∃ c, denotes T (i.1,c) a := by
  obtain ⟨xs,t⟩ := CNames.expand (rootAt g i.1).1 d
  exact ⟨number xs,(denotes_code T (i.1,xs) a).mpr t⟩

theorem code_denotesC {i : ℕ × ℕ} (d : denotes T i a) :
    denotesC T (i.1,(pathOf i.2).map .call) a :=
  (denotesC_plain T i.1 (pathOf i.2) a).mpr d

theorem nameCut_sound (g : Jumps T F) {i : CutAddr} (e : nameCut T i = some U) :
    acceptsC T i = true ∧ Root U ∧ ∃ a, HasRankRaw U a ∧ denotesC T i a ∧ a < height F := by
  obtain ⟨Q,w,c,d⟩ := nameCut_iff.mp e
  have hQ := (rootAt g i.1).1.reached (cwalk_reach (rootAt g i.1).1 w)
  have hU : Root U := d ▸ hQ.child (show rawStep Q 0 = some Q.dropLast by simp [rawStep,c])
  obtain ⟨a,r⟩ := hU.ranked
  have n : denotesC T i a := ⟨Q,w,c,d ▸ r⟩
  obtain ⟨k,v⟩ := denotesC_code g n
  exact ⟨by rw [acceptsC,e]; rfl,hU,a,r,n,(spectrum g a).mp ⟨_,v⟩⟩

theorem domainC (g : Jumps T F) (i : CutAddr) : acceptsC T i = true ↔ ∃ a, denotesC T i a := by
  constructor
  · intro h
    obtain ⟨U,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_,_,a,_,n,_⟩ := nameCut_sound g e
    exact ⟨a,n⟩
  · rintro ⟨a,Q,w,c,_⟩
    have e : nameCut T i = some Q.dropLast := nameCut_iff.mpr ⟨Q,w,c,rfl⟩
    rw [acceptsC,e]
    rfl

theorem spectrumC (g : Jumps T F) (a : O) : (∃ i, denotesC T i a) ↔ a < height F := by
  rw [← spectrum g]
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨c,v⟩ := denotesC_code g h
    exact ⟨_,v⟩
  · rintro ⟨i,h⟩
    exact ⟨_,code_denotesC h⟩

/-! ## Comparison of two names with cuts -/

/-- The two-cursor scan of `BOPath.scan`, on walks with cuts. -/
def cscan : ℕ → Pat → Pat → List Step → List Step → Bool
  | 0,P,Q,_,_ => decide (P.length < Q.length)
  | k+1,P,Q,xs,ys =>
    if P.length < Q.length then
      match ys with
      | [] => true
      | j::js => cscan k P ((cstep Q j).getD Q) xs js
    else if Q.length < P.length then
      match xs with
      | [] => false
      | i::is => cscan k ((cstep P i).getD P) Q is ys
    else
      match xs,ys with
      | [],_ => false
      | _::_,[] => true
      | i::is,j::js => cscan k ((cstep P i).getD P) ((cstep Q j).getD Q) is js

def ltCut (T : ℕ → Pat) (i j : CutAddr) : Bool :=
  cscan (i.2.length + j.2.length) (family T i.1) (family T j.1) i.2 j.2

def cmpCut (T : ℕ → Pat) (i j : CutAddr) : Ordering :=
  if ltCut T i j then .lt else if ltCut T j i then .gt else .eq

theorem ready (h : Root P) : Ready P := ⟨h.valid,h.stable,h.ranked⟩

theorem take_child (p : Root P) (lt : k < P.length) {i : ℕ} (e : rawStep P i = some R) :
    P.take k <+: R :=
  (List.prefix_of_prefix_length_le (List.take_prefix k P) (List.dropLast_prefix P)
    (by rw [List.length_take,List.length_dropLast]; omega)).trans
    (RawStablePrefixAccess.stable_step_prefix p.valid p.stable ⟨i,e⟩)

theorem cstep_right (d : Nested P Q) (l : P.length < Q.length) (q : Root Q)
    (e : cstep Q s = some R) : Nested P R := by
  cases s with
  | call i => exact move_right d l (ready q) e
  | cut k =>
    obtain ⟨_,_,rfl⟩ := cut_iff.mp e
    exact List.prefix_or_prefix_of_prefix (d.prefix l.le) (List.take_prefix k Q)

theorem csiblings (p : Root P) {A C : Pat} (e : cstep P s = some A) (f : cstep P s' = some C) :
    Nested A C := by
  cases s with
  | call i =>
    cases s' with
    | call j => exact siblings e f
    | cut k =>
      obtain ⟨_,lt,rfl⟩ := cut_iff.mp f
      exact .inr (take_child p lt e)
  | cut k =>
    obtain ⟨_,lt,rfl⟩ := cut_iff.mp e
    cases s' with
    | call j => exact .inl (take_child p lt f)
    | cut k' =>
      obtain ⟨_,_,rfl⟩ := cut_iff.mp f
      exact List.prefix_or_prefix_of_prefix (List.take_prefix _ _) (List.take_prefix _ _)

/-- After any step from a successor call the names are below the name of the call itself. -/
theorem cafter (p : Root P) (t : Names P [] b) (r : CNames P (s::ss) a) : a < b := by
  obtain ⟨R,e,u⟩ := r.tail
  obtain ⟨xs,u'⟩ := u.expand (cstep_root p e)
  cases s with
  | call i => exact after_step t (u'.cons e)
  | cut k =>
    obtain ⟨_,lt,rfl⟩ := cut_iff.mp e
    have rP : HasRankRaw P (b+1) := .succ t.nil.1 t.nil.2
    have x := Nested.lt (.inl (List.take_prefix k P)) (by rw [List.length_take]; omega)
      (cstep_root p e) p u'.result rP
    exact (lt_add_one a).trans_le (Order.lt_succ_iff.mp x)

theorem cscan_iff : ∀ (k : ℕ) {P Q : Pat} {xs ys : List Step}, Root P → Root Q → Nested P Q →
    CNames P xs a → CNames Q ys b → xs.length + ys.length ≤ k →
    (cscan k P Q xs ys = true ↔ a < b)
  | 0,P,Q,xs,ys,p,q,d,r,t,h => by
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs ys
    have r' : Names P [] a := r
    have t' : Names Q [] b := t
    simp only [cscan,decide_eq_true_eq]
    refine ⟨fun l => before_nil d l (ready p) (ready q) r' t',fun l => ?_⟩
    rcases lt_trichotomy P.length Q.length with f|f|f
    · exact f
    · have e := d.equal f
      subst Q
      exact (l.ne (r'.unique t')).elim
    · exact (l.asymm (before_nil d.symm f (ready q) (ready p) t' r')).elim
  | k+1,P,Q,xs,ys,p,q,d,r,t,h => by
    obtain ⟨xs',r'⟩ := r.expand p
    obtain ⟨ys',t'⟩ := t.expand q
    by_cases l : P.length < Q.length
    · rw [cscan.eq_def]; dsimp only; rw [if_pos l]
      cases ys with
      | nil => exact iff_of_true rfl (before_nil d l (ready p) (ready q) r' (t : Names Q [] b))
      | cons j js =>
        obtain ⟨R,e,u⟩ := t.tail
        simpa [e] using cscan_iff k p (cstep_root q e) (cstep_right d l q e) r u
          (by simp at h;omega)
    rw [cscan.eq_def]; dsimp only; rw [if_neg l]
    by_cases g : Q.length < P.length
    · rw [if_pos g]
      cases xs with
      | nil =>
        exact iff_of_false (by simp)
          (before_nil d.symm g (ready q) (ready p) t' (r : Names P [] a)).not_gt
      | cons i is =>
        obtain ⟨R,e,u⟩ := r.tail
        simpa [e] using cscan_iff k (cstep_root p e) q (cstep_right d.symm g p e).symm u t
          (by simp at h;omega)
    rw [if_neg g]
    have eq := d.equal (by omega)
    subst Q
    cases xs with
    | nil =>
      have r0 : Names P [] a := r
      exact iff_of_false (by simp) (Order.lt_succ_iff.mp (t'.lt r0.result.nil)).not_gt
    | cons i is =>
      cases ys with
      | nil => exact iff_of_true rfl (cafter p (t : Names P [] b) r)
      | cons j js =>
        obtain ⟨A,e,u⟩ := r.tail
        obtain ⟨C,f,v⟩ := t.tail
        simpa [e,f] using cscan_iff k (cstep_root p e) (cstep_root p f) (csiblings p e f) u v
          (by simp at h;omega)

/-- **Comparison on names with cuts.** -/
theorem comparisonC (g : Jumps T F) {i j : CutAddr} (p : denotesC T i a) (q : denotesC T j b) :
    ltCut T i j = true ↔ a < b :=
  cscan_iff _ (rootAt g i.1).1 (rootAt g j.1).1 (nested _ _) p q le_rfl

theorem cmpCut_spec (g : Jumps T F) {i j : CutAddr} (p : denotesC T i a) (q : denotesC T j b) :
    (cmpCut T i j).Compares a b := by
  unfold cmpCut
  by_cases h : ltCut T i j = true
  · rw [if_pos h]
    exact (comparisonC g p q).mp h
  · rw [if_neg h]
    by_cases k : ltCut T j i = true
    · rw [if_pos k]
      exact (comparisonC g q p).mp k
    · rw [if_neg k]
      exact le_antisymm (le_of_not_gt fun x => k ((comparisonC g q p).mpr x))
        (le_of_not_gt fun x => h ((comparisonC g p q).mpr x))

/-! ## The navigator -/

/-- The number of common leading rows. -/
def lcp : Pat → Pat → ℕ
  | [],_ => 0
  | _::_,[] => 0
  | x::xs,y::ys => if x = y then lcp xs ys + 1 else 0

theorem lcp_le_left : ∀ (P X : Pat), lcp P X ≤ P.length
  | [],_ => by simp [lcp]
  | _::_,[] => by simp [lcp]
  | x::xs,y::ys => by
    by_cases h : x = y
    · have := lcp_le_left xs ys
      simp [lcp,h]
      omega
    · simp [lcp,h]

theorem lcp_le_right : ∀ (P X : Pat), lcp P X ≤ X.length
  | [],_ => by simp [lcp]
  | _::_,[] => by simp [lcp]
  | x::xs,y::ys => by
    by_cases h : x = y
    · have := lcp_le_right xs ys
      simp [lcp,h]
      omega
    · simp [lcp,h]

/-- One row past the common prefix is no longer a prefix of the other tape. -/
theorem lcp_stop : ∀ (P X : Pat), lcp P X < P.length → lcp P X < X.length →
    ¬ P.take (lcp P X + 1) <+: X
  | [],_ => by simp [lcp]
  | _::_,[] => by simp [lcp]
  | x::xs,y::ys => by
    by_cases h : x = y
    · subst h
      intro hp hx
      have hp' : lcp xs ys < xs.length := by simp [lcp] at hp; omega
      have hx' : lcp xs ys < ys.length := by simp [lcp] at hx; omega
      have := lcp_stop xs ys hp' hx'
      simpa [lcp,List.take_succ_cons] using this
    · intro _ _
      simp [lcp,h]

theorem le_lcp {A : Pat} (hP : A <+: P) (hX : A <+: X) : A.length ≤ lcp P X := by
  obtain ⟨t,rfl⟩ := hP
  obtain ⟨u,rfl⟩ := hX
  induction A with
  | nil => exact Nat.zero_le _
  | cons x xs ih => simpa [lcp] using ih

/-- The least child index below `bound` whose child is not a prefix of `U`. -/
def pick (P U : Pat) (bound : ℕ) : Option ℕ :=
  (List.range bound).find? fun m =>
    match rawStep P m with
    | some R => !decide (R <+: U)
    | none => false

/-- The step of the navigator. Only the child index of a call is searched, below `bound`. -/
def navStep (bound : ℕ) (P U : Pat) : Option Step :=
  if lcp P U + 1 < P.length then some (.cut (lcp P U + 1)) else (pick P U bound).map .call

def done (P U : Pat) : Bool := decide (Raw.case P = .successor) && decide (P.dropLast = U)

/-- The navigator: a walk with cuts from `P` to a successor call whose child is `U`. -/
def nav : ℕ → Pat → Pat → Option (List Step)
  | 0,P,U => if done P U then some [] else none
  | f+1,P,U =>
    if done P U then some [] else
      (navStep (f+1) P U).bind fun s => (cstep P s).bind fun R => (nav f R U).map (s :: ·)

/-- A name with cuts, in root `n`, for the tape `U` alone. -/
def nameFor (T : ℕ → Pat) (fuel n : ℕ) (U : Pat) : Option (List Step) :=
  nav fuel (family T n) U

theorem done_iff : done P U = true ↔ Raw.case P = .successor ∧ P.dropLast = U := by
  simp [done]

theorem nav_sound : ∀ (f : ℕ) {P : Pat} {ms : List Step}, nav f P U = some ms →
    ∃ Q, cwalk P ms = some Q ∧ Raw.case Q = .successor ∧ Q.dropLast = U
  | 0,P,ms,h => by
    rw [nav] at h
    by_cases dn : done P U = true
    · rw [if_pos dn] at h
      obtain rfl := Option.some.inj h
      exact ⟨P,rfl,(done_iff.mp dn).1,(done_iff.mp dn).2⟩
    · rw [if_neg dn] at h
      cases h
  | f+1,P,ms,h => by
    rw [nav] at h
    by_cases dn : done P U = true
    · rw [if_pos dn] at h
      obtain rfl := Option.some.inj h
      exact ⟨P,rfl,(done_iff.mp dn).1,(done_iff.mp dn).2⟩
    · rw [if_neg dn] at h
      obtain ⟨s,_,h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨R,e,h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ms',h4,rfl⟩ := Option.map_eq_some_iff.mp h3
      obtain ⟨Q,w,c,d⟩ := nav_sound f h4
      exact ⟨Q,by simp [cwalk,e,w],c,d⟩

/-- **Soundness of the navigator**, for every `T` and every input: what it returns is a name
with cuts of the tape. -/
theorem nameFor_sound {fuel n : ℕ} {ms : List Step} (h : nameFor T fuel n U = some ms) :
    nameCut T (n,ms) = some U :=
  nameCut_iff.mpr (nav_sound fuel h)

theorem pick_some {bound m : ℕ} (h : pick P U bound = some m) :
    ∃ R, rawStep P m = some R ∧ ¬ R <+: U := by
  have x := List.find?_some h
  cases e : rawStep P m with
  | none => simp [e] at x
  | some R => exact ⟨R,rfl,by simpa [e] using x⟩

theorem pick_mono {b b' m : ℕ} (l : b ≤ b') (h : pick P U b = some m) : pick P U b' = some m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold pick at h ⊢
  rw [List.range_add,List.find?_append,h]
  rfl

theorem pick_exists {i : ℕ} {C : Pat} (e : rawStep P i = some C) (n : ¬ C <+: U) :
    ∃ m, pick P U (i+1) = some m ∧ m ≤ i := by
  have s : ((List.range (i+1)).find? fun m =>
      match rawStep P m with
      | some R => !decide (R <+: U)
      | none => false).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨i,List.mem_range.mpr (Nat.lt_succ_self i),by simp [e,n]⟩
  obtain ⟨m,f⟩ := Option.isSome_iff_exists.mp s
  exact ⟨m,f,Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some f))⟩

theorem navStep_mono {b b' : ℕ} (l : b ≤ b') (h : navStep b P U = some s) :
    navStep b' P U = some s := by
  unfold navStep at h ⊢
  by_cases c : lcp P U + 1 < P.length
  · rw [if_pos c] at h ⊢
    exact h
  · rw [if_neg c] at h ⊢
    obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [pick_mono l hm]
    rfl

theorem nav_succ : ∀ (f : ℕ) {P : Pat} {ms : List Step}, nav f P U = some ms →
    nav (f+1) P U = some ms
  | 0,P,ms,h => by
    rw [nav] at h
    by_cases dn : done P U = true
    · rw [if_pos dn] at h
      rw [nav,if_pos dn]
      exact h
    · rw [if_neg dn] at h
      cases h
  | f+1,P,ms,h => by
    rw [nav] at h
    by_cases dn : done P U = true
    · rw [if_pos dn] at h
      rw [nav,if_pos dn]
      exact h
    · rw [if_neg dn] at h
      obtain ⟨s,hs,h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨R,e,h3⟩ := Option.bind_eq_some_iff.mp h2
      obtain ⟨ms',h4,rfl⟩ := Option.map_eq_some_iff.mp h3
      rw [nav,if_neg dn,navStep_mono (Nat.le_succ _) hs,Option.bind_some,e,Option.bind_some,
        nav_succ f h4]
      rfl

theorem nav_mono {f f' : ℕ} {ms : List Step} (l : f ≤ f') (h : nav f P U = some ms) :
    nav f' P U = some ms := by
  induction l with
  | refl => exact h
  | step _ ih => exact nav_succ _ ih

theorem prefix_drop (pre : R <+: Q) (n : ¬ R <+: Q.dropLast) : R = Q := by
  rcases Nat.lt_or_ge R.length Q.length with x|x
  · exact (n (List.prefix_of_prefix_length_le pre (List.dropLast_prefix Q)
      (by rw [List.length_dropLast]; omega))).elim
  · exact pre.eq_of_length_le x

/-- **Completeness of the navigator.** From a root that reaches a successor call `Q`, it
returns a walk with cuts to a successor call with the same child. -/
theorem nav_complete (c : Raw.case Q = .successor) :
    ∀ {P : Pat}, Acc (Relation.TransGen (StepR rawStep)) P → Root P → Reaches P Q →
      ∃ f ms, nav f P Q.dropLast = some ms := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro h w
    by_cases dn : done P Q.dropLast = true
    · exact ⟨0,[],by rw [nav,if_pos dn]⟩
    have ne : P ≠ Q := by
      rintro rfl
      exact dn (done_iff.mpr ⟨c,rfl⟩)
    have hQ := h.reached w
    have hU : Root Q.dropLast := hQ.child (show rawStep Q 0 = some Q.dropLast by simp [rawStep,c])
    have key : ∃ s R b, cstep P s = some R ∧ Relation.TransGen (StepR rawStep) R P ∧
        Reaches R Q ∧ ∀ b', b ≤ b' → navStep b' P Q.dropLast = some s := by
      by_cases long : lcp P Q.dropLast + 1 < P.length
      · have two : 2 ≤ lcp P Q.dropLast := le_lcp h.valid.starts hU.valid.starts
        have e : cstep P (.cut (lcp P Q.dropLast + 1)) = some (P.take (lcp P Q.dropLast + 1)) :=
          cut_iff.mpr ⟨by omega,long,rfl⟩
        have out : ¬ P.take (lcp P Q.dropLast + 1) <+: Q.dropLast := by
          rcases Nat.lt_or_ge (lcp P Q.dropLast) Q.dropLast.length with x|x
          · exact lcp_stop P Q.dropLast (by omega) x
          · intro pre
            have := pre.length_le
            rw [List.length_take] at this
            omega
        have r1 := cstep_reach h e
        have tg : Relation.TransGen (StepR rawStep) (P.take (lcp P Q.dropLast + 1)) P := by
          rcases Relation.reflTransGen_iff_eq_or_transGen.mp r1 with x|x
          · have := congrArg List.length x
            rw [List.length_take] at this
            omega
          · exact x
        refine ⟨_,_,0,e,tg,?_,fun b' _ => by rw [navStep,if_pos long]⟩
        obtain ⟨xs,wx⟩ := reach_walk w
        rcases frozen h (List.take_prefix _ P) wx with pre|⟨ys,wy⟩
        · rw [prefix_drop pre out]
          exact Reaches.refl _
        · exact walk_reach wy
      · rcases reach_cases w with x|⟨C,⟨i,ei⟩,rc⟩
        · exact (ne x).elim
        have hC := h.child ei
        have outC : ¬ C <+: Q.dropLast := by
          intro pc
          obtain ⟨x,rx⟩ := hC.ranked
          obtain ⟨y,ry⟩ := hQ.ranked
          have len : C.length < Q.length := by
            have := pc.length_le
            have := hQ.valid.base_len
            rw [List.length_dropLast] at *
            omega
          have gap := prefix_gap hQ.valid hQ.stable hQ.free ry rx
            (pc.trans (List.dropLast_prefix Q)) hC.valid.base_len len
          obtain ⟨y',le,ry'⟩ := reach_rank rc rx
          rw [hasRankRaw_unique ry ry'] at gap
          exact absurd ((lt_add_one x).trans_le gap) (not_lt.mpr le)
        obtain ⟨m,pm,le⟩ := pick_exists ei outC
        obtain ⟨R,em,outR⟩ := pick_some pm
        refine ⟨.call m,R,i+1,em,.single ⟨m,em⟩,?_,fun b' hb => by
          rw [navStep,if_neg long,pick_mono hb pm]; rfl⟩
        obtain ⟨xs,wx⟩ := reach_walk rc
        rcases frozen hC (child_prefix em ei le) wx with pre|⟨ys,wy⟩
        · rw [prefix_drop pre outR]
          exact Reaches.refl _
        · exact walk_reach wy
    obtain ⟨s,R,b,e,tg,rq,stp⟩ := key
    obtain ⟨f,ms,hn⟩ := ih R tg (cstep_root h e) rq
    refine ⟨max f b + 1,s::ms,?_⟩
    rw [nav,if_neg dn,stp _ (by omega),Option.bind_some,e,Option.bind_some,
      nav_mono (le_max_left f b) hn]
    rfl

/-- **The navigator returns on every tape that has a name with cuts**, in the same root. -/
theorem nameFor_of_cut (g : Jumps T F) {i : CutAddr} (e : nameCut T i = some U) :
    ∃ fuel ms, nameFor T fuel i.1 U = some ms := by
  obtain ⟨Q,w,c,rfl⟩ := nameCut_iff.mp e
  have h := (rootAt g i.1).1
  obtain ⟨a,ra⟩ := h.ranked
  exact nav_complete c (raw_calls_accessible ra).transGen h (cwalk_reach h w)

/-- **… and on every tape that has a path-code name.** -/
theorem nameFor_complete (g : Jumps T F) {n c : ℕ} (e : nameChild T (n,c) = some U) :
    ∃ fuel ms, nameFor T fuel n U = some ms ∧ nameCut T (n,ms) = some U := by
  have e' : nameCut T (n,(pathOf c).map .call) = some U := by
    rw [nameCut_plain]
    exact e
  obtain ⟨fuel,ms,h⟩ := nameFor_of_cut g e'
  exact ⟨fuel,ms,h,nameFor_sound h⟩

theorem nameFor_mono {f f' n : ℕ} {ms : List Step} (l : f ≤ f')
    (h : nameFor T f n U = some ms) : nameFor T f' n U = some ms := nav_mono l h

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cwalk_walk
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameCut_plain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameCut_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.denotesC_code
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameCut_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.domainC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.spectrumC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cscan_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.comparisonC
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.cmpCut_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameFor_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nav_mono
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nav_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameFor_of_cut
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameFor_complete
