import LogicUnity.CrossRepo.RoadCrossRootTreeSyn

/-!
# CROSS-ROOT: an exact reader for the recursive class

`readT` searches the pieces of the tape. `readT_tree`: every answer comes from a tree.
`readT_complete`, `treeD_iff`: at each leaf budget it answers exactly on the described trees.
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
variable {U V X S : Pat} {D E : Desc} {i j n f K : ℕ} {o : Op} {c d : Cnf} {u v w : Expr}
variable {G : O → O} {z r p α β : O} {L : ℕ → Pat} {k k' : SKey} {b : Bool} {g : Pat → Option Desc}

/-! ## The search -/

/-- A step found in a word; `none` is the ε-step. -/
abbrev SCand := Option Cand

def SCand.key (x : SCand) : SKey := Option.map Cand.key x
def SCand.step : SCand → ℕ → Pat
  | none => epsStep
  | some x => Cand.step x

def SCand.has (X : Pat) : SCand → Bool
  | none => false
  | some x => decide (x.2.2.2.1 = X) || decide (x.2.2.2.2 = X)

/-- The search may be asked to use the rows `X` as a part or letter. -/
def wants (h : Option Pat) (t : Pat → Bool) : Bool := match h with
  | none => true
  | some X => t X

def splits : Option Pat → List (Option Pat × Option Pat)
  | none => [(none,none)]
  | some X => [(some X,none),(none,some X)]

/-- A step, alone or with a letter. -/
def atomT (n : ℕ) (g : Pat → Option Desc) (D : Desc) (h : Option Pat) (k : SKey) (x : SCand)
    (j : ℕ) (S : Pat) : Option Cnf :=
  if S = x.step j then if wants h (fun Y => x.has Y) = true then absorbS D k x.key [(none,0)] else none
  else
    let X := unl (j-3) (j-4+(x.step j).length) (S.drop (x.step j).length)
    if S = Product.placed x.step X j then
      (if wants h (fun Y => x.has Y || decide (X = Y)) = true then
        ((g X).bind asExpr).bind fun w => absorbS D k x.key [(some w,0)] else none).orElse fun _ =>
      if wants h (fun Y => x.has Y) = true then
        (smallG n X).bind fun f => absorbS D k x.key [(none,f)] else none else none

/-- Read consecutive pieces that start at the given slots. -/
def readSp (rec : Option Pat → ℕ → Pat → Option Cnf) : List ℕ → Option Pat → ℕ → Pat → Option Cnf
  | [], _, _, _ => none
  | [s], h, j, R => if s = j then rec h j R else none
  | s::s'::t, h, j, R => if s = j ∧ j ≤ s' ∧ s' ≤ j+R.length then (splits h).findSome? fun u =>
      (rec u.1 j (R.take (s'-j))).bind fun a =>
        (readSp rec (s'::t) u.2 s' (R.drop (s'-j))).map fun b => cnfAdd a b else none

/-- Read a word with a cut at the slot `a` of the given depth. -/
def rdA (rec : Option Pat → SKey → ℕ → Pat → Option Cnf) (cs : List SCand) (D : Desc) :
    ℕ → ℕ → Option Bool → Option Pat → SKey → ℕ → Pat → ℕ → Option Cnf
  | 0, _, _, _, _, _, _, _ => none
  | f+1, d, o, h, k, j, S, a =>
    (if o ≠ none ∧ d = 0 ∧ j ≤ a ∧ a ≤ j+S.length then (splits h).findSome? fun u =>
      (rec u.1 k j (S.take (a-j))).bind fun x => (rec u.2 k a (S.drop (a-j))).map fun y => cnfAdd x y
      else none).orElse fun _ =>
    ((List.range S.length).findSome? fun m => (splits h).findSome? fun u =>
      (rdA rec cs D f d o u.1 k j (S.take m) a).bind fun x =>
        (rec u.2 k (j+m) (S.drop m)).map fun y => cnfAdd x y).orElse fun _ =>
    (if o = none then none else (List.range S.length).findSome? fun m => (splits h).findSome? fun u =>
      (rec u.1 k j (S.take m)).bind fun x =>
        (rdA rec cs D f d (some false) u.2 k (j+m) (S.drop m) a).map fun y => cnfAdd x y).orElse fun _ =>
    if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then (cdn o d).bind fun d' =>
      cs.findSome? fun x => (rdA rec cs D f d' (some true) h x.key j S.dropLast a).bind fun c =>
        if c.isEmpty = true then none else absorbS D k x.key (cnfMulPow c nOne)
    else none

/-- Read a word with a cut at the slot `a`, of depth `d` and with `z` rows to it already. -/
def rdT (rec : Option Pat → SKey → ℕ → Pat → Option Cnf) (cs : List SCand) (D : Desc) :
    ℕ → ℕ → ℕ → Option Pat → SKey → ℕ → Pat → ℕ → Option Cnf
  | 0, _, _, _, _, _, _, _ => none
  | f+1, d, z, h, k, j, S, a =>
    ((List.range S.length).findSome? fun m => (splits h).findSome? fun u =>
      (rdT rec cs D f d z u.1 k j (S.take m) a).bind fun x =>
        (rec u.2 k (j+m) (S.drop m)).map fun y => cnfAdd x y).orElse fun _ =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      cs.findSome? fun x => ((if z = 0 then rdA rec cs D (f+1) d (some true) h x.key j S.dropLast a
        else none).orElse fun _ => rdT rec cs D f d z h x.key j S.dropLast a).bind fun c =>
        if c.isEmpty = true then none else absorbS D k x.key (cnfMulPow c nOne)
      else none).orElse fun _ =>
    (List.range S.length).findSome? fun q =>
      if S = S.take q ++ rowsTo a (j+q) (S.length-q-1+1) ∧ S.length-q-1+1 ≤ z then
        cs.findSome? fun x => (rdT rec cs D f d (z-(S.length-q-1+1)) h x.key j (S.take q) a).bind fun c =>
          if c.isEmpty = true then none else
            absorbS D k x.key (cnfMulPow c (rpN d (z-(S.length-q-1+1)+(S.length-q-1))))
      else none

/-- A closed row, with or without an interior pointer; `rec` reads the word inside. -/
def shutT (n : ℕ) (rec : Bool → Option Pat → SKey → ℕ → Pat → Option Cnf) (cs : List SCand) (D : Desc)
    (b : Bool) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) : Option Cnf :=
  cs.findSome? fun x => if b = true ∧ sameS k x.key = false then none else
    let fin := fun (c : Cnf) (f : NONote) =>
      if c.isEmpty = true then none else absorbS D k x.key (cnfMulPow c f)
    let T := S.dropLast
    let W := T.dropLast
    (if S = T ++ [nodeRow j (j+T.length)] then (rec false h x.key j T).bind fun c => fin c nOne
      else none).orElse fun _ =>
    (if T = W ++ [nodeRow j (j+W.length)] then
      (if S = T ++ [nodeRow (j+W.length) (j+W.length+1)] then
        (rec false h x.key j W).bind fun c => fin c omegaNote else none).orElse fun _ =>
      (List.range W.length).findSome? fun q =>
        if S = T ++ [nodeRow (j+q) (j+W.length+1)] then (splits h).findSome? fun t =>
          (rec false t.1 x.key j (W.take q)).bind fun a =>
            (rec false t.2 x.key (j+q) (W.drop q)).bind fun b => fin (cnfAdd a b) omegaNote
        else none
    else none).orElse fun _ =>
    ((List.range S.length).findSome? fun m =>
      let X := unl (j-3) (j-4+m) (S.drop m)
      if S = S.take m ++ relabel (j-3) (j-4+m) X then (smallG n X).bind fun f =>
        if f = 0 then none else (rec false h x.key j (S.take m)).bind fun c => fin c f
      else none).orElse fun _ =>
    let R := W.dropLast
    ((List.range R.length).findSome? fun q =>
      if T = R ++ [nodeRow (j+q) (j+R.length)] ++ [nodeRow j (j+R.length+1)] then
        (List.range (R.drop q).length).findSome? fun p =>
          if S = T ++ [nodeRow (j+q+p) (j+R.length+2)] then
            (splits h).findSome? fun t => (splits t.1).findSome? fun u =>
              (rec false u.1 x.key j (R.take q)).bind fun a =>
                (rec false u.2 x.key (j+q) ((R.drop q).take p)).bind fun b =>
                  (rec false t.2 x.key (j+q+p) ((R.drop q).drop p)).bind fun c =>
                    fin (cnfAdd (cnfAdd a b) c) towNote
          else none
      else none).orElse fun _ =>
    ((List.range S.length).findSome? fun q =>
      let g := (S.drop q).map fun r => r.1.getD 3 0
      if 3 ≤ g.length ∧ S = S.take q ++ zr g.dropLast (j+q) ++
          [nodeRow (g.getLastD 0) (j+q+(g.length-1))] then
        (readSp (fun h j S => rec false h x.key j S) (g.dropLast.reverse ++ [g.getLastD 0]) h j
          (S.take q)).bind fun c => fin c (towN (g.length-3))
      else none).orElse fun _ =>
    let a := (S.getLastD ([],0)).1.getD 3 0
    (List.range S.length).findSome? fun q =>
      let V := S.take q
      let v := S.length-q-1
      if S = V ++ rowsTo a (j+q) (v+1) then (List.range S.length).findSome? fun d =>
        (List.range S.length).findSome? fun z =>
          (rdT (rec false) cs D (q+1) d z h x.key j V a).bind fun c => fin c (rpN d (z+v))
      else none

/-- Read a word relative to the step `k`. With `b`, its last part must be in the step `k`. With
`h = some X`, the rows `X` must be a part or letter of it. -/
def wordT (n : ℕ) (g : Pat → Option Desc) (cs : List SCand) (D : Desc) :
    ℕ → Bool → Option Pat → SKey → ℕ → Pat → Option Cnf
  | 0, _, _, _, _, _ => none
  | f+1, b, h, k, j, S =>
    (cs.findSome? fun x => if b = true ∧ sameS k x.key = false then none else
      atomT n g D h k x j S).orElse fun _ =>
    (shutT n (wordT n g cs D f) cs D b h k j S).orElse fun _ =>
    (List.range S.length).findSome? fun m => (splits h).findSome? fun t =>
      (wordT n g cs D f false t.1 k j (S.take m)).bind fun a =>
        (wordT n g cs D f b t.2 k (j+m) (S.drop m)).map fun b => cnfAdd a b

/-- The rows that can be a part or a letter of the word. -/
def boundsT (cs : List SCand) (j : ℕ) (S : Pat) : List Pat :=
  (cs.flatMap fun x => match x with
    | none => []
    | some x => [x.2.2.2.1,x.2.2.2.2]) ++
  (List.range S.length).flatMap fun t => cs.flatMap fun x => (List.range (S.length+1)).map fun m =>
    unl (j+t-3) (j+t-4+(x.step (j+t)).length) ((S.drop (t+(x.step (j+t)).length)).take m)

def rowT (n : ℕ) (g : Pat → Option Desc) (o : Op) (D : Desc) (j : ℕ) (S : Pat) : Option Desc :=
  let cs : List SCand := none :: (cands g j S).map some
  (cs.findSome? fun x => (wordT n g cs D (S.length+1) (decide (o = .opn)) none x.key j S).bind
    (finS o x.key D)).orElse fun _ =>
  (boundsT cs j S).findSome? fun X => ((g X).bind asExpr).bind fun w =>
    if (cmpG D (pureD w) != .gt) = true then cs.findSome? fun x =>
      (if o = .opn then
        shutT n (wordT n g cs (pureD w) (S.length+1)) cs (pureD w) true (some X) x.key j S
      else wordT n g cs (pureD w) (S.length+1) false (some X) x.key j S).bind
        (finS o x.key (pureD w))
    else none

def readT (n : ℕ) : ℕ → Pat → Option Desc
  | 0, _ => none
  | k+1, U =>
    (leafG n U).orElse fun _ => (srcG U).orElse fun _ =>
    (if U = innRows (U.take (U.length-3)) then
      (readT n k (U.take (U.length-3))).map fun D => D.add [(none,omegaNote)] else none).orElse fun _ =>
    (List.range U.length).findSome? fun m => [Op.opn,Op.cls,Op.inn].findSome? fun o =>
      (cutOp o m U).bind fun S => (readT n k (U.take m)).bind fun D =>
        rowT n (readT n k) o D (slot (U.take m)) S

/-! ## Every answer comes from a tree -/

mutual
def Tr.At (n : ℕ) : Tr → Prop
  | .leaf _ m => m ≤ n
  | .src _ => True
  | .stub U => U.At n
  | .row _ U s w => U.At n ∧ s.At n ∧ w.At n
  | .big _ U X s w => U.At n ∧ X.At n ∧ s.At n ∧ w.At n
def Sp.At (n : ℕ) : Sp → Prop
  | .eps => True
  | .ins _ p q => p.At n ∧ q.At n
def Wd.At (n : ℕ) : Wd → Prop
  | .one s => s.At n
  | .put s X => s.At n ∧ X.At n
  | .sm s _ m => s.At n ∧ m ≤ n
  | .cat a b => a.At n ∧ b.At n
  | .cap s a => s.At n ∧ a.At n
  | .inn s a => s.At n ∧ a.At n
  | .ptr s a b => s.At n ∧ a.At n ∧ b.At n
  | .ovr s a _ m => s.At n ∧ a.At n ∧ m ≤ n
  | .nst s a b c => s.At n ∧ a.At n ∧ b.At n ∧ c.At n
  | .hi s w _ => s.At n ∧ w.At n
  | .mk s w _ _ => s.At n ∧ w.At n
end

def TreesT (n : ℕ) (g : Pat → Option Desc) : Prop :=
  ∀ U D, g U = some D → ∃ s : Tr, s.At n ∧ s.rows = U ∧ s.desc = some D

def StepOK (n : ℕ) (x : SCand) : Prop :=
  ∃ s : Sp, s.At n ∧ s.step = x.step ∧ s.key = some x.key ∧ ∀ X, s.has X = x.has X

theorem step_none : StepOK n none :=
  ⟨.eps,by rw [Sp.At]; trivial,by rw [Sp.step]; rfl,by rw [Sp.key]; rfl,fun _ => rfl⟩

theorem cand_ok (tg : TreesT n g) {x : Cand} (h : x ∈ cands g j S) : StepOK n (some x) := by
  simp only [cands,List.mem_flatMap,List.mem_filterMap] at h
  obtain ⟨_,_,i,_,_,_,_,_,h⟩ := h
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
  refine ⟨.ins i sp sq,by rw [Sp.At]; exact ⟨ap,aq⟩,by rw [Sp.step,ep,eq]; rfl,?_,
    fun Y => by rw [Sp.has,ep,eq]; rfl⟩
  rw [Sp.key,dp,dq,Option.bind_some,hu,Option.bind_some,Option.bind_some,hv]
  rfl

theorem steps_ok (tg : TreesT n g) :
    ∀ x ∈ (none :: (cands g j S).map some : List SCand), StepOK n x := by
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact step_none
  · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact cand_ok tg hy

theorem want_split {ι : Type} {q : Bool} {y : Option ι} {t : ι}
    (h : (if q = true then y else none) = some t) : q = true ∧ y = some t := by
  split at h
  next e => exact ⟨e,h⟩
  next => cases h

theorem atomT_tree (tg : TreesT n g) {h : Option Pat} {x : SCand} (hx : StepOK n x)
    (h1 : atomT n g D h k x j S = some c) : ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧
      e.fin k = sameS k x.key ∧ wants h (fun X => e.has X) = true := by
  obtain ⟨s,as,es,ks,hs⟩ := hx
  unfold atomT at h1
  split at h1
  next e =>
    obtain ⟨q,h1⟩ := want_split h1
    exact ⟨.one s,by rw [Wd.At]; exact as,by rw [Wd.den,es]; exact e.symm,by
      rw [Wd.inc,ks]; exact h1,by rw [Wd.fin,key_fin ks],by simp only [Wd.has,hs]; exact q⟩
  dsimp only at h1
  split at h1
  swap
  · cases h1
  next e =>
  rcases orElse_split h1 with h1|h1
  · obtain ⟨q,h1⟩ := want_split h1
    obtain ⟨w,hw,h1⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨Dx,hD,hw⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨t,at',et,dt⟩ := tg _ _ hD
    refine ⟨.put s t,by rw [Wd.At]; exact ⟨as,at'⟩,by rw [Wd.den,es,et]; exact e.symm,?_,by
      rw [Wd.fin,key_fin ks],by simp only [Wd.has,hs,et]; exact q⟩
    rw [Wd.inc,ks,dt,Option.bind_some,Option.bind_some,hw]; exact h1
  · obtain ⟨q,h1⟩ := want_split h1
    obtain ⟨f,hf,h1⟩ := Option.bind_eq_some_iff.mp h1
    refine ⟨.sm s (unl (j-3) (j-4+(x.step j).length) (S.drop (x.step j).length)) n,by
      rw [Wd.At]; exact ⟨as,le_rfl⟩,by rw [Wd.den,es]; exact e.symm,?_,by
      rw [Wd.fin,key_fin ks],by simp only [Wd.has,hs]; exact q⟩
    rw [Wd.inc,ks,Option.bind_some,hf]; exact h1

theorem wants_split {h : Option Pat} {t : Option Pat × Option Pat} (m : t ∈ splits h)
    {p q : Pat → Bool} (a : wants t.1 p = true) (b : wants t.2 q = true) :
    wants h (fun X => p X || q X) = true := by
  cases h with
  | none => rfl
  | some X =>
    rcases List.mem_cons.mp m with rfl|m
    · exact Bool.or_eq_true_iff.mpr (.inl a)
    · obtain rfl := List.mem_singleton.mp m
      exact Bool.or_eq_true_iff.mpr (.inr b)

theorem splits_of {h : Option Pat} {p q : Pat → Bool} (a : wants h (fun X => p X || q X) = true) :
    ∃ t ∈ splits h, wants t.1 p = true ∧ wants t.2 q = true := by
  cases h with
  | none => exact ⟨_,List.mem_singleton_self _,rfl,rfl⟩
  | some X =>
    rcases Bool.or_eq_true_iff.mp a with a|a
    · exact ⟨_,List.mem_cons_self,a,rfl⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _),rfl,a⟩

theorem guard_split {ι : Type} {x : SKey} {y : Option ι} {t : ι}
    (h : (if b = true ∧ sameS k x = false then none else y) = some t) :
    y = some t ∧ (b = true → sameS k x = true) := by
  split at h
  · cases h
  next q =>
    refine ⟨h,fun hb => ?_⟩
    cases e : sameS k x with
    | true => rfl
    | false => exact absurd ⟨hb,e⟩ q

theorem guard_pass {ι : Type} {x : SKey} {y : Option ι} (h : b = true → sameS k x = true) :
    (if b = true ∧ sameS k x = false then none else y) = y := by
  refine if_neg fun q => ?_
  rw [h q.1] at q
  exact Bool.noConfusion q.2

theorem take_len {m : ℕ} (h : m ∈ List.range S.length) : (S.take m).length = m := by
  rw [List.length_take]; exact min_eq_left (List.mem_range.mp h).le

theorem readSp_tree {rec : Option Pat → ℕ → Pat → Option Cnf} {k : SKey}
    (hr : ∀ q j S {c : Cnf}, rec q j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true) :
    ∀ (fl : List ℕ) (q : Option Pat) (j : ℕ) (R : Pat) {c : Cnf}, readSp rec fl q j R = some c →
      ∃ e : Wd, e.At n ∧ e.den j = R ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true ∧
        fl.length ≤ e.wide+1 ∧ fl = flA e.parts (fl.length-1) j
  | [], _, _, _, _, h => by cases h
  | [s], q, j, R, c, h => by
    rw [readSp] at h
    split at h
    swap
    · cases h
    next e =>
    obtain ⟨x,a,b,d,w⟩ := hr _ _ _ h
    exact ⟨x,a,b,d,w,by simp,by rw [e]; rfl⟩
  | s::s'::t, q, j, R, c, h => by
    rw [readSp] at h
    split at h
    swap
    · cases h
    next g =>
    obtain ⟨g1,g2,g3⟩ := g
    obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨x,ax,dx,ix,wx⟩ := hr _ _ _ h1
    obtain ⟨y,ay,dy,iy,wy,ly,fy⟩ := readSp_tree hr (s'::t) u.2 s' _ h2
    have lx : j+(x.den j).length = s' := by
      rw [dx,List.length_take,min_eq_left (by omega)]; omega
    refine ⟨.cat x y,by rw [Wd.At]; exact ⟨ax,ay⟩,?_,by rw [Wd.inc,ix,iy]; rfl,
      by simp only [Wd.has]; exact wants_split hu wx wy,?_,?_⟩
    · rw [Wd.den,two,lx,dx,dy,List.take_append_drop]
    · rw [List.length_cons,Wd.wide]; exact Nat.succ_le_succ ly
    · have e1 : (fun i => (Wd.cat x y).parts (i+1)) = y.parts := by funext i; rw [Wd.parts]
      have l1 : (s::s'::t).length-1 = ((s'::t).length-1)+1 := by simp
      rw [l1,flA,e1,Wd.parts,lx,← fy,g1]

theorem rdA_tree {rec : Option Pat → SKey → ℕ → Pat → Option Cnf} {cs : List SCand}
    (hc : ∀ x ∈ cs, StepOK n x) (hr : ∀ q k j S {c : Cnf}, rec q k j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true) :
    ∀ (f d : ℕ) (o : Option Bool) (q : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ) {c : Cnf},
      rdA rec cs D f d o q k j S a = some c → ∃ (e : Wd) (p : List Dir), e.At n ∧ e.den j = S ∧
        e.inc D k = some c ∧ wants q (fun X => e.has X) = true ∧ e.dG p o = some d ∧ e.mkpos p j = a
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | f+1, d, o, q, k, j, S, a, c, h => by
    rw [rdA] at h
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next g =>
      obtain ⟨g0,g1,g2,g3⟩ := g
      obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,dx,ix,wx⟩ := hr _ _ _ _ h1
      obtain ⟨y,ay,dy,iy,wy⟩ := hr _ _ _ _ h2
      have lx : j+(x.den j).length = a := by
        rw [dx,List.length_take,min_eq_left (by omega)]; omega
      refine ⟨.cat x y,[],by rw [Wd.At]; exact ⟨ax,ay⟩,by
        rw [Wd.den,two,lx,dx,dy,List.take_append_drop],by rw [Wd.inc,ix,iy]; rfl,
        by simp only [Wd.has]; exact wants_split hu wx wy,?_,by rw [Wd.mkpos,lx]⟩
      cases o with
      | none => exact absurd rfl g0
      | some o => rw [Wd.dG,Wd.dep,g1]
    rcases orElse_split h with h|h
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,p,ax,dx,ix,wx,px,sx⟩ := rdA_tree hc hr f _ _ _ _ _ _ _ h1
      obtain ⟨y,ay,dy,iy,wy⟩ := hr _ _ _ _ h2
      exact ⟨.cat x y,.l::p,by rw [Wd.At]; exact ⟨ax,ay⟩,by
        rw [Wd.den,two,dx,take_len hm,dy,List.take_append_drop],by rw [Wd.inc,ix,iy]; rfl,
        by simp only [Wd.has]; exact wants_split hu wx wy,by rw [Wd.dG_l]; exact px,by
          rw [Wd.mkpos]; exact sx⟩
    rcases orElse_split h with h|h
    · split at h
      · cases h
      next g0 =>
      obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,dx,ix,wx⟩ := hr _ _ _ _ h1
      obtain ⟨y,p,ay,dy,iy,wy,py,sy⟩ := rdA_tree hc hr f _ _ _ _ _ _ _ h2
      cases o with
      | none => exact absurd rfl g0
      | some o =>
      exact ⟨.cat x y,.r::p,by rw [Wd.At]; exact ⟨ax,ay⟩,by
        rw [Wd.den,two,dx,take_len hm,dy,List.take_append_drop],by rw [Wd.inc,ix,iy]; rfl,
        by simp only [Wd.has]; exact wants_split hu wx wy,by rw [Wd.dG_r]; exact py,by
          rw [Wd.mkpos,dx,take_len hm]; exact sy⟩
    · split at h
      swap
      · cases h
      next er =>
      obtain ⟨d',hd,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,as,es,ks,_⟩ := hc x hx
      obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdA_tree hc hr f _ _ _ _ _ _ _ h1
      exact ⟨.cap s w,.c::p,by rw [Wd.At]; exact ⟨as,aw⟩,by rw [Wd.den,capStep,dw]; exact er.symm,by
        rw [Wd.inc,ks,Option.bind_some,iw]; exact h,by simp only [Wd.has]; exact ww,
        (Wd.dG_c s w p o).mpr ⟨d',hd,pw⟩,by rw [Wd.mkpos]; exact sw⟩

theorem rdT_tree {rec : Option Pat → SKey → ℕ → Pat → Option Cnf} {cs : List SCand}
    (hc : ∀ x ∈ cs, StepOK n x) (hr : ∀ q k j S {c : Cnf}, rec q k j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true) :
    ∀ (f d z : ℕ) (q : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ) {c : Cnf},
      rdT rec cs D f d z q k j S a = some c → ∃ (e : Wd) (p : List Dir), e.At n ∧ e.den j = S ∧
        e.inc D k = some c ∧ wants q (fun X => e.has X) = true ∧ e.dS p = some (d,z) ∧ e.mkpos p j = a
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | f+1, d, z, q, k, j, S, a, c, h => by
    rw [rdT] at h
    rcases orElse_split h with h|h
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c2,h2,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,p,ax,dx,ix,wx,px,sx⟩ := rdT_tree hc hr f _ _ _ _ _ _ _ h1
      obtain ⟨y,ay,dy,iy,wy⟩ := hr _ _ _ _ h2
      exact ⟨.cat x y,.l::p,by rw [Wd.At]; exact ⟨ax,ay⟩,by
        rw [Wd.den,two,dx,take_len hm,dy,List.take_append_drop],by rw [Wd.inc,ix,iy]; rfl,
        by simp only [Wd.has]; exact wants_split hu wx wy,by rw [Wd.dS]; exact px,by
          rw [Wd.mkpos]; exact sx⟩
    rcases orElse_split h with h|h
    · split at h
      swap
      · cases h
      next er =>
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,as,es,ks,_⟩ := hc x hx
      have r : ∃ (w : Wd) (p : List Dir), w.At n ∧ w.den j = S.dropLast ∧ w.inc D x.key = some c1 ∧
          wants q (fun X => w.has X) = true ∧ (Wd.cap s w).dS (.c::p) = some (d,z) ∧ w.mkpos p j = a := by
        rcases orElse_split h1 with h1|h1
        · split at h1
          swap
          · cases h1
          next z0 =>
          obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdA_tree hc hr _ _ _ _ _ _ _ _ h1
          exact ⟨w,p,aw,dw,iw,ww,Wd.dS_cap.mpr (.inl ⟨pw,z0⟩),sw⟩
        · obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdT_tree hc hr f _ _ _ _ _ _ _ h1
          exact ⟨w,p,aw,dw,iw,ww,Wd.dS_cap.mpr (.inr pw),sw⟩
      obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := r
      exact ⟨.cap s w,.c::p,by rw [Wd.At]; exact ⟨as,aw⟩,by rw [Wd.den,capStep,dw]; exact er.symm,by
        rw [Wd.inc,ks,Option.bind_some,iw]; exact h,by simp only [Wd.has]; exact ww,pw,by
          rw [Wd.mkpos]; exact sw⟩
    · obtain ⟨y,hy,h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      swap
      · cases h
      next er =>
      obtain ⟨er,zl⟩ := er
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,as,es,ks,_⟩ := hc x hx
      obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdT_tree hc hr f _ _ _ _ _ _ _ h1
      refine ⟨.mk s w p (S.length-y-1),[.s],by rw [Wd.At]; exact ⟨as,aw⟩,by
        rw [Wd.mk_den pw,dw,sw,take_len hy]; exact er.symm,?_,by simp only [Wd.has]; exact ww,by
          rw [Wd.dS,pw]
          simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
          omega,by rw [Wd.mkpos]; exact sw⟩
      rw [Wd.inc,pw,Option.bind_some,ks,Option.bind_some,iw]
      exact h

theorem cut3 (R : Pat) (q p : ℕ) (r1 r2 r3 : Pat) :
    R.take q ++ (R.drop q).take p ++ ((R.drop q).drop p ++ r1 ++ r2) ++ r3 = R ++ r1 ++ r2 ++ r3 := by
  have t : R.take q ++ ((R.drop q).take p ++ (R.drop q).drop p) = R := by
    rw [List.take_append_drop,List.take_append_drop]
  conv_rhs => rw [← t]
  simp only [List.append_assoc]

theorem shutT_tree {rec : Bool → Option Pat → SKey → ℕ → Pat → Option Cnf} {cs : List SCand}
    {qq : Option Pat} (hc : ∀ x ∈ cs, StepOK n x)
    (hr : ∀ q k j S {c : Cnf}, rec false q k j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ wants q (fun X => e.has X) = true)
    (h : shutT n rec cs D b qq k j S = some c) :
    ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ (b = true → e.fin k = true) ∧
      wants qq (fun X => e.has X) = true ∧ e.shut = true := by
  obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨h,q⟩ := guard_split h
  obtain ⟨s,as,es,ks,_⟩ := hc x hx
  dsimp only at h
  rcases orElse_split h with h|h
  · split at h
    swap
    · cases h
    next er =>
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,aa,da,ia,wa⟩ := hr _ _ _ _ hw
    refine ⟨.cap s a,by rw [Wd.At]; exact ⟨as,aa⟩,by rw [Wd.den,capStep,da]; exact er.symm,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,by simp only [Wd.has]; exact wa,rfl⟩
    rw [Wd.inc,ks,Option.bind_some,ia]; exact h
  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
  rcases orElse_split h with h|h
  swap
  · obtain ⟨y,hy,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next er =>
    obtain ⟨d,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨z,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,p,aw,dw,iw,ww,pw,sw⟩ := rdT_tree hc (fun q k j S {c} h => hr q k j S h) _ _ _ _ _ _ _ _ hw
    refine ⟨.mk s w p (S.length-y-1),by rw [Wd.At]; exact ⟨as,aw⟩,by
      rw [Wd.mk_den pw,dw,sw,take_len hy]; exact er.symm,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,by simp only [Wd.has]; exact ww,rfl⟩
    rw [Wd.inc,pw,Option.bind_some,ks,Option.bind_some,iw]
    exact h
  · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next er =>
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,aw,dw,iw,ww,lw,fw⟩ := readSp_tree (k:=x.key) (fun q j S {c} h => hr q x.key j S h) _ _ _ _ hw
    generalize hg : (S.drop m).map (fun r => r.1.getD 3 0) = g at h lw fw er
    obtain ⟨l3,er⟩ := er
    have ll : (g.dropLast.reverse ++ [g.getLastD 0]).length = g.length := by
      simp only [List.length_append,List.length_reverse,List.length_dropLast,List.length_singleton]
      omega
    rw [ll] at lw fw
    have wd : (g.length-3)+2 ≤ w.wide := by omega
    rw [show g.length-1 = (g.length-3+1)+1 by omega,flA_snoc] at fw
    obtain ⟨f1,f2⟩ := List.append_inj' fw rfl
    have f2 := List.singleton_inj.mp f2
    refine ⟨.hi s w (g.length-3),by rw [Wd.At]; exact ⟨as,aw⟩,?_,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,by simp only [Wd.has]; exact ww,rfl⟩
    · rw [Wd.hi_den wd,dw,take_len hm,← f1,List.reverse_reverse,
        show g.length-3+2 = g.length-3+1+1 by omega,← f2,
        show g.length-3+1+1 = g.length-1 by omega]
      exact er.symm
    · split at h
      · cases h
      next ne =>
      rw [Wd.inc,ks,Option.bind_some,iw,Option.bind_some,if_neg (not_or.mpr ⟨ne,not_not.mpr wd⟩)]
      exact h
  · obtain ⟨q1,hq,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next eT =>
    obtain ⟨p,hp,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next er =>
    obtain ⟨t,ht,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u,hu,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c3,h3,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,aa,da,ia,wa⟩ := hr _ _ _ _ h1
    obtain ⟨a',aa',da',ia',wa'⟩ := hr _ _ _ _ h2
    obtain ⟨a2,aa2,da2,ia2,wa2⟩ := hr _ _ _ _ h3
    have l1 := take_len hq
    have l2 := take_len hp
    refine ⟨.nst s a a' a2,by rw [Wd.At]; exact ⟨as,aa,aa',aa2⟩,?_,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,
      by simp only [Wd.has]; exact wants_split ht (wants_split hu wa wa') wa2,rfl⟩
    · have l3 : j+q1+p+(((S.dropLast.dropLast.dropLast).drop q1).drop p).length =
          j+(S.dropLast.dropLast.dropLast).length := by
        rw [List.length_drop,List.length_drop]
        have := List.mem_range.mp hq
        have := List.mem_range.mp hp
        rw [List.length_drop] at this
        omega
      rw [Wd.den,nestS]
      simp only [da,l1,da',l2,da2,l3]
      rw [cut3]
      exact (er.trans (congrArg (· ++ [_]) eT)).symm
    · rw [Wd.inc,ks,Option.bind_some,ia,Option.bind_some,ia',Option.bind_some,ia2]; exact h
  · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next er =>
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next f0 =>
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,aa,da,ia,wa⟩ := hr _ _ _ _ hw
    refine ⟨.ovr s a (unl (j-3) (j-4+m) (S.drop m)) n,by rw [Wd.At]; exact ⟨as,aa,le_rfl⟩,by
      rw [Wd.den,Product.placed,da,take_len hm]; exact er.symm,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,by simp only [Wd.has]; exact wa,rfl⟩
    split at h
    · cases h
    next ne =>
    rw [Wd.inc,ks,Option.bind_some,ia,Option.bind_some,hf,Option.bind_some,
      if_neg (not_or.mpr ⟨ne,f0⟩)]
    exact h
  split at h
  swap
  · cases h
  next eT =>
  rcases orElse_split h with h|h
  · split at h
    swap
    · cases h
    next er =>
    obtain ⟨c',hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,aa,da,ia,wa⟩ := hr _ _ _ _ hw
    refine ⟨.inn s a,by rw [Wd.At]; exact ⟨as,aa⟩,by
      rw [Wd.den,innStep,capStep,da,← eT]; exact er.symm,?_,
      fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,by simp only [Wd.has]; exact wa,rfl⟩
    rw [Wd.inc,ks,Option.bind_some,ia]; exact h
  obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  next er =>
  obtain ⟨t,ht,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨c1,h1,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c2,h2,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,aa,da,ia,wa⟩ := hr _ _ _ _ h1
  obtain ⟨a',aa',da',ia',wa'⟩ := hr _ _ _ _ h2
  have l := take_len hm
  refine ⟨.ptr s a a',by rw [Wd.At]; exact ⟨as,aa,aa'⟩,?_,?_,
    fun hb => by rw [Wd.fin,key_fin ks]; exact q hb,
    by simp only [Wd.has]; exact wants_split ht wa wa',rfl⟩
  · rw [Wd.den,ptrStep,capStep,two,da,l,da',List.take_append_drop,← eT]; exact er.symm
  · rw [Wd.inc,ks,Option.bind_some,ia,Option.bind_some,ia']; exact h

theorem wordT_tree (tg : TreesT n g) {cs : List SCand} (hc : ∀ x ∈ cs, StepOK n x) :
    ∀ f b q k j S {c : Cnf}, wordT n g cs D f b q k j S = some c →
      ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧ (b = true → e.fin k = true) ∧
        wants q (fun X => e.has X) = true
  | 0, _, _, _, _, _, _, h => by cases h
  | f+1, b, qq, k, j, S, c, h => by
    rw [wordT] at h
    rcases orElse_split h with h|h
    · obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨h,q⟩ := guard_split h
      obtain ⟨e,ae,de,ie,fe,we⟩ := atomT_tree tg (hc x hx) h
      exact ⟨e,ae,de,ie,fun hb => fe.trans (q hb),we⟩
    rcases orElse_split h with h|h
    · obtain ⟨e,ae,de,ie,fe,we,_⟩ := shutT_tree hc (fun q k j S c h => by
        obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
        exact ⟨e,a,d,i,w⟩) h
      exact ⟨e,ae,de,ie,fe,we⟩
    · obtain ⟨m,hm,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨t,ht,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b',hb,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨x,ax,hx,ix,_,wx⟩ := wordT_tree tg hc f _ _ _ _ _ ha
      obtain ⟨y,ay,hy,iy,fy,wy⟩ := wordT_tree tg hc f _ _ _ _ _ hb
      refine ⟨.cat x y,by rw [Wd.At]; exact ⟨ax,ay⟩,?_,by rw [Wd.inc,ix,iy]; rfl,
        fun hb => by rw [Wd.fin]; exact fy hb,by simp only [Wd.has]; exact wants_split ht wx wy⟩
      have l : (S.take m).length = m := by
        rw [List.length_take]; exact min_eq_left (List.mem_range.mp hm).le
      rw [Wd.den,two,hx,l,hy,List.take_append_drop]

theorem readT_tree (n : ℕ) : ∀ k, TreesT n (readT n k)
  | 0, _, _, h => by cases h
  | k+1, U, D, h => by
    have ih := readT_tree n k
    rw [readT] at h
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
    obtain ⟨o,_,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨S,hS,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    have eU := cutOp_some hS
    obtain ⟨B,aB,eB,dB⟩ := ih _ _ hE
    unfold rowT at h
    dsimp only at h
    rcases orElse_split h with h|h
    swap
    · obtain ⟨X,_,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨le,h⟩ := want_split h
      obtain ⟨Dx,hX,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨t,at',et,dt⟩ := ih _ _ hX
      obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨s,as,es,ks,_⟩ := steps_ok ih x hx
      obtain ⟨e,ae,de,ie,ho,we⟩ : ∃ e : Wd, e.At n ∧ e.den (slot (U.take m)) = S ∧
          e.inc (pureD w) x.key = some c ∧ (o ≠ .opn ∨ e.shut = true ∧ e.fin x.key = true) ∧
          e.has X = true := by
        split at hc
        · obtain ⟨e,ae,de,ie,fe,we,sh⟩ := shutT_tree (steps_ok ih) (fun q k j S c h => by
            obtain ⟨e,a,d,i,_,w⟩ := wordT_tree ih (steps_ok ih) _ _ _ _ _ _ h
            exact ⟨e,a,d,i,w⟩) hc
          exact ⟨e,ae,de,ie,.inr ⟨sh,fe rfl⟩,we⟩
        next ho =>
          obtain ⟨e,ae,de,ie,_,we⟩ := wordT_tree ih (steps_ok ih) _ _ _ _ _ _ hc
          exact ⟨e,ae,de,ie,.inl ho,we⟩
      refine ⟨.big o B t s e,by rw [Tr.At]; exact ⟨aB,at',as,ae⟩,by rw [Tr.rows,eB,de]; exact eU,?_⟩
      rw [Tr.desc,dB,dt,Option.bind_some,Option.bind_some,hw,Option.bind_some,ks,Option.bind_some,
        ie,Option.bind_some,if_pos ⟨ho,by rw [et]; exact we,le⟩]
      exact h
    obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,as,es,ks,_⟩ := steps_ok ih x hx
    obtain ⟨e,ae,de,ie,fe,_⟩ := wordT_tree ih (steps_ok ih) _ _ _ _ _ _ hc
    refine ⟨.row o B s e,by rw [Tr.At]; exact ⟨aB,as,ae⟩,by rw [Tr.rows,eB,de]; exact eU,?_⟩
    rw [Tr.desc,dB,Option.bind_some,ks,Option.bind_some,ie,Option.bind_some,if_neg ?_]
    · exact h
    · rintro ⟨ho,q⟩
      rw [fe (decide_eq_true ho)] at q
      cases q

/-! ## Steps and lengths -/

def Wd.atoms : Wd → List Sp
  | .one s => [s]
  | .put s _ => [s]
  | .sm s _ _ => [s]
  | .cat a b => a.atoms ++ b.atoms
  | .cap _ a => a.atoms
  | .inn _ a => a.atoms
  | .ptr _ a b => a.atoms ++ b.atoms
  | .ovr _ a _ _ => a.atoms
  | .nst _ a b c => (a.atoms ++ b.atoms) ++ c.atoms
  | .hi _ w _ => w.atoms
  | .mk _ w _ _ => w.atoms

theorem Sp.pos (s : Sp) (j : ℕ) : 0 < (s.step j).length := by
  cases s with
  | eps => rw [Sp.step]; exact Nat.succ_pos _
  | ins i p q => rw [Sp.step]; exact stp_pos i p.rows q.rows j

theorem Wd.pos : ∀ (e : Wd) (j : ℕ), 0 < (e.den j).length
  | .one s, j => by rw [Wd.den]; exact s.pos j
  | .put s X, j => by
    rw [Wd.den,Product.placed,List.length_append]; exact Nat.add_pos_left (s.pos j) _
  | .sm s X _, j => by
    rw [Wd.den,Product.placed,List.length_append]; exact Nat.add_pos_left (s.pos j) _
  | .cat a b, j => by
    rw [Wd.den,two,List.length_append]; exact Nat.add_pos_left (a.pos j) _
  | .cap _ a, j => by rw [Wd.den,capStep,List.length_append]; exact Nat.succ_pos _
  | .inn _ a, j => by rw [Wd.den,innStep,List.length_append]; exact Nat.succ_pos _
  | .ptr _ a b, j => by rw [Wd.den,ptrStep,List.length_append]; exact Nat.succ_pos _
  | .ovr _ a X _, j => by
    rw [Wd.den,Product.placed,List.length_append]; exact Nat.add_pos_left (a.pos j) _
  | .nst _ a b c, j => by rw [Wd.den,nestS,List.length_append]; exact Nat.succ_pos _
  | .mk s w p v, j => by
    obtain ⟨Z,e⟩ := Wd.mk_ext s w p v j
    rw [e,List.length_append]; exact Nat.add_pos_left (w.pos j) _
  | .hi s w N, j => by
    obtain ⟨Z,e⟩ := Wd.hi_ext s w N j
    rw [e,List.length_append]; exact Nat.add_pos_left (w.pos j) _

theorem absorbS_ne (gk : KGoodS k) (g' : KGoodS k') (h : absorbS D k k' c = some d)
    (ne : d.isEmpty ≠ true) : k' = k := by
  cases k with
  | none => cases k' with
    | none => rfl
    | some k' => cases h
  | some k => cases k' with
    | none =>
      change (if lowLead D k.2.1 k.2.2 c = true then some [] else none) = some d at h
      split at h
      · obtain rfl := Option.some.inj h; exact absurd rfl ne
      · cases h
    | some k' =>
      have h : absorb D k k' c = some d := h
      unfold absorb at h
      split at h
      next s => rw [sameK_eq gk g' s]
      split at h
      · obtain rfl := Option.some.inj h; exact absurd rfl ne
      · cases h

/-- A word with a nonzero sum contains the step. -/
theorem Wd.occ : ∀ (e : Wd) {k : SKey} {c : Cnf}, KGoodS k → e.inc D k = some c →
    c.isEmpty ≠ true → ∃ s ∈ e.atoms, s.key = some k
  | .one s, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact ⟨s,List.mem_singleton_self _,hk⟩
  | .put s X, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact ⟨s,List.mem_singleton_self _,hk⟩
  | .sm s X _, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact ⟨s,List.mem_singleton_self _,hk⟩
  | .cat a b, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases ea : x.isEmpty = true
    · by_cases eb : y.isEmpty = true
      · rw [List.isEmpty_iff] at ea eb
        subst ea eb
        exact absurd rfl ne
      · obtain ⟨t,m,e⟩ := Wd.occ b gk hy eb
        exact ⟨t,List.mem_append_right _ m,e⟩
    · obtain ⟨t,m,e⟩ := Wd.occ a gk hx ea
      exact ⟨t,List.mem_append_left _ m,e⟩
  | .cap s a, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ a gk hc ne'
  | .inn s a, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ a gk hc ne'
  | .ovr s a X n, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ a gk hc (not_or.mp ne').1
  | .nst s a b d, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    by_cases ea : x.isEmpty = true
    · by_cases eb : y.isEmpty = true
      · by_cases ec : z.isEmpty = true
        · rw [List.isEmpty_iff] at ea eb ec
          subst ea eb ec
          exact absurd rfl ne'
        · obtain ⟨t,m,e⟩ := Wd.occ d gk hz ec
          exact ⟨t,List.mem_append_right _ m,e⟩
      · obtain ⟨t,m,e⟩ := Wd.occ b gk hy eb
        exact ⟨t,List.mem_append_left _ (List.mem_append_right _ m),e⟩
    · obtain ⟨t,m,e⟩ := Wd.occ a gk hx ea
      exact ⟨t,List.mem_append_left _ (List.mem_append_left _ m),e⟩
  | .mk s w p v, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ w gk hc ne'
  | .hi s w N, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    exact Wd.occ w gk hc (not_or.mp ne').1
  | .ptr s a b, k, c, gk, h, ne => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne' =>
    obtain rfl := absorbS_ne gk (s.jumps hk).1 h ne
    by_cases ea : x.isEmpty = true
    · by_cases eb : y.isEmpty = true
      · rw [List.isEmpty_iff] at ea eb
        subst ea eb
        exact absurd rfl ne'
      · obtain ⟨t,m,e⟩ := Wd.occ b gk hy eb
        exact ⟨t,List.mem_append_right _ m,e⟩
    · obtain ⟨t,m,e⟩ := Wd.occ a gk hx ea
      exact ⟨t,List.mem_append_left _ m,e⟩

/-- Rows found in one of the three words are found in the nested pointer row. -/
theorem nest_rows {A B C : ℕ → Pat} (X : Unit → ℕ → Pat) {p q r : Prop}
    (a : p → ∀ j, ∃ L R, L ++ X () (j+L.length) ++ R = A j)
    (b : q → ∀ j, ∃ L R, L ++ X () (j+L.length) ++ R = B j)
    (c : r → ∀ j, ∃ L R, L ++ X () (j+L.length) ++ R = C j) (h : (p ∨ q) ∨ r) (j : ℕ) :
    ∃ L R, L ++ X () (j+L.length) ++ R = nestS A B C j := by
  simp only [nestS]
  rcases h with (h|h)|h
  · obtain ⟨L,R,e⟩ := a h j
    refine ⟨L,?_,?_⟩
    swap
    · rw [← e]; simp only [List.append_assoc]; rfl
  · obtain ⟨L,R,e⟩ := b h (j+(A j).length)
    refine ⟨A j ++ L,?_,?_⟩
    swap
    · rw [← e,List.length_append,← Nat.add_assoc]; simp only [List.append_assoc]; rfl
  · obtain ⟨L,R,e⟩ := c h (j+(A j).length+(B (j+(A j).length)).length)
    refine ⟨A j ++ (B (j+(A j).length) ++ L),?_,?_⟩
    swap
    · rw [← e,List.length_append,List.length_append,← Nat.add_assoc,← Nat.add_assoc]
      simp only [List.append_assoc]; rfl

theorem Wd.occ_rows : ∀ (e : Wd) {s : Sp}, s ∈ e.atoms → ∀ j, ∃ A R,
    A ++ s.step (j+A.length) ++ R = e.den j
  | .one s, t, h, j => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],[],by rw [Wd.den]; simp⟩
  | .put s X, t, h, j => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],_,by rw [Wd.den]; rfl⟩
  | .sm s X _, t, h, j => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨[],_,by rw [Wd.den]; rfl⟩
  | .cat a b, x, h, j => by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨A,R,e⟩ := Wd.occ_rows a h j
      exact ⟨A,R ++ b.den (j+(a.den j).length),by rw [Wd.den,two,← List.append_assoc,e]⟩
    · obtain ⟨A,R,e⟩ := Wd.occ_rows b h (j+(a.den j).length)
      refine ⟨a.den j ++ A,R,?_⟩
      rw [Wd.den,two,← e,List.length_append,← add_assoc]
      simp only [List.append_assoc]
  | .cap _ a, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows a h j
    exact ⟨A,R ++ [nodeRow j (j+(a.den j).length)],by rw [Wd.den,capStep,← List.append_assoc,e]⟩
  | .inn _ a, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows a h j
    exact ⟨A,R ++ ([nodeRow j (j+(a.den j).length)] ++ [_]),by
      rw [Wd.den,innStep,capStep,← List.append_assoc,e,← List.append_assoc]⟩
  | .ovr _ a X _, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows a h j
    exact ⟨A,R ++ relabel (j-3) (j-4+(a.den j).length) X,by
      rw [Wd.den,Product.placed,← List.append_assoc,e]⟩
  | .nst _ a b d, x, h, j => by
    rw [Wd.den]
    exact nest_rows (fun s j => x.step j) (fun m => Wd.occ_rows a m) (fun m => Wd.occ_rows b m)
      (fun m => Wd.occ_rows d m) (by simpa only [Wd.atoms,List.mem_append] using h) j
  | .mk s w p v, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows w h j
    obtain ⟨Z,z⟩ := Wd.mk_ext s w p v j
    exact ⟨A,R ++ Z,by rw [z,← List.append_assoc,e]⟩
  | .hi s w N, x, h, j => by
    obtain ⟨A,R,e⟩ := Wd.occ_rows w h j
    obtain ⟨Z,z⟩ := Wd.hi_ext s w N j
    exact ⟨A,R ++ Z,by rw [z,← List.append_assoc,e]⟩
  | .ptr _ a b, x, h, j => by
    rcases List.mem_append.mp h with h|h
    · obtain ⟨A,R,e⟩ := Wd.occ_rows a h j
      exact ⟨A,R ++ (b.den (j+(a.den j).length) ++ ([_] ++ [_])),by
        rw [Wd.den,ptrStep,capStep,two,← List.append_assoc,e]; simp only [List.append_assoc]; rfl⟩
    · obtain ⟨A,R,e⟩ := Wd.occ_rows b h (j+(a.den j).length)
      have e2 : (a.den j ++ A) ++ x.step (j+(a.den j ++ A).length) ++ R = two a.den b.den j := by
        rw [two,← e,List.length_append,← add_assoc]
        simp only [List.append_assoc]
      exact ⟨a.den j ++ A,R ++ ([nodeRow j (j+(two a.den b.den j).length)] ++ [nodeRow
        (j+(a.den j).length) (j+(two a.den b.den j).length+1)]),by
          rw [Wd.den,ptrStep,capStep,← List.append_assoc,e2,← List.append_assoc]⟩

theorem Wd.at_atoms : ∀ (e : Wd) {s : Sp}, e.At n → s ∈ e.atoms → s.At n
  | .one s, _, a, h => by obtain rfl := List.mem_singleton.mp h; rw [Wd.At] at a; exact a
  | .put s _, _, a, h => by obtain rfl := List.mem_singleton.mp h; rw [Wd.At] at a; exact a.1
  | .sm s _ _, _, a, h => by obtain rfl := List.mem_singleton.mp h; rw [Wd.At] at a; exact a.1
  | .cat x y, _, a, h => by
    rw [Wd.At] at a
    exact (List.mem_append.mp h).elim (x.at_atoms a.1) (y.at_atoms a.2)
  | .cap _ x, _, a, h => by rw [Wd.At] at a; exact x.at_atoms a.2 h
  | .inn _ x, _, a, h => by rw [Wd.At] at a; exact x.at_atoms a.2 h
  | .ovr _ x _ _, _, a, h => by rw [Wd.At] at a; exact x.at_atoms a.2.1 h
  | .nst _ x y w, _, a, h => by
    rw [Wd.At] at a
    exact (List.mem_append.mp h).elim (fun h => (List.mem_append.mp h).elim (x.at_atoms a.2.1)
      (y.at_atoms a.2.2.1)) (w.at_atoms a.2.2.2)
  | .mk _ w _ _, _, a, h => by rw [Wd.At] at a; exact w.at_atoms a.2 h
  | .hi _ w _, _, a, h => by rw [Wd.At] at a; exact w.at_atoms a.2 h
  | .ptr _ x y, _, a, h => by
    rw [Wd.At] at a
    exact (List.mem_append.mp h).elim (x.at_atoms a.2.1) (y.at_atoms a.2.2)

/-! ## Completeness -/

/-- `g` reads every tree with fewer than `K` rows. -/
def FullT (n K : ℕ) (g : Pat → Option Desc) : Prop :=
  ∀ (s : Tr) D, s.At n → s.desc = some D → s.rows.length < K → g s.rows = some D

/-- All steps of the word are in the list. -/
def Wd.In (cs : List SCand) (e : Wd) : Prop := ∀ s ∈ e.atoms, ∀ k, s.key = some k →
  ∃ x ∈ cs, x.step = s.step ∧ x.key = k ∧ ∀ X, x.has X = s.has X

theorem read_tr (hg : FullT n K g) {s : Tr} (a : s.At n) (l : s.rows.length < K)
    (h : s.desc.bind asExpr = some u) : (g s.rows).bind asExpr = some u := by
  obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
  rw [hg s D a hD l]; exact h

theorem Wd.in_cands (hg : FullT n K g) (e : Wd) (lK : (e.den j).length ≤ K) (a : e.At n) :
    e.In (none :: (cands g j (e.den j)).map some) := by
  intro s hs k hk
  obtain ⟨A,R,h⟩ := e.occ_rows hs j
  have as := e.at_atoms a hs
  cases s with
  | eps =>
    rw [Sp.key] at hk
    obtain rfl := Option.some.inj hk
    exact ⟨none,List.mem_cons_self,by rw [Sp.step]; rfl,rfl,fun _ => rfl⟩
  | ins i p q =>
    rw [Sp.key] at hk
    rw [Sp.At] at as
    rw [Sp.step] at h ⊢
    obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hk
    have len := congrArg List.length h
    simp only [List.length_append] at len
    have ⟨l1,l2⟩ := stp_parts i p.rows q.rows (j+A.length)
    exact ⟨some (i,u,v,p.rows,q.rows),List.mem_cons_of_mem _ (List.mem_map_of_mem
      (cand_mem (A:=A) R (read_tr hg as.1 (by omega) hu) (read_tr hg as.2 (by omega) hv) h)),
      rfl,rfl,fun _ => rfl⟩

/-- A block of ε rank from `z` on that ends at slot `j` or later. -/
def AtT (z : O) (j : ℕ) : Prop :=
  ∃ V r, Block V r ∧ 0 < V.length ∧ 4 < j ∧ j ≤ slot V ∧ (ω:O)^r = r ∧ z ≤ r

theorem seg_eq {S T : ℕ → Pat} (s : Segment S) (t : Segment T) (h : 4 < j) {m : ℕ} (l : j ≤ m)
    (e : S j = T j) : S m = T m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← s.shift j h j h le_rfl d,← t.shift j h j h le_rfl d,e]

theorem seg_len {S : ℕ → Pat} (s : Segment S) (h : 4 < j) {m : ℕ} (l : j ≤ m) :
    (S m).length = (S j).length := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← s.shift j h j h le_rfl d,Above.lift_len]

theorem AtT.next {S' : ℕ → Pat} (jl : Jumps L G) (h : AtT z j)
    (s : ∀ r, z ≤ r → (ω:O)^r = r → Pass G r S' β) : AtT z (j+(S' j).length) := by
  obtain ⟨V,r,b,l,h4,lj,e,g⟩ := h
  have p := s r g e
  obtain ⟨r',b',m',g'⟩ := p.move b l (.start jl e)
  refine ⟨_,r',b',by rw [List.length_append]; omega,by omega,?_,m'.eps,g.trans g'⟩
  rw [slot_add,seg_len p.seg h4 lj]; omega

theorem AtT.unique {S T : ℕ → Pat} {β' : O} (jl : Jumps L G) (h : AtT z j)
    (s : ∀ r, z ≤ r → (ω:O)^r = r → Pass G r S β)
    (t : ∀ r, z ≤ r → (ω:O)^r = r → Pass G r T β') (same : S j = T j) : β = β' := by
  obtain ⟨V,r,b,l,h4,lj,e,g⟩ := h
  exact Pass.unique jl ⟨V,r,b,l,rfl,e,g⟩ s t (seg_eq (s r g e).seg (t r g e).seg h4 lj same)

/-- The sum of a word is determined by its rows. -/
theorem Wd.inc_unique (ok : D.Ok) (gk : KGoodS k) (jl : Jumps L (fnS k)) (h : AtT D.rank j)
    {e e' : Wd} (he : e.inc D k = some c) (he' : e'.inc D k = some d) (de : e'.den j = e.den j) :
    d = c :=
  good_unique (e'.spec ok gk jl le_rfl D.rank_eps he').good (e.spec ok gk jl le_rfl D.rank_eps he).good
    (h.unique jl (fun _ a b => (e'.spec ok gk jl a b he').pass)
      (fun _ a b => (e.spec ok gk jl a b he).pass) de)

theorem wordT_value (tg : TreesT n g) {cs : List SCand} (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok)
    (gk : KGoodS k) (jl : Jumps L (fnS k)) (h : AtT D.rank j) {e : Wd} {q : Option Pat}
    (he : e.inc D k = some c) (hr : (wordT n g cs D f b q k j (e.den j)).isSome = true) :
    wordT n g cs D f b q k j (e.den j) = some c := by
  obtain ⟨c',h'⟩ := Option.isSome_iff_exists.mp hr
  obtain ⟨e',_,de,ie,_⟩ := wordT_tree tg hc _ _ _ _ _ _ h'
  rw [h',Wd.inc_unique ok gk jl h he ie de]

theorem atomT_letter {q : Option Pat} {x : SCand} {X : Pat}
    (h : ((if wants q (fun Y => x.has Y || decide (X = Y)) = true then
        ((g X).bind asExpr).bind fun w => absorbS D k x.key [(some w,0)] else none).orElse fun _ =>
      if wants q (fun Y => x.has Y) = true then
        (smallG n X).bind fun f => absorbS D k x.key [(none,f)] else none).isSome = true) :
    (atomT n g D q k x j (Product.placed x.step X j)).isSome = true ∨
      Product.placed x.step X j = x.step j := by
  by_cases e : Product.placed x.step X j = x.step j
  · exact .inr e
  refine .inl ?_
  have dr : (Product.placed x.step X j).drop (x.step j).length =
      relabel (j-3) (j-4+(x.step j).length) X := List.drop_left
  rw [atomT,if_neg e]
  dsimp only
  rw [dr,unl_relabel,if_pos rfl]
  exact h

theorem placed_ne {T : ℕ → Pat} (h : 0 < X.length) : Product.placed T X j ≠ T j := by
  intro e
  have := congrArg List.length e
  rw [Product.placed,List.length_append,relabel_len] at this
  omega

/-- Whether a digit without an expression is absorbed does not depend on its exponent. -/
theorem absorbS_digit {f e : NONote} (h : (absorbS D k k' [(none,f)]).isSome = true) :
    (absorbS D k k' [(none,e)]).isSome = true := by
  cases k with
  | none => cases k' with
    | none => rfl
    | some k' => cases h
  | some k => cases k' with
    | none => rfl
    | some k' =>
      change (absorb D k k' [(none,f)]).isSome = true at h
      change (absorb D k k' [(none,e)]).isSome = true
      unfold absorb at h ⊢
      split at h
      next s => rw [if_pos s]; rfl
      next s =>
      rw [if_neg s]
      split at h
      next t =>
        have t : lowOK D k.1 k.2.1 k.2.2 k'.1 k'.2.1 k'.2.2 [(none,e)] = true := t
        rw [if_pos t]; rfl
      next => cases h

/-- The word reader is complete at fuel `f`. -/
def CompAt (n : ℕ) (g : Pat → Option Desc) (cs : List SCand) (D : Desc) (K f : ℕ) : Prop :=
  ∀ (e : Wd) (b : Bool) (q : Option Pat) (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, KGoodS k →
    Jumps L (fnS k) → AtT D.rank j → e.At n → e.In cs → (b = true → e.fin k = true) →
    wants q (fun X => e.has X) = true →
    e.inc D k = some c → (e.den j).length < f → (e.den j).length ≤ K →
    wordT n g cs D f b q k j (e.den j) = some c

theorem Wd.mkpos_ge : ∀ (e : Wd) (p : List Dir) (j : ℕ), j ≤ e.mkpos p j
  | .cat a _, [], j => by rw [Wd.mkpos]; exact Nat.le_add_right _ _
  | .cat a _, .l::p, j => by rw [Wd.mkpos]; exact a.mkpos_ge p j
  | .cat a b, .r::p, j => by rw [Wd.mkpos]; exact (Nat.le_add_right _ _).trans (b.mkpos_ge p _)
  | .cap _ a, .c::p, j => by rw [Wd.mkpos]; exact a.mkpos_ge p j
  | .cat _ _, .c::_, j => by simp [Wd.mkpos]
  | .cat _ _, .s::_, j => by simp [Wd.mkpos]
  | .cap _ _, [], j => by simp [Wd.mkpos]
  | .cap _ _, .l::_, j => by simp [Wd.mkpos]
  | .cap _ _, .r::_, j => by simp [Wd.mkpos]
  | .cap _ _, .s::_, j => by simp [Wd.mkpos]
  | .one _, _, j => by simp [Wd.mkpos]
  | .put _ _, _, j => by simp [Wd.mkpos]
  | .sm _ _ _, _, j => by simp [Wd.mkpos]
  | .inn _ _, _, j => by simp [Wd.mkpos]
  | .ptr _ _ _, _, j => by simp [Wd.mkpos]
  | .ovr _ _ _ _, _, j => by simp [Wd.mkpos]
  | .nst _ _ _ _, _, j => by simp [Wd.mkpos]
  | .hi _ _ _, _, j => by simp [Wd.mkpos]
  | .mk _ w p _, .s::_, j => by rw [Wd.mkpos]; exact w.mkpos_ge p j
  | .mk _ _ _ _, [], j => by simp [Wd.mkpos]
  | .mk _ _ _ _, .l::_, j => by simp [Wd.mkpos]
  | .mk _ _ _ _, .r::_, j => by simp [Wd.mkpos]
  | .mk _ _ _ _, .c::_, j => by simp [Wd.mkpos]

/-- A cut leaves the depth below the number of rows. -/
theorem Wd.dG_lt : ∀ (e : Wd) (p : List Dir) (o : Option Bool) (j : ℕ) {d : ℕ}, e.dG p o = some d →
    d < (e.den j).length
  | .cat a b, [], o, j, d, h => by
    cases o with
    | none => simp [Wd.dG,Wd.depT] at h
    | some o =>
      rw [Wd.dG,Wd.dep] at h
      obtain rfl := Option.some.inj h
      exact Wd.pos _ j
  | .cat a b, .l::p, o, j, d, h => by
    rw [Wd.dG_l] at h
    rw [Wd.den,two,List.length_append]
    exact (a.dG_lt p o j h).trans_le (Nat.le_add_right _ _)
  | .cat a b, .r::p, o, j, d, h => by
    cases o with
    | none => simp [Wd.dG,Wd.depT] at h
    | some o =>
      rw [Wd.dG_r] at h
      rw [Wd.den,two,List.length_append]
      exact (b.dG_lt p _ _ h).trans_le (Nat.le_add_left _ _)
  | .cap s a, .c::p, o, j, d, h => by
    obtain ⟨d',e,h⟩ := (Wd.dG_c s a p o).mp h
    have q := a.dG_lt p _ j h
    rw [Wd.den,capStep,List.length_append,List.length_singleton]
    rcases o with _|_|_
    · obtain rfl := Option.some.inj e; omega
    · cases d with
      | zero => cases e
      | succ d => obtain rfl := Option.some.inj e; omega
    · obtain rfl := Option.some.inj e; omega
  | .cat _ _, .c::_, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cat _ _, .s::_, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, [], o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .l::_, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .r::_, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .s::_, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .one _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .put _ _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .sm _ _ _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .inn _ _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .ptr _ _ _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .ovr _ _ _ _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .nst _ _ _ _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .hi _ _ _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .mk _ _ _ _, _, o, _, _, h => by cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h

theorem rdA_complete {cs : List SCand} (tg : TreesT n g) (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok)
    (H : CompAt n g cs D K f) : ∀ (e : Wd) (p : List Dir) (o : Option Bool) (F d : ℕ) (q : Option Pat)
      (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, KGoodS k → Jumps L (fnS k) → e.dG p o = some d →
      AtT D.rank j → e.At n → e.In cs → wants q (fun X => e.has X) = true → e.inc D k = some c →
      (e.den j).length < f → (e.den j).length ≤ K → (e.den j).length < F →
      (rdA (wordT n g cs D f false) cs D F d o q k j (e.den j) (e.mkpos p j)).isSome = true
  | e, p, o, 0, d, q, k, L, j, c, _, _, _, _, _, _, _, _, _, _, lF => absurd lF (Nat.not_lt_zero _)
  | .cat x y, [], o, F+1, d, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append] at l lK lF
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    rw [rdA]
    refine isSome_orElse' ?_
    have g : o ≠ none ∧ d = 0 := by
      cases o with
      | none => simp [Wd.dG,Wd.depT] at hd
      | some o => rw [Wd.dG,Wd.dep] at hd; exact ⟨by simp,(Option.some.inj hd).symm⟩
    rw [Wd.mkpos,if_pos ⟨g.1,g.2,Nat.le_add_right _ _,by rw [List.length_append]; omega⟩,
      List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Nat.add_sub_cancel_left,List.take_left,List.drop_left,
      H x false t.1 k L j gk jl h a.1 (fun z hz => mem z (List.mem_append_left _ hz))
        (fun q => by cases q) w1 h1 (by omega) (by omega),Option.bind_some,Option.isSome_map,
      H y false t.2 k L _ gk jl (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w2 h2 (by omega) (by omega)]
    rfl
  | .cat x y, .l::p, o, F+1, d, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append] at l lK lF
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    rw [Wd.dG_l] at hd
    have ih := rdA_complete tg hc ok H x p o F d t.1 k L j gk jl hd h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) w1 h1 (by omega) (by omega) (by omega)
    obtain ⟨c1,ih⟩ := Option.isSome_iff_exists.mp ih
    rw [rdA]
    refine isSome_orElse (isSome_orElse' (range_hit (m:=(x.den j).length)
      (by rw [List.length_append]; omega) ?_))
    rw [List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Wd.mkpos,List.take_left,List.drop_left,ih,Option.bind_some,Option.isSome_map,
      H y false t.2 k L _ gk jl (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w2 h2 (by omega) (by omega)]
    rfl
  | .cat x y, .r::p, o, F+1, d, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append] at l lK lF
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    cases o with
    | none => simp [Wd.dG,Wd.depT] at hd
    | some o =>
    rw [Wd.dG_r] at hd
    have ih := rdA_complete tg hc ok H y p (some false) F d t.2 k L _ gk jl hd
      (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
      (fun z hz => mem z (List.mem_append_right _ hz)) w2 h2 (by omega) (by omega) (by omega)
    rw [rdA]
    refine isSome_orElse (isSome_orElse (isSome_orElse' ?_))
    rw [if_neg (by simp)]
    refine range_hit (m:=(x.den j).length) (by rw [List.length_append]; omega) ?_
    rw [List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Wd.mkpos,List.take_left,List.drop_left,H x false t.1 k L j gk jl h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) (fun q => by cases q) w1 h1 (by omega) (by omega),
      Option.bind_some,Option.isSome_map]
    exact ih
  | .cap s x, .c::p, o, F+1, d, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have e1 : (Wd.cap s x).den j = x.den j ++ [nodeRow j (j+(x.den j).length)] := by
      rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append,List.length_singleton] at l lK lF
    obtain ⟨d',ed,hd⟩ := (Wd.dG_c s x p o).mp hd
    have ih := rdA_complete tg hc ok H x p (some true) F d' q k' _ j g' j' hd h a.2 mem wa hc'
      (by omega) (by omega) (by omega)
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,_,d2,i2,_⟩ := rdA_tree hc (fun q k j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩) _ _ _ _ _ _ _ _ h2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    rw [rdA]
    refine isSome_orElse (isSome_orElse (isSome_orElse ?_))
    rw [List.dropLast_concat,if_pos rfl,ed,Option.bind_some,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [kt,Wd.mkpos,h2,Option.bind_some,if_neg ne,he]
    rfl
  | .cat _ _, .c::_, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cat _ _, .s::_, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, [], o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .l::_, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .r::_, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .cap _ _, .s::_, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .one _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .put _ _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .sm _ _ _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .inn _ _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .ptr _ _ _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .ovr _ _ _ _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .nst _ _ _ _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .hi _ _ _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h
  | .mk _ _ _ _, _, o, _+1, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by
    cases o <;> simp [Wd.dG,Wd.dep,Wd.depT] at h

theorem readSp_complete {cs : List SCand} (ok : D.Ok) (H : CompAt n g cs D K f) (g' : KGoodS k')
    (jl : Jumps L (fnS k')) : ∀ (m : ℕ) (e : Wd) (q : Option Pat) (j : ℕ) {c : Cnf}, m ≤ e.wide →
      AtT D.rank j → e.At n → e.In cs → wants q (fun X => e.has X) = true → e.inc D k' = some c →
      (e.den j).length < f → (e.den j).length ≤ K →
      (readSp (fun h j S => wordT n g cs D f false h k' j S) (flA e.parts m j) q j (e.den j)).isSome = true
  | 0, e, q, j, c, _, h, a, mem, wa, he, l, lK => by
    rw [flA,readSp,if_pos rfl]
    exact Option.isSome_iff_exists.mpr ⟨c,H e false q k' L j g' jl h a mem (fun q => by cases q) wa he l lK⟩
  | m+1, .cat x y, q, j, c, w, h, a, mem, wa, he, l, lK => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    have ep : (fun i => (Wd.cat x y).parts (i+1)) = y.parts := by funext i; rw [Wd.parts]
    have py := y.pos (j+(x.den j).length)
    rw [e1] at l lK ⊢
    rw [List.length_append] at l lK
    have ih := readSp_complete ok H g' jl m y t.2 (j+(x.den j).length) (Nat.succ_le_succ_iff.mp w)
      (h.next jl fun r a b => (x.spec ok g' jl a b h1).pass) a.2
      (fun z hz => mem z (List.mem_append_right _ hz)) w2 h2 (by omega) (by omega)
    rw [flA,ep,Wd.parts]
    obtain ⟨s,tl,es⟩ : ∃ s tl, flA y.parts m (j+(x.den j).length) = (j+(x.den j).length)::tl ∧ s = 0 := by
      cases m with
      | zero => exact ⟨0,[],rfl,rfl⟩
      | succ m => exact ⟨0,_,rfl,rfl⟩
    rw [es.1] at ih ⊢
    rw [readSp,if_pos ⟨rfl,Nat.le_add_right _ _,by rw [List.length_append]; omega⟩,
      List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Nat.add_sub_cancel_left,List.take_left,List.drop_left,
      H x false t.1 k' L j g' jl h a.1 (fun z hz => mem z (List.mem_append_left _ hz))
        (fun q => by cases q) w1 h1 (by omega) (by omega),Option.bind_some,Option.isSome_map]
    exact ih
  | _+1, .one _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .put _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .sm _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .cap _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .inn _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .ptr _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .ovr _ _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .nst _ _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])
  | _+1, .hi _ _ _, _, _, _, w, _, _, _, _, _, _, _ => absurd w (by simp [Wd.wide])

theorem zr_starts : ∀ (l : List ℕ) (m : ℕ), (∀ s ∈ l, s ≠ 0) →
    (zr l m).map (fun r => r.1.getD 3 0) = l
  | [], _, _ => rfl
  | s::l, m, h => by
    have e : (nodeRow s m).1.getD 3 0 = s := by
      rw [nodeRow,if_neg (h s List.mem_cons_self)]; rfl
    rw [zr,List.map_cons,e,zr_starts l (m+1) fun s q => h s (List.mem_cons_of_mem _ q)]

theorem Wd.dS_lt : ∀ (e : Wd) (p : List Dir) (j : ℕ) {t : ℕ × ℕ}, e.dS p = some t →
    t.1 < (e.den j).length ∧ t.2 < (e.den j).length
  | .cat a b, .l::p, j, t, h => by
    rw [Wd.dS] at h
    rw [Wd.den,two,List.length_append]
    have := a.dS_lt p j h
    omega
  | .cap s a, .c::p, j, t, h => by
    rw [Wd.den,capStep,List.length_append,List.length_singleton]
    rcases Wd.dS_cap.mp h with ⟨h,z⟩|h
    · have := a.dG_lt p (some true) j h
      omega
    · have := a.dS_lt p j h
      omega
  | .mk s w p v, [.s], j, t, h => by
    rw [Wd.dS] at h
    obtain ⟨t',h',rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.mk_den h',List.length_append,rowsTo_length]
    have := w.dS_lt p j h'
    dsimp only
    omega
  | .one _, _, _, _, h => by simp [Wd.dS] at h
  | .put _ _, _, _, _, h => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .inn _ _, _, _, _, h => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, [], _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, _, h => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, [], _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, _, h => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _, _, h => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _, _, h => by simp [Wd.dS] at h

theorem rdT_complete {cs : List SCand} (tg : TreesT n g) (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok)
    (H : CompAt n g cs D K f) : ∀ (e : Wd) (p : List Dir) (F d z : ℕ) (q : Option Pat)
      (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, KGoodS k → Jumps L (fnS k) → e.dS p = some (d,z) →
      AtT D.rank j → e.At n → e.In cs → wants q (fun X => e.has X) = true → e.inc D k = some c →
      (e.den j).length < f → (e.den j).length ≤ K → (e.den j).length < F →
      (rdT (wordT n g cs D f false) cs D F d z q k j (e.den j) (e.mkpos p j)).isSome = true
  | e, p, 0, d, z, q, k, L, j, c, _, _, _, _, _, _, _, _, _, _, lF => absurd lF (Nat.not_lt_zero _)
  | .cat x y, .l::p, F+1, d, z, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,_⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append] at l lK lF
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    rw [Wd.dS] at hd
    have ih := rdT_complete tg hc ok H x p F d z t.1 k L j gk jl hd h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) w1 h1 (by omega) (by omega) (by omega)
    obtain ⟨c1,ih⟩ := Option.isSome_iff_exists.mp ih
    rw [rdT]
    refine isSome_orElse' (range_hit (m:=(x.den j).length) (by rw [List.length_append]; omega) ?_)
    rw [List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [Wd.mkpos,List.take_left,List.drop_left,ih,Option.bind_some,Option.isSome_map,
      H y false t.2 k L _ gk jl (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w2 h2 (by omega) (by omega)]
    rfl
  | .cap s x, .c::p, F+1, d, z, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have e1 : (Wd.cap s x).den j = x.den j ++ [nodeRow j (j+(x.den j).length)] := by
      rw [Wd.den]; rfl
    rw [e1] at l lK lF ⊢
    rw [List.length_append,List.length_singleton] at l lK lF
    have hr : ∀ (q : Option Pat) (k : SKey) (j : ℕ) (S : Pat) {c : Cnf},
        wordT n g cs D f false q k j S = some c → ∃ e : Wd, e.At n ∧ e.den j = S ∧ e.inc D k = some c ∧
          wants q (fun X => e.has X) = true := fun q k j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩
    have r : ∃ c2, ((if z = 0 then rdA (wordT n g cs D f false) cs D (F+1) d (some true) q k' j (x.den j)
        (x.mkpos p j) else none).orElse fun _ => rdT (wordT n g cs D f false) cs D F d z q k' j (x.den j)
          (x.mkpos p j)) = some c2 := by
      refine Option.isSome_iff_exists.mp ?_
      rcases Wd.dS_cap.mp hd with ⟨hd,z0⟩|hd
      · have z0 : z = 0 := z0
        refine isSome_orElse' ?_
        rw [if_pos z0]
        exact rdA_complete tg hc ok H x p (some true) (F+1) d q k' _ j g' j' hd h a.2 mem wa hc'
          (by omega) (by omega) (by omega)
      · exact isSome_orElse (rdT_complete tg hc ok H x p F d z q k' _ j g' j' hd h a.2 mem wa hc'
          (by omega) (by omega) (by omega))
    obtain ⟨c2,h2⟩ := r
    have r2 : ∃ e2 : Wd, e2.den j = x.den j ∧ e2.inc D k' = some c2 := by
      rcases orElse_split h2 with h2|h2
      · split at h2
        swap
        · cases h2
        obtain ⟨e2,_,_,d2,i2,_⟩ := rdA_tree hc hr _ _ _ _ _ _ _ _ h2
        exact ⟨e2,d2,i2⟩
      · obtain ⟨e2,_,_,d2,i2,_⟩ := rdT_tree hc hr _ _ _ _ _ _ _ _ h2
        exact ⟨e2,d2,i2⟩
    obtain ⟨e2,d2,i2⟩ := r2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    rw [rdT]
    refine isSome_orElse (isSome_orElse' ?_)
    rw [List.dropLast_concat,if_pos rfl,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [kt,Wd.mkpos,h2,Option.bind_some,if_neg ne,he]
    rfl
  | .mk s w p v, [.s], F+1, d, z, q, k, L, j, c, gk, jl, hd, h, a, mem, wa, he, l, lK, lF => by
    rw [Wd.inc] at he
    obtain ⟨m,hm,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := w.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have e1 := Wd.mk_den (s:=s) (v:=v) hm j
    rw [e1] at l lK lF ⊢
    rw [List.length_append,rowsTo_length] at l lK lF
    have py := w.pos j
    rw [Wd.dS,hm] at hd
    have hd := Prod.mk.inj (Option.some.inj hd)
    obtain ⟨m1,m2⟩ := m
    obtain ⟨rfl,rfl⟩ := hd
    have ih := rdT_complete tg hc ok H w p F m1 m2 q k' _ j g' j' hm h a.2 mem wa hc'
      (by omega) (by omega) (by omega)
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,_,d2,i2,_⟩ := rdT_tree hc (fun q k j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩) _ _ _ _ _ _ _ _ h2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    have ln : (w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1)).length-(w.den j).length-1 = v := by
      rw [List.length_append,rowsTo_length]; omega
    rw [rdT]
    refine isSome_orElse (isSome_orElse (range_hit (m:=(w.den j).length)
      (by rw [List.length_append,rowsTo_length]; omega) ?_))
    rw [ln,List.take_left,Wd.mkpos,if_pos ⟨rfl,by omega⟩,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [kt,show m2+v+1-(v+1) = m2 by omega,h2,Option.bind_some,if_neg ne]
    erw [he]
    rfl
  | .one _, _, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .put _ _, _, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .sm _ _ _, _, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .inn _ _, _, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .hi _ _ _, _, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .cat _ _, [], _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .cap _ _, [], _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _+1, _, _, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _ => by simp [Wd.dS] at h

theorem shutT_complete {cs : List SCand} (tg : TreesT n g) (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok) (H : CompAt n g cs D K f) (e : Wd)
    (sh : e.shut = true) {q : Option Pat} (h : AtT D.rank j) (a : e.At n) (mem : e.In cs)
    (fi : b = true → e.fin k = true) (wa : wants q (fun X => e.has X) = true)
    (he : e.inc D k = some c) (l : (e.den j).length < f+1) (lK : (e.den j).length ≤ K) :
    (shutT n (wordT n g cs D f) cs D b q k j (e.den j)).isSome = true := by
  cases e with
  | one s => cases sh
  | put s X => cases sh
  | sm s X m => cases sh
  | cat x y => cases sh
  | cap s x =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have e1 : (Wd.cap s x).den j = x.den j ++ [nodeRow j (j+(x.den j).length)] := by
      rw [Wd.den]; rfl
    rw [e1] at l lK ⊢
    rw [List.length_append,List.length_singleton] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse' ?_
    rw [List.dropLast_concat,if_pos rfl,kt,
      H x false q k' _ j g' j' h a.2 mem (fun q => by cases q) wa hc' (by omega) (by omega),
      Option.bind_some]
    dsimp only
    rw [if_neg ne,he]
    rfl
  | inn s x =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have e1 : (Wd.inn s x).den j = x.den j ++ [nodeRow j (j+(x.den j).length)] ++
        [nodeRow (j+(x.den j).length) (j+(x.den j).length+1)] := by
      rw [Wd.den]; rfl
    rw [e1] at l lK ⊢
    simp only [List.length_append,List.length_singleton] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse' ?_)
    rw [List.dropLast_concat,List.dropLast_concat,if_pos rfl]
    refine isSome_orElse' ?_
    rw [if_pos rfl,kt,
      H x false q k' _ j g' j' h a.2 mem (fun q => by cases q) wa hc' (by omega) (by omega),
      Option.bind_some]
    dsimp only
    rw [if_neg ne,he]
    rfl
  | ovr s x X m =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨t',ht',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    obtain ⟨ne,f0⟩ := not_or.mp ne
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := x.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have pX : 0 < X.length := by
      rcases X.eq_nil_or_concat with rfl|⟨A,r,rfl⟩
      · exact absurd (hasRankRaw_unique (smallG_sound ht').rank unit.rank) (small_ne_one f0)
      · simp
    have px := x.pos j
    have e1 : (Wd.ovr s x X m).den j =
        x.den j ++ relabel (j-3) (j-4+(x.den j).length) X := by rw [Wd.den]; rfl
    rw [e1] at l lK ⊢
    rw [List.length_append,relabel_len] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse (isSome_orElse' (range_hit (m:=(x.den j).length)
      (by rw [List.length_append,relabel_len]; omega) ?_)))
    dsimp only
    rw [List.drop_left,List.take_left,unl_relabel,if_pos rfl,smallG_mono a.2.2 ht',Option.bind_some,
      if_neg f0,kt,
      H x false q k' _ j g' j' h a.2.1 mem (fun q => by cases q) wa hc' (by omega) (by omega),
      Option.bind_some,if_neg ne,he]
    rfl
  | nst s x x' x2 =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c2,h2,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c3,h3,he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    obtain ⟨t0,ht0,w12,w3⟩ := splits_of wa
    obtain ⟨u,hu,w1,w2⟩ := splits_of w12
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := (Wd.cat (.cat x x') x2).occ (c:=cnfAdd (cnfAdd c1 c2) c3) g'
      (by rw [Wd.inc,Wd.inc,h1,Option.bind_some,h2,Option.map_some,Option.bind_some,h3]; rfl) ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    set A := x.den j with hA
    set B := x'.den (j+A.length) with hB
    set C := x2.den (j+A.length+B.length) with hC
    have e1 : (Wd.nst s x x' x2).den j = (A ++ (B ++ C)) ++ [nodeRow (j+A.length) (j+(A ++ (B ++ C)).length)] ++
        [nodeRow j (j+(A ++ (B ++ C)).length+1)] ++
        [nodeRow (j+A.length+B.length) (j+(A ++ (B ++ C)).length+2)] := by
      have l3 : j+(A ++ (B ++ C)).length = j+A.length+B.length+C.length := by
        simp only [List.length_append]; omega
      rw [Wd.den,l3]
      simp only [nestS,List.append_assoc]
      rfl
    have pB : 0 < B.length := x'.pos _
    have pC : 0 < C.length := x2.pos _
    have lA : (x.den j).length = A.length := rfl
    have lB : (x'.den (j+A.length)).length = B.length := rfl
    have lC : (x2.den (j+A.length+B.length)).length = C.length := rfl
    rw [e1] at l lK ⊢
    simp only [List.length_append,List.length_singleton] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse' ?_)))
    rw [List.dropLast_concat,List.dropLast_concat,List.dropLast_concat]
    refine range_hit (m:=A.length) (by simp only [List.length_append]; omega) ?_
    rw [if_pos rfl]
    refine range_hit (m:=B.length) (by rw [List.drop_left]; simp only [List.length_append]; omega) ?_
    rw [if_pos rfl,List.findSome?_isSome_iff]
    refine ⟨t0,ht0,?_⟩
    rw [List.findSome?_isSome_iff]
    refine ⟨u,hu,?_⟩
    have n1 := h.next j' fun r a b => (x.spec ok g' j' a b h1).pass
    have n2 := n1.next j' fun r a b => (x'.spec ok g' j' a b h2).pass
    rw [List.take_left,List.drop_left,List.take_left,List.drop_left,kt,
      H x false u.1 k' _ j g' j' h a.2.1 (fun z hz => mem z (List.mem_append_left _
        (List.mem_append_left _ hz))) (fun q => by cases q) w1 h1 (by omega) (by omega),Option.bind_some,
      H x' false u.2 k' _ (j+A.length) g' j' n1 a.2.2.1 (fun z hz => mem z (List.mem_append_left _
        (List.mem_append_right _ hz))) (fun q => by cases q) w2 h2 (by omega) (by omega),Option.bind_some,
      H x2 false t0.2 k' _ (j+A.length+B.length) g' j' n2 a.2.2.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w3 h3
        (by omega) (by omega),Option.bind_some]
    dsimp only
    rw [if_neg ne,he]
    rfl
  | mk s w p v =>
    rw [Wd.inc] at he
    obtain ⟨m,hm,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := w.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have hj : 4 < j := by obtain ⟨_,_,_,_,h4,_⟩ := h; exact h4
    have e1 := Wd.mk_den (s:=s) (v:=v) hm j
    rw [e1] at l lK ⊢
    rw [List.length_append,rowsTo_length] at l lK
    obtain ⟨m,z⟩ := m
    have ih := rdT_complete tg hc ok H w p ((w.den j).length+1) m z q k' _ j g' j' hm h a.2 mem wa hc'
      (by omega) (by omega) (Nat.lt_succ_self _)
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,_,d2,i2,_⟩ := rdT_tree hc (fun q k j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩) _ _ _ _ _ _ _ _ h2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    have sl : ((w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1)).getLastD ([],0)).1.getD 3 0 =
        w.mkpos p j := by
      have := w.mkpos_ge p j
      rw [rowsTo_last,← List.append_assoc,List.getLastD_concat,nodeRow,if_neg (by omega)]; rfl
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse ?_))))
    dsimp only
    rw [sl]
    have py := w.pos j
    have ln : (w.den j ++ rowsTo (w.mkpos p j) (j+(w.den j).length) (v+1)).length-(w.den j).length-1 = v := by
      rw [List.length_append,rowsTo_length]; omega
    refine range_hit (m:=(w.den j).length) (by rw [List.length_append,rowsTo_length]; omega) ?_
    rw [ln,List.take_left,if_pos rfl]
    have lt := Wd.dS_lt w p j hm
    refine range_hit (m:=m) (by rw [List.length_append]; dsimp only at lt; omega) ?_
    refine range_hit (m:=z) (by rw [List.length_append]; dsimp only at lt; omega) ?_
    rw [kt]
    erw [h2]
    rw [Option.bind_some]
    show (if _ then _ else _ : Option Cnf).isSome = true
    rw [if_neg ne]
    erw [he]
    rfl
  | hi s w N =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c',hc',he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    obtain ⟨ne,wd⟩ := not_or.mp ne
    have wd := not_not.mp wd
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := w.occ g' hc' ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    have hj : 4 < j := by obtain ⟨_,_,_,_,h4,_⟩ := h; exact h4
    have e1 := Wd.hi_den (s:=s) wd j
    rw [e1] at l lK ⊢
    set R := w.den j with hR
    set fl := flA w.parts (N+1) j with hfl
    set cu := stA w.parts (N+2) j with hcu
    have l1 : fl.length = N+2 := flA_length _ _ _
    have f0 : ∀ s ∈ fl.reverse, s ≠ 0 := fun s m => by
      have := flA_ge _ _ _ s (List.mem_reverse.mp m); omega
    have c0 : cu ≠ 0 := by rw [hcu,stA]; omega
    have hg : ((R ++ zr fl.reverse (j+R.length) ++ [nodeRow cu (j+R.length+(N+2))]).drop R.length).map
        (fun r => r.1.getD 3 0) = fl.reverse ++ [cu] := by
      have q := zr_starts [cu] (j+R.length+(N+2)) (fun s m => by
        obtain rfl := List.mem_singleton.mp m; exact c0)
      rw [List.append_assoc,List.drop_left,List.map_append,zr_starts _ _ f0]
      exact congrArg _ q
    have gl : (fl.reverse ++ [cu]).length = N+3 := by
      rw [List.length_append,List.length_reverse,l1]; rfl
    simp only [List.length_append,List.length_singleton] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse (isSome_orElse'
      (range_hit (m:=R.length) (by simp only [List.length_append,List.length_singleton]; omega) ?_)))))
    dsimp only
    have gd : (fl.reverse ++ [cu]).getLastD 0 = cu := by simp
    rw [hg,gl,List.dropLast_concat,gd,List.reverse_reverse,if_pos ⟨by omega,by
      rw [List.append_assoc,List.take_left]; exact (List.append_assoc _ _ _).symm⟩,kt]
    have ih := readSp_complete ok H g' j' (N+2) w q j wd h a.2 mem wa hc'
      (by rw [← hR]; omega) (by rw [← hR]; omega)
    rw [flA_snoc] at ih
    obtain ⟨c2,h2⟩ := Option.isSome_iff_exists.mp ih
    obtain ⟨e2,_,d2,i2,_⟩ := readSp_tree (k:=k') (fun q j S {c} h => by
      obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tg hc f _ _ _ _ _ h
      exact ⟨e,a,d,i,w⟩) _ _ _ _ h2
    obtain rfl := Wd.inc_unique ok g' j' h hc' i2 d2
    rw [List.append_assoc,List.take_left]
    erw [h2]
    rw [Option.bind_some]
    show (if _ then _ else _ : Option Cnf).isSome = true
    rw [if_neg ne]
    erw [he]
    rfl
  | ptr s x x' =>
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨c2,h2,he⟩ := Option.bind_eq_some_iff.mp he
    split at he
    · cases he
    next ne =>
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    obtain ⟨u,hu,w1,w2⟩ := splits_of wa
    rw [Wd.At] at a
    obtain ⟨g',j'⟩ := s.jumps hk
    obtain ⟨y,hy,ky⟩ := (Wd.cat x x').occ (c:=cnfAdd c1 c2) g' (by rw [Wd.inc,h1,Option.bind_some,h2]; rfl) ne
    obtain ⟨t,ht,_,kt,_⟩ := mem y hy k' ky
    set A := x.den j with hA
    set B := x'.den (j+A.length) with hB
    have e1 : (Wd.ptr s x x').den j = (A ++ B) ++ [nodeRow j (j+(A ++ B).length)] ++
        [nodeRow (j+A.length) (j+(A ++ B).length+1)] := by
      rw [Wd.den]; rfl
    have pB : 0 < B.length := x'.pos _
    have lA : (x.den j).length = A.length := rfl
    have lB : (x'.den (j+A.length)).length = B.length := rfl
    rw [e1] at l lK ⊢
    simp only [List.length_append,List.length_singleton] at l lK
    rw [shutT,List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [guard_pass (by rw [kt]; exact fi)]
    refine isSome_orElse (isSome_orElse' ?_)
    rw [List.dropLast_concat,List.dropLast_concat,if_pos rfl]
    refine isSome_orElse (range_hit (m:=A.length) (by rw [List.length_append]; omega) ?_)
    rw [if_pos rfl,List.findSome?_isSome_iff]
    refine ⟨u,hu,?_⟩
    rw [List.take_left,List.drop_left,kt,
      H x false u.1 k' _ j g' j' h a.2.1 (fun z hz => mem z (List.mem_append_left _ hz))
        (fun q => by cases q) w1 h1 (by omega) (by omega),Option.bind_some,
      H x' false u.2 k' _ (j+A.length) g' j'
        (h.next j' fun r a b => (x.spec ok g' j' a b h1).pass) a.2.2
        (fun z hz => mem z (List.mem_append_right _ hz)) (fun q => by cases q) w2 h2
        (by omega) (by omega),Option.bind_some]
    dsimp only
    rw [if_neg ne,he]
    rfl

theorem wordT_complete (tg : TreesT n g) (hg : FullT n K g) {cs : List SCand}
    (hc : ∀ x ∈ cs, StepOK n x) (ok : D.Ok) :
    ∀ (e : Wd) (f : ℕ) (b : Bool) (q : Option Pat) (k : SKey) (L : ℕ → Pat) (j : ℕ) {c : Cnf}, KGoodS k →
      Jumps L (fnS k) → AtT D.rank j → e.At n → e.In cs → (b = true → e.fin k = true) →
      wants q (fun X => e.has X) = true →
      e.inc D k = some c → (e.den j).length < f → (e.den j).length ≤ K →
      wordT n g cs D f b q k j (e.den j) = some c
  | e, 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, l, _ => by omega
  | .one s, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, _, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨x,hx,ex,kx,wx⟩ := mem s (List.mem_singleton_self _) k' hk
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [wordT]
    refine isSome_orElse' ?_
    rw [List.findSome?_isSome_iff]
    refine ⟨x,hx,?_⟩
    rw [guard_pass (by rw [kx]; exact fi),Wd.den,atomT,ex,if_pos rfl,if_pos (by simp only [wx]; exact wa),kx,he]
    rfl
  | .put s X, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, _, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨x,hx,ex,kx,wx⟩ := mem s (List.mem_singleton_self _) k' hk
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    obtain ⟨Dx,hD,_⟩ := Option.bind_eq_some_iff.mp hw
    have lX := (X.reads hD).len
    have ps := s.pos j
    rw [Wd.den] at lK ⊢
    rw [Product.placed,List.length_append,relabel_len] at lK
    rw [wordT]
    refine isSome_orElse' ?_
    rw [List.findSome?_isSome_iff]
    refine ⟨x,hx,?_⟩
    rw [guard_pass (by rw [kx]; exact fi),← ex]
    refine (atomT_letter ?_).resolve_right (placed_ne lX)
    refine isSome_orElse' ?_
    rw [if_pos (by simp only [wx]; exact wa),read_tr hg a.2 (by omega) hw,Option.bind_some,kx,he]
    rfl
  | .sm s X m, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, _, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨k',hk,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨t,ht,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨x,hx,ex,kx,wx⟩ := mem s (List.mem_singleton_self _) k' hk
    rw [Wd.fin,key_fin hk] at fi
    simp only [Wd.has] at wa
    rw [Wd.At] at a
    rw [Wd.den] at lK ⊢
    rw [wordT]
    refine isSome_orElse' ?_
    rw [List.findSome?_isSome_iff]
    refine ⟨x,hx,?_⟩
    rw [guard_pass (by rw [kx]; exact fi),← ex]
    have yes : (absorbS D k x.key [(none,t)]).isSome = true := by rw [kx,he]; rfl
    have wx : wants q (fun Y => x.has Y) = true := by simp only [wx]; exact wa
    rcases atomT_letter (g:=g) (n:=n) (D:=D) (q:=q) (k:=k) (x:=x) (X:=X) (j:=j)
      (isSome_orElse (by rw [if_pos wx,smallG_mono a.2 ht]; exact yes)) with q|q
    · exact q
    · rw [atomT,if_pos q,if_pos wx]; exact absorbS_digit yes
  | .cap s x, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete tg hc ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
  | .inn s x, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete tg hc ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
  | .ovr s x X m, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete tg hc ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
  | .nst s x y w, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete tg hc ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
  | .mk s x p v, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete tg hc ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
  | .hi s x N, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete tg hc ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
  | .ptr s x y, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [wordT]
    exact isSome_orElse (isSome_orElse' (shutT_complete tg hc ok
      (fun e' => wordT_complete tg hg hc ok e' f) _ rfl h a mem fi wa he l lK))
  | .cat x y, f+1, b, q, k, L, j, c, gk, jl, h, a, mem, fi, wa, he, l, lK => by
    refine wordT_value tg hc ok gk jl h he ?_
    rw [Wd.inc] at he
    obtain ⟨d1,h1,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨d2,h2,he⟩ := Option.map_eq_some_iff.mp he
    rw [Wd.fin] at fi
    rw [Wd.At] at a
    simp only [Wd.has] at wa
    obtain ⟨t,ht,w1,w2⟩ := splits_of wa
    have e1 : (Wd.cat x y).den j = x.den j ++ y.den (j+(x.den j).length) := by rw [Wd.den]; rfl
    have px := x.pos j
    have py := y.pos (j+(x.den j).length)
    rw [e1] at l lK ⊢
    rw [List.length_append] at l lK
    rw [wordT]
    refine isSome_orElse (isSome_orElse
      (range_hit (m:=(x.den j).length) (by rw [List.length_append]; omega) ?_))
    rw [List.findSome?_isSome_iff]
    refine ⟨t,ht,?_⟩
    rw [List.take_left,List.drop_left,wordT_complete tg hg hc ok x f false t.1 k L j gk jl h a.1
      (fun z hz => mem z (List.mem_append_left _ hz)) (fun q => by cases q) w1 h1 (by omega) (by omega),
      Option.bind_some,wordT_complete tg hg hc ok y f b t.2 k L _ gk jl
      (h.next jl fun r a b => (x.spec ok gk jl a b h1).pass) a.2
      (fun z hz => mem z (List.mem_append_right _ hz)) fi w2 h2 (by omega) (by omega)]
    rfl

/-! ## Bounds -/

/-- All steps of a word with a sum are described. -/
theorem Wd.atoms_key : ∀ (e : Wd) {k : SKey} {c : Cnf}, e.inc D k = some c →
    ∀ s ∈ e.atoms, ∃ k', s.key = some k'
  | .one s, k, c, h, t, m => by
    obtain rfl := List.mem_singleton.mp m
    rw [Wd.inc] at h
    obtain ⟨k',hk,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨k',hk⟩
  | .put s X, k, c, h, t, m => by
    obtain rfl := List.mem_singleton.mp m
    rw [Wd.inc] at h
    obtain ⟨k',hk,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨k',hk⟩
  | .sm s X _, k, c, h, t, m => by
    obtain rfl := List.mem_singleton.mp m
    rw [Wd.inc] at h
    obtain ⟨k',hk,_⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨k',hk⟩
  | .cat a b, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
    exact (List.mem_append.mp m).elim (Wd.atoms_key a hx t) (Wd.atoms_key b hy t)
  | .cap s a, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    exact Wd.atoms_key a hc t m
  | .inn s a, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    exact Wd.atoms_key a hc t m
  | .ovr s a X n, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    exact Wd.atoms_key a hc t m
  | .nst s a b d, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp h
    exact (List.mem_append.mp m).elim (fun m => (List.mem_append.mp m).elim (Wd.atoms_key a hx t)
      (Wd.atoms_key b hy t)) (Wd.atoms_key d hz t)
  | .mk s w p v, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    exact Wd.atoms_key w hc t m
  | .hi s w N, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    exact Wd.atoms_key w hc t m
  | .ptr s a b, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp h
    exact (List.mem_append.mp m).elim (Wd.atoms_key a hx t) (Wd.atoms_key b hy t)

/-- A part or letter of a word belongs to one of its steps, or stands after one. -/
theorem Wd.has_rows : ∀ (e : Wd) {X : Pat}, e.has X = true → ∃ s ∈ e.atoms, s.has X = true ∨
    ∀ j, ∃ A R, A ++ Product.placed s.step X (j+A.length) ++ R = e.den j
  | .one s, X, h => ⟨s,List.mem_singleton_self _,.inl h⟩
  | .put s Y, X, h => by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact ⟨s,List.mem_singleton_self _,.inl h⟩
    · obtain rfl := of_decide_eq_true h
      exact ⟨s,List.mem_singleton_self _,.inr fun j => ⟨[],[],by rw [Wd.den]; simp⟩⟩
  | .sm s _ _, X, h => ⟨s,List.mem_singleton_self _,.inl h⟩
  | .cat a b, X, h => by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · obtain ⟨s,m,h⟩ := Wd.has_rows a h
      refine ⟨s,List.mem_append_left _ m,h.imp id fun h j => ?_⟩
      obtain ⟨A,R,e⟩ := h j
      exact ⟨A,R ++ b.den (j+(a.den j).length),by rw [Wd.den,two,← List.append_assoc,e]⟩
    · obtain ⟨s,m,h⟩ := Wd.has_rows b h
      refine ⟨s,List.mem_append_right _ m,h.imp id fun h j => ?_⟩
      obtain ⟨A,R,e⟩ := h (j+(a.den j).length)
      refine ⟨a.den j ++ A,R,?_⟩
      rw [Wd.den,two,← e,List.length_append,← add_assoc]
      simp only [List.append_assoc]
  | .cap _ a, X, h => by
    obtain ⟨s,m,h⟩ := Wd.has_rows a h
    refine ⟨s,m,h.imp id fun h j => ?_⟩
    obtain ⟨A,R,e⟩ := h j
    exact ⟨A,R ++ [nodeRow j (j+(a.den j).length)],by rw [Wd.den,capStep,← List.append_assoc,e]⟩
  | .inn _ a, X, h => by
    obtain ⟨s,m,h⟩ := Wd.has_rows a h
    refine ⟨s,m,h.imp id fun h j => ?_⟩
    obtain ⟨A,R,e⟩ := h j
    exact ⟨A,R ++ ([nodeRow j (j+(a.den j).length)] ++ [_]),by
      rw [Wd.den,innStep,capStep,← List.append_assoc,e,← List.append_assoc]⟩
  | .ovr _ a Y _, X, h => by
    obtain ⟨s,m,h⟩ := Wd.has_rows a h
    refine ⟨s,m,h.imp id fun h j => ?_⟩
    obtain ⟨A,R,e⟩ := h j
    exact ⟨A,R ++ relabel (j-3) (j-4+(a.den j).length) Y,by
      rw [Wd.den,Product.placed.eq_def a.den,← List.append_assoc,e]⟩
  | .nst _ a b d, X, h => by
    have go : ∀ {s : Sp}, s ∈ (a.atoms ++ b.atoms) ++ d.atoms →
        (∀ j, ∃ A R, A ++ Product.placed s.step X (j+A.length) ++ R = nestS a.den b.den d.den j) →
        ∃ s ∈ (Wd.nst ‹_› a b d).atoms, s.has X = true ∨
          ∀ j, ∃ A R, A ++ Product.placed s.step X (j+A.length) ++ R = (Wd.nst ‹_› a b d).den j :=
      fun m h => ⟨_,m,.inr (by rw [Wd.den]; exact h)⟩
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with h|h
      · obtain ⟨s,m,h⟩ := Wd.has_rows a h
        have m := List.mem_append_left d.atoms (List.mem_append_left b.atoms m)
        rcases h with h|h
        · exact ⟨s,m,.inl h⟩
        · exact go m (nest_rows (p:=True) (q:=False) (r:=False) (fun _ => Product.placed s.step X)
            (fun _ => h) (fun h => h.elim) (fun h => h.elim) (.inl (.inl trivial)))
      · obtain ⟨s,m,h⟩ := Wd.has_rows b h
        have m := List.mem_append_left d.atoms (List.mem_append_right a.atoms m)
        rcases h with h|h
        · exact ⟨s,m,.inl h⟩
        · exact go m (nest_rows (p:=False) (q:=True) (r:=False) (fun _ => Product.placed s.step X)
            (fun h => h.elim) (fun _ => h) (fun h => h.elim) (.inl (.inr trivial)))
    · obtain ⟨s,m,h⟩ := Wd.has_rows d h
      have m := List.mem_append_right (a.atoms ++ b.atoms) m
      rcases h with h|h
      · exact ⟨s,m,.inl h⟩
      · exact go m (nest_rows (p:=False) (q:=False) (r:=True) (fun _ => Product.placed s.step X)
          (fun h => h.elim) (fun h => h.elim) (fun _ => h) (.inr trivial))
  | .mk s0 w p v, X, h => by
    obtain ⟨s,m,h⟩ := Wd.has_rows w h
    refine ⟨s,m,h.imp id fun h j => ?_⟩
    obtain ⟨A,R,e⟩ := h j
    obtain ⟨Z,z⟩ := Wd.mk_ext s0 w p v j
    exact ⟨A,R ++ Z,by rw [z,← List.append_assoc,e]⟩
  | .hi s0 w N, X, h => by
    obtain ⟨s,m,h⟩ := Wd.has_rows w h
    refine ⟨s,m,h.imp id fun h j => ?_⟩
    obtain ⟨A,R,e⟩ := h j
    obtain ⟨Z,z⟩ := Wd.hi_ext s0 w N j
    exact ⟨A,R ++ Z,by rw [z,← List.append_assoc,e]⟩
  | .ptr _ a b, X, h => by
    rcases Bool.or_eq_true_iff.mp h with h|h
    · obtain ⟨s,m,h⟩ := Wd.has_rows a h
      refine ⟨s,List.mem_append_left _ m,h.imp id fun h j => ?_⟩
      obtain ⟨A,R,e⟩ := h j
      exact ⟨A,R ++ (b.den (j+(a.den j).length) ++ ([_] ++ [_])),by
        rw [Wd.den,ptrStep,capStep,two,← List.append_assoc,e]; simp only [List.append_assoc]; rfl⟩
    · obtain ⟨s,m,h⟩ := Wd.has_rows b h
      refine ⟨s,List.mem_append_right _ m,h.imp id fun h j => ?_⟩
      obtain ⟨A,R,e⟩ := h (j+(a.den j).length)
      have e2 : (a.den j ++ A) ++ Product.placed s.step X (j+(a.den j ++ A).length) ++ R =
          two a.den b.den j := by
        rw [two,← e,List.length_append,← add_assoc]
        simp only [List.append_assoc]
      exact ⟨a.den j ++ A,R ++ ([nodeRow j (j+(two a.den b.den j).length)] ++ [nodeRow
        (j+(a.den j).length) (j+(two a.den b.den j).length+1)]),by
          rw [Wd.den,ptrStep,capStep,← List.append_assoc,e2,← List.append_assoc]⟩

theorem Sp.has_len {s : Sp} {X : Pat} (h : s.has X = true) (j : ℕ) : X.length < (s.step j).length := by
  cases s with
  | eps => cases h
  | ins i p q =>
    have ⟨a,b⟩ := stp_parts i p.rows q.rows j
    rw [Sp.step]
    rcases Bool.or_eq_true_iff.mp h with h|h
    · obtain rfl := of_decide_eq_true h; exact a
    · obtain rfl := of_decide_eq_true h; exact b

theorem Wd.has_bound {cs : List SCand} {e : Wd} (mem : e.In cs) (he : e.inc D k = some c)
    {X : Pat} (h : e.has X = true) : X ∈ boundsT cs j (e.den j) ∧ X.length < (e.den j).length := by
  obtain ⟨s,m,h⟩ := e.has_rows h
  obtain ⟨k',hk⟩ := e.atoms_key he s m
  obtain ⟨x,hx,ex,_,wx⟩ := mem s m k' hk
  rcases h with h|h
  · obtain ⟨A,R,q⟩ := e.occ_rows m j
    have l := Sp.has_len h (j+A.length)
    have len := congrArg List.length q
    simp only [List.length_append] at len
    refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,hx,?_⟩),by omega⟩
    rw [← wx] at h
    cases x with
    | none => cases h
    | some x =>
      rcases Bool.or_eq_true_iff.mp h with h|h
      · rw [← of_decide_eq_true h]; exact List.mem_cons_self
      · rw [← of_decide_eq_true h]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  · obtain ⟨A,R,q⟩ := h j
    have ps := s.pos (j+A.length)
    have len := congrArg List.length q
    simp only [List.length_append,Product.placed,relabel_len] at len
    refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨A.length,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨X.length,List.mem_range.mpr (by omega),?_⟩⟩⟩),
      by omega⟩
    rw [ex,← q,Product.placed]
    simp only [List.append_assoc]
    rw [← List.drop_drop,List.drop_left,List.drop_left,List.take_left' (relabel_len _ _ _),
      unl_relabel]

/-- **The search returns on every tree with leaf budgets at most `n`.** -/
theorem readT_complete (n : ℕ) : ∀ k, FullT n k (readT n k)
  | 0, _, _, _, _, l => by omega
  | k+1, s, D, ha, hd, l => by
    have ih := readT_complete n k
    have tr := readT_tree n k
    suffices h : (readT n (k+1) s.rows).isSome = true by
      obtain ⟨D',h⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨s',_,e,h'⟩ := readT_tree n _ _ _ h
      have r := s'.reads h'
      rw [e] at r
      rw [h,r.unique (s.reads hd)]
    rw [readT]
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
      have all := e.in_cands (j:=slot U.rows) ih (by omega) ae
      obtain ⟨y,hy,ky⟩ := e.occ gk hc ne
      obtain ⟨x,hx,_,kx,_⟩ := all y hy q ky
      refine isSome_orElse (isSome_orElse (isSome_orElse (range_hit (m:=U.rows.length)
        (by omega) ?_)))
      rw [List.findSome?_isSome_iff]
      refine ⟨o,by cases o <;> simp,?_⟩
      rw [cutOp_rows,Option.bind_some,tk,ih U E aU hE (by omega),Option.bind_some,rowT]
      refine isSome_orElse' ?_
      rw [List.findSome?_isSome_iff]
      refine ⟨x,hx,?_⟩
      have fi : decide (o = .opn) = true → e.fin q = true := by
        intro ho
        cases f : e.fin q with
        | true => rfl
        | false => exact absurd ⟨of_decide_eq_true ho,f⟩ no
      rw [kx,wordT_complete tr ih (steps_ok tr) rU.ok e _ _ none q _ _ gk jl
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
      have all := e.in_cands (j:=slot U.rows) ih (by omega) ae
      obtain ⟨y,hy,ky⟩ := e.occ gk hc ne
      obtain ⟨x,hx,_,kx,_⟩ := all y hy q ky
      obtain ⟨mb,lb⟩ := Wd.has_bound (j:=slot U.rows) all hc hs
      obtain ⟨f,mf,rf⟩ := e.moves hc
      obtain ⟨b1,e1⟩ := mf.run rU.block rU.len E.rank_eps
      refine isSome_orElse (isSome_orElse (isSome_orElse (range_hit (m:=U.rows.length)
        (by omega) ?_)))
      rw [List.findSome?_isSome_iff]
      refine ⟨o,by cases o <;> simp,?_⟩
      rw [cutOp_rows,Option.bind_some,tk,ih U E aU hE (by omega),Option.bind_some,rowT]
      refine isSome_orElse ?_
      rw [List.findSome?_isSome_iff]
      refine ⟨X.rows,mb,?_⟩
      rw [read_tr ih aX (by omega) hw,Option.bind_some,if_pos le,List.findSome?_isSome_iff]
      refine ⟨x,hx,?_⟩
      have at' : AtT (pureD w).rank (slot U.rows) :=
        ⟨_,_,b1,by rw [List.length_append]; omega,slot_gt rU.len,by rw [slot_add]; omega,e1,by
          rw [pureD_rank,← ew]; exact rf rX.block hs _ E.rank_eps⟩
      have key : (if o = .opn then shutT n (wordT n (readT n k)
          (none :: (cands (readT n k) (slot U.rows) (e.den (slot U.rows))).map some) (pureD w)
            ((e.den (slot U.rows)).length+1))
          (none :: (cands (readT n k) (slot U.rows) (e.den (slot U.rows))).map some) (pureD w) true
            (some X.rows) x.key (slot U.rows) (e.den (slot U.rows))
          else wordT n (readT n k)
            (none :: (cands (readT n k) (slot U.rows) (e.den (slot U.rows))).map some) (pureD w)
            ((e.den (slot U.rows)).length+1) false (some X.rows) x.key (slot U.rows)
            (e.den (slot U.rows))) = some c := by
        rw [kx]
        split
        next op =>
          obtain ⟨sh,fi⟩ := ho.resolve_left fun q => q op
          obtain ⟨c',h'⟩ := Option.isSome_iff_exists.mp (shutT_complete (b:=true) (K:=k) (f:=(e.den (slot U.rows)).length+1) tr (steps_ok tr) (pureD_ok gw)
            (fun e' => wordT_complete tr ih (steps_ok tr) (pureD_ok gw) e' _) e sh (q:=some X.rows)
            at' ae all (fun _ => fi) hs hc (by omega) (by omega))
          obtain ⟨e',_,de,ie,_⟩ := shutT_tree (steps_ok tr) (fun q k j S c h => by
            obtain ⟨e,a,d,i,_,w⟩ := wordT_tree tr (steps_ok tr) _ _ _ _ _ _ h
            exact ⟨e,a,d,i,w⟩) h'
          rw [h',Wd.inc_unique (pureD_ok gw) gk jl at' hc ie de]
        next =>
          exact wordT_complete tr ih (steps_ok tr) (pureD_ok gw) e _ _ (some X.rows) q _ _ gk jl
            at' ae all (fun q => by cases q) hs hc (Nat.lt_succ_self _) (by omega)
      rw [key,Option.bind_some,kx,hd]
      rfl

/-- The search by increasing depth. -/
def treeD (n : ℕ) (U : Pat) : Option Desc :=
  (List.range (U.length+1)).findSome? fun k => readT n (k+1) U

/-- **Exact at each leaf budget.** -/
theorem treeD_iff (n : ℕ) (U : Pat) (D : Desc) : treeD n U = some D ↔
    ∃ s : Tr, s.At n ∧ s.rows = U ∧ s.desc = some D := by
  constructor
  · intro h
    obtain ⟨k,_,h⟩ := List.exists_of_findSome?_eq_some h
    exact readT_tree n _ _ _ h
  · rintro ⟨s,a,rfl,h⟩
    have r : (treeD n s.rows).isSome = true := range_hit (m:=s.rows.length) (Nat.lt_succ_self _)
      (by rw [readT_complete n _ s D a h (Nat.lt_succ_self _)]; rfl)
    obtain ⟨D',r⟩ := Option.isSome_iff_exists.mp r
    obtain ⟨k,_,r'⟩ := List.exists_of_findSome?_eq_some r
    obtain ⟨s',_,e,h'⟩ := readT_tree n _ _ _ r'
    have q := s'.reads h'
    rw [e] at q
    rw [r,q.unique (s.reads h)]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
