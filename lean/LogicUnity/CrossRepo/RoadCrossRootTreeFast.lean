import LogicUnity.CrossRepo.RoadCrossRootTreeRead

/-!
# CROSS-ROOT: a fast reader for the recursive class

Reads words from left to right with a stack; a closing takes the largest step of its word. The
reader is unproved; its answer is checked (`treeF_tree`).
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
variable {U : Pat} {D : Desc} {n : ℕ}

def isPureT (s : Tr) : Bool := (s.desc.bind asExpr).isSome

def skeyLt : SKey → SKey → Bool
  | none, some _ => true
  | some a, some b => keyLt a b
  | _, none => false

/-- The largest step of a word. -/
def Wd.big (e : Wd) : Option Sp :=
  (e.atoms.foldl (fun (b : Option (Sp × SKey)) s => match s.key with
    | none => b
    | some k => match b with
      | none => some (s,k)
      | some (_,k') => if skeyLt k' k then some (s,k) else b) none).map Prod.fst

def Sp.trees : Sp → List Tr
  | .eps => []
  | .ins _ p q => [p,q]

/-- Parts and letters of a word. -/
def Wd.trees : Wd → List Tr
  | .one s => s.trees
  | .put s X => X :: s.trees
  | .sm s _ _ => s.trees
  | .cat a b => a.trees ++ b.trees
  | .cap _ a => a.trees
  | .inn _ a => a.trees
  | .ptr _ a b => a.trees ++ b.trees
  | .ovr _ a _ _ => a.trees
  | .nst _ a b c => (a.trees ++ b.trees) ++ c.trees
  | .hi _ w _ => w.trees
  | .mk _ w _ _ => w.trees

/-- The largest part or letter of a word, if it is larger than `D`. -/
def Wd.max (D : Desc) (e : Wd) : Option Tr :=
  (e.trees.foldl (fun (b : Option Tr × Desc) X => match X.desc.bind asExpr with
    | none => b
    | some w => if cmpG b.2 (pureD w) == .lt then (some X,pureD w) else b) (none,D)).1

/-- The cuts of a word into two words. -/
def Wd.splits : Wd → List (Wd × Wd)
  | .cat a b => (a,b) :: ((Wd.splits a).map (fun t => (t.1,.cat t.2 b)) ++
      (Wd.splits b).map (fun t => (.cat a t.1,t.2)))
  | _ => []

theorem Wd.splits_inc : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c →
    ∀ t ∈ e.splits, (∃ c, t.1.inc D k = some c) ∧ ∃ c, t.2.inc D k = some c
  | .one _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .put _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .sm _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .cap _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .inn _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .ovr _ _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .mk _ _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .hi _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .nst _ _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .ptr _ _ _, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .cat a b, D, k, c, h, t, m => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨⟨x,hx⟩,y,hy⟩
    rcases List.mem_append.mp m with m|m
    · obtain ⟨t,m',rfl⟩ := List.mem_map.mp m
      obtain ⟨p,q,hq⟩ := Wd.splits_inc a hx t m'
      exact ⟨p,cnfAdd q y,by rw [Wd.inc,hq,Option.bind_some,hy]; rfl⟩
    · obtain ⟨t,m',rfl⟩ := List.mem_map.mp m
      obtain ⟨⟨p,hp⟩,q⟩ := Wd.splits_inc b hy t m'
      exact ⟨⟨cnfAdd x p,by rw [Wd.inc,hx,Option.bind_some,hp]; rfl⟩,q⟩

def catT : List (ℕ × Wd) → Option Wd
  | [] => none
  | (_,w)::t => some (t.foldl (fun a b => .cat b.2 a) w)

/-- The steps that can start at slot `j`, with their lengths. -/
def spsAt (g : Pat → Option Tr) (j : ℕ) (S : Pat) : List (Sp × ℕ) :=
  ((List.range (S.length/6+1)).flatMap fun i =>
    let t := (lifted epsStep i j).length
    if S.take t = lifted epsStep i j then
      (List.range (S.length-(t+4))).flatMap fun v =>
        let V := unrel (j+t+2) 2 ((S.drop (t+4)).take (v+1))
        if headOK V && headOK (unrel (j+t) (5+v) ((S.drop (t+5+v)).take 1)) then
          match g V with
          | none => []
          | some p => if isPureT p then
              (List.range (S.length-(t+5+v))).filterMap fun w =>
                let W := unrel (j+t) (5+v) ((S.drop (t+5+v)).take (w+1))
                if !nextOK (j+t+6+v+w) (S.drop (t+6+v+w)) then none else
                  (g W).bind fun q => if isPureT q then some (.ins i p q,t+6+v+w) else none
            else []
        else []
    else []) ++ if S.take 2 = epsStep j then [(.eps,2)] else []

/-- The way to the cut at the slot `a`. -/
def findCut (a : ℕ) : Wd → ℕ → Option (List Dir)
  | .cat x y, j =>
    let m := j+(x.den j).length
    if a = m then some [] else if a < m then (findCut a x j).map (Dir.l :: ·)
      else (findCut a y m).map (Dir.r :: ·)
  | .cap _ x, j => (findCut a x j).map (Dir.c :: ·)
  | .mk _ w p _, j => if w.mkpos p j = a then some [.s] else none
  | _, _ => none

/-- One more row to the cut of the marked word on top of the stack. -/
def markA (a : ℕ) : List (ℕ × Wd) → Option (List (ℕ × Wd))
  | (x,.mk s w p v)::st' => if x < a ∧ w.mkpos p x = a then some ((x,.mk s w p (v+1))::st') else none
  | _ => none

/-- A row to a cut inside a closed word on the stack. -/
def markS (a : ℕ) (st : List (ℕ × Wd)) : Option (List (ℕ × Wd)) :=
  match st.dropWhile (fun p => decide (a ≤ p.1)) with
  | [] => none
  | x::st' => (catT (st.takeWhile (fun p => decide (a ≤ p.1)) ++ [x])).bind fun w =>
    (findCut a w x.1).bind fun p => if (w.dS p).isSome then
      w.big.map fun s => (x.1,Wd.mk s w p 0)::st' else none

/-- The pieces of nested closed words, up to the slot `a`. -/
def unwT (a : ℕ) : ℕ → ℕ → Wd → Option (List Wd)
  | 0, _, _ => none
  | f+1, a0, w => ((w.splits.find? fun q => (q.1.den a0).length == a-a0).map fun q => [q.1,q.2]).orElse
      fun _ => w.splits.findSome? fun q => match q.2 with
        | .cap _ v =>
          let b0 := a0+(q.1.den a0).length
          if b0 < a then (unwT a f b0 v).map fun l => q.1::l else none
        | _ => none

/-- The pieces along the right side of one word. -/
def joinT : List Wd → Option Wd
  | [] => none
  | [w] => some w
  | w::l => (joinT l).map fun e => .cat w e

def scanT (n : ℕ) (g : Pat → Option Tr) : ℕ → ℕ → Pat → List (ℕ × Wd) → Option Wd
  | 0, _, _, _ => none
  | _+1, _, [], st => catT st
  | f+1, pos, r::rs, st =>
    let a := r.1.getD 3 0
    (if r = nodeRow a pos ∧ st.any (fun p => p.1 == a) then
      (catT (st.takeWhile fun p => decide (a ≤ p.1))).bind fun w => w.big.bind fun s =>
        scanT n g f (pos+1) rs ((a,.cap s w)::st.dropWhile fun p => decide (a ≤ p.1))
    else match (if r = nodeRow a pos then (markA a st).orElse fun _ => markS a st else none).orElse fun _ => ((match st with
      | (a0,.cap s w)::st' => if r = nodeRow a pos ∧ a0 < a then
          if a+1 = pos then some ((a0,Wd.inn s w)::st') else
            ((w.splits.find? fun q => (q.1.den a0).length == a-a0).map fun q =>
              (a0,Wd.ptr s q.1 q.2)::st').orElse fun _ =>
            (w.splits.findSome? fun q => match q.2 with
              | .cap _ v =>
                let b0 := a0+(q.1.den a0).length
                if b0 < a then (v.splits.find? fun p => (p.1.den b0).length == a-b0).map fun p =>
                  (a0,Wd.nst s q.1 p.1 p.2)::st' else none
              | _ => none).orElse fun _ =>
            (unwT a a a0 w).bind fun l => if 4 ≤ l.length then
              (joinT l).map fun w => (a0,Wd.hi s w (l.length-3))::st' else none
          else none
      | _ => none) : Option (List (ℕ × Wd))) with
    | some st' => scanT n g f (pos+1) rs st'
    | none =>
      (spsAt g pos (r::rs)).findSome? fun x =>
        let s := x.1
        let l := x.2
        let rest := (r::rs).drop l
        (scanT n g f (pos+l) rest ((pos,.one s)::st)).orElse fun _ =>
          (List.range rest.length).findSome? fun x =>
            let X := unrel pos l (rest.take (x+1))
            if headOK X && nextOK (pos+l+x+1) (rest.drop (x+1)) then
              if (smallG n X).isSome then
                scanT n g f (pos+l+x+1) (rest.drop (x+1)) ((pos,.sm s X n)::st)
              else (g X).bind fun t => if isPureT t then
                scanT n g f (pos+l+x+1) (rest.drop (x+1)) ((pos,.put s t)::st) else none
            else none).orElse fun _ =>
    if st.any (fun p => p.1 == a) then
      (catT (st.takeWhile fun p => decide (a ≤ p.1))).bind fun w => w.big.bind fun s =>
        (List.range rs.length).findSome? fun x =>
          let X := unrel a (pos-a) ((r::rs).take (x+2))
          if nextOK (pos+x+2) (rs.drop (x+1)) then
            match smallG n X with
            | some t => if t = 0 then none else
                scanT n g f (pos+x+2) (rs.drop (x+1))
                  ((a,.ovr s w X n)::st.dropWhile fun p => decide (a ≤ p.1))
            | none => none
          else none
    else none

def guessT (n : ℕ) : ℕ → Pat → Option Tr
  | 0, _ => none
  | k+1, U =>
    if (leafG n U).isSome then some (.leaf U n) else
    let g := guessT n k
    let len := U.length
    let mk := fun (o : Op) (m : ℕ) (S : Pat) => if S.take 2 = epsStep (4+m) then
      (scanT n g (S.length+1) (4+m) S []).bind fun w => w.big.bind fun s =>
        (g (U.take m)).bind fun B =>
          let t := match o, B.desc.bind w.max with
            | .opn, some X => if w.shut then Tr.big o B X s w else Tr.row o B s w
            | _, none => Tr.row o B s w
            | _, some X => Tr.big o B X s w
          if t.desc.isSome then some t else none
      else none
    let a := (U.getLast?.map fun r => r.1.getD 3 0).getD 0
    ((if U.getLast? = some (nodeRow a (3+len)) then
        ((if a = 2+len then
            let b := ((U.dropLast).getLast?.map fun r => r.1.getD 3 0).getD 0
            mk .inn (b-4) ((U.take (len-2)).drop (b-4)) else none).orElse fun _ =>
          mk .cls (a-4) (U.dropLast.drop (a-4))).orElse fun _ =>
          if U = innRows (U.take (len-3)) then (g (U.take (len-3))).map .stub else none
      else none).orElse fun _ =>
        (List.range len).findSome? fun m => mk .opn m (U.drop m))

def treeF (n : ℕ) (U : Pat) : Option Desc :=
  (guessT n (U.length+1) U).bind fun s => if s.rows = U then s.desc else none

theorem treeF_tree (h : treeF n U = some D) : ∃ s : Tr, s.rows = U ∧ s.desc = some D := by
  obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next e => exact ⟨s,e,h⟩
  next => cases h

/-- The answer of the fast reader is right. -/
theorem treeF_sound (h : treeF n U = some D) : Reads U D := by
  obtain ⟨s,e,h⟩ := treeF_tree h
  exact e ▸ s.reads h

/-- The reader: fast first, then the exact search. -/
def treeG (n : ℕ) (U : Pat) : Option Desc := (treeF n U).orElse fun _ => treeD n U

theorem treeG_sound (h : treeG n U = some D) : Reads U D := by
  rcases orElse_split h with h|h
  · exact treeF_sound h
  · obtain ⟨s,_,e,h⟩ := (treeD_iff _ _ _).mp h
    exact e ▸ s.reads h

/-- The class. -/
def TreeBase (U : Pat) : Prop := ∃ s : Tr, s.rows = U ∧ s.desc.isSome = true

mutual
theorem Tr.at_ev : ∀ s : Tr, ∃ N, ∀ n, N ≤ n → s.At n
  | .leaf _ m => ⟨m,fun _ h => by rw [Tr.At]; exact h⟩
  | .src _ => ⟨0,fun _ _ => by rw [Tr.At]; trivial⟩
  | .stub U => by
    obtain ⟨N,h⟩ := U.at_ev
    exact ⟨N,fun n l => by rw [Tr.At]; exact h n l⟩
  | .row _ U s w => by
    obtain ⟨a,h⟩ := U.at_ev
    obtain ⟨b,k⟩ := s.at_ev
    obtain ⟨c,j⟩ := w.at_ev
    exact ⟨max a (max b c),fun n l => by
      rw [Tr.At]; exact ⟨h n (by omega),k n (by omega),j n (by omega)⟩⟩
  | .big _ U X s w => by
    obtain ⟨a,h⟩ := U.at_ev
    obtain ⟨a',h'⟩ := X.at_ev
    obtain ⟨b,k⟩ := s.at_ev
    obtain ⟨c,j⟩ := w.at_ev
    exact ⟨Max.max (Max.max a a') (Max.max b c),fun n l => by
      rw [Tr.At]; exact ⟨h n (by omega),h' n (by omega),k n (by omega),j n (by omega)⟩⟩
theorem Sp.at_ev : ∀ s : Sp, ∃ N, ∀ n, N ≤ n → s.At n
  | .eps => ⟨0,fun _ _ => by rw [Sp.At]; trivial⟩
  | .ins _ p q => by
    obtain ⟨a,h⟩ := p.at_ev
    obtain ⟨b,k⟩ := q.at_ev
    exact ⟨max a b,fun n l => by rw [Sp.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
theorem Wd.at_ev : ∀ e : Wd, ∃ N, ∀ n, N ≤ n → e.At n
  | .one s => by
    obtain ⟨a,h⟩ := s.at_ev
    exact ⟨a,fun n l => by rw [Wd.At]; exact h n l⟩
  | .put s X => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := X.at_ev
    exact ⟨max a b,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
  | .sm s _ m => by
    obtain ⟨a,h⟩ := s.at_ev
    exact ⟨max a m,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),by omega⟩⟩
  | .cat x y => by
    obtain ⟨a,h⟩ := x.at_ev
    obtain ⟨b,k⟩ := y.at_ev
    exact ⟨max a b,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
  | .cap s x => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := x.at_ev
    exact ⟨max a b,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
  | .inn s x => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := x.at_ev
    exact ⟨max a b,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
  | .ovr s x _ m => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := x.at_ev
    exact ⟨max a (max b m),fun n l => by
      rw [Wd.At]; exact ⟨h n (by omega),k n (by omega),by omega⟩⟩
  | .mk s w p v => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := w.at_ev
    exact ⟨max a b,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
  | .hi s w N => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := w.at_ev
    exact ⟨max a b,fun n l => by rw [Wd.At]; exact ⟨h n (by omega),k n (by omega)⟩⟩
  | .nst s x y w => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := x.at_ev
    obtain ⟨c,m⟩ := y.at_ev
    obtain ⟨d,o⟩ := w.at_ev
    exact ⟨max (max a b) (max c d),fun n l => by
      rw [Wd.At]; exact ⟨h n (by omega),k n (by omega),m n (by omega),o n (by omega)⟩⟩
  | .ptr s x y => by
    obtain ⟨a,h⟩ := s.at_ev
    obtain ⟨b,k⟩ := x.at_ev
    obtain ⟨c,m⟩ := y.at_ev
    exact ⟨max a (max b c),fun n l => by
      rw [Wd.At]; exact ⟨h n (by omega),k n (by omega),m n (by omega)⟩⟩
end

/-- **The reader settles on the class**, with the right description. -/
theorem TreeBase.found (h : TreeBase U) : ∃ D, Reads U D ∧ ∃ N, ∀ n, N ≤ n → treeG n U = some D := by
  obtain ⟨s,rfl,h⟩ := h
  obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨N,a⟩ := s.at_ev
  refine ⟨D,s.reads h,N,fun n hn => ?_⟩
  have e := (treeD_iff n s.rows D).mpr ⟨s,a n hn,rfl,h⟩
  rw [treeG]
  cases q : treeF n s.rows with
  | none => exact e
  | some E => rw [(treeF_sound q).unique (s.reads h)]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
