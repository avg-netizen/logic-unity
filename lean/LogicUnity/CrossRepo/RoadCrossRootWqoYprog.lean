import LogicUnity.CrossRepo.RoadCrossRootWqoXfast
/-!
# CROSS-ROOT: a reader for wide blocks that follows the rows, the program

`rdF U`: the exponent of the block `U`. A block is cut at its places as a product, a power, a self-power, a block with an inner closing, or a base and a word; a word is cut
into a word and a step, a letter, a closing, or rows to a cut. The answers for the same rows are collected by what they say of the word (`Ke`: its largest step, its amounts, its
last step), with the parts, letters and cuts seen in some reading (`It`).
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer unlayer_relabel)
namespace Wide

/-! ## Collecting -/

section grp
variable {κ β : Type} [DecidableEq κ] [DecidableEq β]

/-- Put the notes of an answer to an equal answer. -/
def put (k : κ) (L : List β) : List (κ × List β) → List (κ × List β)
  | [] => [(k,L.eraseDups)]
  | (k',L')::r => if k = k' then (k',(L' ++ L).eraseDups)::r else (k',L')::put k L r
def grp (l : List (κ × List β)) : List (κ × List β) := l.foldr (fun p r => put p.1 p.2 r) []

theorem put_out {k k' : κ} {L M : List β} : ∀ {r : List (κ × List β)}, (k',M) ∈ put k L r →
    ((k' = k ∨ ∃ N, (k',N) ∈ r) ∧ ∀ x ∈ M, (k' = k ∧ x ∈ L) ∨ ∃ N, (k',N) ∈ r ∧ x ∈ N)
  | [], h => by
    rw [put,List.mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.inl rfl,fun x m => .inl ⟨rfl,List.mem_eraseDups.mp m⟩⟩
  | (c,N)::r, h => by
    rw [put] at h
    split at h
    next e =>
      rcases List.mem_cons.mp h with h|h
      · rw [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨.inl e.symm,fun x m => ?_⟩
        rcases List.mem_append.mp (List.mem_eraseDups.mp m) with m|m
        · exact .inr ⟨N,List.mem_cons_self,m⟩
        · exact .inl ⟨e.symm,m⟩
      · exact ⟨.inr ⟨M,List.mem_cons_of_mem _ h⟩,fun x m => .inr ⟨M,List.mem_cons_of_mem _ h,m⟩⟩
    next =>
      rcases List.mem_cons.mp h with h|h
      · exact ⟨.inr ⟨M,h ▸ List.mem_cons_self⟩,fun x m => .inr ⟨M,h ▸ List.mem_cons_self,m⟩⟩
      · obtain ⟨a,b⟩ := put_out h
        refine ⟨a.imp id fun ⟨N,m⟩ => ⟨N,List.mem_cons_of_mem _ m⟩,fun x m => (b x m).imp id fun ⟨N,m,y⟩ => ⟨N,List.mem_cons_of_mem _ m,y⟩⟩
theorem put_new {k : κ} {L : List β} : ∀ {r : List (κ × List β)}, ∃ M, (k,M) ∈ put k L r ∧ L ⊆ M
  | [] => ⟨_,List.mem_singleton_self _,fun _ m => List.mem_eraseDups.mpr m⟩
  | (c,N)::r => by
    rw [put]
    split
    next e => subst e; exact ⟨_,List.mem_cons_self,fun _ m => List.mem_eraseDups.mpr (List.mem_append_right _ m)⟩
    next =>
      obtain ⟨M,a,b⟩ := put_new (k:=k) (L:=L) (r:=r)
      exact ⟨M,List.mem_cons_of_mem _ a,b⟩
theorem put_old {k k' : κ} {L N : List β} : ∀ {r : List (κ × List β)}, (k',N) ∈ r → ∃ M, (k',M) ∈ put k L r ∧ N ⊆ M
  | (c,N')::r, h => by
    rw [put]
    split
    next e =>
      rcases List.mem_cons.mp h with h|h
      · rw [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨_,List.mem_cons_self,fun _ m => List.mem_eraseDups.mpr (List.mem_append_left _ m)⟩
      · exact ⟨N,List.mem_cons_of_mem _ h,fun _ m => m⟩
    next =>
      rcases List.mem_cons.mp h with h|h
      · exact ⟨N,h ▸ List.mem_cons_self,fun _ m => m⟩
      · obtain ⟨M,a,b⟩ := put_old (k:=k) (L:=L) h
        exact ⟨M,List.mem_cons_of_mem _ a,b⟩

/-- Every collected answer is an answer, and so is every note of it. -/
theorem grp_out {k : κ} {M : List β} : ∀ {l : List (κ × List β)}, (k,M) ∈ grp l → (∃ N, (k,N) ∈ l) ∧ ∀ x ∈ M, ∃ N, (k,N) ∈ l ∧ x ∈ N
  | [], h => by cases h
  | (c,L)::l, h => by
    obtain ⟨a,b⟩ := put_out (show (k,M) ∈ put c L (grp l) from h)
    refine ⟨?_,fun x m => ?_⟩
    · rcases a with rfl|⟨N,m⟩
      · exact ⟨L,List.mem_cons_self⟩
      · obtain ⟨N,m⟩ := (grp_out m).1; exact ⟨N,List.mem_cons_of_mem _ m⟩
    · rcases b x m with ⟨rfl,m⟩|⟨N,m,y⟩
      · exact ⟨L,List.mem_cons_self,m⟩
      · obtain ⟨N,m,y⟩ := (grp_out m).2 x y; exact ⟨N,List.mem_cons_of_mem _ m,y⟩
/-- No answer is lost, and no note. -/
theorem grp_in {k : κ} {L : List β} : ∀ {l : List (κ × List β)}, (k,L) ∈ l → ∃ M, (k,M) ∈ grp l ∧ L ⊆ M
  | (c,N)::l, h => by
    rcases List.mem_cons.mp h with h|h
    · rw [Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      exact put_new
    · obtain ⟨M,a,b⟩ := grp_in h
      obtain ⟨M',a',b'⟩ := put_old (k:=c) (L:=N) a
      exact ⟨M',a',b.trans b'⟩
end grp

/-! ## Words -/

/-- What is noted of a word: a part, letter or factor `X` of epsilon rank; one that counts for the closing; a cut at the slot `x` with its two depths and its
depth for rows, alone or together with a part, letter or factor in the same reading. -/
inductive It
  | has (X : Pat)
  | hit (X : Pat)
  | ent (x : ℕ) (d d' : Option ℕ) (s : Option (ℕ × ℕ)) (o : Option Pat)
  deriving DecidableEq
/-- The largest step, the amounts in the steps of a list, the last step. -/
abbrev Ke := Option SK × List (Option Tm) × Option SK
instance : DecidableEq Ke :=
  have : DecidableEq (Option SK) := inferInstance
  have : DecidableEq (List (Option Tm)) := inferInstance
  fun a b => @instDecidableEqProd _ _ inferInstance (@instDecidableEqProd _ _ inferInstance inferInstance) a b

/-- The amount in the step `k`. -/
def lkp (k : SK) : List SK → List (Option Tm) → Option Tm
  | k'::Ks, t::l => if k = k' then t else lkp k Ks l
  | _, _ => none
/-- The key of a closing, a letter or rows with the exponent `e` on a word. -/
def clK (a : At) (Ks : List SK) (e : Tm) (u : Ke) : Ke :=
  (u.1,Ks.map (fun k => u.1.bind fun k' => (nzT (lkp k' Ks u.2.1)).bind fun c => absS a k k' (mulPow c e)),u.1)
def catK (u v : Ke) : Ke :=
  (u.1.bind fun k => v.1.map fun k' => maxS k k',List.zipWith (fun x y => x.bind fun c => y.map fun d => add c d) u.2.1 v.2.1,v.2.2)

def itL : It → List It
  | .hit _ => []
  | t => [t]
def itR : It → List It
  | .has X => [.has X]
  | .hit _ => []
  | .ent x _ d' _ o => [.ent x d' d' none o]
def itC : It → List It
  | .has X => [.has X,.hit X]
  | .hit _ => []
  | .ent x d _ s o => [.ent x d (d.map (·+1)) (match d with | some m => some (m,0) | none => s) o]
/-- Parts and letters below a closing. -/
def itO : It → List It
  | .has X => [.has X,.hit X]
  | _ => []
/-- The cuts of a word together with the parts and letters of another. -/
def itX (L M : List It) : List It := L.flatMap fun t => match t with
  | .ent x d d' s none => M.flatMap fun u => match u with
    | .has X => [.ent x d d' s (some X)]
    | _ => []
  | _ => []
/-- The notes of rows to a cut at the slot `x` with the depth `s`, over a word with the notes `L`. -/
def itM (x : ℕ) (s s' : ℕ × ℕ) (L : List It) : List It := L.flatMap fun t => match t with
  | .ent y _ _ q (some X) => if y = x ∧ q = some s then [.has X,.hit X,.ent x none none (some s') (some X)] else []
  | _ => []

/-- The answers of a reader of blocks. -/
abbrev Rb := Pat → List (Tm × List Pat)
variable (rb : Rb)

/-- The atoms from the seed on. -/
def atmsL (U : Pat) : List At := (rb U).filterMap fun t => atL (some t.1)
def atms (U : Pat) : List At := (rb U).filterMap fun t => atm (some t.1)

/-- The steps that a list of rows can be, with their parts. -/
def stK (j : ℕ) (S : Pat) : List (SK × List It) := match stepOf j S with
  | none => []
  | some none => [(none,[])]
  | some (some (i,X,Y)) => (atmsL rb X).flatMap fun u => (atmsL rb Y).map fun v => (some (i,u,v),[.has X,.has Y])

/-- A word that is one step. -/
def ansS (a : At) (Ks : List SK) (j : ℕ) (S : Pat) : List (Ke × List It) :=
  (stK rb j S).flatMap fun s => if s.1 ∈ Ks then [((some s.1,Ks.map (fun k => absS a k s.1 oneT),some s.1),s.2)] else []
/-- A closing over the word with the answers `A`; its rows are `R` at the slot `j+i`. -/
def ansC (a : At) (Ks : List SK) (j i : ℕ) (R : Pat) (A : List (Ke × List It)) : List (Ke × List It) :=
  if R = [nodeRow j (j+i)] then A.map fun u => (clK a Ks oneT u.1,u.2.flatMap itC) else []
/-- A letter. -/
def ansL (a : At) (Ks : List SK) (j i : ℕ) (R : Pat) (A : List (Ke × List It)) : List (Ke × List It) :=
  let X := unlayer (j-3) (j-4+i) R
  if R = relabel (j-3) (j-4+i) X then (rb X).flatMap fun x => if letB (some x.1) = true then
    A.map fun u => (clK a Ks x.1 u.1,u.2.flatMap itO ++ x.2.flatMap fun Y => .has Y::(if (atm (some x.1)).isNone = true then [.hit Y] else [])) else []
  else []
/-- Rows to the cut noted by `t`. -/
def ansR (a : At) (Ks : List SK) (j i : ℕ) (R : Pat) (u : Ke × List It) : It → List (Ke × List It)
  | .ent x _ _ (some s) none => if R ≠ [] ∧ R = rowsTo x (j+i) R.length then
      [(clK a Ks (rpT (s.2+(R.length-1)) s.1) u.1,.ent x none none (some (s.1,s.2+(R.length-1)+1)) none::itM x s (s.1,s.2+(R.length-1)+1) u.2)] else []
  | _ => []
/-- Two words. -/
def ansW (j i : ℕ) (A B : List (Ke × List It)) : List (Ke × List It) :=
  B.flatMap fun v => A.map fun u => 
    let L := u.2.flatMap itL
    let M := v.2.flatMap itR
    let N := [.ent (j+i) (some 0) (some 0) none none]
    (catK u.1 v.1,N ++ (L ++ (M ++ (itX L M ++ (itX M L ++ (itX N L ++ itX N M))))))
/-- The readings of the rows `S` at the slot `j` as a word over the base `a`, from the readings `rec` of shorter rows. -/
def wdB (a : At) (Ks : List SK) (rec : ℕ → Pat → List (Ke × List It)) (j : ℕ) (S : Pat) : List (Ke × List It) :=
  if (Co.pw j S).isSome = true then grp (ansS rb a Ks j S ++
    (List.range S.length).flatMap fun i => if i = 0 then [] else match rec j (S.take i) with
      | [] => []
      | A => ansC a Ks j i (S.drop i) A ++ (ansL rb a Ks j i (S.drop i) A ++
          (A.flatMap (fun u => u.2.flatMap (ansR a Ks j i (S.drop i) u)) ++ ansW j i A (rec (j+i) (S.drop i))))) else []
def wdF (a : At) (Ks : List SK) : ℕ → ℕ → Pat → List (Ke × List It)
  | 0, _, _ => []
  | m+1, j, S => wdB rb a Ks (wdF a Ks m) j S

/-- A table of answers that are found when they are needed. -/
abbrev WTab := List ((ℕ × Pat) × Thunk (List (Ke × List It)))
def wlk (a : At) (Ks : List SK) (tb : WTab) (j : ℕ) (S : Pat) : List (Ke × List It) := match tb.find? fun e => decide (e.1 = (j,S)) with
  | some e => e.2.get
  | none => wdF rb a Ks (S.length+1) j S
def wtab (a : At) (Ks : List SK) : List (ℕ × Pat) → WTab
  | [] => []
  | (j,S)::r => let tb := wtab a Ks r
    ((j,S),Thunk.mk fun _ => wdB rb a Ks (wlk rb a Ks tb) j S)::tb
/-- All pieces of a list of rows, the longer ones first. -/
def segs (j : ℕ) (S : Pat) : List (ℕ × Pat) := (List.range S.length).flatMap fun d => (List.range (d+1)).map fun s => (j+s,(S.drop s).take (S.length-d))
/-- The readings of a word. -/
def wdT (a : At) (Ks : List SK) (j : ℕ) (S : Pat) : List (Ke × List It) := wlk rb a Ks (wtab rb a Ks (segs j S)) j S

/-- The steps in a word. -/
def keysF (j : ℕ) (S : Pat) : List SK := ((List.range (S.length+1)).flatMap fun i => (List.range (S.length+1)).flatMap fun l =>
  (stK rb (j+i) ((S.drop i).take l)).map (·.1)).eraseDups

/-- The exponents of a row with the word `S`, the amount taken over `b`. -/
def rowF (S : Pat) (j : ℕ) (b : At) (h : List It → Bool) : List Tm :=
  let Ks := keysF rb j S
  (wdT rb b Ks j S).filterMap fun u => u.1.1.bind fun k => if u.1.2.2 = some k ∧ h u.2 = true then (lkp k Ks u.1.2.1).bind (finT k b) else none
def hitO : It → List Pat
  | .hit X => [X]
  | _ => []
/-- The blocks that count for the closing of the word `S`. -/
def hitsF (S : Pat) (j : ℕ) (b : At) : List Pat := ((wdT rb b (keysF rb j S) j S).flatMap fun u => u.2.flatMap hitO).eraseDups

/-- Exponents by the quick reader of the tool. -/
def expQF (U : Pat) : Option (Te Ix) := Tool.expPR Tool.reader (U.length+1) U
theorem expQF_eq : expQF = expQ := by funext U; rw [expQF,Tool.expPR_eq]; rfl

/-! ## Blocks -/

abbrev Ab := List (Tm × List Pat)
/-- The block itself is noted if it has epsilon rank. -/
def nte (t : Tm) (U : Pat) (L : List Pat) : List Pat := if (atm (some t)).isSome = true then U::L else L
def ansM (U V W : Pat) : Ab := if U = product V W then (rb V).flatMap fun x => (rb W).map fun y => (add x.1 y.1,nte (add x.1 y.1) U (x.2++y.2)) else []
def ansP (U V W : Pat) : Ab := if U = layer 1 V W then (rb V).flatMap fun x => (nzT (some x.1)).toList.flatMap fun a => (rb W).map fun y => (mulPow a y.1,nte (mulPow a y.1) U (x.2++y.2)) else []
def ansF (U : Pat) : Ab := if U ≠ [] ∧ U = Calc.ready U.dropLast then (rb U.dropLast).filterMap fun x => (nzT (some x.1)).map fun a => (mulPow a a,nte (mulPow a a) U x.2) else []
def ansU (U V : Pat) : Ab := if U = innRows V then (atms rb V).map fun a => (.at (outA none a towT) .z,[U]) else []
def ansB (U V R : Pat) (j : ℕ) : Ab := if (Co.pw j R).isSome = true then (atms rb V).flatMap fun a =>
    ((rowF rb R j a fun _ => true) ++
      (hitsF rb R j a).flatMap fun X => (atms rb X).flatMap fun x => if (cmpA a x != .gt) = true then rowF rb R j x fun L => decide (It.hit X ∈ L) else []).map
        fun t => (t,[U]) else []
/-- The readings of the rows `U` as a block, from the readings `rb` of shorter rows. -/
def blB (U : Pat) : Ab := grp (((expQF U).toList.map fun t => (ofT t,nte (ofT t) U [])) ++ (ansF rb U ++
  (List.range U.length).flatMap fun i => if i = 0 then [] else
    ansM rb U (U.take i) (unlift i (U.drop i)) ++ (ansP rb U (U.take i) (unlayer 1 i (U.drop i)) ++
      (ansU rb U (U.take i) ++ ansB rb U (U.take i) (U.drop i) (4+i)))))
def blF : ℕ → Rb
  | 0, _ => []
  | n+1, U => blB (blF n) U

abbrev BTab := List (Pat × Thunk Ab)
def blk (tb : BTab) : Rb := fun U => match tb.find? fun e => decide (e.1 = U) with
  | some e => e.2.get
  | none => blF (U.length+1) U
def btab : List Pat → BTab
  | [] => []
  | U::r => let tb := btab r
    (U,Thunk.mk fun _ => blB (blk tb) U)::tb

/-- Rows that may be read as parts of `U`. -/
def subs (U : Pat) : List Pat := U.dropLast::(List.range U.length).flatMap fun i => if i = 0 then [] else
  let V := U.take i
  let R := U.drop i
  (if U = product V (unlift i R) then [V,unlift i R] else []) ++ ((if U = layer 1 V (unlayer 1 i R) then [V,unlayer 1 i R] else []) ++
    ((if U = innRows V then [V] else []) ++ if (Co.pw (4+i) R).isSome = true then V::(segs (4+i) R).flatMap fun e =>
      (match stepOf e.1 e.2 with | some (some (_,X,Y)) => [X,Y] | _ => []) ++
        (List.range e.2.length).filterMap fun l => if l = 0 then none else
          let T := e.2.drop l
          let X := unlayer (e.1-3) (e.1-4+l) T
          if T = relabel (e.1-3) (e.1-4+l) X ∧ (Co.pw e.1 (e.2.take l)).isSome = true then some X else none else []))
/-- All rows that may be asked for, the longer ones first. -/
def allS : ℕ → List Pat → List Pat → List Pat
  | 0, _, acc => acc
  | m+1, l, acc => match l with
    | [] => acc
    | U::l => if U ∈ acc then allS m l acc else allS m (subs U ++ l) (U::acc)
def tbF (U : Pat) : BTab := btab ((allS (2^(U.length+8)) [U] []).mergeSort fun V W => decide (W.length ≤ V.length))

/-- **The exponent of a block**, read from its rows. -/
def rdF (U : Pat) : Option Tm := (blk (tbF U) U).head?.map (·.1)

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
