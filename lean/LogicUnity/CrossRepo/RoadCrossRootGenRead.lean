import LogicUnity.CrossRepo.RoadCrossRootGenFast
import LogicUnity.CrossRepo.RoadCrossRootGenParse

/-!
# CROSS-ROOT: a reader for the general closings

`guess` parses a row list into a syntax tree. Nothing is proved about it: `chk` rebuilds the
rows and compares. If the guess fails, the complete search `deepG` runs, so the reader returns
on every tape that has a described tree (`GenBase.found`).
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
variable {U V P Q : Pat} {D E : Desc} {x y : O} {fuel : ℕ} {i : CutAddr}

/-! ## The parser (unproved, checked by `chk`) -/

/-- Undo `placed`: the letter written after `l` rows of a step at slot `j`. -/
def unrel (j l : ℕ) (X : Pat) : Pat :=
  X.map (mapRow fun x => if x < 3 then x else if x = j then 3 else x-(j-4+l))

def headOK (X : Pat) : Bool := X.head? == factorRows.head? || X.head? == rootZero.head?

/-- What can follow a finished part at slot `pos`: nothing, a step, a letter or a closing row. -/
def nextOK (pos : ℕ) (rest : Pat) : Bool := match rest with
  | [] => true
  | r::_ => some r == (epsStep pos).head? || r == nodeRow (r.1.getD 3 0) pos

def isPure (s : Syn) : Bool := (s.desc.bind asExpr).isSome

def cats : List (ℕ × Wrd) → Option Wrd
  | [] => none
  | (_,w)::t => some (t.foldl (fun a b => .cat b.2 a) w)

/-- Read a word in the step `L` from left to right; the stack holds the parts with their
starts, last part first. -/
def scan (n : ℕ) (g : Pat → Option Syn) (L : ℕ → Pat) : ℕ → ℕ → Pat → List (ℕ × Wrd) → Option Wrd
  | 0, _, _, _ => none
  | _+1, _, [], st => cats st
  | f+1, pos, r::rs, st =>
    let l := (L pos).length
    if (r::rs).take l = L pos then
      let rest := (r::rs).drop l
      (scan n g L f (pos+l) rest ((pos,.one)::st)).orElse fun _ =>
        (List.range rest.length).findSome? fun x =>
          let X := unrel pos l (rest.take (x+1))
          if headOK X && nextOK (pos+l+x+1) (rest.drop (x+1)) then
            if (smallG n X).isSome then
              scan n g L f (pos+l+x+1) (rest.drop (x+1)) ((pos,.sm X n)::st)
            else (g X).bind fun s =>
              if isPure s then scan n g L f (pos+l+x+1) (rest.drop (x+1)) ((pos,.put s)::st)
              else none
          else none
    else
      let a := r.1.getD 3 0
      if r = nodeRow a pos ∧ st.any (fun p => p.1 == a) then
        (cats (st.takeWhile fun p => decide (a ≤ p.1))).bind fun w =>
          scan n g L f (pos+1) rs ((a,.cap w)::st.dropWhile fun p => decide (a ≤ p.1))
      else none

/-- Read a word in an inscribed step of stage `i` at slot `j`. -/
def wordAt (n : ℕ) (g : Pat → Option Syn) (j : ℕ) (S : Pat) (i : ℕ) :
    Option (Option (ℕ × Syn × Syn) × Wrd) :=
  let t := (lifted epsStep i j).length
  if S.take t = lifted epsStep i j then
    (List.range S.length).findSome? fun v =>
      let V := unrel (j+t+2) 2 ((S.drop (t+4)).take (v+1))
      if headOK V && headOK (unrel (j+t) (5+v) ((S.drop (t+5+v)).take 1)) then
        (g V).bind fun p => if isPure p then
          (List.range (S.length-(t+5+v))).findSome? fun w =>
            let W := unrel (j+t) (5+v) ((S.drop (t+5+v)).take (w+1))
            if !nextOK (j+t+6+v+w) (S.drop (t+6+v+w)) then none else (g W).bind fun q => if isPure q then
              (scan n g (inscribe (atBlock V) W (lifted epsStep i)) (S.length+1) j S []).map
                fun e => (some (i,p,q),e)
            else none
        else none
      else none
  else none

/-- Read a word at slot `j` together with its step. -/
def word (n : ℕ) (g : Pat → Option Syn) (j : ℕ) (S : Pat) :
    Option (Option (ℕ × Syn × Syn) × Wrd) :=
  if S.take 2 = epsStep j then
    ((scan n g epsStep (S.length+1) j S []).map fun w => (none,w)).orElse fun _ =>
      (List.range (S.length/6+1)).findSome? (wordAt n g j S)
  else none

def build (o : Op) (B : Syn) : Option (ℕ × Syn × Syn) × Wrd → Syn
  | (none,e) => .eps o B e
  | (some (i,p,q),e) => .step i o B p q e

def guess (n : ℕ) : ℕ → Pat → Option Syn
  | 0, _ => none
  | k+1, U =>
    if (leafG n U).isSome then some (.leaf U n) else
    let g := guess n k
    let len := U.length
    let mk := fun (o : Op) (m : ℕ) (S : Pat) =>
      (word n g (4+m) S).bind fun w => (g (U.take m)).map fun B => build o B w
    let a := (U.getLast?.map fun r => r.1.getD 3 0).getD 0
    ((if U.getLast? = some (nodeRow a (3+len)) then
        ((if a = 2+len then
            let b := ((U.dropLast).getLast?.map fun r => r.1.getD 3 0).getD 0
            mk .inn (b-4) ((U.take (len-2)).drop (b-4)) else none).orElse fun _ =>
          mk .cls (a-4) (U.dropLast.drop (a-4))).orElse fun _ =>
          if U = innRows (U.take (len-3)) then (g (U.take (len-3))).map .stub else none
      else none).orElse fun _ =>
        (List.range len).findSome? fun m => mk .opn m (U.drop m))

/-! ## The reader -/

def chk (U : Pat) (s : Syn) : Option Desc := if s.rows = U then s.desc else none

/-- The fast reader. -/
def fastD (n : ℕ) (U : Pat) : Option Desc := (guess n (U.length+1) U).bind (chk U)

def genD (n : ℕ) (U : Pat) : Option Desc := (fastD n U).orElse fun _ => deepG n U

theorem chk_sound {s : Syn} (h : chk U s = some D) : Reads U D := by
  unfold chk at h
  split at h
  next e => exact e ▸ s.reads h
  next => cases h

theorem fastD_sound (h : fastD fuel U = some D) : Reads U D := by
  obtain ⟨s,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact chk_sound h

/-- **Sound on every row list.** -/
theorem genD_sound (h : genD fuel U = some D) : Reads U D := by
  rcases orElse_split h with h|h
  · exact fastD_sound h
  · obtain ⟨s,_,e,h⟩ := (deepG_iff _ _ _).mp h
    exact e ▸ s.reads h

/-- The class: row lists with a described syntax tree. -/
def GenBase (U : Pat) : Prop := ∃ s : Syn, s.rows = U ∧ s.desc.isSome = true

theorem GenBase.found (h : GenBase U) :
    ∃ N, ∀ fuel, N ≤ fuel → (genD fuel U).isSome = true := by
  obtain ⟨s,rfl,h⟩ := h
  obtain ⟨D,e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨N,a⟩ := s.at_ev
  refine ⟨N,fun fuel hf => orElse_some ?_⟩
  rw [(deepG_iff fuel s.rows D).mpr ⟨s,a fuel hf,rfl,e⟩]
  rfl

theorem GenBase.reads (h : GenBase U) : ∃ D, Reads U D := by
  obtain ⟨s,rfl,h⟩ := h
  obtain ⟨D,e⟩ := Option.isSome_iff_exists.mp h
  exact ⟨D,s.reads e⟩

/-! ## The clause and the comparison -/

def genC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then (genD fuel (P.drop 3)).bind (nameC fuel) else none

/-- The clause with the fast reader only. -/
def fastC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then (fastD fuel (P.drop 3)).bind (nameC fuel) else none

theorem fastC_sound (h : fastC fuel P = some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold fastC at h
  split at h
  next c =>
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    have r := fastD_sound hD
    refine ⟨D.rank,?_,nameC_sound r.ok h⟩
    rw [c]
    exact r.block.rank
  next => cases h

/-- **Sound on every tape, with no promise.** -/
theorem genC_sound (h : genC fuel P = some i) : ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold genC at h
  split at h
  next c =>
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    have r := genD_sound hD
    refine ⟨D.rank,?_,nameC_sound r.ok h⟩
    rw [c]
    exact r.block.rank
  next => cases h

def GenIn (P : Pat) : Prop := ∃ U, P = stem ++ U ∧ GenBase U

theorem genC_settles (h : GenIn P) : Some' fun fuel => genC fuel P := by
  obtain ⟨U,rfl,h⟩ := h
  obtain ⟨N,f⟩ := h.found
  obtain ⟨D,rd⟩ := h.reads
  obtain ⟨M,n⟩ := nameC_total rd.ok
  refine ⟨max N M,fun fuel hf => ?_⟩
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp (f fuel (by omega))
  have d : (stem ++ U).drop 3 = U := rfl
  obtain rfl := (genD_sound hE).unique rd
  dsimp only
  rw [genC,d,if_pos rfl,hE]
  exact n fuel (by omega)

/-! ## The earlier class is included -/

def ofLetter : Option Src → Wrd
  | none => .one
  | some i => .put (.src (ltr i))

def ofSeg {ι : Type} (k : ι → Wrd) : SegE ι → Wrd
  | .atom i => k i
  | .cat a b => .cat (ofSeg k a) (ofSeg k b)
  | .rep a m => .rep (ofSeg k a) m
  | .cap a => .cap (ofSeg k a)

theorem ofSeg_den {ι : Type} {k : ι → Wrd} {A : ι → ℕ → Pat} {L : ℕ → Pat}
    (h : ∀ i, (k i).den L = A i) : ∀ e : SegE ι, (ofSeg k e).den L = e.den A
  | .atom i => h i
  | .cat a b => by rw [ofSeg,Wrd.den,ofSeg_den h a,ofSeg_den h b]; rfl
  | .rep a m => by rw [ofSeg,Wrd.den,ofSeg_den h a]; rfl
  | .cap a => by rw [ofSeg,Wrd.den,ofSeg_den h a]; rfl

theorem ofSeg_inc {ι : Type} {k : ι → Wrd} (h : ∀ i, ((k i).inc).isSome = true) :
    ∀ e : SegE ι, ((ofSeg k e).inc).isSome = true
  | .atom i => h i
  | .cat a b => by
    obtain ⟨c,x⟩ := Option.isSome_iff_exists.mp (ofSeg_inc h a)
    obtain ⟨d,y⟩ := Option.isSome_iff_exists.mp (ofSeg_inc h b)
    rw [ofSeg,Wrd.inc,x,y]; rfl
  | .rep a m => by
    obtain ⟨c,x⟩ := Option.isSome_iff_exists.mp (ofSeg_inc h a)
    rw [ofSeg,Wrd.inc,x]; rfl
  | .cap a => by
    obtain ⟨c,x⟩ := Option.isSome_iff_exists.mp (ofSeg_inc h a)
    rw [ofSeg,Wrd.inc,x]; rfl

theorem src_desc {p : Src} (l : p.lv4.isSome = true) :
    (Syn.src p).desc = some (pureD (form p.term)) := by rw [Syn.desc,if_pos l]

theorem letter_inc (i : Option Src) : ((ofLetter i).inc).isSome = true := by
  cases i with
  | none => rw [ofLetter,Wrd.inc]; rfl
  | some i =>
    rw [ofLetter,Wrd.inc,src_desc (ltr_ok i),Option.bind_some,asExpr_pure]; rfl

theorem letter_den (L : ℕ → Pat) (i : Option Src) : (ofLetter i).den L = advAtoms L LX i := by
  cases i <;> rw [ofLetter,Wrd.den] <;> rfl

theorem step_desc {o : Op} {s : Syn} {p q : Src} {e : Wrd} (hs : s.desc.isSome = true)
    (lp : p.lv4.isSome = true) (lq : q.lv4.isSome = true) (he : e.inc.isSome = true)
    (ho : o ≠ .opn) : (Syn.step 0 o s (.src p) (.src q) e).desc.isSome = true := by
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp he
  rw [Syn.desc,hD,src_desc lp,src_desc lq,hc]
  simp only [Option.bind_some,asExpr_pure]
  have z : ∀ w, fineB 0 w = true := fun w => by cases w <;> rfl
  have zs : ∀ c, fineSumB 0 c = true := fun c => List.all_eq_true.mpr fun d _ => by
    rcases d with ⟨_|w,_⟩
    · rfl
    · exact z w
  cases o
  · exact absurd rfl ho
  all_goals
    simp only [opAmt,Option.bind_some,z,zs,Bool.and_self,if_true]
    rfl

theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.SymBase.gen (h : SymBase U) :
    GenBase U := by
  induction h with
  | @mixed U r =>
    refine ⟨.leaf U 0,by rw [Syn.rows],?_⟩
    rw [Syn.desc]
    refine orElse_some' ?_
    rw [Option.isSome_map]
    exact r
  | @small U x a e =>
    have b := a.block
    obtain ⟨_,hb,_⟩ := a
    obtain ⟨N,ex⟩ := Compose.Tm.builds_ex hb
    refine ⟨.leaf U N,by rw [Syn.rows],?_⟩
    rw [Syn.desc]
    refine orElse_some ?_
    obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp (ex N le_rfl _ (Nat.lt_succ_self _))
    have r := Compose.Tm.expo_reads
      (fun h => Compose.Tm.pathLeaf_sound epsilon_jump N h) _ hA
    have v : Compose.Tm.val A = x := r.unique (by rw [e]; exact b)
    obtain ⟨f,rfl⟩ := Compose.Tm.eps_form r.1 (by rw [v,e])
    rw [hA]
    rfl
  | @close U p q h e lp lq ih =>
    obtain ⟨s,rfl,hs⟩ := ih
    refine ⟨.step 0 .cls s (.src p) (.src q) (ofSeg ofLetter e),?_,
      step_desc hs lp lq (ofSeg_inc letter_inc e) (by decide)⟩
    rw [Syn.rows,Syn.rows,Syn.rows,ofSeg_den (letter_den _)]
    rfl
  | @eps U h e ih =>
    obtain ⟨s,rfl,hs⟩ := ih
    refine ⟨.eps .cls s (ofSeg (fun _ => .one) e),?_,?_⟩
    · rw [Syn.rows,ofSeg_den (A:=fun _ => epsStep) (fun _ => by rw [Wrd.den])]
      rfl
    · obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp
        (ofSeg_inc (k:=fun _ : Unit => Wrd.one) (fun _ => by rw [Wrd.inc]; rfl) e)
      rw [Syn.desc,hD,hc]; rfl
  | @epsInner U h ih =>
    obtain ⟨s,rfl,hs⟩ := ih
    refine ⟨.stub s,by rw [Syn.rows],?_⟩
    rw [Syn.desc,Option.isSome_map]
    exact hs
  | @inner U p q h lp lq ih =>
    obtain ⟨s,rfl,hs⟩ := ih
    refine ⟨.step 0 .inn s (.src p) (.src q) .one,?_,
      step_desc hs lp lq (by rw [Wrd.inc]; rfl) (by decide)⟩
    rw [Syn.rows,Syn.rows,Syn.rows,Wrd.den]
    rfl

theorem _root_.LogicUnity.CrossRepo.RoadCrossRoot.Calc.SymIn.gen (h : SymIn P) : GenIn P := by
  obtain ⟨U,e,h,_⟩ := h
  exact ⟨U,e,h.gen⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
