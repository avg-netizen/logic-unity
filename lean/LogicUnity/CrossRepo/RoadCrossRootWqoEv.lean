import LogicUnity.CrossRepo.RoadCrossRootWqoSxd
/-!
# CROSS-ROOT: the amount program without repeated work

`Co.am` and `Co.ds` evaluate the same part of a nest of marked rows more than once. `Co.ev K Λ D C j` builds one record for every part of `C`, that
is for every position (read off the program, no theorem), with what is known there: the largest step, the amount as a function of the step, the marked
cuts and the nested closings. The functions in a record can be applied more than once.
* **`Co.ev_eq`**: these are `Co.top`, `Co.am`, `Co.ds`, `Co.fl`, for all readings `K`, `Λ` and every base.
* `rowE_eq`, **`levE_eq`**: one level of the test with `Co.ev` and with the tables of `WqoSxd` is `lev`.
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
variable {j x : ℕ} {D : Desc} {k : SKey} {g : Rdr} {B : Pat → Option Desc}

/-- What is known of a word at its place. -/
structure Ev where
  t : Option SKey
  a : SKey → Option Cnf
  d : ℕ → Option (ℕ × ℕ)
  f : ℕ → SKey → Option (Cnf × ℕ)

namespace Co

/-- **The amount program, each part once.** The values that are needed at several places are kept (`Thunk`). -/
def ev (K : ℕ → Pat → Option SKey) (Λ : Lam) (D : Desc) : Co → ℕ → Ev
  | .st T, j =>
    let t := Thunk.mk fun _ => K j T
    ⟨t.get,fun k => t.get.bind fun m => absorbS D k m [(none,0)],fun _ => none,fun _ _ => none⟩
  | .cat a b, j =>
    let l := j+(a.den j).length
    let r := ev K Λ D a j
    let s := ev K Λ D b l
    ⟨r.t.bind fun x => s.t.map (maxK x),fun k => (r.a k).bind fun c => (s.a k).map fun d => cnfAdd c d,
      fun x => if x < l then r.d x else none,
      fun x k => (r.a k).bind fun c => if x = l then (s.a k).map fun d => (cnfAdd c d,0) else (s.f x k).map fun t => (cnfAdd c t.1,t.2)⟩
  | .ov a X, j =>
    let r := ev K Λ D a j
    let v := Thunk.mk fun _ => match a.asSt with
      | some _ => Λ.dig X
      | none => r.t.bind fun m => (r.a m).bind fun c => Λ.cls X c
    ⟨r.t,fun k => r.t.bind fun m => v.get.bind fun d => absorbS D k m d,
      fun x => if X = capsP X.length then match dpC true a j x with
        | some d => some (d,0)
        | none => r.d x
        else none,
      fun x k => if X = capsP 1 ∧ a.isCat = true then (r.f x k).map fun t => (t.1,t.2+1) else none⟩
  | .mk a y v, j =>
    let r := ev K Λ D a j
    let c := Thunk.mk fun _ => r.t.bind r.a
    let w := Thunk.mk fun _ => r.t.bind fun m =>
      ((r.d y).bind fun t => c.get.bind fun c => if c.isEmpty = true then none else some (cnfMulPow c (rpN t.1 (t.2+v)))).orElse fun _ =>
        if v = 0 ∧ a.isCat = false then (r.f y m).bind fun t => match t.2 with
          | 0 => none
          | n+1 => if t.1.isEmpty = true then none else some (cnfMulPow t.1 (rpN n 0))
        else none
    ⟨r.t,fun k => r.t.bind fun m => w.get.bind fun d => absorbS D k m d,
      fun x => if x = y then c.get.bind fun c => if c.isEmpty = true then none else (r.d x).map fun t => (t.1,t.2+v+1) else none,
      fun _ _ => none⟩

/-- **It gives the values of the four programs.** -/
theorem ev_eq (K : ℕ → Pat → Option SKey) (Λ : Lam) (D : Desc) : ∀ (C : Co) (j : ℕ), ev K Λ D C j =
    ⟨top K C j,fun k => am K Λ D C j k,fun x => ds K Λ D C j x,fun x k => fl K Λ D C j x k⟩
  | .st T, j => by
    rw [ev]; congr 1
  | .cat a b, j => by
    rw [ev,ev_eq K Λ D a,ev_eq K Λ D b]
    congr 1
  | .ov a X, j => by
    rw [ev,ev_eq K Λ D a]
    congr 1
    · refine funext fun k => ?_
      rw [am]
      cases h : a.asSt with
      | some T => obtain rfl := asSt_some h; rfl
      | none =>
        change ((top K a j).bind fun m => ((top K a j).bind fun m => (am K Λ D a j m).bind fun c => Λ.cls X c).bind fun d => absorbS D k m d) =
          (top K a j).bind fun m => (am K Λ D a j m).bind fun c => (Λ.cls X c).bind fun d => absorbS D k m d
        cases top K a j with
        | none => rfl
        | some m => rw [Option.bind_some,Option.bind_some,Option.bind_some,Option.bind_assoc]
  | .mk a y v, j => by
    rw [ev,ev_eq K Λ D a]
    congr 1
    · refine funext fun k => ?_
      rw [am]
      cases h : top K a j with
      | none => rfl
      | some m => rfl
    · refine funext fun x => ?_
      rw [ds]
      split
      · change ((top K a j).bind (am K Λ D a j)).bind _ = _
        rw [Option.bind_assoc]
      · rfl

theorem ev_am (K : ℕ → Pat → Option SKey) (Λ : Lam) (D : Desc) (C : Co) (j : ℕ) (k : SKey) : (ev K Λ D C j).a k = am K Λ D C j k := by rw [ev_eq]
theorem ev_ds (K : ℕ → Pat → Option SKey) (Λ : Lam) (D : Desc) (C : Co) (j x : ℕ) : (ev K Λ D C j).d x = ds K Λ D C j x := by rw [ev_eq]

end Co

/-! ## A level -/

/-- `rowN` with one record for each part of the word and each base, and one table in each reading of a letter or closing. -/
def rowE (g : Rdr) (D : Desc) (C : Co) (j : ℕ) : Option Desc := (Co.lastK (keyG g) C j).bind fun k =>
  (((Co.ev (keyG g) (letE g) D C j).a k).bind (finS .opn k D)).orElse fun _ =>
    if Co.shC (letE g) C j = true then (Co.prt (keyG g) (letE g) C j).findSome? fun x =>
      if (cmpG D (pureD x) != .gt) = true then ((Co.ev (keyG g) (letE g) (pureD x) C j).a k).bind (finS .opn k (pureD x)) else none
    else none
theorem rowE_eq (g : Rdr) (D : Desc) (C : Co) (j : ℕ) : rowE g D C j = rowN g D C j := by
  unfold rowE rowN; simp only [letE_eq,Co.ev_am]

/-- The rows and stubs of a level, after the bottoms. -/
def rowsE (g : Rdr) (F : Fm) : Option Desc := match F with
  | .lit _ => none
  | .stub V => (g.tp V.rows).map fun D => D.add [(none,omegaNote)]
  | .row W C _ _ => (C.sfx (slot W.rows)).findSome? fun p => (g.tp (F.rows.take (p.1-4))).bind fun D => rowE g D p.2 p.1
/-- `lev` with `rowE`. -/
def levE (B : Pat → Option Desc) (g : Rdr) (F : Fm) : Option Desc := (botT B F.rows).orElse fun _ => rowsE g F
/-- **The level without repeated work is the level of `WqoClass`**, for all tests. -/
theorem levE_eq (B : Pat → Option Desc) (g : Rdr) (F : Fm) : levE B g F = lev B g F := by
  cases F <;> simp only [levE,rowsE,lev,rowE_eq]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
