import LogicUnity.CrossRepo.RoadCrossRootIncIdx

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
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
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {up uq : Expr}

/-! ## The index of a description, computed on expressions -/

/-- The index sum of a description `w` relative to the head `(0, up, uq)`: the sum whose value
is, up to one, the number of points of the section of `(up, uq)` at or below the value of
`w`. Comparisons are Codex's exact comparator. -/
def idxF (up uq : Expr) : ℕ → Expr → Cnf
  | 0, _ => []
  | _+1, .seed => []
  | f+1, .move i u' v' s' =>
    if cmpExpr (.move i u' v' s') up = .gt then
      if 0 < i ∨ cmpExpr up u' = .lt then
        (if cmpExpr uq (.move i u' v' s') = .lt then [(some (.move i u' v' s'),0)] else [])
      else if cmpExpr u' up = .eq then
        match cmpExpr v' uq with
        | .eq => s'
        | .gt => [(some (.move i u' v' s'),0)]
        | .lt =>
          match s' with
          | (some w₁,_)::_ => idxF up uq f w₁
          | _ => []
      else
        match s' with
        | (some w₁,_)::_ => if cmpExpr v' w₁ = .lt then idxF up uq f w₁ else idxF up uq f v'
        | _ => idxF up uq f v'
    else []

/-- The invariant: a clean printable sorted sum below stage `n` whose value is the index of
`z` in `S` up to one. -/
structure IdxOK (F : O → O) (S : O → O) (I : Cnf) (z : O) (n : ℕ) : Prop where
  sorted : cnfSorted F I
  print : PrintableSum 0 I
  clean : CleanSum F I
  stage : lastSum I ≤ n
  lo : cnfVal F I ≤ offset S z
  hi : offset S z ≤ cnfVal F I + 1

theorem IdxOK.nil {S : O → O} {z : O} {n : ℕ} (h : offset S z ≤ 1) : IdxOK F S [] z n :=
  ⟨⟨trivial,trivial⟩,trivial,trivial,Nat.zero_le n,zero_le,by
    change offset S z ≤ 0 + 1
    rwa [zero_add]⟩

theorem IdxOK.move {S : O → O} {I : Cnf} {z z' : O} {n n' : ℕ} (h : IdxOK F S I z n)
    (e : offset S z' = offset S z) (l : n ≤ n') : IdxOK F S I z' n' :=
  ⟨h.sorted,h.print,h.clean,h.stage.trans l,e ▸ h.lo,e ▸ h.hi⟩

theorem IdxOK.self (g : Jumps T F) {S : O → O} {w : Expr} (wf : w.WF F) (cl : Clean F w)
    (pw : Printable 0 w) (h : offset S (w.val F) = w.val F + 1) :
    IdxOK F S [(some w,0)] (w.val F) (lastStage w) := by
  have v : cnfVal F [(some w,0)] = w.val F := by
    change (ω:O)^(w.val F + (0:NONote).repr) + 0 = _
    rw [zero_repr,add_zero,add_zero,Expr.val_eps g]
  refine ⟨⟨⟨wf,trivial⟩,trivial⟩,⟨pw,trivial⟩,⟨cl,trivial⟩,?_,?_,?_⟩
  · change max (lastStage w) 0 ≤ _
    exact max_le le_rfl (Nat.zero_le _)
  · rw [v,h]
    exact le_self_add
  · rw [v,h]

theorem cmp_gt_val (g : Jumps T F) {u w : Expr} (hu : u.WF F) (hw : w.WF F)
    (c : cmpExpr u w = .gt) : w.val F < u.val F := by
  have x := cmpExpr_spec g hu hw
  rw [c] at x
  exact x

theorem cmp_not_gt (g : Jumps T F) {u w : Expr} (hu : u.WF F) (hw : w.WF F)
    (c : ¬ cmpExpr u w = .gt) : u.val F ≤ w.val F := by
  have x := cmpExpr_spec g hu hw
  cases e : cmpExpr u w with
  | lt =>
    rw [e] at x
    exact (show u.val F < w.val F from x).le
  | eq =>
    rw [e] at x
    exact (show u.val F = w.val F from x).le
  | gt => exact absurd e c

theorem cmp_not_lt (g : Jumps T F) {u w : Expr} (hu : u.WF F) (hw : w.WF F)
    (c : ¬ cmpExpr u w = .lt) : w.val F ≤ u.val F := by
  have x := cmpExpr_spec g hu hw
  cases e : cmpExpr u w with
  | lt => exact absurd e c
  | eq =>
    rw [e] at x
    exact (show u.val F = w.val F from x).ge
  | gt =>
    rw [e] at x
    exact (show w.val F < u.val F from x).le

theorem printableSum_lower {i : ℕ} : ∀ s : Cnf, PrintableSum i s → PrintableSum 0 s
  | [], _ => trivial
  | (none,_)::_, h => h.elim
  | (some _,_)::t, h => ⟨h.1.lower (Nat.zero_le i),printableSum_lower t h.2⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
