import LogicUnity.CrossRepo.RoadCrossRootFastRun

/-!
# CROSS-ROOT: the readers of cuts, one level over themselves

`AF`, `TF`: `rdA`, `rdT` with enough fuel; `AF_eq`, `TF_eq`, `shutT_eq`: their equations in the order of the programs.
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
variable {S : Pat} {D : Desc} {i j k m n a d z f f' : ℕ} {cs : List SCand} {r : RecK} {h : Option Pat} {o : Option Bool}

theorem bind_comm' {α β γ : Type} (x : Option α) (y : Option β) (g : α → β → γ) :
    (x.bind fun a => y.map fun b => g a b) = y.bind fun b => x.map fun a => g a b := by cases x <;> cases y <;> rfl
theorem snoc_ne {α : Type} {x : α} {T : List α} (h : ([]:List α) = T ++ [x]) : False := by
  have := congrArg List.length h; simp at this

/-- No answer for no rows. -/
def Nil (r : RecK) : Prop := ∀ h k j, r h k j [] = none

theorem rdA_nil (hr : Nil r) {k : SKey} : ∀ f, rdA r cs D f d o h k j [] a = none
  | 0 => rfl
  | f+1 => by
    have e1 : (if o ≠ none ∧ d = 0 ∧ j ≤ a ∧ a ≤ j+([]:Pat).length then (splits h).findSome? fun u =>
        (r u.1 k j (([]:Pat).take (a-j))).bind fun x => (r u.2 k a (([]:Pat).drop (a-j))).map fun y => cnfAdd x y else none) = none := by
      split
      · rw [List.findSome?_eq_none_iff]; intro u _; rw [List.take_nil,hr]; rfl
      · rfl
    rw [rdA,e1,if_neg (fun h => snoc_ne h)]
    simp

theorem rdA_same (hr : Nil r) : ∀ (N f f' d : ℕ) (o : Option Bool) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ), S.length < N →
    S.length < f → S.length < f' → rdA r cs D f d o h k j S a = rdA r cs D f' d o h k j S a
  | 0, _, _, _, _, _, _, _, _, _, l, _, _ => absurd l (Nat.not_lt_zero _)
  | _+1, 0, _, _, _, _, _, _, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | _+1, _+1, 0, _, _, _, _, _, _, _, _, _, l => absurd l (Nat.not_lt_zero _)
  | N+1, f+1, f'+1, d, o, h, k, j, S, a, l, l1, l2 => by
    rw [rdA,rdA]
    refine orE rfl (orE (fiE _ fun m hm => fiE _ fun u _ => biE ?_ fun _ => rfl) (orE (neE fun _ => fiE _ fun m hm => fiE _ fun u _ => ?_) ?_))
    · have := List.mem_range.mp hm
      have q := take_len hm
      exact rdA_same hr N _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos m with rfl|p
      · rw [List.take_zero,hr]; rfl
      · have := List.mem_range.mp hm
        have q : (S.drop m).length = S.length-m := List.length_drop
        exact biE rfl fun _ => maE _ (rdA_same hr N _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega))
    · refine ifE fun e => biE rfl fun d' => fiE _ fun x _ => biE ?_ fun _ => rfl
      have q := congrArg List.length e
      rw [List.length_append,List.length_singleton] at q
      exact rdA_same hr N _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

def AF (r : RecK) (cs : List SCand) (D : Desc) (d : ℕ) (o : Option Bool) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ) : Option Cnf :=
  rdA r cs D (S.length+1) d o h k j S a

theorem AF_of (hr : Nil r) {k : SKey} (l : S.length < f) : rdA r cs D f d o h k j S a = AF r cs D d o h k j S a :=
  rdA_same hr _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_self _) l (Nat.lt_succ_self _)

theorem AF_eq (hr : Nil r) {k : SKey} : AF r cs D d o h k j S a =
    (if o ≠ none ∧ j ≤ a ∧ a ≤ j+S.length then if d = 0 then (splits h).findSome? fun u =>
      (r u.1 k j (S.take (a-j))).bind fun x => (r u.2 k a (S.drop (a-j))).map fun y => cnfAdd x y else none else none).orElse fun _ =>
    ((List.range S.length).findSome? fun m => if m = 0 then none else (splits h).findSome? fun u =>
      (r u.2 k (j+m) (S.drop m)).bind fun y => (AF r cs D d o u.1 k j (S.take m) a).map fun x => cnfAdd x y).orElse fun _ =>
    (if o = none then none else (List.range S.length).findSome? fun m => if m = 0 then none else (splits h).findSome? fun u =>
      (r u.1 k j (S.take m)).bind fun x => (AF r cs D d (some false) u.2 k (j+m) (S.drop m) a).map fun y => cnfAdd x y).orElse fun _ =>
    if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      cs.findSome? fun x => (cdn o d).bind fun d' => (AF r cs D d' (some true) h x.key j S.dropLast a).bind (shutC D k x.key nOne)
    else none := by
  unfold AF
  rw [rdA]
  refine orE ?_ (orE (fiE _ fun m hm => ?_) (orE (neE fun _ => fiE _ fun m hm => ?_) (ifE fun e => ?_)))
  · split_ifs <;> first | rfl | (exfalso; tauto)
  · have := List.mem_range.mp hm
    have q := take_len hm
    split
    next e =>
      rw [List.findSome?_eq_none_iff]; intro u _
      rw [e,List.take_zero,rdA_nil hr]; rfl
    next e =>
      refine fiE _ fun u _ => ?_
      rw [bind_comm',rdA_same hr (S.length+1) S.length ((S.take m).length+1) _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  · have := List.mem_range.mp hm
    have q : (S.drop m).length = S.length-m := List.length_drop
    split
    next e =>
      rw [List.findSome?_eq_none_iff]; intro u _
      rw [e,List.take_zero,hr]; rfl
    next e =>
      refine fiE _ fun u _ => biE rfl fun _ => maE _ ?_
      exact (rdA_same hr (S.length+1) S.length ((S.drop m).length+1) _ _ _ _ _ _ _ (by omega) (by omega) (by omega))
  · have q := congrArg List.length e
    rw [List.length_append,List.length_singleton] at q
    have : ∀ d', cs.findSome? (fun x => (rdA r cs D S.length d' (some true) h x.key j S.dropLast a).bind fun c =>
        if c.isEmpty = true then none else absorbS D k x.key (cnfMulPow c nOne)) =
        cs.findSome? fun x => (rdA r cs D (S.dropLast.length+1) d' (some true) h x.key j S.dropLast a).bind (shutC D k x.key nOne) :=
      fun d' => fiE _ fun x _ => biE (rdA_same hr (S.length+1) _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)) fun _ => rfl
    cases cdn o d with
    | none => exact (List.findSome?_eq_none_iff.mpr fun _ _ => rfl).symm
    | some d' => exact this d'

theorem rdT_nil {k : SKey} : ∀ f, rdT r cs D f d z h k j [] a = none
  | 0 => rfl
  | f+1 => by rw [rdT,if_neg (fun h => snoc_ne h)]; simp

theorem rdT_same (hr : Nil r) : ∀ (N f f' d z : ℕ) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ), S.length < N →
    S.length < f → S.length < f' → rdT r cs D f d z h k j S a = rdT r cs D f' d z h k j S a
  | 0, _, _, _, _, _, _, _, _, _, l, _, _ => absurd l (Nat.not_lt_zero _)
  | _+1, 0, _, _, _, _, _, _, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | _+1, _+1, 0, _, _, _, _, _, _, _, _, _, l => absurd l (Nat.not_lt_zero _)
  | N+1, f+1, f'+1, d, z, h, k, j, S, a, l, l1, l2 => by
    rw [rdT,rdT]
    refine orE (fiE _ fun m hm => fiE _ fun u _ => biE ?_ fun _ => rfl) (orE (ifE fun e => fiE _ fun x _ => biE (orE (ifE fun _ => ?_) ?_)
      fun _ => rfl) (fiE _ fun q hq => ifE fun _ => fiE _ fun x _ => biE ?_ fun _ => rfl))
    · have := List.mem_range.mp hm
      have q := take_len hm
      exact rdT_same hr N _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · have q := congrArg List.length e
      rw [List.length_append,List.length_singleton] at q
      rw [AF_of hr (by omega),AF_of hr (by omega)]
    · have q := congrArg List.length e
      rw [List.length_append,List.length_singleton] at q
      exact rdT_same hr N _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
    · have := List.mem_range.mp hq
      have q := take_len hq
      exact rdT_same hr N _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

def TF (r : RecK) (cs : List SCand) (D : Desc) (d z : ℕ) (h : Option Pat) (k : SKey) (j : ℕ) (S : Pat) (a : ℕ) : Option Cnf :=
  rdT r cs D (S.length+1) d z h k j S a

theorem TF_of (hr : Nil r) {k : SKey} (l : S.length < f) : rdT r cs D f d z h k j S a = TF r cs D d z h k j S a :=
  rdT_same hr _ _ _ _ _ _ _ _ _ _ (Nat.lt_succ_self _) l (Nat.lt_succ_self _)

theorem TF_eq (hr : Nil r) {k : SKey} : TF r cs D d z h k j S a =
    ((List.range S.length).findSome? fun m => if m = 0 then none else (splits h).findSome? fun u =>
      (r u.2 k (j+m) (S.drop m)).bind fun y => (TF r cs D d z u.1 k j (S.take m) a).map fun x => cnfAdd x y).orElse fun _ =>
    (if S = S.dropLast ++ [nodeRow j (j+S.dropLast.length)] then
      cs.findSome? fun x => ((if z = 0 then AF r cs D d (some true) h x.key j S.dropLast a else none).orElse fun _ =>
        TF r cs D d z h x.key j S.dropLast a).bind (shutC D k x.key nOne) else none).orElse fun _ =>
    (List.range S.length).findSome? fun q => if S = S.take q ++ rowsTo a (j+q) (S.length-q-1+1) then
      cs.findSome? fun x => if S.length-q-1+1 ≤ z then (TF r cs D d (z-(S.length-q-1+1)) h x.key j (S.take q) a).bind
        (shutC D k x.key (rpN d (z-(S.length-q-1+1)+(S.length-q-1)))) else none else none := by
  unfold TF
  rw [rdT]
  refine orE (fiE _ fun m hm => ?_) (orE (ifE fun e => fiE _ fun x _ => biE (orE (ifE fun _ => ?_) ?_) fun _ => rfl) (fiE _ fun q hq => ?_))
  · have := List.mem_range.mp hm
    have q := take_len hm
    split
    next e =>
      rw [List.findSome?_eq_none_iff]; intro u _
      rw [e,List.take_zero,rdT_nil]; rfl
    next e =>
      refine fiE _ fun u _ => ?_
      rw [bind_comm',rdT_same hr (S.length+1) S.length ((S.take m).length+1) _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
  · have q := congrArg List.length e
    rw [List.length_append,List.length_singleton] at q
    rw [AF_of hr (by omega)]
  · have q := congrArg List.length e
    rw [List.length_append,List.length_singleton] at q
    exact rdT_same hr (S.length+1) _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)
  · have := List.mem_range.mp hq
    have q' := take_len hq
    by_cases e : S = S.take q ++ rowsTo a (j+q) (S.length-q-1+1)
    · by_cases l : S.length-q-1+1 ≤ z
      · rw [if_pos ⟨e,l⟩,if_pos e]
        refine fiE _ fun x _ => ?_
        rw [if_pos l]
        exact biE (rdT_same hr (S.length+1) _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega)) fun _ => rfl
      · rw [if_neg (fun h => l h.2),if_pos e]
        symm
        rw [List.findSome?_eq_none_iff]; intro x _; rw [if_neg l]
    · rw [if_neg (fun h => e h.1),if_neg e]

/-- Loops over the places with a property. -/
theorem fi_filter {ι κ : Type} (l : List ι) (p : ι → Prop) [DecidablePred p] (g : ι → Option κ) :
    (l.filter fun x => decide (p x)).findSome? g = l.findSome? fun x => if p x then g x else none := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons,List.findSome?_cons]
    by_cases h : p x
    · rw [if_pos (by simpa using h),if_pos h,List.findSome?_cons,ih]
    · rw [if_neg (by simpa using h),if_neg h,ih]

/-- The closings, with the places found in advance. -/
theorem shutT_eq {rec : RecB} {b : Bool} (hr : Nil (rec false)) {k : SKey} : shutT n rec cs D b h k j S =
    cs.findSome? fun x => if b = true ∧ sameS k x.key = false then none else
    let T := S.dropLast
    let W := T.dropLast
    (if S = T ++ [nodeRow j (j+T.length)] then (rec false h x.key j T).bind fun c => shutC D k x.key nOne c
      else none).orElse fun _ =>
    (if T = W ++ [nodeRow j (j+W.length)] then
      (if S = T ++ [nodeRow (j+W.length) (j+W.length+1)] then
        (rec false h x.key j W).bind fun c => shutC D k x.key omegaNote c else none).orElse fun _ =>
      (List.range W.length).findSome? fun q =>
        if S = T ++ [nodeRow (j+q) (j+W.length+1)] then (splits h).findSome? fun t =>
          (rec false t.1 x.key j (W.take q)).bind fun a =>
            (rec false t.2 x.key (j+q) (W.drop q)).bind fun b => shutC D k x.key omegaNote (cnfAdd a b)
        else none
    else none).orElse fun _ =>
    ((cutO j S).findSome? fun m => (rec false h x.key j (S.take m)).bind fun c =>
        (smallG n (unl (j-3) (j-4+m) (S.drop m))).bind fun f => if f = 0 then none else shutC D k x.key f c).orElse fun _ =>
    let R := W.dropLast
    ((cutN j S).findSome? fun q => (List.range (R.drop q).length).findSome? fun p =>
          if S = T ++ [nodeRow (j+q+p) (j+R.length+2)] then
            (splits h).findSome? fun t => (splits t.1).findSome? fun u =>
              (rec false u.1 x.key j (R.take q)).bind fun a =>
                (rec false u.2 x.key (j+q) ((R.drop q).take p)).bind fun b =>
                  (rec false t.2 x.key (j+q+p) ((R.drop q).drop p)).bind fun c =>
                    shutC D k x.key towNote (cnfAdd (cnfAdd a b) c)
          else none).orElse fun _ =>
    ((cutH j S).findSome? fun q => (readSp (fun h j S => rec false h x.key j S) ((heads3 S q).dropLast.reverse ++ [(heads3 S q).getLastD 0]) h j
          (S.take q)).bind fun c => shutC D k x.key (towN ((heads3 S q).length-3)) c).orElse fun _ =>
    (cutR j S).findSome? fun q =>
      (List.range S.length).findSome? fun d => (List.range S.length).findSome? fun z =>
        (TF (rec false) cs D d z h x.key j (S.take q) ((S.getLastD ([],0)).1.getD 3 0)).bind fun c => shutC D k x.key (rpN d (z+(S.length-q-1))) c := by
  unfold shutT cutO cutN cutH cutR
  refine fiE _ fun x _ => neE fun _ => ?_
  dsimp only
  rw [fi_filter,fi_filter,fi_filter,fi_filter]
  refine orE rfl (orE rfl (orE (fiE _ fun m _ => ifE fun _ => ?_) (orE rfl (orE rfl (fiE _ fun q hq => ifE fun _ => fiE _ fun d _ =>
    fiE _ fun z _ => ?_)))))
  · cases smallG n (unl (j-3) (j-4+m) (S.drop m)) with
    | none => cases rec false h x.key j (S.take m) <;> rfl
    | some f =>
      by_cases e : f = 0
      · cases rec false h x.key j (S.take m) <;> simp [e]
      · cases rec false h x.key j (S.take m) with
        | none => simp [e]
        | some c => simp only [Option.bind_some,if_neg e]; rfl
  · have q' := take_len hq
    have := List.mem_range.mp hq
    rw [TF_of hr (by omega)]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
