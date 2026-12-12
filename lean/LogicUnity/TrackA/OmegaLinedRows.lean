import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.Range

/-! Arithmetic realization of finite row instructions on one
spaced critical sequence. An instruction acting at r fixes
indices below r and moves every index at least r by one. -/
namespace LogicUnity.TrackA.OmegaLinedRows

def tailShift (r x : ℕ) : ℕ := if x<r then x else x+1

def run (word : List ℕ) (x : ℕ) : ℕ := word.foldl (fun y r=>tailShift r y) x

theorem run_append (A B : List ℕ) (x : ℕ) : run (A++B) x=run B (run A x) :=
  List.foldl_append

theorem run_repeat (r k x : ℕ) :
    run (List.replicate k r) x=if x<r then x else x+k := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    change run (List.replicate k r) (tailShift r x)=_
    rw [ih]
    by_cases h : x<r
    · simp [h,tailShift]
    · simp [h,tailShift,show ¬x+1<r by omega,Nat.add_assoc,
        show 1+k=k+1 by omega]

def schedule (d : ℕ → ℕ) : ℕ → List ℕ
  | 0 => List.replicate (d 0) 0
  | h+1 => schedule d h++List.replicate (d (h+1)-d h) (h+1+d h)

theorem run_schedule {d : ℕ → ℕ} (mono : Monotone d) (h x : ℕ) :
    run (schedule d h) x=x+d (min h x) := by
  induction h with
  | zero => simp [schedule,run_repeat]
  | succ h ih =>
    rw [schedule,run_append,run_repeat,ih]
    by_cases le : x≤h
    · rw [Nat.min_eq_right le,Nat.min_eq_right (by omega : x≤h+1)]
      have := mono le
      rw [if_pos (by omega)]
    · rw [Nat.min_eq_left (by omega : h≤x),Nat.min_eq_left (by omega : h+1≤x)]
      have := mono (show h≤h+1 by omega)
      rw [if_neg (by omega)]
      omega

theorem schedule_floor {d : ℕ → ℕ} {a : ℕ} (below : ∀ j<a,d j=0) (h : ℕ) :
    ∀ r∈schedule d h,a≤r := by
  induction h with
  | zero =>
    intro r hr
    by_cases a0 : a=0
    · omega
    · simp [schedule,below 0 (by omega)] at hr
  | succ h ih =>
    intro r hr
    rcases List.mem_append.mp hr with old|new
    · exact ih r old
    · by_cases he : h+1<a
      · simp [below (h+1) he] at new
      · have eq : r=h+1+d h := (List.mem_replicate.mp new).2
        omega

def spaced : ℕ → ℕ
  | 0 => 0
  | i+1 => 2^i

theorem spaced_double {i j : ℕ} (h : i<j) : 2*spaced i≤spaced j := by
  cases i with
  | zero => simp [spaced]
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      change 2*2^i≤2^j
      have p : i+1≤j := by omega
      calc
        2*2^i=2^(i+1) := by rw [pow_succ,Nat.mul_comm]
        _≤2^j := Nat.pow_le_pow_right (by decide) p

theorem spaced_strict : StrictMono spaced := by
  intro i j hij
  have h := spaced_double hij
  cases i
  · cases j
    · omega
    · exact Nat.two_pow_pos _
  · next i =>
    have a : 0<spaced (i+1) := Nat.two_pow_pos i
    omega

def profile (P : List (ℕ×ℕ)) (x : ℕ) : ℕ :=
  P.foldr (fun a d=>max (if a.1≤x then a.2 else 0) d) 0

theorem profile_mono (P : List (ℕ×ℕ)) : Monotone (profile P) := by
  induction P with
  | nil => intro _ _ _; exact le_rfl
  | cons a P ih =>
    intro x y xy
    change max (if a.1≤x then a.2 else 0) (profile P x) ≤
      max (if a.1≤y then a.2 else 0) (profile P y)
    apply max_le_max _ (ih xy)
    by_cases h : a.1≤x
    · simp [h,h.trans xy]
    · simp [h]

theorem profile_le (P : List (ℕ×ℕ)) (x t : ℕ)
    (all : ∀ a∈P,a.1≤x → a.2≤t) : profile P x≤t := by
  induction P with
  | nil => exact Nat.zero_le _
  | cons a P ih =>
    change max (if a.1≤x then a.2 else 0) (profile P x)≤t
    apply max_le _ (ih (fun r hr=>all r (List.mem_cons_of_mem _ hr)))
    by_cases hx : a.1≤x
    · exact (if_pos hx).symm ▸ all a (List.mem_cons_self ..) hx
    · rw [if_neg hx]
      exact Nat.zero_le _

theorem profile_mem (P : List (ℕ×ℕ)) (a : ℕ×ℕ) (ha : a∈P) (x : ℕ) (ax : a.1≤x) :
    a.2≤profile P x := by
  induction P with
  | nil => simp at ha
  | cons r P ih =>
    change _≤max (if r.1≤x then r.2 else 0) (profile P x)
    rcases List.mem_cons.mp ha with rfl|h
    · rw [if_pos ax]
      exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def sourceAt {N ell : ℕ} (s : Fin N → ℕ) (j : Fin (N-ell)) : ℕ :=
  spaced (s ⟨j.val,by have := j.isLt; omega⟩)

def targetAt {N ell : ℕ} (s : Fin N → ℕ) (j : Fin (N-ell)) : ℕ :=
  spaced (s ⟨j.val+ell,by have := j.isLt; omega⟩)

def rowData {N ell : ℕ} (s : Fin N → ℕ) : List (ℕ×ℕ) :=
  (List.finRange (N-ell)).map (fun j=>(sourceAt s j,targetAt s j-sourceAt s j))

theorem row_displacement {N ell : ℕ} (s : Fin N → ℕ) (strict : StrictMono s) (ep : 0<ell)
    {i j : Fin (N-ell)} (le : sourceAt s i≤sourceAt s j) :
    targetAt s i-sourceAt s i≤targetAt s j-sourceAt s j := by
  by_cases same : i=j
  · rw [same]
  · have ij : i<j := by
      by_contra h
      have e : j<i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm same)
      have h' : sourceAt s j<sourceAt s i := spaced_strict (strict (by exact e))
      omega
    have upper : 2*targetAt s i≤targetAt s j := spaced_double (strict (by
      change i.val+ell<j.val+ell
      have e : i.val<j.val := ij
      omega))
    have low : 2*sourceAt s j≤targetAt s j := spaced_double (strict (by
      change j.val<j.val+ell; omega))
    omega

/-- The finite compiler works simultaneously for every row
on one critical sequence with common first three indices 0,1,2. -/
theorem row_compiles {N ell : ℕ} (s : Fin N → ℕ) (strict : StrictMono s)
    (short : ell<N) (ep : 0<ell) :
    ∃ word : List ℕ,
      (∀ r∈word,spaced (s ⟨0,by omega⟩)≤r) ∧
      ∀ j : Fin (N-ell),run word (sourceAt s j)=targetAt s j := by
  let P := rowData (ell:=ell) s
  let d := profile P
  let a := spaced (s ⟨0,by omega⟩)
  let h := spaced (s ⟨N-1,by omega⟩)
  have lower (j : Fin (N-ell)) : a≤sourceAt s j := by
    exact spaced_strict.monotone (strict.monotone (by change 0≤j.val; omega))
  refine ⟨schedule d h,schedule_floor (fun x hx=>?_) h,?_⟩
  · apply Nat.eq_zero_of_le_zero
    apply profile_le
    intro r hr hr'
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    have g := lower j
    change sourceAt s j≤x at hr'
    omega
  · intro j
    have lb : sourceAt s j≤h := by
      exact spaced_strict.monotone (strict.monotone (by
        change j.val≤N-1
        have := j.isLt
        omega))
    have lt : sourceAt s j<targetAt s j :=
      spaced_strict (strict (by change j.val<j.val+ell; omega))
    have ej : d (sourceAt s j)=targetAt s j-sourceAt s j := by
      apply Nat.le_antisymm
      · apply profile_le
        intro r hr le
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
        exact row_displacement s strict ep le
      · apply profile_mem P (sourceAt s j,targetAt s j-sourceAt s j) _ _ le_rfl
        apply List.mem_map.mpr
        exact ⟨j,by simp,rfl⟩
    rw [run_schedule (profile_mono P),Nat.min_eq_right lb]
    change sourceAt s j+d (sourceAt s j)=targetAt s j
    rw [ej]
    omega

theorem first_three_spaced : spaced 0=0 ∧ spaced 1=1 ∧ spaced 2=2 := by decide

end LogicUnity.TrackA.OmegaLinedRows

#print axioms LogicUnity.TrackA.OmegaLinedRows.row_compiles
