import LogicUnity.CrossRepo.BOPathSlice

/-!
# Computable routes between BO endpoints

Test suffixes before adding another zero. Termination is certified by
the literal slice theorem. The all-zero path to the base independently
bounds the number of iterations of this search.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


theorem base_root : Root base := by
  refine ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),
    start (by decide) ?_,0,.zero (by decide)⟩
  intro i Q e
  simp [rawStep,show Raw.case base = .zero by decide] at e

def zeroFuel (P : Pat) (p : Root P) : ℕ :=
  Nat.find (to_prefix p base_root p.valid.starts)

theorem zero_max (p : Root P)
    (w : walk rawStep P (List.replicate n 0 ++ zs) = some U) : n ≤ zeroFuel P p := by
  have h : walk rawStep P (List.replicate (zeroFuel P p) 0) = some base :=
    Nat.find_spec (to_prefix p base_root p.valid.starts)
  by_contra! l
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,Nat.succ_add,List.replicate_succ] at w
  have eq : zeroFuel P p + k + 1 = zeroFuel P p + (k+1) := by omega
  have d : 0 :: List.replicate (zeroFuel P p + k) 0 =
      List.replicate (zeroFuel P p) 0 ++ 0 :: List.replicate k 0 := by
    rw [←List.replicate_succ,eq,List.replicate_add,List.replicate_succ]
  rw [d,List.append_assoc,walk_append,h] at w
  simp [walk,rawStep,show Raw.case base = .zero by decide] at w

def path (ys : List ℕ) (n k : ℕ) := List.replicate n 0 ++ ys.drop k

def hit (R U : Pat) (ys : List ℕ) (n : ℕ) : Option ℕ :=
  (List.range (ys.length+1)).find? fun k => decide (walk rawStep R (path ys n k) = some U)

theorem hit_iff : (hit R U ys n).isSome = true ↔
    ∃ k, k ≤ ys.length ∧ walk rawStep R (path ys n k) = some U := by
  simp only [hit,List.find?_isSome,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]

theorem succeeds (p : Root P) (wx : walk rawStep P xs = some R)
    (wy : walk rawStep P ys = some U) (c : earlier P ys xs = true) :
    ∃ n, (hit R U ys n).isSome = true := by
  obtain ⟨a,r⟩ := (p.reached (ConeDownJointStack.walk_iff.mp ⟨_,wx⟩)).ranked
  obtain ⟨b,t⟩ := (p.reached (ConeDownJointStack.walk_iff.mp ⟨_,wy⟩)).ranked
  have g := (earlier_iff p (a:=b) (b:=a) ⟨_,wy,t⟩ ⟨_,wx,r⟩).mp c
  obtain ⟨n,h⟩ := via_zeros p wx wy r t g
  exact ⟨n,hit_iff.mpr h⟩

def route (p : Root P) (wx : walk rawStep P xs = some R)
    (wy : walk rawStep P ys = some U) (c : earlier P ys xs = true) : List ℕ :=
  let n := Nat.find (succeeds p wx wy c)
  path ys n ((hit R U ys n).getD 0)

def bound (ys : List ℕ) := ys.foldr max 0

theorem le_bound (m : i ∈ ys) : i ≤ bound ys := by
  induction ys with
  | nil => cases m
  | cons j js ih =>
    change i ≤ max j (bound js)
    rcases List.mem_cons.mp m with rfl|u
    · exact le_max_left _ _
    · exact (ih u).trans (le_max_right _ _)

theorem route_spec (p : Root P) (wx : walk rawStep P xs = some R)
    (wy : walk rawStep P ys = some U) (c : earlier P ys xs = true) :
    let zs := route p wx wy c
    walk rawStep R zs = some U ∧
      (∀ i ∈ zs, i = 0 ∨ i ∈ ys) ∧
      bound zs ≤ bound ys ∧
      zs.length ≤ zeroFuel R (p.reached (ConeDownJointStack.walk_iff.mp ⟨_,wx⟩)) + ys.length := by
  let n := Nat.find (succeeds p wx wy c)
  have z : (hit R U ys n).isSome = true := Nat.find_spec (succeeds p wx wy c)
  obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp z
  have w : walk rawStep R (path ys n k) = some U := by
    have a := List.find?_some (p:=fun j => decide (walk rawStep R (path ys n j) = some U)) h
    exact of_decide_eq_true a
  have f : route p wx wy c = path ys n k := by
    change path ys n ((hit R U ys n).getD 0) = _
    rw [h];rfl
  dsimp only
  rw [f]
  have m (i) (a : i ∈ path ys n k) : i = 0 ∨ i ∈ ys :=
    (List.mem_append.mp a).imp (fun b => (List.mem_replicate.mp b).2) List.mem_of_mem_drop
  refine ⟨w,m,?_,?_⟩
  · suffices ∀ zs : List ℕ, (∀ i ∈ zs, i = 0 ∨ i ∈ ys) → bound zs ≤ bound ys from
      this _ m
    intro zs
    induction zs with
    | nil => exact fun _ => Nat.zero_le _
    | cons j js ih =>
      intro u
      refine max_le ?_ (ih fun i a => u i (List.mem_cons_of_mem _ a))
      rcases u j (by simp) with rfl|a
      · exact Nat.zero_le _
      · exact le_bound a
  · simp only [path,List.length_append,List.length_replicate,List.length_drop]
    exact Nat.add_le_add (zero_max _ w) (Nat.sub_le _ _)

def descend (P : Pat) (p : Root P) (xs ys : List ℕ) : Option (List ℕ) :=
  match wx : walk rawStep P xs, wy : walk rawStep P ys with
  | some _,some _ => if c : earlier P ys xs then some (route p wx wy c) else none
  | _,_ => none

def boDown := descend Named.bo bo


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.zero_max
#print axioms LogicUnity.CrossRepo.BOPath.succeeds
#print axioms LogicUnity.CrossRepo.BOPath.route_spec
#print axioms LogicUnity.CrossRepo.BOPath.descend
#print axioms LogicUnity.CrossRepo.BOPath.boDown

