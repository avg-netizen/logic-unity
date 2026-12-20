import LogicUnity.CrossRepo.BOPathIntervalBlockReflection

/-!
# Requests and answers stay in the selected interval
-/

namespace LogicUnity.CrossRepo.BOPath.Interval
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder ReflectionCertificates ReflectionCompletion
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R : Pat} {i j k m n l : ℕ} {x y a b : O}
variable {xs ys us zs : List O} {S : Sys O} {T : ImageSys O}
variable {θ : ℕ → O}


namespace Blocks
variable {B : Blocks}

theorem Within.take (v : B.Within i xs) (n : ℕ) : B.Within i (xs.take n) :=
  fun _ h=>v _ ((List.take_sublist ..).subset h)

theorem Within.drop (v : B.Within i xs) (n : ℕ) : B.Within i (xs.drop n) :=
  fun _ h=>v _ (List.mem_of_mem_drop h)

theorem Within.init (v : B.Within i xs) : B.Within i xs.dropLast :=
  fun _ h=>v _ ((List.dropLast_sublist _).subset h)

theorem Within.append (v : B.Within i xs) (w : B.Within i ys) : B.Within i (xs++ys) :=
  fun _ h=>(List.mem_append.mp h).elim (v _) (w _)

theorem Within.request (v : B.Within i xs) (h : xs.length=2*l+1) (d : 2≤l)
    (e : ∀ u∈us, (∀ x∈xs.take l, x<u) ∧ (∀ x∈xs.drop l, u<x)) :
    B.Within i us := by
  obtain ⟨x,p⟩ := List.exists_mem_of_ne_nil (xs.take l) (List.ne_nil_of_length_pos (by
    rw [List.length_take];omega))
  obtain ⟨y,q⟩ := List.exists_mem_of_ne_nil (xs.drop l) (List.ne_nil_of_length_pos (by
    rw [List.length_drop];omega))
  exact fun _ w=>⟨(v.take l _ p).1.trans ((e _ w).1 _ p),
    ((e _ w).2 _ q).le.trans (v.drop l _ q).2⟩

theorem Within.answer (v : B.Within i xs) (h : xs.length=2*l+1)
    (e : ∀ y∈ys, ∀ x∈xs.drop (2*l), up (B.base i) y<x) :
    B.Within i (ys.map (up (B.base i))) := by
  obtain ⟨x,p⟩ := List.exists_mem_of_ne_nil (xs.drop (2*l)) (List.ne_nil_of_length_pos (by
    rw [List.length_drop];omega))
  intro z r
  obtain ⟨y,q,rfl⟩ := List.mem_map.mp r
  exact ⟨above .., (e _ q _ p).le.trans (v.drop _ _ p).2⟩

theorem Within.upper (v : B.Within i xs) (h : down (B.base i) x < y) (m : x∈xs) :
    x < up (B.base i) y := (raise (v x m).1).symm.trans_lt (strict _ h)

theorem Within.lower (v : B.Within i xs) (h : y < down (B.base i) x) (m : x∈xs) :
    up (B.base i) y < x := (strict _ h).trans_eq (raise (v x m).1)

theorem down_map (a : O) (ys : List O) : (ys.map (up a)).map (down a)=ys :=
  (List.map_map).trans ((List.map_congr_left (g:=id) fun _ _=>lower _ _).trans (List.map_id _))
end Blocks


end LogicUnity.CrossRepo.BOPath.Interval

#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.Within.request
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.Within.answer
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.Within.upper
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.Within.lower
#print axioms LogicUnity.CrossRepo.BOPath.Interval.Blocks.down_map
