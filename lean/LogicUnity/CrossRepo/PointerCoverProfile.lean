import LogicUnity.CrossRepo.PointerCoverAct
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Counts of jumps and deletion of jumps bound a whole action
-/

namespace LogicUnity.CrossRepo.PointerCover.Stack

open Ordinal
open scoped Ordinal

noncomputable section


variable {X : Type 1} [PartialOrder X]
variable {α β γ δ : K}
set_option maxHeartbeats 1200000

variable [Flow X] {x y z : X}
open Flow
open Act
variable {f g : Act X} {c d : X}

/-- The interleaving affects a single execution. For a limit iteration
the jump count and the product of the other instructions suffice. -/
structure Profile (f : Act X) (a : K) (c : X) : Prop where
  plain : a = 0 → f = push c
  floor : ∀ x, up x a ≤ run f x
  keep : ∀ x, cat x c ≤ run f x
  ceiling : ∀ x, run f x ≤ cat (up (cat x c) a) c

theorem profile_push (c : X) : Profile (push c) 0 c := by
  refine ⟨fun _ => rfl,fun x => ?_,fun _ => le_rfl,fun x => ?_⟩
  · rw [up_zero];exact first ..
  rw [up_zero];exact first ..

theorem profile_jump : Profile (jump : Act X) 1 e := by
  refine ⟨fun h => (one_ne_zero h).elim,fun _ => le_rfl,fun x => ?_,fun x => ?_⟩
  · rw [finish];exact inc ..
  rw [finish,finish];exact le_rfl

theorem sweep {a : K} (ha : 1+a=a) (p : 0 < β) (h : x ≤ y) :
    up (cat (rep y a) x) β ≤ up (rep y a) β := by
  have e : up (cat (rep y a) y) β = up (rep y a) β := by
    rw [←rep_succ, up, up, ←rep_mul, ←rep_mul,
      add_mul_of_isSuccLimit ha (isSuccLimit_opow_left isSuccLimit_omega0 p.ne')]
  exact (up_le (mono le_rfl h) le_rfl).trans e.le

theorem swallow (p : 0 < α) : (1:K) + ω^α = ω^α :=
  add_omega0_opow (one_lt_opow.mpr ⟨one_lt_omega0,p.ne'⟩)

theorem Profile.seq (u : Profile f α c) (v : Profile g β d) :
    Profile (cat f g) (α+β) (cat c d) := by
  constructor
  · intro h
    have a : α=0 := le_bot_iff.mp ((le_self_add : α ≤ α + β).trans h.le)
    have b : β=0 := le_bot_iff.mp ((le_add_self : β ≤ α + β).trans h.le)
    rw [u.plain a,v.plain b]
    exact Act.ext fun x => assoc x c d
  · intro x
    rw [up_add,next]
    exact (up_le (u.floor _) le_rfl).trans (v.floor _)
  · intro x
    rw [←assoc,next]
    exact (mono (u.keep x) le_rfl).trans (v.keep _)
  intro x
  rw [next,←assoc x]
  rcases eq_or_ne β 0 with b|b
  · rw [v.plain b,b,add_zero]
    change cat (run f x) d ≤ _
    rw [←assoc]
    exact mono ((u.ceiling x).trans (mono (up_le (first ..) le_rfl) le_rfl)) le_rfl
  have p : 0 < β := pos_iff_ne_zero.mpr b
  refine (v.ceiling _).trans (mono ?_ (last ..))
  rcases eq_or_ne α 0 with a|a
  · rw [u.plain a,a,zero_add];exact le_rfl
  let y := cat (cat x c) d
  have cd : cat c d ≤ y := by unfold y;rw [assoc];exact last ..
  have h : cat (run f x) d ≤ cat (up y α) (cat c d) := by
    rw [←assoc]
    exact mono ((u.ceiling x).trans (mono (up_le (first ..) le_rfl) le_rfl)) le_rfl
  rw [up_add]
  exact (up_le h le_rfl).trans (sweep (swallow (pos_iff_ne_zero.mpr a)) p cd)

#print axioms sweep
#print axioms Profile.seq

end
end LogicUnity.CrossRepo.PointerCover.Stack
