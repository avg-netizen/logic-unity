import LogicUnity.CrossRepo.RealizeDirectFinite

/-!
# The part of the critical order seen by finite quotients

A label survives in some finite quotient exactly when it has finitely
many predecessors. Thus residual finiteness of the algebraic limit
can be tested without specifying a presentation.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit
namespace Series
variable (C : Series)


theorem label_drop {k l : C.Levels} (h : k < l) : C.applyAt (C.label l) (C.label k) = C.label k := by
  obtain ⟨i,a,b,rfl,rfl⟩ := C.levels_together k l
  have e : a < b := (leg_mono C.steps i).lt_iff_lt.mp h
  rw [label_at,label_at,apply_put,edge_app,if_neg e.not_ge]

theorem label_push (i j k : ℕ) :
    C.atLevel (i+j) (image (prefix_regular i j C.reg) k) = C.atLevel i k := by
  apply C.label_inj
  rw [label_at,label_at,←edge_image]
  exact C.consistent.advance _ _ _

variable {C} {k l : C.Levels} {Y : Type*} {g : C.Space → Y}

theorem Lawful.above (h : Lawful g) (t : k ≤ l) (e : g (C.label k) = g C.unit) :
    g (C.label l) = g C.unit := by
  have a := h e (rfl : g (C.label l) = g (C.label l))
  rw [(C.compare_labels _ _).mpr t,unit_left] at a
  exact a.symm

theorem Lawful.strict_before (h : Lawful g) (s : g (C.label k) ≠ g C.unit)
    {a b : C.Levels} (t : a < b) (e : a ≤ k) : g (C.label a) ≠ g (C.label b) := by
  intro q
  have v := h (rfl : g (C.label b) = g (C.label b)) q
  rw [C.label_drop t,(C.compare_labels _ _).mpr le_rfl] at v
  exact s (h.above e v)

theorem Lawful.finite_before (h : Lawful g) (b : (Set.range g).Finite)
    (s : g (C.label k) ≠ g C.unit) : (Set.Iio k).Finite := by
  refine Set.Finite.of_injOn (t:=Set.range g) (f:=g ∘ C.label) (fun a _ => ⟨_,rfl⟩) ?_ b
  intro a x c y u
  rcases lt_trichotomy a c with d|d|d
  · exact (h.strict_before s d (le_of_lt x) u).elim
  · exact d
  · exact (h.strict_before s d (le_of_lt y) u.symm).elim

variable (C)

theorem invisible_at (i k : ℕ) :
    C.completion (C.label (C.atLevel i k)) = C.completion C.unit ↔
      ∀ n, ∃ j, n ≤ image (prefix_regular i j C.reg) k := by
  rw [label_at,completion_put,completion_unit]
  have a (n : ℕ) : width (infinity C.f i) n ≤ k ↔ ∃ j, n ≤ image (prefix_regular i j C.reg) k := by
    rw [←not_lt,forward_width (all_forward C.f i)]
    push Not
    simp only [image_spec]
  exact ⟨fun e n => (a n).mp (((edge_at k).app_top _ n).mp
      (congrArg (fun x : Point => x.val n) e)),
    fun h => RealizeLaverLimit.ext _ _ fun n => ((edge_at k).app_top _ n).mpr ((a n).mpr (h n))⟩

theorem visible (k : C.Levels) :
    C.completion (C.label k) ≠ C.completion C.unit ↔ (Set.Iio k).Finite := by
  constructor
  · intro d
    rw [ne_eq,C.finite_kernel] at d
    push Not at d
    obtain ⟨g,h,b,s⟩ := d
    exact h.finite_before b s
  · intro h d
    obtain ⟨i,k,rfl⟩ := full C.steps k
    let S := Set.Iio (C.atLevel i k)
    letI : Finite S := h
    let n := Nat.card S + 1
    obtain ⟨j,l⟩ := (C.invisible_at i k).mp d n
    let f : Fin n → S := fun a => ⟨C.atLevel (i+j) a.val,by
      change C.atLevel _ _ < C.atLevel i k
      rw [←C.label_push i j k]
      exact leg_mono _ _ (lt_of_lt_of_le a.isLt l)⟩
    have a : Function.Injective f := fun _ _ e =>
      Fin.ext ((leg_mono C.steps _).injective (congrArg Subtype.val e))
    have b := Nat.card_le_card_of_injective f a
    rw [Nat.card_fin] at b
    exact Nat.not_succ_le_self _ b

theorem finite_levels_iff : (∀ k : C.Levels, (Set.Iio k).Finite) ↔ C.ResiduallyFinite := by
  have t : Lawful C.completion := by
    intro a b c d e g
    rw [completion_preserves,completion_preserves,e,g]
  rw [residual_iff,←faithful_iff]
  refine ⟨fun h p q e => ?_,fun h k => (C.visible k).mp (fun e => C.distinct k (h e))⟩
  rcases t.fiber.mp e with d|⟨k,d,_⟩
  · exact d
  exact ((C.visible k).mpr (h k) d).elim

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.invisible_at
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.visible
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.finite_levels_iff
