import LogicUnity.CrossRepo.HeightWilkenTraceEndsCopy

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# Decomposition at the final marker

If there are younger siblings, include the entire first marker and
its body in the initial complete forest. At a last sibling, descend
into the body. These operations preserve the possible placements.
-/

theorem terminal (R : Rows) (v : Legal N i t) :
    ∃ p : TailCode Trace, GoodTail N i p ∧ (t ≠ .nil → p.2 ≠ []) ∧
      ∀ A u y, Play R A i t u y ↔ TailRun R A i p u y := by
  induction t generalizing i with
  | nil =>
    refine ⟨(.nil,[]), ⟨trivial,trivial,fun _ => rfl⟩,
      fun h => (h rfl).elim, fun A u y => ⟨?_, ?_⟩⟩
    · exact fun t => ⟨y,t,.nil le_rfl⟩
    · exact fun t => .nil t.le
  | cons j a r iha ihr =>
    obtain ⟨ji,hj,va,vr⟩ := v.parts
    by_cases e : r = .nil
    · subst r
      obtain ⟨⟨L,xs⟩,⟨vL,vx,en⟩,_,p⟩ := iha va
      refine ⟨(.nil,(j,L)::xs), ⟨trivial,⟨ji,hj,vL,vx,en⟩,fun _ => rfl⟩,
        fun _ h => List.cons_ne_nil _ _ h, fun A u y => ⟨?_, ?_⟩⟩
      · intro z
        cases z with
        | cons _ l q b row tail =>
          obtain ⟨w,B,x⟩ := (p _ _ _).mp b
          exact ⟨u,.nil le_rfl,.cons ji l q B x row tail.le⟩
      · rintro ⟨_,l,z⟩
        cases z with
        | cons _ h q b x row dy =>
          exact .cons ji (l.le.trans_lt h) q ((p _ _ _).mpr ⟨_,b,x⟩) row (.nil dy)
    · obtain ⟨⟨L,xs⟩,⟨vL,vx,_⟩,ne,p⟩ := ihr vr
      refine ⟨(.cons j a L,xs), ⟨⟨ji,hj,va,vL⟩,vx,fun h => (ne e h).elim⟩,
        fun _ => ne e, fun A u y => ⟨?_, ?_⟩⟩
      · intro z
        cases z with
        | cons _ l q b row tail =>
          obtain ⟨w,B,x⟩ := (p _ _ _).mp tail
          exact ⟨w,.cons ji l q b row B,x⟩
      · rintro ⟨_,z,x⟩
        cases z with
        | cons _ l q b row tail =>
          exact .cons ji l q b row ((p _ _ _).mpr ⟨_,tail,x⟩)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.terminal

