import LogicUnity.CrossRepo.ImageCoreCofinalLiftFreeRunWidths

/-!
# Separating free vertices while preserving every triple sign

Move each free entry to the weighted forest with its whole block
of consecutive positions. Distinct free entries become infinitely
far apart. No new finite distance is introduced. The exact triple
table remains unchanged.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


variable {reg : Reg Ω} {B : Ω → Ω} {i w : Ω → ℕ} {P : Ω → Ω → Prop}

namespace FreeRuns
variable (s : FreeRuns reg G B i)
  (t : WeightedForest reg F (G.image B) a b d P w f)
local notation "g" => placeSegments reg f B i

include s

theorem at_base (j : x ∈ G) (e : B x = x) : g x = f x := by
  rw [placeSegments,(s.zero j).mpr e,e];rfl

theorem offset_same (j : x ∈ G) (k : y ∈ G) (e : B x = B y) :
    y = run reg x m ↔ g y = run reg (g x) m := by
  have v := s.run_eq _ j
  rw [e] at v
  have h (r) : run reg r (i y) = run reg (run reg r (i x)) m ↔ i y = i x + m := by
    rw [run_plus];exact (run_strict reg r).injective.eq_iff
  have q := h (B y)
  rw [v,s.run_eq _ k] at q
  rw [q,placeSegments,placeSegments,e,h]

include t

omit s in
theorem far (j : x ∈ G) (k : y ∈ G) (l : B x < B y) (m) :
    run reg (g x) m < g y := by
  rw [placeSegments,run_plus]
  exact (t.far (Finset.mem_image_of_mem _ j) (Finset.mem_image_of_mem _ k) l _).trans_le
    (run_ge reg _ _)

theorem strict (x) (j : x ∈ G) (y) (k : y ∈ G) (l : x < y) : g x < g y := by
  rcases (s.mono j k l.le).eq_or_lt with e|e
  · have v := s.run_eq _ j
    rw [e] at v
    have u := (run_strict reg (B y)).lt_iff_lt.mp
      (v.trans_lt (l.trans_eq (s.run_eq _ k).symm))
    rw [placeSegments,placeSegments,e];exact run_strict reg _ u
  exact far t j k e 0

theorem reflect_offset (j : x ∈ G) (k : y ∈ G) (u : g y = run reg (g x) m) :
    y = run reg x m := by
  have l := (run_ge reg (g x) m).trans_eq u.symm
  have xy := le_of_not_gt fun e => l.not_gt (s.strict t _ k _ j e)
  have e := (s.mono j k xy).eq_of_not_lt fun p => (far t j k p _).ne u.symm
  exact (s.offset_same j k e).mpr u

theorem triple (lim : ∀ z ∈ G, i z ≤ w (B z) + 1)
    (jx : x ∈ G) (jy : y ∈ G) (jz : z ∈ G) (xy : x < y) (yz : y < z) :
    Fact [g x,g y,g z] 1 ↔ B x = x ∧ B y = y ∧ P x y ∧ B z = y ∧ i z ≤ w x + 1 := by
  have ix := Finset.mem_image_of_mem B jx
  have iy := Finset.mem_image_of_mem B jy
  have iz := Finset.mem_image_of_mem B jz
  have roof (e : B z = y) : g z = run reg (f y) (i z) := by rw [placeSegments,e]
  constructor
  · intro h
    have ex : B x = x := by
      apply (s.zero jx).mp
      cases r : i x with
      | zero => rfl
      | succ k =>
        rw [placeSegments,r] at h
        exact (no_triple_succ (run_cov reg _ k) _ _ h).elim
    have ey : B y = y := by
      apply (s.zero jy).mp
      by_contra! v
      have l := (t.root _ ix).lt.le.trans (run_ge reg (f (B x)) (i x))
      exact t.no_inner iy l (Nat.pos_of_ne_zero v) (lim _ jy) ⟨_,h⟩
    rw [s.at_base jx ex,s.at_base jy ey] at h
    rw [ex] at ix;rw [ey] at iy
    have p := (t.reach _ ix _ iy xy).mp (show Pin (f x) (f y) from ⟨_,h⟩).reach
    have u := (t.cap _ ix).bound h
    have ez := s.mono jy jz yz.le
    rw [ey] at ez
    have q : B z = y := by
      apply Eq.symm
      exact ez.eq_of_not_lt (fun l => (t.far iy iz l _).not_ge
        ((run_ge reg (f (B z)) (i z)).trans u))
    rw [roof q] at u
    exact ⟨ex,ey,p,q,(run_strict reg _).le_iff_le.mp u⟩
  rintro ⟨ex,ey,p,ez,u⟩
  rw [ex] at ix;rw [ey] at iy
  have l := s.strict t _ jy _ jz yz
  rw [s.at_base jy ey,roof ez] at l
  have v := lim _ jz
  rw [ez] at v
  have m : 0 < i z := (run_strict reg (f y)).lt_iff_lt.mp l
  rw [s.at_base jx ex,s.at_base jy ey,roof ez]
  obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero m.ne'
  rw [r]
  exact ((t.width _ ix _ iy xy k (by omega)).mpr ⟨p,by omega⟩).row


end FreeRuns


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.strict
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.reflect_offset
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.triple

