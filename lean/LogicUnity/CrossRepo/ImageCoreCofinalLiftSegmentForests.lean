import LogicUnity.CrossRepo.ImageCoreCofinalLiftStepCopies

/-!
# Successor segments carried by a weighted ordered forest

Each block starts at one vertex. An ancestor of weight w has all
triples through the first w+1 successor positions of every descendant
block, subject to the positions actually present. No other triple
occurs. The description uses only vertex order, successor distances,
weights, and the finite forest.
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


variable {reg : Reg Ω} {P : Ω → Ω → Prop} {B : Ω → Ω} {i w : Ω → ℕ}

theorem Segments.zero (t : Segments reg G n B i) (j : x ∈ G) : i x = 0 ↔ B x = x := by
  have h := t.run_eq _ j
  constructor
  · intro e;rw [e] at h;exact h
  intro e;rw [e] at h;exact (run_strict reg x).injective h

theorem Segments.base (t : Segments reg G n B i) (j : x ∈ G) : B (B x) = B x :=
  t.same (t.mem _ j) j (t.base_le j) ((t.run_eq _ j).symm.trans_lt (run_lt_crest reg _ _))

noncomputable def placeSegments (reg : Reg Ω) (f B : Ω → Ω) (i : Ω → ℕ) (x : Ω) :=
  run reg (f (B x)) (i x)

structure SegmentForest (reg : Reg Ω) (G : Finset Ω) (n : ℕ) (B : Ω → Ω) (i w : Ω → ℕ)
    (P : Ω → Ω → Prop) : Prop where
  seg : Segments reg G n B i
  forest : Forest (G.image B) P
  bound : ∀ x ∈ G, i x ≤ w (B x) + 1
  row : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → y < z →
    (Fact [x,y,z] 1 ↔ B x = x ∧ B y = y ∧ P x y ∧ B z = y ∧ i z ≤ w x + 1)

namespace Segments

variable (s : Segments reg G n B i)
  (t : WeightedForest reg F (G.image B) a b d P w f)
local notation "g" => placeSegments reg f B i

include s

theorem at_base (j : x ∈ G) (e : B x = x) : g x = f x := by
  rw [placeSegments,(s.zero j).mpr e,e];rfl

include t

theorem steps : StepCopy reg G g := by
  have far (x) (j : x ∈ G) (y) (k : y ∈ G) (l : B x < B y) (m) :
      run reg (g x) m < g y := by
    rw [placeSegments,run_plus]
    exact (t.far (Finset.mem_image_of_mem _ j) (Finset.mem_image_of_mem _ k) l _).trans_le
      (run_ge reg _ _)
  have mono (x) (j : x ∈ G) (y) (k : y ∈ G) (l : x < y) : g x < g y := by
    rcases (s.mono j k l.le).eq_or_lt with e|e
    · have v := s.run_eq _ j
      rw [e] at v
      have u := (run_strict reg (B y)).lt_iff_lt.mp
        (v.trans_lt (l.trans_eq (s.run_eq _ k).symm))
      rw [placeSegments,placeSegments,e];exact run_strict reg _ u
    exact far _ j _ k e 0
  refine ⟨mono,?_⟩
  intro x j y k m
  rcases lt_or_ge y x with l|l
  · exact iff_of_false (fun h => l.not_ge ((run_ge reg _ _).trans_eq h.symm))
      (fun h => (mono _ k _ j l).not_ge ((run_ge reg _ _).trans_eq h.symm))
  rcases (s.mono j k l).eq_or_lt with e|e
  · have v := s.run_eq _ j
    rw [e] at v
    have h (r) : run reg r (i y) = run reg (run reg r (i x)) m ↔ i y = i x + m := by
      rw [run_plus];exact (run_strict reg r).injective.eq_iff
    have q := h (B y)
    rw [v,s.run_eq _ k] at q
    rw [q,placeSegments,placeSegments,e,h]
  exact iff_of_false (fun h => (s.before j k e m).not_ge ((s.base_le k).trans_eq h))
    (fun h => (far _ j _ k e _).ne h.symm)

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
  have l := (s.steps t).strict _ jy _ jz yz
  rw [s.at_base jy ey,roof ez] at l
  have v := lim _ jz
  rw [ez] at v
  have m : 0 < i z := (run_strict reg (f y)).lt_iff_lt.mp l
  rw [s.at_base jx ex,s.at_base jy ey,roof ez]
  obtain ⟨k,r⟩ := Nat.exists_eq_succ_of_ne_zero m.ne'
  rw [r]
  exact ((t.width _ ix _ iy xy k (by omega)).mpr ⟨p,by omega⟩).row

end Segments


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Segments.steps
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Segments.triple

