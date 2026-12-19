import LogicUnity.CrossRepo.JointPinsHighCopy

/-!
# Descent of a low motion to one width-two row at the cut

If s reaches a roof, a row at that roof which moves any point
below s yields a test at s itself with only three positions,
bottom, the moved point, and s. The bottom point is fixed.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg

theorem bottom_fix {A : Finset Ω} {f : Ω → Ω} (r : Response n x y E E A f)
    (h : o ∈ A) (y0 : y 0 ∈ A) :
    f (o) = (o) := by
  rcases (botElem_le hreg (x 0)).eq_or_lt with z|l
  · have w := r.pin 0 (Nat.zero_le _) y0
    rcases (botElem_le hreg (y 0)).eq_or_lt with e|b
    · exact (congrArg f e).trans (w.trans z.symm)
    exact ((r.mono _ h _ y0 b).not_ge ((w.trans z.symm).le.trans (botElem_le hreg _))).elim
  exact r.fix _ h l

def triple (z b a : Ω) : ℕ → Ω := cons z (cons b (fun _ => a))

def Motion (z a p q : Ω) : Prop :=
  p < q ∧ E 2 (triple z p a) (triple z q a)

theorem Motion.lo {z : Ω} (e : Motion z a p q) : z < p :=
  e.2.shape.left 0 1 Nat.zero_lt_one (by decide)

theorem Motion.hi {z : Ω} (e : Motion z a p q) : q < a :=
  e.2.shape.right 1 2 (by decide) le_rfl

omit [WellFoundedLT Ω] in
theorem trip_shape {z : Ω} (e : z < p) (f : p ≤ q) (g : q < a) :
    Shape 2 (triple z p a) (triple z q a) := by
  have l {b} (u : z < b) (v : b < a) :
      ∀ i j, i < j → j ≤ 2 → triple z b a i < triple z b a j := by
    intro i j s t
    have bi : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first | exact u | exact v | exact u.trans v
  refine ⟨l e (f.trans_lt g),l (e.trans_le f) g,?_⟩
  intro j h
  interval_cases j <;> first | exact le_rfl | exact f

theorem descend (e : E n x y) (r : Reach a (y n)) (b : i < n)
    (l : y i < a) (d : x i < y i) : Motion (o) a (x i) (y i) := by
  classical
  have z : o < x i := by
    obtain ⟨f,h⟩ := e.respond {o,y i} (by
      intro p hp
      have v := e.shape.right _ _ b le_rfl
      rcases Finset.mem_insert.mp hp with rfl|h
      · exact (botElem_le hreg _).trans_lt v
      · rwa [Finset.mem_singleton.mp h])
    have c := h.pin i b.le (by simp)
    exact (botElem_le hreg _).trans_lt ((h.mono (o) (by simp) (y i) (by simp)
      ((botElem_le hreg _).trans_lt d)).trans_eq c)
  refine ⟨d,unfold_E.mpr ⟨trip_shape z d.le l,?_⟩⟩
  intro A low
  change ∀ t ∈ A, t < a at low
  let B := insert (o) (insert (y 0) (insert (y i) A))
  have zero : o ∈ B := by simp [B]
  have ih : y i ∈ B := by simp [B]
  have sub : A ⊆ B := by intro t h; simp [B,h]
  have u : a ≤ y n := r.shape.le 0 le_rfl
  obtain ⟨g,G⟩ := e.respond B (by
    intro p hp
    simp only [B,Finset.mem_insert] at hp
    rcases hp with rfl|rfl|rfl|h
    · exact (z.trans d).trans (e.shape.right _ _ b le_rfl)
    · exact e.shape.right 0 _ (by omega) le_rfl
    · exact e.shape.right _ _ b le_rfl
    exact (low _ h).trans_le u)
  obtain ⟨f,H⟩ := r.respond (B.image g) (by
    intro p hp
    obtain ⟨t,tb,rfl⟩ := Finset.mem_image.mp hp
    exact (G.bound _ tb).trans_le (e.shape.le _ le_rfl))
  have mem {t} (h : t ∈ B) := Finset.mem_image_of_mem g h
  refine ⟨f ∘ g,fun p hp q hq h => H.mono _ (mem (sub hp)) _ (mem (sub hq))
    (G.mono _ (sub hp) _ (sub hq) h),?_,?_,fun _ hp => H.bound _ (mem (sub hp)),?_⟩
  · intro p _ hl
    exact (hl.not_ge (botElem_le hreg _)).elim
  · intro j hj m
    interval_cases j
    · have t := bottom_fix hreg G zero (by simp [B])
      exact (H.fix _ (mem zero) (t.trans_lt (z.trans (d.trans l)))).trans t
    · have t := G.pin i b.le ih
      exact (H.fix _ (mem ih) (t.trans_lt (d.trans l))).trans t
    exact (lt_irrefl a (low _ m)).elim
  intro m u v k sup
  exact H.keep m _ _ (G.keep m _ _ k (fun i b =>
    ⟨sub (sup i b).1,sub (sup i b).2⟩)) (fun i b =>
      ⟨mem (sub (sup i b).1),mem (sub (sup i b).2)⟩)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.bottom_fix
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.lo
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Motion.hi
#print axioms LogicUnity.CrossRepo.JointPinsRoom.trip_shape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.descend
