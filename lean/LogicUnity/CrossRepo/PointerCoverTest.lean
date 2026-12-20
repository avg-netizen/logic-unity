import LogicUnity.CrossRepo.PointerCoverPower

/-!
# Bounded tests for cut and staircase cover

Total maps in the mathematical definition are convenient for
splicing. It suffices to search the two maps between the finite sets
of slots. This is a decidability proof, with no complexity claim.
-/

namespace LogicUnity.CrossRepo.PointerCover

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawPointerAccessible

variable {s t u v w z : Word} {f g F G : ℕ → ℕ} {a b i j k x y : ℕ}


def Matches (w z : Word) (g f : Fin w.length → Fin z.length) : Prop :=
  (∀ i j, i < j → g i < g j) ∧
  (∀ i j, i < j → f i < f j) ∧
  (∀ i, g i ≤ f i) ∧
  (∀ i a, a < i → w[i.val] = a.val+3 → z[(f i).val] = (g a).val+3)

instance (w z : Word) (g f : Fin w.length → Fin z.length) : Decidable (Matches w z g f) := by
  unfold Matches
  infer_instance

private def extend (f : Fin a → Fin b) (i : ℕ) : ℕ :=
  if h : i < a then (f ⟨i,h⟩).val else b + (i-a)

private theorem ext_mono {d : Fin a → Fin b} (s : ∀ i j, i < j → d i < d j) :
    StrictMono (extend d) := by
  intro i j h
  unfold extend
  split_ifs with l k k
  · exact s _ _ (by exact h)
  · exact (d ⟨i,l⟩).isLt.trans_le (Nat.le_add_right _ _)
  · omega
  · omega

theorem Matches.fits {g f : Fin w.length → Fin z.length} (e : Matches w z g f) :
    Fits w z (extend g) (extend f) := by
  obtain ⟨a,b,l,r⟩ := e
  refine ⟨ext_mono a,ext_mono b,?_,?_,?_⟩
  · intro i
    unfold extend
    split
    · exact l _
    exact le_rfl
  · intro i h
    rw [extend,dif_pos h]
    exact (f _).isLt
  intro i t h lt v
  simp only [extend,dif_pos h,dif_pos (lt.trans h)]
  exact r ⟨i,h⟩ ⟨t,lt.trans h⟩ lt v

theorem cuts_iff_finite :
    Cuts w z ↔ ∃ g f : Fin w.length → Fin z.length, Matches w z g f := by
  constructor
  · rintro ⟨g,f,h⟩
    let G (i : Fin w.length) : Fin z.length := ⟨g i,(h.before _).trans_lt (h.bound _ i.isLt)⟩
    let F (i : Fin w.length) : Fin z.length := ⟨f i,h.bound _ i.isLt⟩
    exact ⟨G,F,fun _ _ k => h.cuts k,fun _ _ k => h.slots k,fun _ => h.before _,
      fun i a lt e => h.hit _ _ i.isLt lt e⟩
  rintro ⟨g,f,e⟩
  exact ⟨_,_,e.fits⟩

theorem parent_iff_finite :
    Parent w z ↔ ∃ f : Fin w.length → Fin z.length, Matches w z f f := by
  constructor
  · rintro ⟨f,h⟩
    let F (i : Fin w.length) : Fin z.length := ⟨f i,h.bound _ i.isLt⟩
    exact ⟨F,fun _ _ k => h.cuts k,fun _ _ k => h.slots k,fun _ => h.before _,
      fun i a lt e => h.hit _ _ i.isLt lt e⟩
  rintro ⟨f,e⟩
  exact ⟨_,e.fits⟩

instance cutsDec : DecidableRel Cuts := fun _ _ => decidable_of_iff _ cuts_iff_finite.symm
instance parentDec : DecidableRel Parent := fun _ _ => decidable_of_iff _ parent_iff_finite.symm
instance powerDec : DecidableRel Power := fun w z => by unfold Power; infer_instance

end LogicUnity.CrossRepo.PointerCover

#print axioms LogicUnity.CrossRepo.PointerCover.cuts_iff_finite
#print axioms LogicUnity.CrossRepo.PointerCover.parent_iff_finite
#print axioms LogicUnity.CrossRepo.PointerCover.parentDec
#print axioms LogicUnity.CrossRepo.PointerCover.cutsDec
#print axioms LogicUnity.CrossRepo.PointerCover.powerDec

