import LogicUnity.Lanes.AstraA8.HistoryStepThreeReplacement

/-! A trailing root buffer repairs later capacity but
cannot create a spare address between two pinned live
images. The interstitial capacity test is exact before
asking for a receiving Real certificate. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {W : Pat} {q : R}

private theorem descending_interval_capacity {xs : List ℕ} {a b : ℕ}
    (descending : xs.Pairwise (·>·)) (ordered : a<b)
    (range : ∀ x∈xs,a<x ∧ x<b) : xs.length+a<b := by
  induction xs generalizing a b with
  | nil => simpa using ordered
  | cons x xs ih =>
    obtain ⟨before,smaller⟩ := List.pairwise_cons.mp descending
    obtain ⟨lo,hi⟩ := range x (by simp)
    have rest := ih smaller lo (fun y m=>⟨(range _ (List.mem_cons_of_mem _ m)).1,before _ m⟩)
    simp only [List.length_cons]
    omega

/-- There is an increasing placement of prescribed
dormant slots in the open interval precisely when the
interval has enough integer addresses. This is just
the geometry; it does not promise paid worlds there. -/
theorem interstitial_slots_iff {D : List ℕ} {lo hi : ℕ}
    (desc : D.Pairwise (·>·)) (order : lo<hi) :
    (∃ f : ℕ→ℕ, (∀ x∈D,lo<f x ∧ f x<hi) ∧ (∀ x∈D,∀ y∈D,x < y → f x<f y)) ↔
      D.length+lo<hi := by
  constructor
  · rintro ⟨f,range,mono⟩
    have descMap : (D.map f).Pairwise (·>·) := by
      rw [List.pairwise_map]
      exact desc.imp_of_mem (fun a b e=>mono _ b _ a e)
    have all : ∀ x∈D.map f,lo<x ∧ x<hi := by
      intro x hx
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp hx
      exact range _ m
    simpa only [List.length_map] using descending_interval_capacity descMap order all
  intro room
  let f := parkedSlot lo D
  refine ⟨f,?_,fun _ a _ b ab=>parkedSlot_order desc a b ab⟩
  intro x m
  have top := List.idxOf_lt_length_iff.mpr m
  unfold f parkedSlot
  omega

theorem live_anchors_bound_slots {D : List ℕ} {lo hi n k : ℕ} {f : ℕ→ℕ}
    (desc : D.Pairwise (·>·)) (place : Ren n k (SelfReadNames Γ W q) f)
    (hasLo : SelfReadNames Γ W q lo) (hasHi : SelfReadNames Γ W q hi)
    (sort : lo<hi) (dorm : ∀ x∈D,SelfReadNames Γ W q x ∧ lo<x ∧ x<hi) :
    D.length+f lo<f hi := by
  have order := place.lt hasLo hasHi sort
  apply (interstitial_slots_iff desc order).mp
  refine ⟨f,?_,?_⟩
  · intro x m
    obtain ⟨named,a,b⟩ := dorm _ m
    exact ⟨place.lt hasLo named a,place.lt named hasHi b⟩
  · intro x mx y my e
    exact place.lt (dorm _ mx).1 (dorm _ my).1 e

/-- If two live reads have adjacent old images, a
dormant slot strictly between their input addresses
has no position. Enlarging only the tail leaves these
two pinned images unchanged. -/
theorem adjacent_live_images_block_buffer {n k a b d : ℕ} {f : ℕ→ℕ}
    (place : Ren n k (SelfReadNames Γ W q) f)
    (ha : SelfReadNames Γ W q a) (hb : SelfReadNames Γ W q b)
    (hd : SelfReadNames Γ W q d) (lo : a < d) (hi : d < b) :
    f b≠f a+1 := by
  have x := place.lt ha hd lo
  have y := place.lt hd hb hi
  omega

#print axioms interstitial_slots_iff
#print axioms live_anchors_bound_slots
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
