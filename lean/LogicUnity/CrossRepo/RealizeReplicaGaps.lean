import LogicUnity.CrossRepo.RealizeFullSupport

/-!
# Two different criteria for cofinal loss

Among marked points, the period must grow. Among all points, losing any
slot is enough. We can require the witness to have support exactly two.
-/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}

theorem jump (h : StrictMono f) (e : f a+r < f (a+r)) :
    ∃ y > f a, y < f (a+r) ∧ y ∉ Set.range f := by
  by_contra! b
  have t (k : ℕ) (l : k ≤ r) : f (a+k) ≤ f a + k := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨y,g⟩ := b (f a+(k+1)) (by omega) (by omega)
      have u : a+k < y := h.lt_iff_lt.mp (by rw [g];have := ih (by omega);omega)
      exact (h.monotone (by omega : a+(k+1) ≤ y)).trans_eq g
  exact e.not_ge (t r le_rfl)

theorem skip (h : StrictMono f) (e : a < f a) : ∃ y, y ∉ Set.range f := by
  by_cases b : 0 < f 0
  · exact ⟨0,by rintro ⟨x,u⟩;exact b.not_ge ((h.monotone (Nat.zero_le x)).trans_eq u)⟩
  obtain ⟨y,_,_,g⟩ := jump (a:=0) (r:=a) h (by simpa [show f 0 = 0 by omega] using e)
  exact ⟨y,g⟩

theorem Band.growth (h : Band a r t f) : r ≤ t := by
  have e := stretch h.mono (Nat.le_add_right a r)
  rw [h.slide _ le_rfl] at e
  omega

theorem Band.gaps (h : Band a r t f) :
    (∀ k, ∃ y > k, y ∉ Set.range f) ↔ r < t := by
  constructor
  · intro loss
    obtain ⟨y,l,z⟩ := loss (f a)
    by_contra! le
    have g := h.growth
    have u := h.end_pos
    have b := reduce_lt u (f a) y
    have w : f a ≤ reduce (f a) t y := by unfold reduce;rw [if_neg (by omega)];omega
    let j := reduce (f a) t y - f a
    have eq : f (a+j) = reduce (f a) t y := by
      have j0 : j ≤ r := by unfold j;omega
      have q := stretch h.mono (Nat.le_add_right a j)
      have o := stretch h.mono (show a+j ≤ a+r by omega)
      rw [h.slide _ le_rfl] at o
      have m := h.mono.monotone (show a+j ≤ a+r by omega)
      rw [h.slide _ le_rfl] at m
      have n := h.mono.monotone (Nat.le_add_right a j)
      have a1 : j+f a=reduce (f a) t y := Nat.sub_add_cancel w
      omega
    exact z ((h.reduce_range y).mpr ⟨_,eq⟩)
  · intro l k
    obtain ⟨y,b,_,e⟩ := jump (a:=a) (r:=r) h.mono (by rw [h.slide _ le_rfl];omega)
    have v (q : ℕ) : y+q*t ∉ Set.range f := by
      induction q with
      | zero => simpa using e
      | succ q ih =>
        rw [Nat.succ_mul,←Nat.add_assoc,h.next (by omega)];exact ih
    have z : k ≤ k*t := Nat.le_mul_of_pos_right _ h.end_pos
    exact ⟨_,by omega,v k⟩

theorem Extension.loss (h : Extension P Q f g) :
    (∃ y, y ∉ Set.range g) ↔ P.length < Q.length := by
  have top := (h.same _ le_rfl).trans h.top
  refine ⟨?_,fun b => skip h.bands.mono (b.trans_eq top.symm)⟩
  rintro ⟨y,e⟩
  by_contra! u
  rw [h.range y] at e
  let k := reduce (cutAt Q) (period Q) y
  have p := h.bands.end_pos
  have l : k < Q.length := by
    have a : k < cutAt Q + period Q := reduce_lt p _ _
    unfold period at p a
    omega
  have t := stretch h.mono (show k ≤ P.length by omega)
  have w := h.mono.monotone (show k ≤ P.length by omega)
  rw [h.top] at t w
  have g0 : k ≤ f k := h.mono.le_apply
  exact e ⟨k,show f k = k by omega⟩


end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.jump
#print axioms LogicUnity.CrossRepo.RealizeReplica.skip
#print axioms LogicUnity.CrossRepo.RealizeReplica.Band.growth
#print axioms LogicUnity.CrossRepo.RealizeReplica.Band.gaps
#print axioms LogicUnity.CrossRepo.RealizeReplica.Extension.loss
