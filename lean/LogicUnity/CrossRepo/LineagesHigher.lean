import LogicUnity.CrossRepo.LineagesDepth

/-!
# II-4. Exact embeddings at every order with bounded second-row height
-/

namespace LogicUnity.CrossRepo.Lineages

open OriginalProblems.Patterns
open RnKruskalCover RnRespectingForestWQO RnPatternWQODichotomy
open RnBoundedHeightInfEmbWQO
open scoped Classical

noncomputable section

universe u
variable {Q : Type u} {R : Q → Q → Prop} {n m h c d : ℕ}

/-- The upper rows of the pattern, addressed by the depth of the predecessor. -/
def entry (c y a k : ℕ) : Prop :=
  ∃ x : Fin (size c), rel c 2 x y ∧ depth2 c x = a ∧ rel c k x y

theorem entry_at (P : pattern 2 c) {x y : Fin (size c)} (e : rel c 2 x y) (k : ℕ) :
    entry c y (depth2 c x) k ↔ rel c k x y := by
  constructor
  · rintro ⟨z,u,v,w⟩
    rwa [ancestor_unique P u e v] at w
  · exact fun a => ⟨x,e,rfl,a⟩

/-- No additional predecessors in rows 2 and above may be inserted by this map. -/
structure ClosedMap (n c d : ℕ) extends Map2 c d where
  rows : ∀ k ≤ n, ∀ x y : Fin (size c), rel c k x y ↔ rel d k (f x) (f y)
  closed : ∀ k, 2 ≤ k → k ≤ n → ∀ (y : Fin (size c)) (z : Fin (size d)),
    rel d k z (f y) → ∃ x : Fin (size c), f x = z ∧ rel c k x y

def profile (h n c : ℕ) (y : Fin (size c)) : Fin (h+1) → Fin (n+1) → Bool :=
  fun a k => decide (entry c y a k)

theorem profile_transfer (u : 2 ≤ n) (P : pattern n c) (D : pattern n d)
    (B : Height h c) (T : Height h d) (e : Map2 c d)
    (E : ∀ x, profile h n c x = profile h n d (e.f x)) :
    ∃ F : ClosedMap n c d, F.f = e.f := by
  have p := restrict P u
  have q := restrict D u
  have A (y : Fin (size c)) (i k : ℕ) (a : i ≤ h) (b : k ≤ n) :
      entry c y i k ↔ entry d (e.f y) i k := by
    have H := congrFun (congrFun (E y) ⟨i,Nat.lt_succ_of_le a⟩) ⟨k,Nat.lt_succ_of_le b⟩
    simpa [profile] using H
  have J (k : ℕ) (b : k ≤ n) (x y : Fin (size c)) :
      rel c k x y ↔ rel d k (e.f x) (e.f y) := by
    by_cases a : 2 ≤ k
    · by_cases r : rel c 2 x y
      · have V := A y _ k (B x x.isLt) b
        rwa [entry_at p r, e.depth x, entry_at q ((e.second x y).mp r)] at V
      · exact iff_of_false (fun v => r (lower P a b v))
          (fun v => r ((e.second x y).mpr (lower D a b v)))
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
    · simpa [rel] using (e.strict.le_iff_le (a := x) (b := y)).symm
    exact e.first x y
  refine ⟨⟨e,J,?_⟩,rfl⟩
  intro k a b y z r
  have t := lower D a b r
  obtain ⟨x,v,w,m⟩ := (A y _ k (T z z.isLt) b).mpr ⟨z,t,rfl,r⟩
  exact ⟨x,ancestor_unique q ((e.second x y).mp v) t ((e.depth x).symm.trans w),m⟩

theorem higher_labelled (u : 2 ≤ n) (W : IsWQO R) (s : ℕ → ℕ) (P : ∀ i, pattern n (s i))
    (B : ∀ i, Height h (s i)) (q : ∀ i, Fin (size (s i)) → Q) :
    ∃ i j, i < j ∧ ∃ e : ClosedMap n (s i) (s j), ∀ x, R (q i x) (q j (e.f x)) := by
  obtain ⟨i,j,l,e,E⟩ := compare_labels
    (isWQO_prod (eq_wqo (Fin (h+1) → Fin (n+1) → Bool)) W)
    s (fun i => restrict (P i) u) B (fun i x => (profile h n (s i) x,q i x))
  obtain ⟨F,r⟩ := profile_transfer u (P i) (P j) (B i) (B j) e (fun x => (E x).1)
  exact ⟨i,j,l,F,fun x => by rw [r]; exact (E x).2⟩

theorem ii4_closed (u : 2 ≤ n) (h : ℕ) :
    ii4 n (Height h) (fun c d => Nonempty (ClosedMap n c d)) := by
  intro s S
  obtain ⟨i,j,l,F,_⟩ := higher_labelled u isWQO_unit.{0} s (fun i => (S i).1)
    (fun i => (S i).2) (fun _ _ => PUnit.unit)
  exact ⟨i,j,l,⟨F⟩⟩

theorem ii4_exact (u : 2 ≤ n) (h : ℕ) : ii4 n (Height h) (CodeEmbN n) := by
  intro s S
  obtain ⟨i,j,l,⟨F⟩⟩ := ii4_closed u h s S
  exact ⟨i,j,l,F.f,F.strict,fun k _ => F.rows k⟩

theorem ii4_positive (u : 2 ≤ n) (h : ℕ) : ii4 n (Height h) (CodeCoversN n) := by
  intro s S
  obtain ⟨i,j,l,⟨F⟩⟩ := ii4_closed u h s S
  exact ⟨i,j,l,F.f,F.strict,fun k _ b x y => (F.rows k b x y).mp⟩

#print axioms profile_transfer
#print axioms higher_labelled
#print axioms ii4_closed
#print axioms ii4_exact
#print axioms ii4_positive

end
end LogicUnity.CrossRepo.Lineages
