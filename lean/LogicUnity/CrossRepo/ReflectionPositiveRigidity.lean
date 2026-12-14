import LogicUnity.CrossRepo.ReflectionBoundedOracle

/-! A transitive membership reduct cannot move an element named by a
globally unique positive existential bounded formula whose witness is
already in the source. This checks the syntactic argument used in the
least-stable-level obstruction, not the fine structure of L. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle

universe u
variable {α : Type u}

private theorem bind_coe {A : Set α} (v : ℕ → A) (i : ℕ) (x : A) :
    (fun j => (bind v i x j).val) = bind (fun j => (v j).val) i x.val := by
  funext j
  unfold bind
  split <;> rfl

theorem bounded_absolute (R : α → α → Prop) (P : α → Prop)
    (A : Set α) (down : ∀ {x y}, y ∈ A → R x y → x ∈ A)
    (p : Formula) (v : ℕ → A) :
    p.holds (fun x y : A => R x.val y.val) (fun x : A => P x.val) v ↔
      p.holds R P (fun i => (v i).val) := by
  induction p generalizing v with
  | eq i j => exact ⟨congrArg Subtype.val, Subtype.ext⟩
  | mem i j => rfl
  | oracle i => rfl
  | not p ih => exact not_congr (ih v)
  | and p q ihp ihq => exact and_congr (ihp v) (ihq v)
  | exIn i j p ih =>
      constructor
      · rintro ⟨y,hy,h⟩
        exact ⟨y.val,hy,bind_coe v i y ▸ (ih (bind v i y)).mp h⟩
      · rintro ⟨y,hy,h⟩
        let y' : A := ⟨y,down (v j).prop hy⟩
        exact ⟨y',hy,(ih (bind v i y')).mpr ((bind_coe v i y').symm ▸ h)⟩

def assign {n : ℕ} (x : α) (w : Fin n → α) : ℕ → α :=
  fun i => if h : i < n then w ⟨i,h⟩ else x

/-- A single free value with a finite block of existential witnesses.
The matrix is bounded, so there is no appeal to correctness of
unbounded universal quantification in the larger structure. -/
def Positive (R : α → α → Prop) (n : ℕ) (p : Formula) (x : α) : Prop :=
  ∃ w : Fin n → α, p.holds R (fun _ => False) (assign x w)

theorem Positive.upward {R : α → α → Prop} {A : Set α}
    (down : ∀ {x y}, y ∈ A → R x y → x ∈ A)
    {n : ℕ} {p : Formula} {x : A}
    (h : Positive (fun y z : A => R y.val z.val) n p x) :
    Positive R n p x.val := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun j => (w j).val, ?_⟩
  have same : (fun j => (assign x w j).val) =
      assign x.val (fun i => (w i).val) := by
    funext j
    unfold assign
    split <;> rfl
  exact same ▸ (bounded_absolute R (fun _ => False) A down p _).mp hw

/-- Positive preservation alone already fixes all globally named
points. The target need only be a transitive substructure. -/
theorem fixes_named (R : α → α → Prop) (A B : Set α) (j : A → B)
    (downB : ∀ {x y}, y ∈ B → R x y → x ∈ B)
    (preserve : ∀ (n : ℕ) (p : Formula) (x : A),
      Positive (fun y z : A => R y.val z.val) n p x →
      Positive (fun y z : B => R y.val z.val) n p (j x))
    (x : A) (named : ∃ (n : ℕ) (p : Formula),
      Positive (fun y z : A => R y.val z.val) n p x ∧
      ∀ y, Positive R n p y → y = x.val) :
    (j x).val = x.val := by
  obtain ⟨n,p,local_name,unique⟩ := named
  exact unique _ ((preserve n p x local_name).upward downB)

/-- A negative source point at the last gap of a positive test
cannot cross into a segment on which the target certifies the test.
Unlike `fixes_named`, this uses reflection of positive formulas
(target to source), not only preservation in the forward direction. -/
theorem cannot_cross_positive_gap [Preorder α]
    (R : α → α → Prop) (A B : Set α) (j : A → B)
    (n : ℕ) (p : Formula) (x : A)
    (no : ¬ Positive (fun y z : A => R y.val z.val) n p x)
    (reflect : Positive (fun y z : B => R y.val z.val) n p (j x) →
      Positive (fun y z : A => R y.val z.val) n p x)
    (beyond : x.val < (j x).val → Positive (fun y z : B => R y.val z.val) n p (j x)) :
    ¬ x.val < (j x).val :=
  fun moved => no (reflect (beyond moved))

end LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle.bounded_absolute
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle.Positive.upward
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle.fixes_named

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.BoundedOracle.cannot_cross_positive_gap
