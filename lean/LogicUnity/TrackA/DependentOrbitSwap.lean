import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Image

/-! A graph-dependent orbit need not be fixed by the top-arity
projection law. A permutation of its outputs preserves the
last-coordinate witness; in any other direction a grounded
witness lies outside the moved part. -/
namespace LogicUnity.TrackA.DependentOrbitSwap

open Set

abbrev Point (B : Type*) (n : ℕ) := Fin (n+1) → B
abbrev Label (I : Type*) (n : ℕ) := I × Equiv.Perm (Fin (n+1))

structure Family (B I : Type*) (n : ℕ) where
  visible : Fin n → B
  output : I → B
  visible_inj : Function.Injective visible
  output_inj : Function.Injective output
  separated : ∀ i j, output i≠visible j

variable {A B I : Type*} {n : ℕ}

def Family.sorted (F : Family B I n) (i : I) : Point B n :=
  Fin.lastCases (F.output i) F.visible

@[simp] theorem Family.sorted_last (F : Family B I n) (i : I) :
    F.sorted i (Fin.last n)=F.output i := Fin.lastCases_last

@[simp] theorem Family.sorted_old (F : Family B I n) (i : I) (j : Fin n) :
    F.sorted i j.castSucc=F.visible j := Fin.lastCases_castSucc j

theorem Family.sorted_injective (F : Family B I n) (i : I) :
    Function.Injective (F.sorted i) := by
  intro x y h
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · rfl
  · next y => exact (F.separated i y (by simpa using h)).elim
  · next x => exact (F.separated i x (by simpa using h.symm)).elim
  · next x y =>
    exact congrArg Fin.castSucc (F.visible_inj (by simpa using h))

def Family.site (F : Family B I n) (z : Label I n) : Point B n :=
  F.sorted z.1 ∘ z.2

theorem Family.site_injective (F : Family B I n) : Function.Injective F.site := by
  intro ⟨i,s⟩ ⟨j,t⟩ eq
  have ident (a : Fin (n+1)) : F.sorted i (s a)=F.sorted j (t a) := congrFun eq a
  let a := s.symm (Fin.last n)
  have h := ident a
  rw [show s a=Fin.last n from s.apply_symm_apply _,F.sorted_last] at h
  have same : i=j := by
    generalize t a=y at h
    induction y using Fin.lastCases
    · exact F.output_inj (by simpa using h)
    · next r => exact (F.separated i r (by simpa using h)).elim
  subst j
  have eq' : s=t := Equiv.ext fun a=>F.sorted_injective i (ident a)
  subst t
  rfl

def drop (i : Fin (n+1)) (x : Point B n) : Fin n → B :=
  x ∘ i.succAbove

/-- The shuffle changes only an output, and that output is
invisible exactly in its own deletion direction. -/
theorem Family.drop_output (F : Family B I n) (i : Fin (n+1))
    (z : Label I n) (p : I) (out : z.2 i=Fin.last n) :
    drop i (F.site (p,z.2))=drop i (F.site z) := by
  funext j
  change F.sorted p (z.2 (i.succAbove j))=F.sorted z.1 (z.2 (i.succAbove j))
  have ne : z.2 (i.succAbove j)≠Fin.last n := by
    rw [←out]
    exact fun h=>Fin.succAbove_ne i j (z.2.injective h)
  generalize z.2 (i.succAbove j)=t at ne ⊢
  induction t using Fin.lastCases
  · exact (ne rfl).elim
  · simp

noncomputable def Family.shift (F : Family B I n) (π : Equiv.Perm I) (x : Point B n) :
    Point B n := by
  classical
  exact if h : ∃ z, F.site z=x then
    F.site (π (Classical.choose h).1,(Classical.choose h).2) else x

@[simp] theorem Family.shift_site (F : Family B I n) (π : Equiv.Perm I) (z : Label I n) :
    F.shift π (F.site z)=F.site (π z.1,z.2) := by
  classical
  let h : ∃ y, F.site y=F.site z := ⟨z,rfl⟩
  have same := F.site_injective (Classical.choose_spec h)
  unfold shift
  rw [dif_pos h,same]

theorem Family.shift_fixed (F : Family B I n) (π : Equiv.Perm I) (x : Point B n)
    (hx : ¬∃ z,F.site z=x) : F.shift π x=x := by
  classical
  simp [shift,hx]

noncomputable def Family.shuffle (F : Family B I n) (π : Equiv.Perm I) :
    Equiv.Perm (Point B n) where
  toFun := F.shift π
  invFun := F.shift π.symm
  left_inv x := by
    classical
    by_cases hx : ∃ z, F.site z=x
    · obtain ⟨z,rfl⟩ := hx
      rw [F.shift_site,F.shift_site]
      simp
    · rw [F.shift_fixed _ _ hx,F.shift_fixed _ _ hx]
  right_inv x := by
    classical
    by_cases hx : ∃ z, F.site z=x
    · obtain ⟨z,rfl⟩ := hx
      rw [F.shift_site,F.shift_site]
      simp
    · rw [F.shift_fixed _ _ hx,F.shift_fixed _ _ hx]

theorem Family.shift_coords (F : Family B I n) (π : Equiv.Perm I)
    (σ : Equiv.Perm (Fin (n+1))) (x : Point B n) :
    F.shift π (x ∘ σ)=F.shift π x ∘ σ := by
  classical
  by_cases hx : ∃ z,F.site z=x
  · obtain ⟨⟨i,t⟩,rfl⟩ := hx
    change F.shift π (F.site (i,σ.trans t))=F.shift π (F.site (i,t)) ∘ σ
    rw [F.shift_site,F.shift_site]
    rfl
  · have h : ¬∃ z,F.site z=x ∘ σ := by
      rintro ⟨⟨i,t⟩,he⟩
      refine hx ⟨(i,σ.symm.trans t),?_⟩
      funext k
      have hh := congrFun he (σ.symm k)
      simpa [Family.site,Function.comp_def] using hh
    rw [F.shift_fixed _ _ h,F.shift_fixed _ _ hx]

def transport (T : Equiv.Perm (Point B n))
    (J : Set (Point A n) → Set (Point B n)) (S : Set (Point A n)) : Set (Point B n) :=
  T ⁻¹' J S

@[simp] theorem transport_compl (T : Equiv.Perm (Point B n))
    (J : Set (Point A n) → Set (Point B n))
    (compl : ∀ S,J Sᶜ=(J S)ᶜ) (S : Set (Point A n)) :
    transport T J Sᶜ=(transport T J S)ᶜ := by
  unfold transport
  rw [compl]
  rfl

@[simp] theorem transport_inter (T : Equiv.Perm (Point B n))
    (J : Set (Point A n) → Set (Point B n))
    (inter : ∀ S T,J (S∩T)=J S∩J T) (S V : Set (Point A n)) :
    transport T J (S∩V)=transport T J S∩transport T J V := by
  unfold transport
  rw [inter]
  rfl

theorem transport_cylinder (T : Equiv.Perm (Point B n))
    (J : Set (Point A n) → Set (Point B n))
    (K : Set (Fin n → A) → Set (Fin n → B))
    (i : Fin (n+1))
    (cyl : ∀ P,J (drop i ⁻¹' P)=drop i ⁻¹' K P)
    (marginal : ∀ t P, drop i (T t)∈K P ↔ drop i t∈K P)
    (P : Set (Fin n → A)) :
    transport T J (drop i ⁻¹' P)=drop i ⁻¹' K P := by
  unfold transport
  rw [cyl]
  exact Set.ext fun t=>marginal t P

theorem transport_perm (F : Family B I n) (π : Equiv.Perm I)
    (J : Set (Point A n) → Set (Point B n))
    (perm : ∀ σ : Equiv.Perm (Fin (n+1)), ∀ S,
      J ((fun x=>x ∘ σ) ⁻¹' S)=(fun x=>x ∘ σ) ⁻¹' J S)
    (σ : Equiv.Perm (Fin (n+1))) (S : Set (Point A n)) :
    transport (F.shuffle π) J ((fun x=>x ∘ σ) ⁻¹' S)=
      (fun x=>x ∘ σ) ⁻¹' transport (F.shuffle π) J S := by
  unfold transport
  rw [perm]
  ext x
  change F.shift π x ∘ σ ∈ J S ↔ F.shift π (x ∘ σ) ∈ J S
  rw [F.shift_coords]

/-- A grounded witness at an orbit site must delete the
special output, and then all exchanged sites share the fiber.
All grounded witnesses off the moved orbit are kept literally. -/
theorem Family.grounded_fiber (F : Family B I n) (π : Equiv.Perm I)
    (i : Fin (n+1)) (grounded : Point B n → Prop)
    (only_output : ∀ z, grounded (F.site z) → z.2 i=Fin.last n)
    (t : Point B n) (ht : grounded t) :
    drop i ((F.shuffle π).symm t)=drop i t := by
  classical
  change drop i (F.shift π.symm t)=drop i t
  by_cases site : ∃ z,F.site z=t
  · obtain ⟨z,rfl⟩ := site
    rw [F.shift_site]
    exact F.drop_output i z _ (only_output z ht)
  · rw [F.shift_fixed _ _ site]

/-- Exact projection after the shuffle. The marginal test gives
one inclusion; ground selector witnesses give the reverse.
The assumptions do not require a dropped graph witness to
be retained at the same top tuple. -/
theorem projection_transport (F : Family B I n) (π : Equiv.Perm I)
    (J : Set (Point A n) → Set (Point B n))
    (K : Set (Fin n → A) → Set (Fin n → B))
    (i : Fin (n+1)) (grounded : Point B n → Prop)
    (mono : Monotone J)
    (project : ∀ S,drop i '' J S=K (drop i '' S))
    (cylinder : ∀ P, J (drop i ⁻¹' P)=drop i ⁻¹' K P)
    (marginal : ∀ (t : Point B n) (P : Set (Fin n → A)),
      drop i ((F.shuffle π) t) ∈ K P ↔ drop i t ∈ K P)
    (witness : ∀ S (t : Point B n),t∈J S →
        ∃ w, w∈J S ∧ drop i w=drop i t ∧ grounded w)
    (only_output : ∀ z, grounded (F.site z) → z.2 i=Fin.last n)
    (S : Set (Point A n)) :
    drop i '' transport (F.shuffle π) J S=K (drop i '' S) := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hs : S⊆drop i ⁻¹' (drop i '' S) := by
      intro q hq
      exact Set.mem_image_of_mem _ hq
    have hbig : (F.shuffle π) t∈J (drop i ⁻¹' (drop i '' S)) := mono hs ht
    rw [cylinder] at hbig
    exact (marginal t _).mp hbig
  · intro hy
    rw [←project] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    obtain ⟨w,hw,eq,g⟩ := witness S t ht
    refine ⟨(F.shuffle π).symm w,?_,?_⟩
    · change (F.shuffle π) ((F.shuffle π).symm w)∈J S
      simpa only [Equiv.apply_symm_apply] using hw
    · exact (F.grounded_fiber π i grounded only_output _ g).trans eq

theorem Family.shift_repeated (F : Family B I n) (π : Equiv.Perm I)
    (x : Point B n) (noninj : ¬ Function.Injective x) : F.shift π x=x := by
  apply F.shift_fixed
  rintro ⟨z,rfl⟩
  exact noninj ((F.sorted_injective z.1).comp z.2.injective)

/-- Every test using a proper coordinate map factors through
one ordinary deletion, including tests with repetitions. -/
theorem proper_factor (χ : Fin (n+1) → Fin (n+1)) (i : Fin (n+1))
    (miss : ∀ j, χ j≠i) :
    ∃ lift : Fin (n+1) → Fin n, ∀ (B : Type*) (x : Point B n),
      x ∘ χ=(drop i x) ∘ lift := by
  classical
  have has (j : Fin (n+1)) : ∃ k, i.succAbove k=χ j := Fin.exists_succAbove_eq (miss j)
  choose lift h using has
  refine ⟨lift,fun _ x=>?_⟩
  funext j
  change x (χ j)=x (i.succAbove (lift j))
  rw [h]

theorem transport_repeated_coords (F : Family B I n) (π : Equiv.Perm I)
    (J : Set (Point A n) → Set (Point B n))
    (K : Set (Fin n → A) → Set (Fin n → B))
    (χ : Fin (n+1) → Fin (n+1)) (i : Fin (n+1))
    (miss : ∀ j, χ j≠i) (noninj : ¬ Function.Injective χ)
    (orig : ∀ S, J ((fun x=>x ∘ χ) ⁻¹' S)=(fun x=>x ∘ χ) ⁻¹' J S)
    (cyl : ∀ P,J (drop i ⁻¹' P)=drop i ⁻¹' K P)
    (marginal : ∀ t P, drop i ((F.shuffle π) t)∈K P ↔ drop i t∈K P)
    (S : Set (Point A n)) :
    transport (F.shuffle π) J ((fun x=>x ∘ χ) ⁻¹' S)=
      (fun x=>x ∘ χ) ⁻¹' transport (F.shuffle π) J S := by
  obtain ⟨g,hg⟩ := proper_factor χ i miss
  let P : Set (Fin n → A) := (fun x=>x ∘ g) ⁻¹' S
  have eq : (fun x=>x ∘ χ) ⁻¹' S=drop i ⁻¹' P := by
    ext t
    change t ∘ χ∈S ↔ drop i t ∘ g∈S
    rw [hg A t]
  have fix (x : Point B n) : F.shift π (x ∘ χ)=x ∘ χ := by
    apply F.shift_repeated
    intro hi
    exact noninj (fun _ _ hh=>hi (congrArg x hh))
  rw [eq,transport_cylinder _ J K i cyl marginal P,←cyl,←eq,orig]
  ext t
  change t ∘ χ∈J S ↔ F.shift π (t ∘ χ)∈J S
  rw [fix]

end LogicUnity.TrackA.DependentOrbitSwap

#print axioms LogicUnity.TrackA.DependentOrbitSwap.Family.site_injective
#print axioms LogicUnity.TrackA.DependentOrbitSwap.Family.shift_coords
#print axioms LogicUnity.TrackA.DependentOrbitSwap.projection_transport

#print axioms LogicUnity.TrackA.DependentOrbitSwap.transport_repeated_coords
