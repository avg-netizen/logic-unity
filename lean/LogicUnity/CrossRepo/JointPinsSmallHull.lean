import LogicUnity.CrossRepo.ImageInvarianceHull
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Small hulls for a family of finitary operations

We use the same three-list representation of operations as the image
invariance proof. The bound is any infinite cardinal and can cover the
set of operation symbols as well as the parameters.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom

open Cardinal ImageInvariance
universe u

variable {X ι : Type u} {κ : Cardinal.{u}} {A : Set X}

def Stable (op : ι → List X → List X → List X → List X) (A : Set X) :=
  ∀ i L K N, (∀ x ∈ L, x ∈ A) → (∀ x ∈ K, x ∈ A) → (∀ x ∈ N, x ∈ A) →
    ∀ y ∈ op i L K N, y ∈ A

theorem small_step (inf : ℵ₀ ≤ κ) (tag : #ι ≤ κ)
    (op : ι → List X → List X → List X → List X) (a : #A ≤ κ) :
    #(ImageInvariance.next op A) ≤ κ := by
  let Y (q : ι × List A × List A × List A) := {y | y ∈ op q.1
    (q.2.1.map Subtype.val) (q.2.2.1.map Subtype.val) (q.2.2.2.map Subtype.val)}
  have sub : ImageInvariance.next op A ⊆ A ∪ ⋃ q, Y q := by
    rintro y (h|⟨i,L,K,N,l,k,n,m⟩)
    · exact .inl h
    obtain ⟨x,rfl⟩ := lift_list L l
    obtain ⟨z,rfl⟩ := lift_list K k
    obtain ⟨w,rfl⟩ := lift_list N n
    exact .inr (Set.mem_iUnion.mpr ⟨(i,x,z,w),m⟩)
  refine (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans (add_le_of_le inf a
    ((mk_iUnion_le Y).trans (mul_le_of_le inf ?_ (ciSup_le' fun q => ?_)))))
  · have u := (mk_list_le_max A).trans (max_le inf a)
    simp only [mk_prod,lift_id]
    exact mul_le_of_le inf tag (mul_le_of_le inf u (mul_le_of_le inf u u))
  · haveI : Finite (Y q) := (List.finite_toSet _).to_subtype
    exact (lt_aleph0_of_finite _).le.trans inf

theorem small_omega (inf : ℵ₀ ≤ κ) (A : ℕ → Set X) (w : ∀ n, #(A n) ≤ κ) :
    #(⋃ n, A n) ≤ κ := by
  have u := mk_iUnion_le_lift A
  simp only [lift_uzero,mk_nat,lift_aleph0] at u
  exact u.trans (mul_le_of_le inf inf (ciSup_le' w))

theorem small_hull (inf : ℵ₀ ≤ κ) (tag : #ι ≤ κ)
    (op : ι → List X → List X → List X → List X) (a : #A ≤ κ) :
    ∃ B : Set X, A ⊆ B ∧ #B ≤ κ ∧ Stable op B := by
  let stage (n : ℕ) := (ImageInvariance.next op)^[n] A
  have m : Monotone stage := monotone_nat_of_le_succ (by
    intro n x hx
    change x ∈ (ImageInvariance.next op)^[n+1] A
    rw [Function.iterate_succ_apply']
    exact .inl hx)
  have b (n : ℕ) : #(stage n) ≤ κ := by
    induction n with
    | zero => exact a
    | succ n ih =>
      dsimp only [stage]
      rw [Function.iterate_succ_apply']
      exact small_step inf tag op ih
  have common (L : List X) (v : ∀ x ∈ L, x ∈ ⋃ n, stage n) :
      ∃ n, ∀ x ∈ L, x ∈ stage n := by
    induction L with
    | nil => exact ⟨0,by simp⟩
    | cons y l ih =>
      obtain ⟨n,u⟩ := ih (fun _ j => v _ (List.mem_cons_of_mem _ j))
      obtain ⟨r,t⟩ := Set.mem_iUnion.mp (v y List.mem_cons_self)
      refine ⟨max n r,fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|e
      · exact m (le_max_right _ _) t
      exact m (le_max_left _ _) (u _ e)
  refine ⟨⋃ n, stage n,fun x hx => Set.mem_iUnion.mpr ⟨0,hx⟩,small_omega inf _ b,?_⟩
  intro i L K N l k n y t
  obtain ⟨r,u⟩ := common (L ++ K ++ N) (by
    intro x hx
    exact (List.mem_append.mp hx).elim
      (fun v => (List.mem_append.mp v).elim (l x) (k x)) (n x))
  refine Set.mem_iUnion.mpr ⟨r+1,?_⟩
  change y ∈ (ImageInvariance.next op)^[r+1] A
  rw [Function.iterate_succ_apply']
  exact .inr ⟨i,L,K,N,fun _ e => u _ (by simp [e]),fun _ e => u _ (by simp [e]),
    fun _ e => u _ (by simp [e]),t⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.small_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.small_omega
#print axioms LogicUnity.CrossRepo.JointPinsRoom.small_hull
