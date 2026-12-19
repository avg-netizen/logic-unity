import LogicUnity.CrossRepo.RealizeLimitTopology

/-!
# A one-step extension test for F-total

An obstruction would be one finite row whose period never grows,
even if we are free to choose all higher bits of its address. If one
exists then such rows occur over every finite address.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Proofs.III25 LaverFBridge AppDyadicCritical LaverDoughertyJech Topology

def Frozen (x : Point) (n : ℕ) :=
  ∀ y ∈ cylinder x n, ∀ m, width y m ≤ width x n

def BoundedAt (k : ℕ) := {x : Point | ∀ n, width x n ≤ k}

theorem bounded_closed (k : ℕ) : IsClosed (BoundedAt k) := by
  have e : BoundedAt k = {x : Point | app x (pin k) = top} := by
    ext x
    exact ⟨fun h => ext _ _ (fun n => (image_at x k n).mpr (h n)),
      fun h n => (image_at x k n).mp (congrArg (fun z : Point => z.val n) h)⟩
  rw [e]
  exact isClosed_eq (cont_app.comp (continuous_id.prodMk continuous_const)) continuous_const

theorem regular_gdelta : IsGδ {x | Regular x} := by
  have e : {x | Regular x} = ⋂ k, (BoundedAt k)ᶜ := by
    ext x
    simp [Regular,BoundedAt]
  rw [e]
  exact IsGδ.iInter_of_isOpen fun k => (bounded_closed k).isOpen_compl

theorem regular_dense : FTotal ↔ Dense {x | Regular x} := by
  constructor
  · intro h
    exact density.mpr (fun x n => ⟨_,regular_word (leveled_of_F h) (sample x n),sample_eq _ le_rfl⟩)
  · intro d
    obtain ⟨x,h,e⟩ := density.mp d (pin 0) 1
    refine criterion.mpr ⟨x,?_,h⟩
    rintro rfl
    have l := (pin_at 0 1).mp e.symm
    omega

theorem dense_nonunit : Dense {x : Point | x ≠ top} := by
  apply density.mpr
  intro x n
  refine ⟨word (sample x n),?_,sample_eq x le_rfl⟩
  intro e
  have h : evalL (n+1) (sample x n) = 2^(n+1) :=
    congrArg (fun z : Point => z.val (n+1)) e
  obtain ⟨p,b⟩ := range x n
  have g := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self n)
  rw [sample,shiftWord_eval,Nat.sub_add_cancel p,positiveResidue_identity p
    (b.trans g.le)] at h
  omega

theorem refine_bounded {x : Point} {m k : ℕ} (b : cylinder x m ⊆ BoundedAt k) :
    ∃ y ∈ cylinder x m, ∃ n ≥ m, Frozen y n := by
  classical
  have p : ∃ t, ∃ y ∈ cylinder x m, ∃ n ≥ m, k - width y n = t :=
    ⟨_,x,rfl,m,le_rfl,rfl⟩
  obtain ⟨y,e,n,l,d⟩ := Nat.find_spec p
  refine ⟨y,e,n,l,fun z u i => ?_⟩
  have v : z ∈ cylinder x m := (earlier z y l u).trans e
  have a := Nat.find_min' p (m:=k - width z (max i m))
    ⟨z,v,max i m,le_max_right _ _,rfl⟩
  have r : width z (max i m) ≤ k := b v _
  have := width_mono z (le_max_left i m)
  omega

theorem frozen_dense (f : ¬FTotal) (x : Point) (m : ℕ) :
    ∃ y ∈ cylinder x m, ∃ n ≥ m, Frozen y n := by
  let T (k : ℕ) := BoundedAt k ∪ {top}
  have cl (k) : IsClosed (T k) := (bounded_closed k).union isClosed_singleton
  have cover : (⋃ k, T k) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_cases t : y = top
    · exact Set.mem_iUnion.mpr ⟨0,.inr t⟩
    have h : ¬ Regular y := fun u => f (criterion.mpr ⟨y,t,u⟩)
    unfold Regular at h
    push Not at h
    obtain ⟨k,u⟩ := h
    exact Set.mem_iUnion.mpr ⟨k,.inl u⟩
  have d := dense_iUnion_interior_of_closed cl cover
  obtain ⟨v,ne,e⟩ := density.mp dense_nonunit x m
  have o : IsOpen (cylinder x m ∩ {top}ᶜ) :=
    (clopen_cylinder _ _).isOpen.inter isClosed_singleton.isOpen_compl
  obtain ⟨y,⟨a,i⟩,s⟩ := dense_iff_inter_open.mp d _ o ⟨v,e,ne⟩
  obtain ⟨k,w⟩ := Set.mem_iUnion.mp s
  obtain ⟨n,t⟩ := cylinder_basis (o.inter isOpen_interior) (x:=y)
    (show y ∈ (cylinder x m ∩ {top}ᶜ) ∩ interior (T k) from ⟨⟨a,i⟩,w⟩)
  have b : cylinder y (max n m) ⊆ BoundedAt k := by
    intro z h
    obtain ⟨⟨_,nz⟩,j⟩ := t (show z ∈ cylinder y n from earlier _ _ (le_max_left _ _) h)
    exact (interior_subset j : z ∈ T k).resolve_right nz
  obtain ⟨z,u,l,r,q⟩ := refine_bounded b
  exact ⟨z,(earlier z y (le_max_right _ _) u).trans a,l,(le_max_right _ _).trans r,q⟩

theorem extension : FTotal ↔ ∀ (x : Point) n,
    ∃ y ∈ cylinder x n, ∃ m > n, width x n < width y m := by
  constructor
  · intro h x n
    obtain ⟨y,t,e⟩ := density.mp (regular_dense.mp h) x n
    obtain ⟨m,l⟩ := t (width x n)
    refine ⟨y,e,m,?_,l⟩
    by_contra! b
    exact l.not_ge ((width_mono y b).trans_eq (width_congr y x e))
  · intro h
    by_contra f
    obtain ⟨x,_,n,_,q⟩ := frozen_dense f top 0
    obtain ⟨y,e,m,_,l⟩ := h x n
    exact l.not_ge (q y e m)

theorem finite_extension : FTotal ↔ ∀ (n a p : ℕ), 0 < a → a ≤ 2^n →
    FirstHit (2^n) a p → ∃ m > n, ∃ b, 0 < b ∧ b ≤ 2^m ∧
      PositiveResidue (2^n) b = a ∧ value (2^m) b p ≠ 2^m := by
  rw [extension]
  constructor
  · intro h n a p ap an hit₀
    let x := word (shiftWord (a-1))
    have e : x.val n = a := by
      change evalL n (shiftWord _) = a
      rw [shiftWord_eval,Nat.sub_add_cancel ap,positiveResidue_identity ap an]
    have u := hit x n
    rw [e] at u
    obtain rfl := firstHit_unique hit₀ u
    obtain ⟨y,f,m,l,g⟩ := h x n
    obtain ⟨yp,yb⟩ := range y m
    refine ⟨m,l,y.val m,yp,yb,(project y l.le).trans (Eq.trans f e),?_⟩
    have t := Nat.pow_lt_pow_right (by decide : 1 < 2) g
    exact ((hit y m).2.2.2 _ (Nat.two_pow_pos _) t).ne
  · intro h x n
    obtain ⟨ap,ab⟩ := range x n
    obtain ⟨m,l,b,bp,bm,e,t⟩ := h _ _ _ ap ab (hit x n)
    let y := word (shiftWord (b-1))
    have a : y.val m = b := by
      change evalL m (shiftWord _) = b
      rw [shiftWord_eval,Nat.sub_add_cancel bp,positiveResidue_identity bp bm]
    refine ⟨y,?_,m,l,?_⟩
    · change y.val n = x.val n
      rw [←project y l.le,a,e]
    · by_contra! d
      have z := hit y m
      rw [a] at z
      exact t ((hit_iff_dvd bp bm z (Nat.two_pow_pos _)
        (Nat.pow_le_pow_right (by decide) ((width_le x n).trans l.le))).mpr (pow_dvd_pow 2 d))

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.regular_dense
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.frozen_dense
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.extension
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.finite_extension
