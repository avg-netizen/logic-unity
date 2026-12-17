import LogicUnity.CrossRepo.ReflectionPortFusion

/-! Extra universal laws for canonical ternary reflection. -/
namespace LogicUnity.CrossRepo.RoadmapTriples
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {x y a b c : Ω}

/-- For a protected pair the earliest roof suffices.
    To raise a to b, adjoin the pin b. To raise b to c use the image bound. -/
theorem fixedPair (row : T a b c) (p : T x y a) : T x y c := by
  classical
  obtain ⟨ab,bc,r⟩ := (unfold_T ..).mp row
  have left (u v : Ω) (e : T x y u) (uv : u < v)
      (shrink : ∀ F : Finset Ω, (∀ z ∈ F, z < v) →
        ∃ h : Ω → Ω,
          (∀ z ∈ F, ∀ w ∈ F, z < w → h z < h w) ∧
          (∀ z ∈ F, z < a → h z = z) ∧ (∀ z ∈ F, h z < u) ∧
          ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F, T i j k → T (h i) (h j) (h k)) :
      T x y v := by
    obtain ⟨xy,ya,_⟩ := (unfold_T ..).mp p
    obtain ⟨_,yu,inner⟩ := (unfold_T ..).mp e
    refine (unfold_T ..).mpr ⟨xy,yu.trans uv,?_⟩
    intro F lt
    obtain ⟨h,inc,fix,bd,keep⟩ := shrink F lt
    have hi (z) (hz : z ∈ F) := Finset.mem_image_of_mem h hz
    obtain ⟨g,gm,gf,gp,gb,gk⟩ := inner (F.image h) (by
      intro z hz
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
      exact bd w hw)
    refine ⟨g ∘ h,?_,?_,?_,?_,?_⟩
    · exact fun i fi j fj ij => gm _ (hi _ fi) _ (hi _ fj) (inc _ fi _ fj ij)
    · intro z hz zx
      have eq := fix z hz (zx.trans (xy.trans ya))
      simpa only [Function.comp_apply,eq] using gf _ (hi _ hz) (by rwa [eq] : h z < x)
    · intro hy
      have eq := fix y hy ya
      simpa only [Function.comp_apply,eq] using gp (eq ▸ hi y hy)
    · exact fun z hz => gb _ (hi _ hz)
    · intro i fi j fj k fk old
      have out := gk _ (hi _ fi) _ (hi _ fj) _ (hi _ fk) ⟨bd _ fk,keep _ fi _ fj _ fk old.2⟩
      exact ⟨out.1.trans uv,out.2⟩
  have mid : T x y b := by
    apply left a b p ab
    intro F lt
    have inc (z) (hz : z ∈ F) : z ∈ insert b F := Finset.mem_insert_of_mem hz
    obtain ⟨h,m,f,pin,_,k⟩ := r (insert b F) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      exact bc
      exact (lt z hz).trans bc)
    refine ⟨h,fun i u j v => m _ (inc _ u) _ (inc _ v),
      fun z hz => f _ (inc _ hz),?_,?_⟩
    · intro z hz
      rw [← pin (by simp)]
      exact m _ (inc _ hz) _ (by simp) (lt _ hz)
    · exact fun i u j v z w old =>
        (k _ (inc _ u) _ (inc _ v) _ (inc _ w) ⟨(lt z w).trans bc,old⟩).2
  apply left b c mid bc
  intro F lt
  obtain ⟨h,m,f,_,bd,k⟩ := r F lt
  exact ⟨h,m,f,bd,fun i u j v z w old => (k _ u _ v _ w ⟨lt z w,old⟩).2⟩

/-- Even when y is moved, x alone needs protection at the middle roof. -/
theorem incoming (row : T a b c) (xa : x < a) (p : T x y b) : T x y c := by
  classical
  obtain ⟨ab,bc,r⟩ := (unfold_T ..).mp row
  obtain ⟨xy,yb,_⟩ := (unfold_T ..).mp p
  by_cases yl : y < a
  · exact fixedPair row (top_down p yl ab)
  refine (unfold_T ..).mpr ⟨xy,yb.trans bc,?_⟩
  intro F lt
  let G := insert x (insert y (insert b F))
  have ix : x ∈ G := by simp [G]
  have iy : y ∈ G := by simp [G]
  have ib : b ∈ G := by simp [G]
  have sub (z) (hz : z ∈ F) : z ∈ G := by simp [G,hz]
  obtain ⟨h,m,f,pin,bd,k⟩ := r G (by
    intro z hz
    simp only [G,Finset.mem_insert] at hz
    rcases hz with rfl|rfl|rfl|hz
    exacts [xa.trans (ab.trans bc),yb.trans bc,bc,lt z hz])
  have t := (k x ix y iy b ib ⟨bc,p⟩).2
  rw [f x ix xa,pin ib] at t
  have ya := ((unfold_T ..).mp t).2.1
  have inner := top_down (fixedPair row t) (ya.trans ab) bc
  have hi (z) (hz : z ∈ G) := Finset.mem_image_of_mem h hz
  obtain ⟨_,_,s⟩ := (unfold_T ..).mp inner
  obtain ⟨g,gm,gf,gp,gb,gk⟩ := s (G.image h) (by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    exact bd w hw)
  refine ⟨g ∘ h,?_,?_,fun _ => gp (hi y iy),?_,?_⟩
  · exact fun i u j v ij => gm _ (hi _ (sub _ u)) _ (hi _ (sub _ v)) (m _ (sub _ u) _ (sub _ v) ij)
  · intro z hz zx
    have eq := f z (sub _ hz) (zx.trans xa)
    have l : h z < x := by rwa [eq]
    simpa only [Function.comp_apply,eq] using gf _ (hi _ (sub _ hz)) l
  · exact fun z hz => (gb _ (hi _ (sub _ hz))).trans (ya.trans_le (le_of_not_gt yl))
  · intro i u j v z w old
    have out := gk _ (hi _ (sub _ u)) _ (hi _ (sub _ v)) _ (hi _ (sub _ w))
      ⟨bd _ (sub _ w),(k _ (sub _ u) _ (sub _ v) _ (sub _ w) old).2⟩
    exact ⟨out.1.trans bc,out.2⟩

end LogicUnity.CrossRepo.RoadmapTriples
#print axioms LogicUnity.CrossRepo.RoadmapTriples.fixedPair
#print axioms LogicUnity.CrossRepo.RoadmapTriples.incoming

namespace LogicUnity.CrossRepo.RoadmapTriples
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

def threeLaws {α : Type*} [LinearOrder α] (R : α → α → α → Prop) : Prop :=
  (∀ x y z, R x y z → x < y ∧ y < z) ∧
  (∀ x y z w, R x y z → y < w → w < z → R x y w) ∧
  (∀ x y z w, R x y z → R y z w → R x z w)

def example4 (i j k : Fin 4) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 0 ∧ j = 2 ∧ k = 3)

theorem passes : threeLaws example4 := by
  unfold threeLaws example4
  refine ⟨?_,?_,?_⟩ <;> intros <;> omega

theorem impossible {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] (v : Fin 4 → Ω)
    (exactTable : ∀ i j k, example4 i j k ↔ T (v i) (v j) (v k)) : False := by
  have l := (exactTable 0 1 2).mp (.inl ⟨rfl,rfl,rfl⟩)
  have r := (exactTable 1 2 3).mp (.inr (.inl ⟨rfl,rfl,rfl⟩))
  exact (by unfold example4; omega : ¬ example4 0 1 3)
    ((exactTable 0 1 3).mpr (incoming r ((unfold_T ..).mp l).1 l))

/-- An increasing list with only consecutive windows marked is a clique. -/
theorem windows {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
    (X : ℕ → Ω) (inc : StrictMono X)
    (h : ∀ i, T (X i) (X (i+1)) (X (i+2))) :
    ∀ i j k : ℕ, i < j → j < k → T (X i) (X j) (X k) := by
  have step (k : ℕ) : ∀ i, i+1 < k → T (X i) (X (i+1)) (X k) := by
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro i l
      by_cases e : i+1 = k
      · subst k; exact h i
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact incoming (h u) (inc (by omega : i < u)) (ih i (by omega))
  intro i j k ij jk
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp ij with lt|rfl
    · exact fuse_at_roof (ih (j+1) lt (by omega)) (step k j jk)
    · exact step k i jk
end LogicUnity.CrossRepo.RoadmapTriples

#print axioms LogicUnity.CrossRepo.RoadmapTriples.passes
#print axioms LogicUnity.CrossRepo.RoadmapTriples.impossible
#print axioms LogicUnity.CrossRepo.RoadmapTriples.windows
