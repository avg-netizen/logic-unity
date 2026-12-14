import LogicUnity.CrossRepo.ReflectionPortFusion

/-! At the least infinite canonical clique roof, each gap between
two points of the witnessing clique already contains arbitrarily
large *finite* cliques but no infinite one below its right endpoint. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

def InfiniteBelow (d : Ω) : Prop :=
  ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i, X i < d) ∧
    ∀ i j k, i < j → j < k → T (X i) (X j) (X k)

def FiniteBetween (n : ℕ) (a b : Ω) : Prop :=
  ∃ X : Fin n → Ω, StrictMono X ∧ (∀ i, a < X i ∧ X i < b) ∧
    ∀ i j k, i < j → j < k → T (X i) (X j) (X k)

/-- Pull any prescribed finite clique strictly above b into (a,b)
by one actual canonical reflection. No countable map is claimed. -/
theorem reflect_finite_between {n : ℕ} {a b c : Ω} (row : T a b c)
    {Y : Fin n → Ω} (inc : StrictMono Y) (range : ∀ i, b < Y i ∧ Y i < c)
    (clique : ∀ i j k, i < j → j < k → T (Y i) (Y j) (Y k)) :
    FiniteBetween n a b := by
  classical
  let F := insert b (Finset.univ.image Y)
  have bF : b ∈ F := Finset.mem_insert_self _ _
  have yF (i : Fin n) : Y i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨_,bc,reflect⟩ := (unfold_T ..).mp row
  have cut : ∀ x ∈ F, x < c := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | inImage
    · exact bc
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inImage
      exact (range i).2
  obtain ⟨h,mono,_,pin,bnd,keep⟩ := reflect F cut
  refine ⟨fun i => h (Y i),fun i j ij => mono _ (yF i) _ (yF j) (inc ij),?_,?_⟩
  · intro i
    exact ⟨(pin bF) ▸ mono _ bF _ (yF i) (range i).1, bnd _ (yF i)⟩
  · intro i j k ij jk
    exact (keep _ (yF i) _ (yF j) _ (yF k) ⟨(range k).2,clique i j k ij jk⟩).2

theorem cofinal_at_least_roof {d : Ω} {X : ℕ → Ω} (inc : StrictMono X)
    (clique : ∀ i j k, i < j → j < k → T (X i) (X j) (X k))
    (least : ∀ e < d, ¬ InfiniteBelow e) :
    ∀ q < d, ∃ n, q < X n := by
  intro q qd
  by_contra! none
  exact least q qd ⟨X,inc,fun i => (inc (Nat.lt_succ_self i)).trans_le (none (i+1)),clique⟩

theorem first_infinite_roof_finite_intervals (witness : ∃ d : Ω, InfiniteBelow d) :
    ∃ (d : Ω) (X : ℕ → Ω), StrictMono X ∧ (∀ i, X i < d) ∧
      (∀ i j k, i < j → j < k → T (X i) (X j) (X k)) ∧
      ∀ i j, i < j →
        (∀ n, FiniteBetween n (X i) (X j)) ∧ ¬ InfiniteBelow (X j) := by
  let S : Set Ω := {d | InfiniteBelow d}
  have nonempty : S.Nonempty := witness
  let d := wellFounded_lt.min S nonempty
  have atD : InfiniteBelow d :=
    (wellFounded_lt : WellFounded ((· < ·) : Ω → _ → Prop)).prop_min nonempty
  have least : ∀ e < d, ¬ InfiniteBelow e := by
    intro e ed h
    exact (wellFounded_lt : WellFounded ((· < ·) : Ω → _ → Prop)).not_lt_min S h ed
  obtain ⟨X,inc,under,clique⟩ := atD
  refine ⟨d,X,inc,under,clique,?_⟩
  intro i j ij
  have cofinal := cofinal_at_least_roof inc clique least
  have row : T (X i) (X j) d := by
    apply top_cofinal (inc ij) (under j)
    intro q qd
    obtain ⟨m,qm⟩ := cofinal q qd
    let k := max m (j+1)
    have jk : j < k := (Nat.lt_succ_self j).trans_le (le_max_right _ _)
    exact ⟨X k,qm.trans_le (inc.monotone (le_max_left _ _)),under k,clique _ _ _ ij jk⟩
  refine ⟨fun n => ?_,least _ (under j)⟩
  apply reflect_finite_between row (Y := fun k : Fin n => X (j+1+k.val))
  · intro u v uv
    exact inc (by have h : u.val < v.val := uv; omega)
  · intro u
    exact ⟨inc (by omega),under _⟩
  · intro u v t uv vt
    apply clique
    · have h : u.val < v.val := uv; omega
    · have h : v.val < t.val := vt; omega

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.reflect_finite_between
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.first_infinite_roof_finite_intervals
