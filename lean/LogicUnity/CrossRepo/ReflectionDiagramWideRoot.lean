import LogicUnity.CrossRepo.ReflectionDiagramOrbit

/-! The width of a starter window is not a bound on the rows of the
system it generates. Already one certified suitable root produces
arbitrarily wide actual facts if its left gap has room. This does
not assert that a prescribed wide row occurs or is a raw descendant. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open ReflectionCompletion

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

theorem root_wide_images {a b c d e : Ω} (root : Fact [a,b,c,d,e] 2)
    {us : List Ω} (nonempty : us ≠ []) (ordered : us.Pairwise (· < ·))
    (gap : ∀ u ∈ us, b < u ∧ u < c) :
    ∃ ys, ys.length = us.length ∧
      (∀ k < us.length, Fact ([a,b] ++ us.take (k+1) ++ [c,d] ++ ys.take (k+1))
        (2+k+1)) ∧
      Fact ([a,b] ++ us ++ [c,d] ++ ys ++ [e]) (2+us.length) := by
  have inc := (fact_shape root).1.1
  have ab : a < b := List.pairwise_iff_getElem.mp inc 0 1 (by simp) (by simp) (by decide)
  have cd : c < d := List.pairwise_iff_getElem.mp inc 2 3 (by simp) (by simp) (by decide)
  have de : d < e := List.pairwise_iff_getElem.mp inc 3 4 (by simp) (by simp) (by decide)
  have space : ∀ u ∈ us,
      (∀ x ∈ ([a,b,c,d,e] : List Ω).take 2, x < u) ∧
      (∀ x ∈ ([a,b,c,d,e] : List Ω).drop 2, u < x) := by
    intro u hu
    obtain ⟨bu,uc⟩ := gap u hu
    constructor
    · intro x hx
      change x ∈ [a,b] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact ab.trans bu
      · exact bu
    · intro x hx
      change x ∈ [c,d,e] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact uc
      · exact uc.trans cd
      · exact uc.trans (cd.trans de)
  obtain ⟨ys,len,_,_,even,odd⟩ := (imageSystem (Ω := Ω)).image
    [a,b,c,d,e] 2 us root (by simp) le_rfl nonempty ordered space
  exact ⟨ys,len,even,odd⟩

theorem root_unbounded_width {a b c d e : Ω} (root : Fact [a,b,c,d,e] 2)
    (many : ∀ n : ℕ, ∃ us : List Ω, us.length = n+1 ∧
      us.Pairwise (· < ·) ∧ ∀ u ∈ us, b < u ∧ u < c) :
    ∀ n : ℕ, ∃ row : List Ω, row.length = 2*(n+3)+1 ∧ Fact row (n+3) := by
  intro n
  obtain ⟨us,nus,order,gap⟩ := many n
  have ne : us ≠ [] := by
    intro eq
    rw [eq,List.length_nil] at nus
    omega
  obtain ⟨ys,len,_,odd⟩ := root_wide_images root ne order gap
  refine ⟨[a,b] ++ us ++ [c,d] ++ ys ++ [e],?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_nil,len,nus]
    omega
  · rw [← show 2+us.length = n+3 by omega]
    exact odd

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.root_unbounded_width
