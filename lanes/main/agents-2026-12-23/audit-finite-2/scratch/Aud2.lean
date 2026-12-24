import LogicUnity.CrossRepo.RoadWeakBaseRstCov
open LogicUnity.CrossRepo.WeakBase RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- Second relative bound of the page, in every model: if each sequence of canonical codes has i < j with U_i covered by U_j, there is no descending sequence of them. No KT(Σ). -/
theorem no_descent_of_good (g : GoodPairs {U : 𝔐.N | Cod U} Cov) : NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := by
  rintro ⟨F, f, dom, d⟩
  obtain ⟨i, j, l, h⟩ := g F f dom
  obtain ⟨n, -, -, c⟩ := break_cov f l h
  exact c (less_cod.mp (d n))
#print axioms no_descent_of_good
#print axioms cov_good
