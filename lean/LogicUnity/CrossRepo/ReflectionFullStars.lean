import LogicUnity.CrossRepo.ReflectionInterpolation
import LogicUnity.CrossRepo.ReflectionForestOrbit
import LogicUnity.CrossRepo.ReflectionConverse
import LogicUnity.CrossRepo.RawValidCallOrder

/-! Full certificates below small affine seeds. In particular ordinary
compositions can seed a full certificate for twoLeaf: after actual
reflection the chart no longer lies on a single affine orbit. -/

namespace LogicUnity.CrossRepo.ReflectionCertificates.FullStars

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawTransientClosure ReflectionOrbitIndex
open ReflectionCertificates.Converse

variable {Ω : Type*} [LinearOrder Ω]

/-- The ordinary iterate orbit supplies rows with one positive displacement
on all overlapping pairs. The two halves need not be consecutive. -/
def Orbit (S : Sys Ω) (X : ℕ → Ω) : Prop :=
  ∀ (xs : Row) (l d : ℕ), xs.Pairwise (· < ·) → 0 < l → l < xs.length → 0 < d →
    (xs.take (xs.length-l)).map (· + d) = xs.drop l → S.Fact (xs.map X) l

/-- Affine index data are sufficient to seed the *full* certificate interface.
A subsequent call need not have an affine index assignment. -/
theorem cert_of_affine (S : Sys Ω) {X : ℕ → Ω} (ord : StrictMono X) (facts : Orbit S X)
    {P : Pat} (v : Valid P) {n : ℕ → ℕ} (mono : StrictMono n)
    (rowAffine : ∀ r ∈ P, Affine n r) : Cert S P (X ∘ n) := by
  refine ⟨fun _ _ h _ => ord (mono h), ?_⟩
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  let r := P[j]
  have tag : RowAt (j + 1) r := v.rows j hj
  obtain ⟨d, delta⟩ := rowAffine r (List.getElem_mem hj)
  have fit := tag.step_fits
  have pos := tag.step_pos
  have dpos : 0 < d := by
    have h0 : 0 < r.1.length := by omega
    have h1 : r.2 < r.1.length := by omega
    have lt := List.pairwise_iff_getElem.mp tag.increasing 0 r.2 h0 h1 pos
    have ne := mono lt
    have eq := delta 0 r.1[0] r.1[r.2]
      (List.getElem?_eq_getElem h0) (by simp [List.getElem?_eq_getElem, h1])
    omega
  have sorted : (r.1.map n).Pairwise (· < ·) := List.pairwise_map.mpr (tag.increasing.imp (fun h => mono h))
  have lens : ((r.1.map n).take ((r.1.map n).length-r.2)).length =
      ((r.1.map n).drop r.2).length := by simp
  have shifts : ((r.1.map n).take ((r.1.map n).length-r.2)).map (· + d) =
      (r.1.map n).drop r.2 := by
    apply List.ext_getElem
    · simpa only [List.length_map] using lens
    · intro i hl hr
      simp only [List.length_map, List.length_take, List.length_drop] at hl hr
      have h0 : i < r.1.length := by omega
      have h1 : r.2 + i < r.1.length := by omega
      simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
      have right : r.1[i+r.2]? = some r.1[r.2+i] := by
        rw [Nat.add_comm i r.2]
        exact List.getElem?_eq_getElem h1
      exact (delta i r.1[i] r.1[r.2+i] (List.getElem?_eq_getElem h0) right).symm
  simpa only [List.map_map] using facts (r.1.map n) r.2 d sorted pos
    (by simpa [List.length_map] using show r.2 < r.1.length by omega) dpos shifts

def oneEdge : Pat := base ++ [nodeRow 0 3, nodeRow 3 4]
def twoEdges : Pat := oneEdge ++ [nodeRow 4 5]

theorem twoEdges_valid : Valid twoEdges := valid_iff_syntax.mpr (by decide)

theorem twoEdges_cert (S : Sys Ω) {X : ℕ → Ω} (ord : StrictMono X) (facts : Orbit S X) :
    Cert S twoEdges X := by
  refine ⟨fun _ _ ij _ => ord ij, ?_⟩
  intro r hr
  simp only [twoEdges, oneEdge, base, nodeRow, if_pos, if_false, Nat.reduceEqDiff, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact facts _ _ 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact facts _ _ 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact facts _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact facts _ _ 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact facts _ _ 4 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- One root and k leaf children. -/
def star (k : ℕ) : Pat := base ++ [nodeRow 0 3] ++ (List.range' 4 k).map (nodeRow 3)

private theorem star_copies (k : ℕ) :
    copies 4 [nodeRow 3 4] k = (List.range' 4 k).map (nodeRow 3) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies, ih, List.range'_concat, List.map_append]
    simp [nodeRow, mapRow, sh]; omega

/-- Literal repeated reflection converts the affine chain with two edges to
every full star certificate, including non-affine ones. -/
theorem star_cert (S : Sys Ω) {X : ℕ → Ω} (ord : StrictMono X) (facts : Orbit S X) (k : ℕ) :
    ∃ θ, Cert S (star k) θ := by
  have source := twoEdges_cert S ord facts
  cases k with
  | zero =>
    have c := (cert_dropLast source (by decide)).1
    exact ⟨X, (cert_dropLast c (by decide)).1⟩
  | succ k =>
    obtain ⟨θ, c, _⟩ := cert_copies S (Y := oneEdge) (a := 4) twoEdges_valid
      (by decide) (by decide) source k
    have eq : oneEdge.take (4-1) ++ copies 4 (oneEdge.drop (4-1)) (k+1) = star (k+1) := by
      change (base ++ [nodeRow 0 3]) ++ copies 4 [nodeRow 3 4] (k+1) = star (k+1)
      rw [star_copies]; rfl
    exact ⟨θ, eq ▸ c⟩

theorem twoLeaf_full_cert (S : Sys Ω) {X : ℕ → Ω} (ord : StrictMono X) (facts : Orbit S X) :
    ∃ θ, Cert S twoLeaf θ := star_cert S ord facts 2

/-- The full twoLeaf pattern genuinely exceeds one common affine index chart. -/
theorem not_twoLeaf_affine {n : ℕ → ℕ} (mono : StrictMono n) :
    ¬ ∀ r ∈ twoLeaf, Affine n r := by
  intro a
  obtain ⟨d,h₁⟩ := a _ (by decide : ([0,1,2,3],1) ∈ twoLeaf)
  obtain ⟨e,h₂⟩ := a _ (by decide : ([0,1,2,3,4,5],3) ∈ twoLeaf)
  obtain ⟨f,h₃⟩ := a _ (by decide : ([0,1,2,3,5,6],3) ∈ twoLeaf)
  have hd := h₁ 0 0 1 rfl rfl
  have h20 := h₂ 0 0 3 rfl rfl
  have h21 := h₂ 1 1 4 rfl rfl
  have h30 := h₃ 0 0 3 rfl rfl
  have h31 := h₃ 1 1 5 rfl rfl
  have lt : n 4 < n 5 := mono (by decide)
  omega

/-! ### A literal transient leaves the common affine orbit -/

def transientPrefix : Pat := base ++ [nodeRow 0 3, ([0,1,2,3,4,5],2)]
def copySeed : Pat := transientPrefix ++ [([3,4,5,6],1)]
def copyChild : Pat := transientPrefix ++ [([0,1,2,4,5,6],2)]

theorem copySeed_valid : Valid copySeed := valid_iff_syntax.mpr (by decide)
theorem copySeed_moves : M copySeed = some copyChild := by decide

theorem copyChild_not_affine {n : ℕ → ℕ} (mono : StrictMono n) :
    ¬ ∀ r ∈ copyChild, Affine n r := by
  intro a
  obtain ⟨d, hd, p2, _, p4, _⟩ := common_prefix_progression
    (a _ (by decide : ([0,1,2,3],1) ∈ copyChild))
    (a _ (by decide : ([0,1,2,3,4,5],2) ∈ copyChild))
  obtain ⟨e, g⟩ := a _ (by decide : ([0,1,2,4,5,6],2) ∈ copyChild)
  have g0 := g 0 0 2 rfl rfl
  have g1 := g 1 1 4 rfl rfl
  have pos : n 0 < n 1 := mono (by decide)
  omega

theorem transientPrefix_fact (S : Sys Ω) {X : ℕ → Ω} (facts : Orbit S X) :
    ∀ r ∈ transientPrefix, S.Fact (r.1.map X) r.2 := by
  intro r hr
  simp only [transientPrefix, base, nodeRow, if_pos, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact facts _ _ 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact facts _ _ 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact facts _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact facts _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem copyChild_cert (S : Sys Ω) {X : ℕ → Ω} (ord : StrictMono X) (facts : Orbit S X) :
    ∃ θ, Cert S copyChild θ ∧ θ (copyChild.length+1) < X (copySeed.length+1) := by
  apply cert_copied S copySeed_valid (show copied copySeed = some copyChild by decide)
  refine ⟨fun _ _ ij _ => ord ij, ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact transientPrefix_fact S facts _ h
  · obtain rfl := List.mem_singleton.mp h
    exact facts _ _ 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### A real closing chain with two ordered interpolants -/

open ReflectionCompletion

def completeSeed : Pat := transientPrefix ++ [([2,3,4,5,6],2)]
def completeRaw : Pat := transientPrefix ++ [([0,1,4,5,6],2)]
def completeChild : Pat := transientPrefix ++
  [([0,1,2,4,5,6],3), ([0,1,2,3,4,5,6,7],4), ([0,1,2,3,4,5,6,7,8],4)]

theorem completeSeed_valid : Valid completeSeed := valid_iff_syntax.mpr (by decide)
theorem completeSeed_copied : copied completeSeed = some completeRaw := by decide
theorem completeSeed_moves : M completeSeed = some completeChild := by decide
theorem complete_chain : fullcomp completeRaw 5 = comp completeRaw 5 [2,3] := by decide

theorem completeChild_cert (S : Sys Ω) (J : ChainSingleInterp S)
    {X : ℕ → Ω} (ord : StrictMono X) (facts : Orbit S X) :
    ∃ θ, Cert S completeChild θ ∧ θ (completeChild.length+1) < X (completeSeed.length+1) := by
  apply cert_M_chain S J.chainImage completeSeed_valid completeSeed_moves
  refine ⟨fun _ _ ij _ => ord ij, ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact transientPrefix_fact S facts _ h
  · obtain rfl := List.mem_singleton.mp h
    exact facts _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)

end LogicUnity.CrossRepo.ReflectionCertificates.FullStars

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FullStars.star_cert
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FullStars.twoLeaf_full_cert
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FullStars.not_twoLeaf_affine

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FullStars.copyChild_cert
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FullStars.copyChild_not_affine
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FullStars.completeChild_cert

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.FullStars.cert_of_affine
