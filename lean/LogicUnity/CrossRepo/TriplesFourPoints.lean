import LogicUnity.CrossRepo.TriplesLimitRoof
import LogicUnity.CrossRepo.TriplesGlobalBarriers
import LogicUnity.CrossRepo.TriplesTwoRoofsZfc
import LogicUnity.CrossRepo.TriplesSharedTopExact
import LogicUnity.CrossRepo.TriplesTttfAndOmission

/-! Recognition of the canonical triple tables on four points.

The four laws (with strict order) are necessary at every size.  On four points they are also
sufficient in the ordinals as soon as two consecutive triples `T a b c`, `T b c d` exist.  Without
that hypothesis, seven of the nine closed tables occur in ZFC; the other two are the clique and
the clique without its last triple. -/
namespace LogicUnity.CrossRepo.TriplesFourPoints
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples
open LogicUnity.CrossRepo.TriplesGlobalBarriers (FourLawsClosed Occurs fourLawsClosed_of_occurs)
open Ordinal

private abbrev O := Ordinal.{0}
private abbrev Table := Fin 4 → Fin 4 → Fin 4 → Prop

private theorem ext4 {R S : Table} (h1 : ∀ i j k, R i j k → i < j ∧ j < k)
    (h2 : ∀ i j k, S i j k → i < j ∧ j < k)
    (e0 : R 0 1 2 ↔ S 0 1 2) (e1 : R 0 1 3 ↔ S 0 1 3)
    (e2 : R 0 2 3 ↔ S 0 2 3) (e3 : R 1 2 3 ↔ S 1 2 3) : ∀ i j k, R i j k ↔ S i j k := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals
    first
    | exact e0
    | exact e1
    | exact e2
    | exact e3
    | (constructor <;> intro h <;> [have := h1 _ _ _ h; have := h2 _ _ _ h] <;>
        (simp only [Fin.mk_lt_mk] at this; omega))

/-- Four bits decide whether an ordered table occurs along a given tuple. -/
theorem occurs_of_bits {R : Table} (hR : ∀ i j k, R i j k → i < j ∧ j < k)
    {a b c d : O} (ab : a < b) (bc : b < c) (cd : c < d)
    (e0 : R 0 1 2 ↔ T a b c) (e1 : R 0 1 3 ↔ T a b d)
    (e2 : R 0 2 3 ↔ T a c d) (e3 : R 1 2 3 ↔ T b c d) : Occurs O 4 R := by
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [ab.trans bc, (ab.trans bc).trans cd, bc.trans cd]
  · have inc : StrictMono ![a, b, c, d] := by
      intro i j h
      fin_cases i <;> fin_cases j <;>
        simp_all [ab.trans bc, (ab.trans bc).trans cd, bc.trans cd]
    refine ext4 hR (fun i j k h => ?_) e0 e1 e2 e3
    obtain ⟨l, r, -⟩ := (unfold_T ..).mp h
    exact ⟨inc.lt_iff_lt.mp l, inc.lt_iff_lt.mp r⟩

/-- Read the bits of a table that is already known to occur. -/
theorem bits {S : Table} (h : ∃ v : Fin 4 → O, StrictMono v ∧
    ∀ i j k, S i j k ↔ T (v i) (v j) (v k)) :
    ∃ a b c d : O, a < b ∧ b < c ∧ c < d ∧ (S 0 1 2 ↔ T a b c) ∧ (S 0 1 3 ↔ T a b d) ∧
      (S 0 2 3 ↔ T a c d) ∧ (S 1 2 3 ↔ T b c d) := by
  obtain ⟨v, inc, h⟩ := h
  exact ⟨v 0, v 1, v 2, v 3, inc (by decide), inc (by decide), inc (by decide),
    h .., h .., h .., h ..⟩

/-- The closed tables other than the clique and `(T,T,T,F)` occur in ZFC. -/
theorem occurs_zfc {R : Table} (h : FourLawsClosed R) (small : ¬ (R 0 1 3 ∧ R 0 2 3)) :
    Occurs O 4 R := by
  obtain ⟨ord, down, fuse, -, inco⟩ := h
  have l1 : R 0 1 3 → R 0 1 2 := fun h => down 0 1 3 2 h (by decide) (by decide)
  have l2 : R 0 1 2 → R 1 2 3 → R 0 2 3 := fuse 0 1 2 3
  have l3 : R 0 1 2 → R 1 2 3 → R 0 1 3 := fun h k => inco 0 1 1 2 3 k (by decide) h
  by_cases t0 : R 0 1 2 <;> by_cases t1 : R 0 1 3 <;> by_cases t2 : R 0 2 3 <;>
    by_cases t3 : R 1 2 3
  all_goals try (exfalso; clear ord down fuse inco; tauto)
  · obtain ⟨a, b, c, d, ab, bc, cd, e0, e1, e2, e3⟩ := bits TriplesTwoRoofsZfc.realizes_TTFF_exists
    exact occurs_of_bits ord ab bc cd (by rw [← e0]; simp [t0, TriplesTwoRoofsZfc.tableTTFF])
      (by rw [← e1]; simp [t1, TriplesTwoRoofsZfc.tableTTFF])
      (by rw [← e2]; simp [t2, TriplesTwoRoofsZfc.tableTTFF])
      (by rw [← e3]; simp [t3, TriplesTwoRoofsZfc.tableTTFF])
  · obtain ⟨a, b, c, d, ab, bc, cd, e0, e1, e2, e3⟩ := TriplesLimitRoof.exists_exact_ordinal
    exact occurs_of_bits ord ab bc cd (by simp [t0, e0]) (by simp [t1, e1]) (by simp [t2, e2])
      (by simp [t3, e3])
  · obtain ⟨a, b, c, d, ab, bc, cd, e0, e1, e2, e3⟩ := bits TriplesGlobalBarriers.occurs_table012
    exact occurs_of_bits ord ab bc cd
      (by rw [← e0]; simp [t0, TriplesGlobalBarriers.table012])
      (by rw [← e1]; simp [t1, TriplesGlobalBarriers.table012])
      (by rw [← e2]; simp [t2, TriplesGlobalBarriers.table012])
      (by rw [← e3]; simp [t3, TriplesGlobalBarriers.table012])
  · obtain ⟨a, b, c, d, ab, bc, cd, e0, e1, e2, e3⟩ :=
      bits TriplesSharedTopExact.realizes_FFTT_exists
    exact occurs_of_bits ord ab bc cd (by rw [← e0]; simp [t0, TriplesSharedTopExact.tableFFTT])
      (by rw [← e1]; simp [t1, TriplesSharedTopExact.tableFFTT])
      (by rw [← e2]; simp [t2, TriplesSharedTopExact.tableFFTT])
      (by rw [← e3]; simp [t3, TriplesSharedTopExact.tableFFTT])
  · obtain ⟨a, b, c, d, ab, bc, cd, e0, e1, e2, e3⟩ := bits TriplesGlobalBarriers.occurs_table023
    exact occurs_of_bits ord ab bc cd
      (by rw [← e0]; simp [t0, TriplesGlobalBarriers.table023])
      (by rw [← e1]; simp [t1, TriplesGlobalBarriers.table023])
      (by rw [← e2]; simp [t2, TriplesGlobalBarriers.table023])
      (by rw [← e3]; simp [t3, TriplesGlobalBarriers.table023])
  · -- put the least point of a three-point window above `0`
    obtain ⟨a, b, c, d, ab, bc, cd, e0, e1, e2, e3⟩ := bits TriplesGlobalBarriers.occurs_table012
    have h : T a b c := e0.mp ⟨rfl, rfl, rfl⟩
    obtain ⟨z, hz⟩ := TriplesLimitRoof.below_start h
    have no (y z : O) : ¬ T 0 y z := fun h => by
      obtain ⟨w, hw⟩ := TriplesLimitRoof.below_start h
      exact absurd hw not_lt_zero
    exact occurs_of_bits ord (bot_le.trans_lt hz : (0 : O) < a) ab bc (by simp [t0, no])
      (by simp [t1, no]) (by simp [t2, no]) (by simp [t3, h])
  · obtain ⟨a, b, c, d, ab, bc, cd, e0, e1, e2, e3⟩ :=
      bits TriplesGlobalBarriers.occurs_tableEmpty
    exact occurs_of_bits ord ab bc cd
      (by rw [← e0]; simp [t0, TriplesGlobalBarriers.tableEmpty])
      (by rw [← e1]; simp [t1, TriplesGlobalBarriers.tableEmpty])
      (by rw [← e2]; simp [t2, TriplesGlobalBarriers.tableEmpty])
      (by rw [← e3]; simp [t3, TriplesGlobalBarriers.tableEmpty])

/-- **Recognition on four points.**  If two consecutive triples exist, a table on four points
occurs in the ordinals exactly when it is closed under the laws. -/
theorem recognition (long : ∃ a b c d : O, T a b c ∧ T b c d) (R : Table) :
    Occurs O 4 R ↔ FourLawsClosed R := by
  refine ⟨fourLawsClosed_of_occurs, fun h => ?_⟩
  by_cases small : R 0 1 3 ∧ R 0 2 3
  · obtain ⟨t1, t2⟩ := small
    have t0 : R 0 1 2 := h.2.1 0 1 3 2 t1 (by decide) (by decide)
    obtain ⟨a, b, c, d, h1, h2⟩ := long
    obtain ⟨ab, bc, -⟩ := (unfold_T ..).mp h1
    by_cases t3 : R 1 2 3
    · exact occurs_of_bits h.1 ab bc ((unfold_T ..).mp h2).2.1 (by simp [t0, h1])
        (by simp [t1, incoming h2 ab h1]) (by simp [t2, fuse_at_roof h1 h2]) (by simp [t3, h2])
    · obtain ⟨v, inc, e0, e1, e2, e3⟩ := TriplesTttfAndOmission.realizes_TTTF_of_consec4 h1 h2
      exact occurs_of_bits h.1 (inc (by decide : (0 : Fin 4) < 1)) (inc (by decide : (1 : Fin 4) < 2))
        (inc (by decide : (2 : Fin 4) < 3)) (by simp [t0, e0, TriplesTttfAndOmission.tableTTTF])
        (by simp [t1, e1, TriplesTttfAndOmission.tableTTTF])
        (by simp [t2, e2, TriplesTttfAndOmission.tableTTTF])
        (by simp [t3, e3, TriplesTttfAndOmission.tableTTTF])
  · exact occurs_zfc h small

end LogicUnity.CrossRepo.TriplesFourPoints

#print axioms LogicUnity.CrossRepo.TriplesFourPoints.occurs_zfc
#print axioms LogicUnity.CrossRepo.TriplesFourPoints.recognition
