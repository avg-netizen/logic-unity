import LogicUnity.CrossRepo.DotRankNCTSound

namespace LogicUnity.CrossRepo.DotRankNCTSix

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover.Stack
open Alexander313.Carlson (coreBound)
open BOPath.Projection (stableSup)
open LogicUnity.CrossRepo.RoadRankA LogicUnity.CrossRepo.RoadRankB LogicUnity.CrossRepo.RoadRankC
open LogicUnity.CrossRepo.DotRankNCTIterate DotRankNCTCofinal DotRankNCTSound
open LogicUnity.CrossRepo.DotRankTransientMoveSound
open U3
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {G : O → O}

theorem thin_enc3 (x : U3) (a u v i : ℕ) : ∀ r ∈ enc3 x a u v i, r.1.length ≤ 6 := by
  induction x generalizing a u v i with
  | nil => simp [enc3]
  | child p k IH1 IH2 =>
    intro r R
    simp only [enc3,List.mem_append,List.mem_cons] at R
    rcases R with R | rfl | R
    · exact IH1 _ _ _ _ _ R
    · exact node_len _ _
    · exact IH2 _ _ _ _ _ R
  | unit p k IH1 IH2 =>
    intro r R
    simp only [enc3,List.mem_append,List.mem_cons] at R
    rcases R with R | rfl | R
    · exact IH1 _ _ _ _ _ R
    · change 4 ≤ 6
      decide
    · exact IH2 _ _ _ _ _ R
  | tr p IH =>
    intro r R
    simp only [enc3,List.mem_append,List.mem_singleton] at R
    rcases R with R | rfl
    · exact IH _ _ _ _ _ R
    · change 5 ≤ 6
      decide

theorem thin_nct (x : U3) : ThinOp (nctOp x (iter (t3 x))) := by
  intro j q r m
  rcases List.mem_append.mp m with m | m
  · exact thin_large j q r m
  · exact thin_enc3 x _ _ _ _ _ m

theorem nct_thin_tape {x : U3} (H : Top x) (J : Jumps T G) (K : Thin T) :
    nextOf (iter (t3 x) G) coreBound ∈ narrowRanks 6 := by
  have B := ((nct_sound H).jumps J).step factor_block core_power (by decide)
  refine ⟨_, B.root.valid, B.root.stable, ?_, B.rank⟩
  intro r m
  rcases List.mem_append.mp m with m | m
  · exact stem_len r m
  rcases List.mem_append.mp m with m | m
  · exact factor_len r m
  · exact (thin_nct x).op K _ r m

theorem nct_index_realised (J : Jumps T G) (K : Thin T) {α : O} (A : α < veblen ω 0) :
    nextOf (iter α G) coreBound ∈ narrowRanks 6 := by
  obtain ⟨x,H,h⟩ := top_surjective α A
  rw [←h]
  exact nct_thin_tape H J K

theorem next_iter_strict (J : Jumps T G) {α β z : O} (A : α < β) :
    nextOf (iter α G) z < nextOf (iter β G) z := by
  refine next_lt (iter_normal_any _ _) ?_ (iter_normal_any _ _) (iter_fixed_of_lt J.normal A) z
  intro y
  rw [←iter_keeps_base J α y]
  exact J.eps _

theorem phiOmega_le_narrow (J : Jumps T G) (K : Thin T) :
    nextOf (iter (veblen ω 0) G) coreBound ≤ narrowSup 6 := by
  let b := fun n : ℕ => t3 (theta n)
  have L (n : ℕ) : b n < veblen ω 0 := t3_lt_phiOmega (top_theta n).ok
  have S : (⨆ n, b n) = veblen ω 0 := by
    change (⨆ n : ℕ, t3 (theta n)) = _
    simp_rw [t3_theta]
    exact iSup_veblen_succ
  have C (a : O) (A : a < veblen ω 0) : ∃ n, a < b n := by
    rw [←S] at A
    exact Ordinal.lt_iSup_iff.mp A
  rw [next_iter_lim_general J.normal L C]
  exact Ordinal.iSup_le fun n => le_csSup ⟨_,narrow_upper 6⟩ (nct_thin_tape (top_theta n) J K)

/-- At row length six the lower bound reaches the first value above C
of the phi(omega,0)-th diagonal iterate. All earlier indices are
attained by valid, stable, six-wide tapes, in strict order. -/
theorem lower_phiOmega :
    (∀ α < veblen ω 0, nextOf (iter α fun a : O => ε_ a) coreBound ∈ narrowRanks 6) ∧
    (∀ α β : O, α < β → nextOf (iter α fun a : O => ε_ a) coreBound <
      nextOf (iter β fun a : O => ε_ a) coreBound) ∧
    nextOf (iter (veblen ω 0) fun a : O => ε_ a) coreBound ≤ narrowSup 6 ∧
    narrowSup 6 ≤ stableSup := by
  exact ⟨fun _ L => nct_index_realised epsilon_jump thin_eps L,
    fun _ _ L => next_iter_strict epsilon_jump L,
    phiOmega_le_narrow epsilon_jump thin_eps,narrow_le 6⟩

#print axioms thin_enc3
#print axioms nct_thin_tape
#print axioms phiOmega_le_narrow
#print axioms lower_phiOmega
end LogicUnity.CrossRepo.DotRankNCTSix
