import LogicUnity.CrossRepo.DotRankNCTEndpointChain

namespace LogicUnity.CrossRepo.DotRankNCTEndpointSix

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover.Stack
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RoadRankA LogicUnity.CrossRepo.RoadRankB LogicUnity.CrossRepo.RoadRankC
open LogicUnity.CrossRepo.DotRankNCTIterate DotRankNCTSix DotRankNCTEndpointChain
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {G : O → O}

theorem thin_endpoint : ThinOp endpoint := by
  intro j q r R
  change r ∈ transferHead j q ++ transferUnit j q ++ [nodeRow (q+10) (q+10+1)] at R
  rcases List.mem_append.mp R with R | R
  · rcases List.mem_append.mp R with R | R
    · rcases List.mem_append.mp R with R | R
      · exact thin_large j q r R
      · simp only [List.mem_cons,List.mem_nil_iff,or_false] at R
        rcases R with rfl | rfl | rfl | rfl
        · exact node_len _ _
        · exact node_len _ _
        · change 4 ≤ 6; decide
        · change 5 ≤ 6; decide
    · obtain rfl : r = _ := List.mem_singleton.mp R
      change 5 ≤ 6
      decide
  · obtain rfl : r = _ := List.mem_singleton.mp R
    exact node_len _ _

theorem endpoint_thin_tape_aux (J : Jumps T G) (K : Thin T)
    {Φ : TailOp} (S : Φ.Sound) (W : ThinOp Φ) :
    nextOf (Φ.on G) coreBound ∈ narrowRanks 6 := by
  have B := (S.jumps J).step factor_block core_power (by decide)
  refine ⟨_,B.root.valid,B.root.stable,?_,B.rank⟩
  intro r m
  rcases List.mem_append.mp m with m | m
  · exact stem_len r m
  rcases List.mem_append.mp m with m | m
  · exact factor_len r m
  · exact W.op K _ r m

/-- The cofinal endpoint is itself a rank of one literal width-six tape. -/
theorem endpoint_thin_tape (J : Jumps T G) (K : Thin T) :
    nextOf (iter (veblen ω 0) G) coreBound ∈ narrowRanks 6 := by
  rw [← endpoint_on J]
  exact endpoint_thin_tape_aux J K endpoint_sound thin_endpoint

theorem thin_endpoint_diag : ThinOp endpoint.diag := by
  intro j q r R
  change r ∈ endpoint.rows j q ++ [nodeRow q (q+endpoint.len)] at R
  rcases List.mem_append.mp R with R | R
  · exact thin_endpoint j q r R
  · obtain rfl : r = _ := List.mem_singleton.mp R
    exact node_len _ _

theorem endpoint_iter_on (J : Jumps T G) (m : ℕ) :
    endpoint.on^[m] G = (iter (veblen ω 0))^[m] G := by
  induction m with
  | zero => rfl
  | succ m I =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      endpoint_on (endpoint_sound.support J m),I]

theorem diag_endpoint_on (J : Jumps T G) :
    endpoint.diag.on G = iter (veblen ω 0+1) G := by
  rw [iter_succ_general J.normal]
  change derivFamily (fun n : ℕ => endpoint.on^[n] G) =
    derivFamily (fun n : ℕ => (iter (veblen ω 0))^[n] G)
  simp_rw [endpoint_iter_on J]

theorem diag_endpoint_thin_tape (J : Jumps T G) (K : Thin T) :
    nextOf (iter (veblen ω 0+1) G) coreBound ∈ narrowRanks 6 := by
  rw [←diag_endpoint_on J]
  exact endpoint_thin_tape_aux J K endpoint_sound.diag thin_endpoint_diag

/-- In fact the lower bound from the cofinal N/C/T argument is strictly
below the supremum of six-wide ranks, not only attained. -/
theorem endpoint_lt_narrow (J : Jumps T G) (K : Thin T) :
    nextOf (iter (veblen ω 0) G) coreBound < narrowSup 6 :=
  (next_iter_strict J (lt_add_one _)).trans_le
    (le_csSup ⟨_,narrow_upper 6⟩ (diag_endpoint_thin_tape J K))

#print axioms endpoint_thin_tape
#print axioms diag_endpoint_thin_tape
#print axioms endpoint_lt_narrow
end LogicUnity.CrossRepo.DotRankNCTEndpointSix
