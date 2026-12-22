import LogicUnity.CrossRepo.ImageCoreCrossingWidthHeight
import LogicUnity.CrossRepo.ImageCoreCofinalLiftFirstLabels

/-!
# At a roof without an internal triple every intermediate reach is a pin
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T
open ImageCoreEscapeBandAndSignedLimit ImageCoreReachMaxAndMinimalScreen
open ImageCoreJumpLowCutAndStoppedRoom
local notation "S" => stageOneI reg
local notation "K" => leastCoreI reg
local notation "O" => botI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg

/-- A terminal row at a cut with no new triple can only have a
nontrivial proper part below the cut. -/
theorem Cut.lower_terminal (c : Cut a) (v : ¬InternalTerminal a z)
    (h : Fact (xs ++ [z]) l) (n : l < xs.length) : ∀ t ∈ xs, t < a := by
  have k : l+2 ≤ (xs ++ [z]).length := by simp;omega
  have u := pivot_triple h k List.getLast?_concat
  have q := c h k ⟨_,List.getElem_mem (by omega : 0 < (xs ++ [z]).length),
    lt_of_not_ge fun w => v ⟨_,_,w,u⟩⟩
  rwa [List.dropLast_concat] at q

theorem Cut.lower_test (c : Cut a) (v : ¬InternalTerminal a z) (r : Reach a z)
    (ax : a ≤ x) (xz : x ≤ z) (lo : ∀ y ∈ F, y < x) : Tests F z x := by
  rintro xs n ⟨i,h⟩
  refine ⟨i,?_⟩
  rcases lt_or_ge n xs.length with s|s
  · exact (cut_interval c r ax xz (c.lower_terminal v h s)).mp h
  exact (fact_iff_shape_of_len_lt (by simp;omega)).mpr
    (shape_smaller (fact_shape h) (fun _ m => lo _ (i _ m)))

include reg in
theorem Cut.active_limit (c : Cut a) (v : ¬InternalTerminal a z) (r : Reach a z)
    (ax : a < z) (k : ∀ x, ¬x ⋖ z) : Active z := by
  by_contra m
  obtain ⟨F,u,t⟩ := (inactive_iff reg).mp m
  let G := insert a F
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have s : G.max' n < z := (Finset.mem_insert.mp (G.max'_mem n)).elim
    (fun e => e.trans_lt ax) (u _)
  obtain ⟨y,l,e⟩ := (not_preceded_iff z).mp k _ s
  have j (x) (i : x ∈ F) : x < y := (G.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt l
  exact t y e j (c.lower_test v r ((G.le_max' _ (Finset.mem_insert_self _ _)).trans l.le) e.le j)

include reg in
theorem Cut.pin_inside (c : Cut a) (v : ¬InternalTerminal a z) (r : Reach a z)
    (ax : a ≤ x) (xz : x < z) : Pin x z ↔ Reach x z := by
  refine ⟨Pin.reach,fun k => ?_⟩
  have step := cov_step reg z
  refine ⟨_,(triple_iff xz step.1).mpr ?_⟩
  intro F _ low
  let G := F.filter (· < z)
  have le (y) (j : y ∈ F) : y ≤ z := le_of_not_gt fun u => step.2 u (low _ j)
  have m (y) (j : y ∈ G) := (Finset.mem_filter.mp j).2
  have sub (y) (j : y ∈ F) (t : y < z) : y ∈ G := Finset.mem_filter.mpr ⟨j,t⟩
  obtain ⟨f,p,b⟩ := k.2 _ m
  let g (y) := if y < z then f y else x
  have top : g z = x := if_neg (lt_irrefl _)
  have fix (y) (i : y ∈ F) (t : y < x) : g y = y :=
    (if_pos (t.trans xz)).trans (p.2.1 _ (sub _ i (t.trans xz)) t)
  have mono (y) (i : y ∈ F) (u) (j : u ∈ F) (w : y < u) : g y < g u := by
    have yz := w.trans_le (le _ j)
    rw [show g y = f y from if_pos yz]
    rcases (le _ j).lt_or_eq with h|rfl
    · exact (p.1 _ (sub _ i yz) _ (sub _ j h) w).trans_eq (if_pos h).symm
    exact (b _ (sub _ i yz)).trans_eq top.symm
  refine ⟨g,⟨mono,fix,?_⟩,top,fun y i => ?_⟩
  · intro zs l onF h
    rcases lt_or_ge zs.length (l+2) with n|n
    · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
        ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape h))
    by_cases j : z ∈ zs
    · have ne : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
      have e := (all_le h (List.getLast?_eq_some_getLast ne) _ j).antisymm
        (le _ (onF _ (List.getLast_mem ne)))
      have eq : zs = zs.dropLast ++ [z] := by rw [e,List.dropLast_append_getLast ne]
      have a' : Fact (zs.dropLast ++ [z]) l := by rwa [← eq]
      have t := c.lower_terminal v a' (by rw [List.length_dropLast];omega)
      have w : zs.dropLast.map g = zs.dropLast :=
        (List.map_congr_left (g:=id) (fun _ i => fix _ (onF _ (List.mem_of_mem_dropLast i))
          ((t _ i).trans_le ax))).trans (List.map_id _)
      rw [eq,List.map_append,w,List.map_singleton,top]
      exact (cut_interval c r ax xz.le t).mp a'
    have k (y) (i : y ∈ zs) : y < z := (le _ (onF _ i)).lt_of_ne (fun e => j (e ▸ i))
    rw [List.map_congr_left (g:=f) (fun _ i => if_pos (k _ i))]
    exact p.2.2 _ _ (fun _ i => sub _ (onF _ i) (k _ i)) h
  rcases (le _ i).lt_or_eq with t|rfl
  · exact (if_pos t).trans_lt ((b _ (sub _ i t)).trans (xz.trans step.1))
  exact top.trans_lt (xz.trans step.1)

#print axioms Cut.lower_terminal
#print axioms Cut.lower_test
#print axioms Cut.active_limit
#print axioms Cut.pin_inside

end LogicUnity.CrossRepo.ImageCoreCofinalLift
