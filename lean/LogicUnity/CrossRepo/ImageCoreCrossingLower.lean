import LogicUnity.CrossRepo.ImageCoreCrossingGuard

/-!
# Moving a finite tail into the space below the loss limit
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

/-- Keep all outputs already below d. The other outputs still fit above
any prescribed lower bound, in their original order. -/
theorem LossLimit.compress (L : LossLimit reg d) (rd : r < d)
    (k : ∀ a ∈ F, ∀ b ∈ F, a < b → f a < f b) :
    ∃ g : Ω → Ω, (∀ a ∈ F, ∀ b ∈ F, a < b → g a < g b) ∧
      (∀ a ∈ F, g a < d) ∧ (∀ a ∈ F, f a < d → g a = f a) ∧
      (∀ a ∈ F, d ≤ f a → r ≤ g a) := by
  classical
  let S := insert r ((F.image f).filter (· < d))
  have ne : S.Nonempty := Finset.insert_nonempty _ _
  have l : S.max' ne < d := by
    rcases Finset.mem_insert.mp (S.max'_mem ne) with e|j
    · exact e.trans_lt rd
    exact (Finset.mem_filter.mp j).2
  obtain ⟨t,v,w,_⟩ := L _ l
  let m (x) := (F.filter (· < x)).card
  let g (x) := if f x < d then f x else run reg t (m x)
  have old (x) (a : f x < d) : g x = f x := if_pos a
  have tail (x) (a : d ≤ f x) : t ≤ g x := by
    rw [show g x = run reg t (m x) from if_neg a.not_gt]
    exact run_ge reg _ _
  have low (x) : g x < d := by
    unfold g
    split
    · assumption
    exact run_below reg w (L.limit reg) _
  refine ⟨g,?_,fun x _ => low x,fun x _ => old x,
    fun x _ a => ((S.le_max' _ (Finset.mem_insert_self ..)).trans v.le).trans (tail x a)⟩
  intro a i b j h
  have u := k _ i _ j h
  rcases lt_or_ge (f a) d with p|p
  · rw [old _ p]
    rcases lt_or_ge (f b) d with q|q
    · exact u.trans_eq (old _ q).symm
    have t' : f a ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ i,p⟩)
    exact (S.le_max' _ t').trans_lt (v.trans_le (tail _ q))
  have y : m a < m b := by
    apply Finset.card_lt_card
    refine ⟨?_,fun p => ?_⟩
    · intro x e
      obtain ⟨r,s⟩ := Finset.mem_filter.mp e
      exact Finset.mem_filter.mpr ⟨r,s.trans h⟩
    exact (lt_irrefl a) (Finset.mem_filter.mp
      (p (Finset.mem_filter.mpr ⟨i,h⟩))).2
  unfold g
  rw [if_neg p.not_gt,if_neg (p.trans u.le).not_gt]
  exact run_strict reg _ y

/-- By minimality, the only long facts with lower prefix and a roof
in the intervening space have prefix below r. These descend by the old sweep. -/
theorem FirstLossCrossing.lower_terminal (H : FirstLossCrossing reg r d)
    (C : ClearBelow r d z) (L : ∀ t ∈ xs, t < d) (W : Fact (xs ++ [u]) l)
    (k : l < xs.length) (a : d ≤ u) (o : u < z) (b : r ≤ v) (p : v < d) :
    Fact (xs ++ [v]) l := by
  have n : l+2 ≤ (xs ++ [u]).length := by simp;omega
  have t := pivot_triple W n (c := u) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left k] at t
  have y : xs[0] < r := lt_of_not_ge fun j =>
    C _ _ _ j (L _ (List.getElem_mem _)) a o t
  have V := H.first.right W n ⟨_,List.mem_append_left _ (List.getElem_mem _),y⟩
  rw [List.dropLast_concat] at V
  by_cases low : ∀ t ∈ xs, D ≤ t
  · exact H.supply.sweep reg H.first H.unit H.past H.prior u v b p.le
      u (p.le.trans a) le_rfl _ _ (fun _ i => ⟨low _ i,V _ i⟩) W
  push Not at low
  obtain ⟨x,j,h⟩ := low
  have B := (least_blocks reg).below reg W n ⟨x,List.mem_append_left _ j,h⟩
  rw [List.dropLast_concat] at B
  have e := H.first.lt.le.trans b
  exact (least_terminal reg e B).mpr ((least_terminal reg (e.trans (p.le.trans a)) B).mp W)

#print axioms LossLimit.compress
#print axioms FirstLossCrossing.lower_terminal

end LogicUnity.CrossRepo.ImageCoreCofinalLift
