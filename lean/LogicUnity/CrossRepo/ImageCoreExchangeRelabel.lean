import LogicUnity.CrossRepo.ImageCoreExchangeTables

/-!
# Realizing a favorable table comparison by positive copies

The same relabelling works for every finite upper part.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}
variable {U V W : List Ω} {s t o : Ω}

open ExchangeWindows
variable {N D : ℕ}


namespace Tables
variable (u₀ : Tables q d N V W) (v₀ : Sized q N V)
include u₀ v₀

theorem lower (i : x ∈ V) : relabel q V W x < q :=
  (u₀.size.mp v₀).2 _ (by have j := List.mem_map_of_mem (f:=relabel q V W) i; rwa [u₀.aligned v₀] at j)

theorem order_of_cut (a : x < q → x ∈ V) (b : y < q → y ∈ V) (h : x < y) :
    relabel q V W x < relabel q V W y := by
  rcases lt_or_ge y q with j|j
  · exact u₀.strict v₀ (a (h.trans j)) (b j) h
  rw [relabel.high j]
  rcases lt_or_ge x q with l|l
  · exact (u₀.lower v₀ (a l)).trans_le j
  rwa [relabel.high l]

variable (reg : Reg Ω)
include reg in
theorem transport (c : Cut q) (low : ∀ z ∈ xs, z < d)
    (sub : ∀ z ∈ xs, z < q → z ∈ V)
    (t : Fact xs l) : Fact (xs.map (relabel q V W)) l := by
  have pw := fact_shape t
  by_cases all : ∀ z ∈ xs, z < q
  · exact (u₀.profile v₀ pw.1 (fun _ i => sub _ i (all _ i))
      ((Nat.le_succ l).trans pw.2.2)).1.mp t
  rcases lt_or_ge xs.length (l+2) with n|n
  · apply (fact_iff_shape_of_len_lt (by simpa using n)).mpr
    exact ⟨List.pairwise_map.mpr (pw.1.imp_of_mem (fun i j h =>
      u₀.order_of_cut v₀ (sub _ i) (sub _ j) h)),pw.2.1,by simpa using pw.2.2⟩
  by_cases e : ∃ x ∈ xs, x < q
  · have pre := c t n e
    have ne := List.ne_nil_of_length_pos (show 0 < xs.length by omega)
    let z := xs.getLast ne
    have eq : xs.dropLast ++ [z] = xs := List.dropLast_append_getLast ne
    have qz : q ≤ z := by
      by_contra! h
      apply all
      intro x i
      rw [←eq] at i
      exact (List.mem_append.mp i).elim (pre _)
        (fun j => (List.mem_singleton.mp j).trans_lt h)
    have k : Fact (xs.dropLast ++ [z]) l := by rwa [eq]
    have j := (List.pairwise_append.mp (fact_shape k).1).1
    have sub' (y) (i : y ∈ xs.dropLast) := sub y (List.mem_of_mem_dropLast i) (pre y i)
    have low' : ∀ y ∈ xs.dropLast.map (relabel q V W), y < q := by
      intro y m
      obtain ⟨x,i,rfl⟩ := List.mem_map.mp m
      exact u₀.lower v₀ (sub' x i)
    have inc := (u₀.profile (n:=l) v₀ j sub' (by simp;omega)).2
    have zd := low z (List.getLast_mem ne)
    rw [←eq,List.map_append,List.map_singleton,relabel.high qz]
    exact (expires_iff reg c low' _ qz zd).mpr
      (((expires_iff reg c pre _ qz zd).mp k).trans_le inc)
  push Not at e
  rwa [List.map_congr_left (f:=relabel q V W) (g:=id) (fun z i => relabel.high (e z i)),List.map_id]

include reg in
theorem copy (c : Cut q) (qd : q ≤ d) (low : ∀ z ∈ G, z < d)
    (sub : ∀ z ∈ G, z < q → z ∈ V)
    (fixed : ∀ z ∈ G, z < p → relabel q V W z = z) :
    PosCopy p G (relabel q V W) ∧ ∀ z ∈ G, relabel q V W z < d := by
  refine ⟨⟨fun _ i _ j h => u₀.order_of_cut v₀ (sub _ i) (sub _ j) h,fixed,
    fun _ _ m => u₀.transport v₀ reg c (fun _ i => low _ (m _ i)) (fun _ i => sub _ (m _ i))⟩,?_⟩
  intro z j
  rcases lt_or_ge z q with h|h
  · exact (u₀.lower v₀ (sub _ j h)).trans_le qd
  exact (relabel.high h).trans_lt (low _ j)

end Tables


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Tables.lower
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Tables.order_of_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Tables.transport
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Tables.copy
