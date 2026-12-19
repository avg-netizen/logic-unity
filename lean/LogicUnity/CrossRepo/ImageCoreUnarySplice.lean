import LogicUnity.CrossRepo.ImageCoreTerminalTypes

/-!
# Reducing all mixed signed tests to a unary type on the high part

No truth values of lists with several high entries have to
be added as extra data. Keep the signed diagram on the high
part, and just the terminal type of each individual high point.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


open ImageCoreSignedRestart

theorem Screen.mixed (u : Screen F b) (v : b < d)
    (high : ∀ y ∈ G, d ≤ y) (up : ∀ y ∈ G, b < g y)
    (eq : ∀ y ∈ G, TerminalType F y = TerminalType F (g y)) :
    MixedFactPreserved d g F G := by
  let f (x) := if x < d then x else g x
  have low (x) (j : x ∈ F) := (u x j).1.trans_lt v
  have left {x} (s : x ∈ F) : f x = x := if_pos (low _ s)
  have right {x} (s : x ∈ G) : f x = g x := if_neg (high _ s).not_gt
  intro zs l on m t j k
  change Fact zs l ↔ Fact (zs.map f) l
  obtain ⟨x,h,e⟩ := j
  obtain ⟨i,r,rfl⟩ := List.mem_iff_getElem.mp h
  have y : zs[0]'(by omega) < d :=
    (low_of_at m r (Nat.zero_le _) le_rfl).trans_lt e
  have a : zs[0]'(by omega) ∈ F :=
    (Finset.mem_union.mp (on _ (List.getElem_mem _))).resolve_right
      (fun z => y.not_ge (high _ z))
  by_cases p : ∀ x ∈ zs.dropLast, x ∈ F
  · have ne : zs ≠ [] := by intro z;simp [z] at t
    obtain ⟨x,w,q⟩ := k
    rw [←List.dropLast_append_getLast ne] at w
    have d' : d ≤ zs.getLast ne := by
      rcases List.mem_append.mp w with l|l
      · exact (q.not_gt (low _ (p _ l))).elim
      exact q.trans_eq (List.mem_singleton.mp l)
    have t' : zs.getLast ne ∈ G :=
      (Finset.mem_union.mp (on _ (List.getLast_mem ne))).resolve_left
        (fun z => d'.not_gt (low _ z))
    have pm : zs.dropLast.map f = zs.dropLast :=
      (List.map_congr_left (g:=id) (fun _ s => left (p _ s))).trans (List.map_id _)
    have z := congrFun (congrFun (eq _ t') zs.dropLast) l
    simp only [TerminalType,List.dropLast_append_getLast ne] at z
    conv_rhs => rw [←List.dropLast_append_getLast ne,List.map_append,pm,List.map_singleton,right t']
    exact ⟨fun h => ((Iff.of_eq z).mp ⟨p,h⟩).2,fun h => ((Iff.of_eq z).mpr ⟨p,h⟩).2⟩
  push Not at p
  obtain ⟨x,s,w⟩ := p
  have hx := (Finset.mem_union.mp (on _ (List.mem_of_mem_dropLast s))).resolve_left w
  have r' : l+2 ≤ (zs.map f).length := by simpa using t
  have a' : (zs.map f)[0]'(by omega) ∈ F := by
    rw [List.getElem_map,left a]
    exact a
  exact iff_of_false (fun k => (v.trans_le (high _ hx)).not_ge (u.proper k t a _ s))
    (fun k => ((up _ hx).trans_eq (right hx).symm).not_ge (u.proper k r' a' _
      (by rw [←List.map_dropLast];exact List.mem_map_of_mem s)))

theorem Screen.splice (u : Screen F b) (v : b < d) (high : ∀ y ∈ G, d ≤ y)
    (copy : Copy r G g) (up : ∀ y ∈ G, b < g y)
    (eq : ∀ y ∈ G, TerminalType F y = TerminalType F (g y)) :
    Copy d (F ∪ G) (fun x => if x < d then x else g x) :=
  copy_splice_of_mixedFactPreserved (fun _ i => (u _ i).1.trans_lt v) high copy
    (fun _ i _ j => (u _ i).1.trans_lt (up _ j)) (u.mixed v high up eq)

theorem copy_type (low : ∀ x ∈ F, x < d) (h : Copy d G g)
    (sub : F ⊆ G) (m : z ∈ G) : TerminalType F z = TerminalType F (g z) := by
  funext xs l
  apply propext
  apply and_congr_right
  intro v
  have t : xs.map g = xs := (List.map_congr_left (g:=id)
    (fun _ s => h.2.1 _ (sub (v _ s)) (low _ (v _ s)))).trans (List.map_id _)
  have b := h.2.2 (xs ++ [z]) l (by
    intro x s
    rcases List.mem_append.mp s with r|r
    · exact sub (v _ r)
    rw [List.mem_singleton.mp r]
    exact m)
  rwa [List.map_append,t,List.map_singleton] at b


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Screen.mixed
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Screen.splice
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.copy_type
