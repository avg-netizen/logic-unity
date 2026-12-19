import LogicUnity.CrossRepo.ImageCorePositiveStages
import LogicUnity.CrossRepo.ImageCoreSignedRestart

/-!
# Signed splicing from two positive stages

Mixed rows see only one high point. The sign of a terminal
fact is unchanged if the point stays above the next positive
stage. No restriction on the number of completion rounds enters.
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

include reg

theorem Blocks.mixed (h : Blocks a) (k : PosCovers a b) (bd : b ≤ d)
    (low : ∀ x ∈ F, x < a) (high : ∀ y ∈ G, d ≤ y) (up : ∀ y ∈ G, b ≤ g y) :
    MixedFactPreserved d g F G := by
  classical
  have ab := le_of_posCovers k
  have ad := ab.trans bd
  let f (x) := if x < d then x else g x
  have left {x} (s : x < a) : f x = x := if_pos (s.trans_le ad)
  have left' {x} (s : x ∈ F ∪ G) (v : x < d) : x < a :=
    (Finset.mem_union.mp s).elim (low x) fun r => ((high _ r).not_gt v).elim
  have right {x} (s : x ∈ F ∪ G) (v : a ≤ x) : d ≤ x ∧ b ≤ f x := by
    have r := (Finset.mem_union.mp s).resolve_left (fun j => v.not_gt (low _ j))
    exact ⟨high _ r, (up _ r).trans_eq (if_neg (high _ r).not_gt).symm⟩
  intro zs l v _ e u z
  change Fact zs l ↔ Fact (zs.map f) l
  obtain ⟨x,s,t⟩ := u
  have w := left' (v _ s) t
  have u' : ∃ y ∈ zs.map f, y < a :=
    ⟨_,List.mem_map_of_mem s,by rw [left w];exact w⟩
  by_cases all : ∀ x ∈ zs.dropLast, x < a
  · have ne : zs ≠ [] := by intro q;simp [q] at e
    obtain ⟨y,j,r⟩ := z
    have d' : d ≤ zs.getLast ne := by
      rw [←List.dropLast_append_getLast ne] at j
      rcases List.mem_append.mp j with l|l
      · exact (r.not_gt ((all _ l).trans_le ad)).elim
      exact r.trans_eq (List.mem_singleton.mp l)
    have c := (right (v _ (List.getLast_mem ne)) (ad.trans d')).2
    have eq : zs.dropLast.map f = zs.dropLast :=
      (List.map_congr_left (g:=id) (fun _ s => left (all _ s))).trans (List.map_id _)
    have p := h.tops reg (l:=l) all (posCovers_mono_right (bd.trans d') k)
      (posCovers_mono_right c k)
    rw [List.dropLast_append_getLast ne] at p
    refine p.trans ?_
    conv_rhs => rw [←List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
  push Not at all
  obtain ⟨y,j,r⟩ := all
  have q := (right (v _ (List.mem_of_mem_dropLast j)) r).2
  exact iff_of_false (fun t => r.not_gt (h.below reg t e ⟨_,s,w⟩ _ j))
    (fun t => (ab.trans q).not_gt (h.below reg t (by simpa using e) u' _
      (by rw [←List.map_dropLast];exact List.mem_map_of_mem j)))

theorem Blocks.splice (h : Blocks a) (k : PosCovers a b) (bd : b ≤ d)
    (low : ∀ x ∈ F, x < a) (high : ∀ y ∈ G, d ≤ y)
    (copy : Copy r G g) (up : ∀ y ∈ G, b ≤ g y) :
    Copy d (F ∪ G) (fun x => if x < d then x else g x) :=
  copy_splice_of_mixedFactPreserved
    (fun _ j => (low _ j).trans_le ((le_of_posCovers k).trans bd)) high copy
    (fun _ i _ j => (low _ i).trans_le ((le_of_posCovers k).trans (up _ j)))
    (h.mixed reg k bd low high up)

def Room (d : Ω) :=
  ∀ p < d, ∃ a b, p < a ∧ Blocks a ∧ PosCovers a b ∧ b < d

theorem restart (h : Room d) (v : botI reg < d) : SignedRelCutAtNext r t d := by
  classical
  intro L low
  let M := insert (botI reg) L
  have e : M.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have l : M.max' e < d :=
    (Finset.mem_insert.mp (M.max'_mem e)).elim (fun g => g.trans_lt v) (low _)
  obtain ⟨a,b,u,y,q,c⟩ := h _ l
  have j (x) (s : x ∈ L) := (Finset.le_max' M x (Finset.mem_insert_of_mem s)).trans_lt u
  refine ⟨b,c,fun _ i => (j _ i).le.trans (le_of_posCovers q),?_⟩
  intro w R g _ wd high m t' _
  exact y.mixed reg q c.le j high fun x z =>
    (t'.trans (m.1 _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem z)
      (wd.trans_le (high _ z)))).le

theorem collapse_of_room (h : Room S) : S = C :=
  stageOneI_eq_leastCoreI_of_signedRelCutAt reg (restart reg h (botI_lt_stageOneI reg))


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Blocks.mixed
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Blocks.splice
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.restart
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.collapse_of_room
