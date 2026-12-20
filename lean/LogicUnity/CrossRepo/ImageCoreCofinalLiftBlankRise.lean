import LogicUnity.CrossRepo.ImageCoreCofinalLiftSquareResidual

/-!
# Passing width one to an earlier blank pivot

A globally blank pivot carries no demand from the upper interval
at the pivot itself. Every nontrivial demand at its successor must
therefore be a single pin at that pivot. If all those pins attach
to the later pivot as well, both points can be moved there at once.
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


variable {reg : Reg Ω}

theorem shorten_one (t : Fact [a,b,z] 1) (v : p ⋖ z) (u : b < p) : Fact [a,b,p] 1 := by
  obtain ⟨ab,bz⟩ := triple_shape t
  refine (triple_iff ab u).mpr ?_
  intro F j low
  have k (x) (i : x ∈ insert p F) : x < z :=
    (Finset.mem_insert.mp i).elim (fun e => e.trans_lt v.1) (fun e => (low _ e).trans v.1)
  obtain ⟨g,h,w,s⟩ := (triple_iff ab bz).mp t _ (Finset.mem_insert_of_mem j) k
  have ip : p ∈ insert p F := Finset.mem_insert_self _ _
  have le : g p ≤ p := le_of_not_gt (fun e => v.2 e (s _ ip))
  exact ⟨g,posCopy_mono_subset h (Finset.subset_insert _ _),w,
    fun _ i => (h.1 _ (Finset.mem_insert_of_mem i) _ ip (low _ i)).trans_le le⟩

theorem BlankAt.rise (k : BlankAt d p) (dp : d ≤ p) (t : Translate reg p y f)
    (s : Separates d (Set.Iic (run reg y 1)))
    (pins : ∀ x, d ≤ x → Pin x p → Pin x y) (lim : ∀ x ∈ F, x ≤ run reg p 1) :
    PosCopy p F f := by
  have mono (x) (_i : x ∈ F) (z) (j : z ∈ F) (l : x < z) := t.strict l (lim _ j)
  refine ⟨mono,fun _ _ => t.fix _,?_⟩
  intro zs l onF h
  rcases lt_or_ge zs.length (l+2) with n|n
  · exact (fact_iff_shape_of_len_lt (by simpa using n)).mpr
      ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape h))
  have ne : zs ≠ [] := by intro e; simp [e] at n
  let z := zs.getLast ne
  have last : zs.getLast? = some z := List.getLast?_eq_some_getLast ne
  have low := before_last (xs:=zs.dropLast) (d:=zs.getLast ne) (l:=l)
    (by rw [List.dropLast_append_getLast ne]; exact h)
  rcases lt_or_ge z p with u|u
  · have eq : zs.map f = zs := by
      refine (List.map_congr_left (g:=id) (fun x i => t.fix _ ?_)).trans (List.map_id _)
      rw [← List.dropLast_append_getLast ne] at i
      rcases List.mem_append.mp i with j|j
      exacts [(low _ j).trans u,(List.mem_singleton.mp j).trans_lt u]
    rwa [eq]
  have bound (x) (i : x ∈ zs) : x ≤ run reg y 1 :=
    (lim _ (onF _ i)).trans (run_mono reg t.lt.le _)
  have j := onF _ (List.getLast_mem ne)
  have fp : f p = y := t.move 0
  rcases lt_or_ge (zs[0]'(by omega)) d with m|m
  · have small := s.below bound h n ⟨_,List.getElem_mem _,m⟩
    have eq : zs.dropLast.map f = zs.dropLast :=
      (List.map_congr_left (g:=id) (fun _ i => t.fix _ ((small _ i).trans_le dp))).trans
        (List.map_id _)
    have up : d ≤ f z := dp.trans (t.lt.le.trans (fp.ge.trans
      (u.eq_or_lt.elim (fun q => (congrArg f q).le) (fun q => (t.strict q (lim _ j)).le))))
    rw [← List.dropLast_append_getLast ne,List.map_append,eq,List.map_singleton]
    exact (s.terminal small (dp.trans u) (bound _ (List.getLast_mem ne)) up
      (t.upper (lim _ j))).mp (by rwa [List.dropLast_append_getLast ne])
  have tr := pivot_triple h n last
  have e : z = run reg p 1 := (lim _ j).eq_of_not_lt fun q =>
    k _ m _ ((u.eq_of_not_lt (fun r => (run_cov reg p 0).2 r q)) ▸ tr)
  have cov : p ⋖ z := e.symm ▸ run_cov reg p 0
  have bp := (triple_shape tr).2
  have b : zs[l]'(by omega) = p := (le_of_not_gt (fun q => cov.2 q bp)).eq_of_not_lt
    (fun q => k _ m _ (shorten_one tr cov q))
  have len := row_of_adjacent h n last (b.symm ▸ cov)
  have last' : (zs.map f).getLast? = some (f z) := by rw [List.getLast?_map,last];rfl
  apply (one_pin_iff ((shape_map_iff_of_strictMonoOn mono onF).mp (fact_shape h))
    (by simpa using len) last').mpr
  rw [b] at tr
  rw [List.getElem_map,List.getElem_map,b,fp,e,t.move,t.fix _ (triple_shape tr).1]
  exact (pins _ m ⟨_,tr⟩).at_succ (run_cov reg y 0)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.shorten_one
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.BlankAt.rise

