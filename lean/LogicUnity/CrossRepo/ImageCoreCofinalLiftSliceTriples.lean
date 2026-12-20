import LogicUnity.CrossRepo.ImageCoreCofinalLiftSlices

/-!
# The exact triple relation of a capped diagram

On a single segment translation is a signed copy. Across segments,
first translate the pivot and roof together, then use the finite width
test at the head. Every triple whose roof was infinitely far above its
pivot disappears and every other triple keeps its sign.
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

variable {reg : Reg Ω} {i : Ω → ℕ} {B Q : Ω → Ω}

namespace SliceMap
variable (v : SliceMap reg G n B i Q f)
include v

theorem focus (a : Ω) (lo : ∀ x ∈ A, x < Q a) :
    ∃ g, Copy (Q a) (A ∪ (G.filter (fun y => B y = a)).image f) g ∧
      ∀ x ∈ G, B x = a → g (f x) = x := by
  have high (x) (j : x ∈ (G.filter (fun y => B y = a)).image f) :
      ∃ m ≤ n, x = run reg (Q a) m := by
    obtain ⟨y,h,rfl⟩ := Finset.mem_image.mp j
    obtain ⟨k,l⟩ := Finset.mem_filter.mp h
    exact ⟨_,v.seg.bound _ k,by rw [v.eq,l]⟩
  obtain ⟨g,k,t⟩ := (v.choose a).rise lo high
  refine ⟨g,k,?_⟩
  intro x j e
  rw [v.eq,e,t,← e,v.seg.run_eq _ j]

theorem segment (a : Ω) (m : ∀ x ∈ zs, x ∈ G) (s : ∀ x ∈ zs, B x = a) :
    Fact (zs.map f) l ↔ Fact zs l := by
  obtain ⟨g,h,t⟩ := v.focus (A:=∅) a (by simp)
  have sub (x) (j : x ∈ zs.map f) :
      x ∈ (∅ : Finset Ω) ∪ (G.filter (fun y => B y = a)).image f := by
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp j
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨m _ k,s _ k⟩))
  have eq : (zs.map f).map g = zs := by
    rw [List.map_map,List.map_congr_left (f:=g ∘ f) (g:=id) (fun x j => t x (m _ j) (s _ j)),List.map_id]
  rw [h.2.2 _ _ sub,eq]

theorem roof_pair (j : x ∈ G) (k : y ∈ G) (r : z ∈ G)
    (e : B x < B y) (u : B y = B z) :
    Fact [f x,f y,f z] 1 ↔ Fact [f x,y,z] 1 := by
  have h := (v.le j).trans_lt ((run_ge reg _ _).trans_lt (v.before j k e))
  obtain ⟨g,t,m⟩ := v.focus (A:={f x}) (B y) (by simpa)
  let W := ({f x} : Finset Ω) ∪ (G.filter (fun w => B w = B y)).image f
  have a : f x ∈ W := Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have b : f y ∈ W := Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨k,rfl⟩))
  have c : f z ∈ W := Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mem_filter.mpr ⟨r,u.symm⟩))
  have q := t.2.2 [f x,f y,f z] 1 (by simp only [List.mem_cons,List.not_mem_nil,or_false]
                                      intro w i;rcases i with rfl|rfl|rfl;exacts [a,b,c])
  simpa only [List.map_cons,List.map_nil,t.2.1 _ a h,m _ k rfl,m _ r u.symm] using q

theorem head_only (j : x ∈ G) (k : y ∈ G) (xy : x < y) (yz : y < z)
    (e : z ≤ run reg y n) : Fact [f x,y,z] 1 ↔ Fact [x,y,z] 1 := by
  obtain ⟨m,u,rfl⟩ := run_index yz e
  by_cases h : B x = x
  · rw [v.at_base j h,← width_iff,← width_iff]
    exact (v.choose _).width _ k xy _ u.le
  have nz : i x ≠ 0 := fun t => h (by have := v.seg.run_eq _ j;rw [t] at this; exact this)
  obtain ⟨q,l⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have g := v.seg.run_eq _ j
  have p := v.eq x
  rw [l] at g p
  exact iff_of_false (no_triple_succ (p.symm ▸ run_cov reg (Q (B x)) q) _ _)
    (no_triple_succ (g ▸ run_cov reg (B x) q) _ _)

theorem triple_iff (j : x ∈ G) (k : y ∈ G) (r : z ∈ G) (xy : x < y) (yz : y < z) :
    Fact [f x,f y,f z] 1 ↔ Fact [x,y,z] 1 ∧ z < crest reg y := by
  rcases (v.seg.mono k r yz.le).eq_or_lt with e|e
  · have small := v.seg.in_segment k r e
    rw [and_iff_left (small.trans_lt (run_lt_crest reg _ _))]
    rcases (v.seg.mono j k xy.le).eq_or_lt with l|l
    · exact v.segment (B y) (zs:=[x,y,z]) (by simp [j,k,r]) (by simp [l,e])
    exact (v.roof_pair j k r l e).trans (v.head_only j k xy yz small)
  exact iff_of_false (fun h => (v.far k r e).not_ge ((v.cap x).bound h))
    (fun h => e.ne (v.seg.same k r yz.le h.2))

end SliceMap

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.segment
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SliceMap.triple_iff
