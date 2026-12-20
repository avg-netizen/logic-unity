import LogicUnity.CrossRepo.ImageCoreCofinalLiftEarlyRoofs

/-!
# Descent of terminal truth through a coverage threshold

EarlyCoverage at q requires positive bounds below d for
parameters strictly below q. The proper labels may include
q. On any finite set of these labels, terminal truth decreases
from every later roof to each sufficiently late roof.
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


structure EarlyCoverage (reg : Reg Ω) (d q : Ω) : Prop where
  stop : Stopped d
  space : crest reg q < d
  small : ∀ p < q, ∃ b < d, PosCovers p b

variable {reg : Reg Ω}

theorem EarlyCoverage.lt (v : EarlyCoverage reg d q) : q < d :=
  (lt_crest reg q).trans v.space

theorem EarlyCoverage.row (v : EarlyCoverage reg d q) (lim : ∀ a ∈ xs, a ≤ q) (l : ℕ) :
    ∃ b < d, ∀ y, b < y → ∀ z, y ≤ z → Fact (xs ++ [z]) l → Fact (xs ++ [y]) l := by
  by_cases n : l < xs.length
  · by_cases h : ∃ t, crest reg q ≤ t ∧ Fact (xs ++ [t]) l
    · obtain ⟨t,u,r⟩ := h
      by_cases s : Suitable (xs ++ [t]) l
      · have len : xs.length = 2*l := by simpa using s.1
        have k := s.2
        have pw := (List.pairwise_append.mp (fact_shape r).1).1
        have lt : xs[l] < q := (List.pairwise_iff_getElem.mp pw _ (l+1) n (by omega)
          (by omega)).trans_le (lim _ (List.getElem_mem _))
        obtain ⟨b,r',w⟩ := v.small _ lt
        have ne : xs ≠ [] := by intro e; simp [e] at n
        have hd := List.head?_eq_some_head ne
        have low := (lim _ (List.head_mem ne)).trans_lt v.lt
        obtain ⟨c,m,a,p⟩ := stop_bound low (v.stop _ low)
        refine ⟨max b c,max_lt r' m,?_⟩
        intro y j z yz f
        have g := (le_max_right b c).trans_lt j
        exact lower_suitable f ⟨by simpa using s.1,s.2⟩ hd
          (safe_of_stop (a.trans g.le) (p _ g)) ⟨n,le_rfl⟩ yz
          (Local.of_covers (posCovers_mono_right ((le_max_left ..).trans j.le) w))
      obtain ⟨p,j,a,c⟩ := earlier_basic reg r n u lim
      obtain ⟨b,m,w⟩ := v.small _ j
      refine ⟨max q b,max_lt v.lt m,?_⟩
      intro y i z yz f
      have pz := a.basic c (fun _ k => (lim _ k).trans_lt ((le_max_left ..).trans_lt i)) yz
        (Local.of_covers (posCovers_mono_right ((le_max_right ..).trans i.le) w))
        (fact_unfold (c:=z) (by simp) f).1
      exact fact_of_basic (c:=y) (by simp) pz (fun e => s ⟨by simpa using e.1,e.2⟩)
    exact ⟨_,v.space,fun _ j z k f => (h ⟨z,j.le.trans k,f⟩).elim⟩
  refine ⟨q,v.lt,?_⟩
  intro y j z _ f
  exact (fact_iff_shape_of_len_lt (by simp;omega)).mpr
    (shape_smaller (fact_shape f) (fun _ i => (lim _ i).trans_lt j))

theorem EarlyCoverage.tests (v : EarlyCoverage reg d q) (lim : ∀ a ∈ F, a ≤ q) :
    ∃ b < d, q ≤ b ∧ ∀ y, b < y → ∀ z, y ≤ z → Tests F z y := by
  classical
  let T := (F.sort (· ≤ ·)).sublists.toFinset ×ˢ Finset.range (F.card+1)
  have sub (i : List Ω × ℕ) : ∃ b < d, ∀ y, b < y → ∀ z, y ≤ z →
      TerminalType F z i.1 i.2 → TerminalType F y i.1 i.2 := by
    by_cases h : ∀ a ∈ i.1, a ∈ F
    · obtain ⟨b,u,t⟩ := v.row (fun _ j => lim _ (h _ j)) i.2
      exact ⟨_,u,fun _ g _ l f => ⟨h,t _ g _ l f.2⟩⟩
    exact ⟨_,v.lt,fun _ _ _ _ f => (h f.1).elim⟩
  choose w k using sub
  let M := insert q (T.image w)
  have a : M.Nonempty := ⟨_,Finset.mem_insert_self ..⟩
  have low : M.max' a < d := by
    rcases Finset.mem_insert.mp (M.max'_mem a) with h|h
    · exact h.trans_lt v.lt
    obtain ⟨i,_,p⟩ := Finset.mem_image.mp h
    exact p.symm.trans_lt (k i).1
  refine ⟨_,low,M.le_max' _ (Finset.mem_insert_self ..),?_⟩
  intro y j z yz xs l h
  have sh := fact_shape h.2
  have sel := sorted_test (List.pairwise_append.mp sh.1).1 h.1
  have len := (List.mem_sublists.mp (List.mem_toFinset.mp sel)).length_le
  rw [Finset.length_sort] at len
  have ln : l < F.card+1 := by
    have r := sh.2.2
    simp only [List.length_append,List.length_singleton] at r
    omega
  have i : (xs,l) ∈ T := Finset.mem_product.mpr ⟨sel,Finset.mem_range.mpr ln⟩
  exact (k (xs,l)).2 _ ((M.le_max' _
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i))).trans_lt j) _ yz h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.EarlyCoverage.row
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.EarlyCoverage.tests

