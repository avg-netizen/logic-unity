import LogicUnity.CrossRepo.ImageCoreEscapingAnswers

/-!
# Escaping answers inside a bounded interval

The bound depends only on the first point. The request, its
stride and all the inserted points may vary. At a limit of
strictly advancing positive stages the obstruction disappears.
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


local notation "D" => leastPosCoreI reg

theorem Escapes.fresh (k : Escapes d xs l us) (r : Recurs d xs l)
    (s : Suitable (xs ++ [d]) l) (e : ReqAt (xs ++ [d]) l us)
    (v : b < d) (F : Finset Ω) :
    ∃ y < d, b < y ∧ Fact (xs ++ [y]) l ∧
      ∃ ys, Reply y xs l us ys ∧ ∃ z ∈ ys, z ∉ F := by
  have n : xs.length = 2*l := by simpa using s.1
  obtain ⟨c,w,j⟩ := k F
  obtain ⟨y,u,t,h⟩ := r.above (max_lt v w)
  obtain ⟨ys,a,g⟩ := (fact_unfold (c:=y) (by simp) h).2 ⟨by simp [n],s.2⟩ us
    (req_change n (by have := s.2;omega) (before_last h) e)
  rw [final_eq n] at g
  exact ⟨y,u,(max_lt_iff.mp t).1,h,ys,⟨a,g⟩,j _ (max_lt_iff.mp t).2 u _ ⟨a,g⟩⟩

theorem reply_reach (e : xs.head? = some p) (s : Suitable (xs ++ [d]) l)
    (h : Reply c xs l us ys) (m : z ∈ ys) : Reach p z := by
  have g := s.2
  have w : (expand xs us ys l).head? = some p := expand_head (by omega) e
  have n := expand_len (by simpa using s.1 : xs.length = 2*l) h.1.1
  have t : l+us.length+1 < (expand xs us ys l ++ [c]).length := by
    simp only [List.length_append,List.length_singleton,n]
    omega
  have k := reach_member h.2 t (p:=z) (by
    rw [List.dropLast_concat]
    exact List.mem_append_right _ m)
  obtain ⟨zs,a⟩ := List.head?_eq_some_iff.mp w
  simpa [a] using k

theorem EscapeAt.bounded (v : p < d) (s : Stopped d) (h : EscapeAt d p) :
    ∃ q < d, ∃ (xs : List Ω) (l : ℕ) (us : List Ω), xs.head? = some p ∧
      Suitable (xs ++ [d]) l ∧ ReqAt (xs ++ [d]) l us ∧ Escapes d xs l us ∧
      ∀ b < d, ∀ F : Finset Ω, ∃ y < d, b < y ∧ Fact (xs ++ [y]) l ∧
        ∃ ys, Reply y xs l us ys ∧ ∃ z ∈ ys, z ∉ F ∧ z ≤ q ∧ Reach p z := by
  obtain ⟨q,w,_,k⟩ := stop_bound v (s _ v)
  obtain ⟨xs,l,us,e,r,t,u,a⟩ := h
  refine ⟨q,w,xs,l,us,e,t,u,a,?_⟩
  intro b g F
  obtain ⟨y,i,j,m,ys,f,z,o,n⟩ := a.fresh r t u g F
  have x := reply_reach e t f o
  exact ⟨y,i,j,m,ys,f,z,o,n,le_of_not_gt fun c => k _ c x,x⟩

theorem EscapeAt.infinite (v : p < d) (s : Stopped d) (h : EscapeAt d p) :
    ∃ q < d, (Set.Icc p q).Infinite := by
  classical
  obtain ⟨q,w,_,_,_,_,_,_,_,t⟩ := h.bounded v s
  refine ⟨q,w,?_⟩
  intro f
  obtain ⟨_,_,_,_,_,_,z,_,b,i,j⟩ := t _ v f.toFinset
  exact b (f.mem_toFinset.mpr (Set.mem_Icc.mpr ⟨j.1,i⟩))

include reg in
theorem proper_limit_closed (u : ∀ n, positive reg n < D) (v : p < D) : ClosedHead D p := by
  intro xs l _ r
  classical
  let H := insert p xs.toFinset
  have t : H.Nonempty := ⟨p,Finset.mem_insert_self _ _⟩
  have low : ∀ x ∈ H, x < D := by
    intro x j
    rcases Finset.mem_insert.mp j with rfl|i
    exacts [v,r.below _ (List.mem_toFinset.mp i)]
  obtain ⟨m,q⟩ := cofinal reg (low _ (H.max'_mem t))
  obtain ⟨y,_,w,h⟩ := r.above (u (m+1))
  have f : ∀ x ∈ xs, x < positive reg m := fun _ i =>
    (Finset.le_max' H _ (Finset.mem_insert_of_mem (List.mem_toFinset.mpr i))).trans_lt q
  exact (positive_tops reg f (u _).le w.le).mpr h

include reg in
theorem escape_stabilizes (u : p < D) (h : EscapeAt D p) : ∃ n, positive reg n = D := by
  by_contra! b
  exact (escape_iff (leastPosCoreI_posCoreI reg) u).mp h
    (proper_limit_closed reg (fun n => ((positive_isLUB reg).1 (Set.mem_range_self n)).lt_of_ne
      (b _)) u)


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Escapes.fresh
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.reply_reach
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.EscapeAt.bounded
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.EscapeAt.infinite
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.proper_limit_closed
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.escape_stabilizes
