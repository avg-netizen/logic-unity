import LogicUnity.CrossRepo.ImageCoreCofinalLiftRise


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# Every finite stretch above a pivot is forced

Suppose a triple has n points above the pivot before its roof.
For each i below n there are cofinally many predecessors of the head
with i points of room. The least such predecessor permits exactly
i points of room, since a further roof would reflect an earlier one.
Adding these predecessors to a test forces every one of the first
n successors of the pivot to land at the corresponding successor
of the head. In particular every intervening finite roof is true.
-/

variable {reg : Reg Ω}

/-- Some triple based at a,b has at least n points of room. -/
def Width (reg : Reg Ω) (n : ℕ) (a b : Ω) :=
  ∃ z, run reg b n < z ∧ Fact [a,b,z] 1

theorem Width.pin (k : Width reg n a b) : Pin a b := ⟨_,k.choose_spec.2⟩

theorem Width.lt (k : Width reg n a b) : a < b := k.pin.lt

theorem Width.mono (k : Width reg n a b) (u : m ≤ n) : Width reg m a b :=
  ⟨_,((run_strict reg b).monotone u).trans_lt k.choose_spec.1,k.choose_spec.2⟩

theorem run_mono (reg : Reg Ω) (u : a ≤ b) (n : ℕ) : run reg a n ≤ run reg b n :=
  run_le_of_map reg (f:=id) (a:=b) (fun i _ => (run_cov reg b i).1) u

theorem run_lt (reg : Reg Ω) (u : a < b) (n : ℕ) : run reg a n < run reg b n := by
  induction n with
  | zero => exact u
  | succ n ih =>
    exact (le_of_not_gt fun e => (run_cov reg a n).2 ih e).trans_lt (run_cov reg b n).1

/-- The property proved simultaneously for every pair at each width. -/
def Forced (reg : Reg Ω) (n : ℕ) :=
  ∀ a b, Width reg n a b → ∀ F : Finset Ω, (∀ x ∈ F, x ≤ run reg b n) →
    ∃ f, PosCopy a F f ∧ (∀ i ≤ n, f (run reg b i) = run reg a i) ∧
      ∀ x ∈ F, f x ≤ run reg a n

namespace Forced
variable (k : Forced reg n)
include k

theorem row (w : Width reg n a b) : Fact [a,b,run reg b (n+1)] 1 := by
  have e := run_cov reg b n
  refine (triple_iff w.lt ((run_ge reg _ _).trans_lt e.1)).mpr ?_
  intro F _ low
  obtain ⟨f,u,j,m⟩ := k a b w F (fun _ i => le_of_not_gt fun l => e.2 l (low _ i))
  exact ⟨f,u,j 0 (by omega),fun _ i => (m _ i).trans_lt ((run_mono reg w.lt.le _).trans_lt e.1)⟩

theorem trans (v : Width reg n a b) (w : Width reg n b c) : Width reg n a c := by
  have e := run_cov reg c n
  have ac := v.lt.trans w.lt
  refine ⟨_,e.1,(triple_iff ac ((run_ge reg _ _).trans_lt e.1)).mpr ?_⟩
  intro F _ low
  obtain ⟨f,s,t,m⟩ := k _ _ w F (fun _ i => le_of_not_gt fun r => e.2 r (low _ i))
  have lim (x) (i : x ∈ F.image f) : x ≤ run reg b n := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact m _ j
  obtain ⟨g,h,u,z⟩ := k _ _ v _ lim
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have fc : f c = b := t 0 (by omega)
  exact ⟨g ∘ f,posCopy_comp v.lt.le s sub h,by rw [Function.comp_apply,fc]; exact u 0 (by omega),
    fun _ i => (z _ (sub _ i)).trans_lt ((run_mono reg ac.le _).trans_lt e.1)⟩

theorem incoming (w : Width reg (n+1) a b) :
    Accum a (fun r => Width reg n r a) := by
  intro F low
  have first := k.row (w.mono (Nat.le_succ _))
  obtain ⟨z,t,h⟩ := w
  obtain ⟨ab,bz⟩ := triple_shape h
  let G := insert a (insert b (F ∪ (Finset.range (n+2)).image (run reg b)))
  have sub : F ⊆ G := by intro x i; simp [G,i]
  have ia : a ∈ G := by simp [G]
  have ib : b ∈ G := by simp [G]
  have ir (i) (u : i ≤ n+1) : run reg b i ∈ G := by
    have v := Finset.mem_image_of_mem (run reg b) (Finset.mem_range.mpr (show i < n+2 by omega))
    simp [G,v]
  have lim (x) (i : x ∈ G) : x < z := by
    simp only [G,Finset.mem_insert,Finset.mem_union] at i
    rcases i with i|i|i|i
    · exact i.trans_lt (ab.trans bz)
    · exact i.trans_lt bz
    · exact (low _ i).trans (ab.trans bz)
    obtain ⟨j,e,rfl⟩ := Finset.mem_image.mp i
    exact ((run_strict reg b).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp e))).trans_lt t
  obtain ⟨f,p,e,_⟩ := (triple_iff ab bz).mp h _ ib lim
  have next := p.2.2 [a,b,run reg b (n+1)] 1 (by simp [ia,ib,ir _ le_rfl]) first
  simp only [List.map_cons,List.map_nil,e] at next
  have bound : run reg a (n+1) ≤ f (run reg b (n+1)) :=
    run_le_of_map reg (fun i u => p.1 _ (ir i u.le) _ (ir (i+1) (by omega))
      (run_cov reg _ _).1) e.ge
  exact ⟨f a,(triple_shape next).1,
    fun _ i => (p.2.1 _ (sub i) (low _ i)).symm.trans_lt
      (p.1 _ (sub i) _ ia (low _ i)),_,(run_cov reg _ _).1.trans_le bound,next⟩

/-- A predecessor of a with precisely n points of room pins b with
at least n points of room as well. -/
theorem marker (w : Width reg (n+1) a b) (low : ∀ x ∈ F, x < a) :
    ∃ r < a, (∀ x ∈ F, x < r) ∧ Width reg n r a ∧
      ∀ y, ¬ Width reg (n+1) r y := by
  let S := {r | Width reg n r a ∧ ∀ x ∈ F, x < r}
  obtain ⟨x,_,u,t⟩ := k.incoming w F low
  have s : S.Nonempty := ⟨x,t,u⟩
  let r := wellFounded_lt.min S s
  have v : r ∈ S := wellFounded_lt.min_mem S _
  refine ⟨r,v.1.lt,v.2,v.1,?_⟩
  intro y h
  obtain ⟨y,l,q,j⟩ := k.incoming h _ v.2
  exact wellFounded_lt.not_lt_min S ⟨k.trans j v.1,q⟩ l

end Forced

theorem forced (reg : Reg Ω) (n : ℕ) : Forced reg n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b w F low
    have marks (i : ℕ) : ∃ r, i < n → r < a ∧ Fact [r,b,run reg b (i+1)] 1 ∧
        ∀ y, ¬Width reg (i+1) r y := by
      by_cases j : i < n
      · obtain ⟨r,l,_,v,q⟩ := (ih i j).marker (w.mono (Nat.succ_le_of_lt j)) (F:=∅) (by simp)
        exact ⟨r,fun _ => ⟨l,(ih i j).row ((ih i j).trans v (w.mono j.le)),q⟩⟩
      exact ⟨a,fun e => (j e).elim⟩
    choose r u using marks
    let G := F ∪ ((Finset.range n).image r ∪ (Finset.range (n+1)).image (run reg b))
    have sub : F ⊆ G := Finset.subset_union_left
    have ir (i) (j : i < n) : r i ∈ G := by
      have v := Finset.mem_image_of_mem r (Finset.mem_range.mpr j)
      simp [G,v]
    have ip (i) (j : i ≤ n) : run reg b i ∈ G := by
      have v := Finset.mem_image_of_mem (run reg b) (Finset.mem_range.mpr (Nat.lt_succ_of_le j))
      simp [G,v]
    have ib : b ∈ G := ip 0 (Nat.zero_le _)
    obtain ⟨z,t,h⟩ := w
    obtain ⟨ab,bz⟩ := triple_shape h
    have lim (x) (i : x ∈ G) : x < z := by
      simp only [G,Finset.mem_union] at i
      rcases i with i|i|i
      · exact (low _ i).trans_lt t
      · obtain ⟨j,y,rfl⟩ := Finset.mem_image.mp i
        exact (u _ (Finset.mem_range.mp y)).1.trans (ab.trans bz)
      obtain ⟨j,y,rfl⟩ := Finset.mem_image.mp i
      exact ((run_strict reg b).monotone (Nat.le_of_lt_succ (Finset.mem_range.mp y))).trans_lt t
    obtain ⟨f,k,e,_⟩ := (triple_iff ab bz).mp h _ ib lim
    have shift (i) (j : i ≤ n) : f (run reg b i) = run reg a i := by
      refine le_antisymm ?_ (run_le_of_map reg (fun v l =>
        k.1 _ (ip v (by omega)) _ (ip (v+1) (by omega)) (run_cov reg _ _).1) e.ge)
      cases i with
      | zero => exact e.le
      | succ i =>
        have m := Nat.lt_of_succ_le j
        obtain ⟨l,g,d⟩ := u i m
        have row := k.2.2 [r i,b,run reg b (i+1)] 1 (by simp [ir _ m,ib,ip _ j]) g
        simp only [List.map_cons,List.map_nil,e,k.2.1 _ (ir _ m) l] at row
        exact le_of_not_gt fun t => d a ⟨_,t,row⟩
    refine ⟨f,posCopy_mono_subset k sub,shift,?_⟩
    intro x i
    rcases (low _ i).lt_or_eq with l|l
    · exact ((k.1 _ (sub i) _ (ip n le_rfl) l).trans_eq (shift _ le_rfl)).le
    rw [l,shift _ le_rfl]

theorem Width.test (h : Width reg n a b) (low : ∀ x ∈ F, x ≤ run reg b n) :
    ∃ f, PosCopy a F f ∧ (∀ i ≤ n, f (run reg b i) = run reg a i) ∧
      ∀ x ∈ F, f x ≤ run reg a n :=
  forced reg n a b h F low

theorem Width.row (h : Width reg n a b) : Fact [a,b,run reg b (n+1)] 1 :=
  (forced reg n).row h

theorem Width.trans (v : Width reg n a b) (w : Width reg n b c) : Width reg n a c :=
  (forced reg n).trans v w

theorem Width.incoming (v : Width reg (n+1) a b) : Accum a (fun r => Width reg n r a) :=
  (forced reg n).incoming v

theorem Width.marker (v : Width reg (n+1) a b) (low : ∀ x ∈ F, x < a) :
    ∃ r < a, (∀ x ∈ F, x < r) ∧ Width reg n r a ∧ ∀ y, ¬Width reg (n+1) r y :=
  (forced reg n).marker v low

theorem width_iff : Width reg n a b ↔ Fact [a,b,run reg b (n+1)] 1 :=
  ⟨Width.row,fun h => ⟨_,(run_cov reg _ _).1,h⟩⟩

theorem pin_iff_width (reg : Reg Ω) : Pin a b ↔ Width reg 0 a b :=
  ⟨fun ⟨z,h⟩ => ⟨z,(triple_shape h).2,h⟩,Width.pin⟩

theorem double_iff_width (reg : Reg Ω) : Double a b ↔ Width reg 1 a b :=
  (double_iff reg).trans width_iff.symm

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.forced
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.trans
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Width.marker
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.width_iff
