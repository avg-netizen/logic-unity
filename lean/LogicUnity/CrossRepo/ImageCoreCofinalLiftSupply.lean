import LogicUnity.CrossRepo.ImageCoreCofinalLiftAnchors
import LogicUnity.CrossRepo.ImageCoreCofinalLiftWide

/-!
# Sparse chains in every tail below the positive core

For every finite ordered index set, a single pivot below D receives
pins from that many sparse heads in any prescribed tail. Their
successors are still below D and pass every prescribed positive
terminal test. Any two of the heads are comparable by pinning.
The high input can be taken at signed core points.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem high_chain (G : Finset Ω) :
    ∃ (q : Ω → Ω) (z w : Ω), D < z ∧ z < w ∧ CoreI z ∧
      (∀ x ∈ G, D < q x ∧ CoreI (q x) ∧ Fact [q x,z,w] 1) ∧
      ∀ x ∈ G, ∀ y ∈ G, x < y → q x < q y := by
  obtain ⟨p,e,k,t⟩ := shifted_cores reg ℕ (Iio_leastPosCoreI_countable reg)
  have mono : StrictMono (fun n => p n 0) := fun _ _ u => (t _ _ u).lt 0
  have high (n : ℕ) : D < p n 0 := e.trans_le (mono.monotone (Nat.zero_le _))
  let j := G.card+1
  have succ : (0 : ℕ) < 1 := by decide
  refine ⟨fun x => p (place G x) 0,p j 0,p j 1,high j,(t 0 j (Nat.zero_lt_succ _)).right.strict succ,
    k j,fun x _ => ⟨high _,k _,?_⟩,fun _ i _ _ b => mono (place_strict i b)⟩
  exact (t _ j (Nat.lt_succ_of_le (place_le G x))).triple succ

/-- A coordinate table for an arbitrary finite ordered set. -/
structure Supply (F G : Finset Ω) (b d : Ω) (p : Ω → Ω) : Prop where
  strict : ∀ x ∈ G, ∀ y ∈ G, x < y → p x < p y
  sparse : ∀ x ∈ G, Sparse (p x)
  active : ∀ x ∈ G, ∀ y, ¬ y ⋖ p x
  chain : ∀ x ∈ G, ∀ y ∈ G, x < y → Pin (p x) (p y)
  low : ∀ x ∈ G, b < p x
  upper : ∀ x ∈ G, stepUp reg (p x) < d
  test : ∀ x ∈ G, Tests F d (p x) ∧ Tests F d (stepUp reg (p x))

theorem supply (G : Finset Ω) (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ p, Supply reg F G b D p := by
  classical
  obtain ⟨q,z,w,dz,zw,_,m,mono⟩ := high_chain reg G
  let H := insert z (insert w (G.image q))
  have iz : z ∈ H := by simp [H]
  have iw : w ∈ H := by simp [H]
  have iq (x) (i : x ∈ G) : q x ∈ H := by simp [H,Finset.mem_image_of_mem q i]
  have high (x) (i : x ∈ H) : D ≤ x := by
    rcases Finset.mem_insert.mp i with e|e
    · exact dz.le.trans_eq e.symm
    rcases Finset.mem_insert.mp e with j|j
    · exact (dz.trans zw).le.trans_eq j.symm
    obtain ⟨y,t,rfl⟩ := Finset.mem_image.mp j
    exact (m _ t).1.le
  obtain ⟨a,da,ba,scr⟩ := ((least_blocks reg).stopped reg).screen bd low
  obtain ⟨f,v,r,t⟩ := screened_positive reg low high da
  let u (x) := f (q x)
  have p0 (x) (i : x ∈ G) : Pin (u x) (f z) := ⟨f w,v.2.2 [q x,z,w] 1
    (by simp [iz,iw,iq x i]) (m x i).2.2⟩
  obtain ⟨g,s⟩ := exact_sparse {a} (G.image u)
  have sub (x) (i : x ∈ G) := Finset.mem_image_of_mem u i
  let p := g ∘ u
  have pin (x) (i : x ∈ G) : Pin (p x) (f z) := by
    rcases s.below _ (sub x i) with e|e
    · rw [show p x = u x from e]; exact p0 _ i
    exact e.trans (p0 _ i)
  have pos (x) (i : x ∈ G) : a < p x :=
    s.above _ (sub x i) _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)) (r _ (iq _ i)).1
  have inc (x) (i : x ∈ G) (y) (j : y ∈ G) (l : x < y) : p x < p y :=
    s.strict _ (sub _ i) _ (sub _ j) (v.1 _ (iq _ i) _ (iq _ j) (mono _ i _ j l))
  have next (x) (i : x ∈ G) : stepUp reg (p x) ≤ f z :=
    le_of_not_gt fun u => (cov_step reg _).2 (pin _ i).lt u
  refine ⟨p,inc,fun _ i => s.sparse _ (sub _ i),fun _ i => (pin _ i).no_prev,
    fun _ i _ j l => (pin _ i).tree (pin _ j) (inc _ i _ j l),fun _ i => ba.trans_lt (pos _ i),
    fun _ i => (next _ i).trans_lt (r _ iz).2,?_⟩
  intro x i
  have tests : Tests F D (p x) := fun _ _ h => (pin _ i).terminal (fun _ j =>
    (scr _ j).1.trans_lt (pos _ i)) (t _ iz _ _ h)
  have k := (pin _ i).reach.trim (cov_step reg _).1.le (next _ i)
  exact ⟨tests,fun xs l h => ⟨h.1,lift_fact k (tests xs l h).2⟩⟩

theorem wide_below (low : ∀ x ∈ F, x < D) (bd : b < D) :
    ∃ a p q c, b < a ∧ a < p ∧ p < q ∧ q < c ∧ c < D ∧ Fact [a,p,c] 1 ∧
      ¬Sparse a ∧ Tests F D a ∧ Tests F D p ∧ Tests F D q ∧ Tests F D c := by
  obtain ⟨a,p,c,u,_,h,gap⟩ := wide_high reg
  obtain ⟨ap,pc⟩ := triple_shape h
  obtain ⟨q,pq,l⟩ := first_successor pc
  have qc := l.lt_of_ne (fun e => gap (e ▸ pq))
  let G : Finset Ω := {a,p,q,c}
  have ma : a ∈ G := by simp [G]
  have mp : p ∈ G := by simp [G]
  have mq : q ∈ G := by simp [G]
  have mc : c ∈ G := by simp [G]
  have hi (x) (i : x ∈ G) : D ≤ x := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with j|j|j|j <;> rw [j]
    exacts [u,u.trans ap.le,u.trans (ap.trans pq.1).le,u.trans (ap.trans pc).le]
  obtain ⟨f,k,t,v⟩ := screened_positive reg low hi bd
  have e : Fact [f a,f p,f c] 1 := k.2.2 [a,p,c] 1 (by simp [ma,mp,mc]) h
  have x := k.1 _ mp _ mq pq.1
  have y := k.1 _ mq _ mc qc
  exact ⟨_,_,_,_,(t _ ma).1,k.1 _ ma _ mp ap,x,y,(t _ mc).2,e,
    fun s => (s.triple_covBy e).2 x y,v _ ma,v _ mp,v _ mq,v _ mc⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.high_chain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.supply
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.wide_below
