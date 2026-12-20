import LogicUnity.CrossRepo.ImageCoreCofinalLiftFreeRunLoss

/-!
# Ordering the two outcomes of a width test on a forest

Suppose the width-n ancestors of a vertex are still ancestors at
width n of every intervening ancestor. One can then assign a
natural number to each vertex so that the numbers strictly decrease
along the width-n edges and strictly increase along all remaining
reach edges. The key case, width one, always has this property on
the free entries of a generated diagram.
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


def NestedWidth (reg : Reg Ω) (G : Finset Ω) (n : ℕ) :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, x < y → Desc y z → Width reg n x z → Width reg n x y

structure WidthRanks (reg : Reg Ω) (G : Finset Ω) (n : ℕ) (w : Ω → ℕ) : Prop where
  pos : ∀ x ∈ G, n < w x
  down : ∀ x ∈ G, ∀ y ∈ G, Desc x y → Width reg n x y → w y < w x
  up : ∀ x ∈ G, ∀ y ∈ G, Desc x y → ¬ Width reg n x y → w x < w y

variable {reg : Reg Ω} {w : Ω → ℕ} {B : Ω → Ω} {i : Ω → ℕ}

theorem NestedWidth.of_lower
    (v : ∀ x ∈ G, ∀ y ∈ G, Desc x y → Width reg n x y) : NestedWidth reg G (n+1) :=
  fun _ _ _ j _ k u r h => h.tree_step (v _ j _ k r) u

theorem Generated.nested_one (t : Generated reg d G) (sep : Separates d Set.univ)
    (s : FreeRuns reg G B i) : NestedWidth reg (G.image B) 1 := by
  apply NestedWidth.of_lower
  intro x j y k p
  obtain ⟨a,l,rfl⟩ := Finset.mem_image.mp j
  obtain ⟨b,u,rfl⟩ := Finset.mem_image.mp k
  exact (pin_iff_width reg).mp (pin_of_blank sep (t.high _ (s.mem _ l)) p.1
    (cov_step reg _) p.2 ((t.blank (s.mem _ u)).mp (s.free _ u)))

theorem WidthRanks.between (t : WidthRanks reg G n w)
    (v : NestedWidth reg (insert z G) n) (j : x ∈ G) (k : y ∈ G)
    (xz : Desc x z) (yz : Desc y z) (p : ¬Width reg n x z) (r : Width reg n y z) :
    w x < w y := by
  rcases lt_trichotomy x y with l|l|l
  · exact t.up _ j _ k ⟨l,xz.2.trim l.le yz.1.le⟩ (fun q => p (q.trans r))
  · exact (p (l.symm ▸ r)).elim
  exact t.down _ k _ j ⟨l,yz.2.trim l.le xz.1.le⟩ (v _ (Finset.mem_insert_of_mem k)
    _ (Finset.mem_insert_of_mem j) _ (Finset.mem_insert_self _ _) l xz r)

theorem WidthRanks.extend (t : WidthRanks reg G n w)
    (v : NestedWidth reg (insert z G) n) (top : ∀ x ∈ G, x < z) :
    ∃ h, WidthRanks reg (insert z G) n h := by
  classical
  let A := G.filter (fun x => Desc x z ∧ ¬ Width reg n x z)
  let r := max n (A.sup w)
  let h x := if x = z then 2*r + 2 else 2*w x + 1
  have old (x) (j : x ∈ G) : h x = 2*w x + 1 := if_neg (top _ j).ne
  have new : h z = 2*r + 2 := if_pos rfl
  have ne (x) (m : x ∈ insert z G) (y) (l : y ∈ insert z G) (p : Desc x y) : x ∈ G := by
    rcases Finset.mem_insert.mp m with e|e
    · have u : y ≤ z := (Finset.mem_insert.mp l).elim Eq.le (fun j => (top _ j).le)
      exact (p.1.not_ge (u.trans_eq e.symm)).elim
    exact e
  refine ⟨h,?_,?_,?_⟩
  · intro x j
    rcases Finset.mem_insert.mp j with e|e
    · rw [e,new];unfold r;omega
    rw [old _ e];have := t.pos _ e;omega
  · intro x j y k p q
    have m := ne _ j _ k p
    rw [old _ m]
    rcases Finset.mem_insert.mp k with e|e
    · subst y
      rw [new]
      have a : A.sup w ≤ w x - 1 := by
        apply Finset.sup_le
        intro u l
        obtain ⟨i,u',w'⟩ := Finset.mem_filter.mp l
        have := t.between v i m u' p w' q
        omega
      have := t.pos _ m
      unfold r;omega
    rw [old _ e]
    have := t.down _ m _ e p q
    omega
  intro x j y k p q
  have m := ne _ j _ k p
  rw [old _ m]
  rcases Finset.mem_insert.mp k with e|e
  · subst y
    rw [new]
    have a : w x ≤ A.sup w := Finset.le_sup (Finset.mem_filter.mpr ⟨m,p,q⟩)
    unfold r;omega
  rw [old _ e]
  have := t.up _ m _ e p q
  omega

theorem NestedWidth.ranks (v : NestedWidth reg G n) : ∃ w, WidthRanks reg G n w := by
  induction G using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by constructor <;> simp⟩
  | insert z G h ih =>
    obtain ⟨w,t⟩ := ih (fun _ i _ j _ k => v _ (Finset.mem_insert_of_mem i)
      _ (Finset.mem_insert_of_mem j) _ (Finset.mem_insert_of_mem k))
    exact t.extend v h


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.nested_one
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.WidthRanks.between
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NestedWidth.ranks
