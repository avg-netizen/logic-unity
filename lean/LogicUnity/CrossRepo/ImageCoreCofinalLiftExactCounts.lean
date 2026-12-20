import LogicUnity.CrossRepo.ImageCoreCofinalLiftSprays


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
# Every finite number of roofs occurs exactly

In each prescribed tail below the positive core, take the first head
attaining n roofs. A pair with this head can have at most n roofs
even in the entire ambient order. A further roof below the core would
reflect n shorter ones, and a roof above it is equivalent to the core
itself. The first heads form a strictly increasing sequence.
-/

theorem Many.earlier (v : Many F b d (n+1) x) (low : ∀ t ∈ F, t ≤ b) :
    ∃ a < x, Many F b d n a := by
  obtain ⟨u,_,q,_,w,t⟩ := v
  obtain ⟨e,h⟩ := w n (by omega)
  exact many_earlier h e.2.1.le low u (q:=q)
    (fun i k => ⟨t _ _ k (by omega),(w _ (by omega)).1.2.2,(w _ (by omega)).2⟩)
    (fun _ _ l _ => t _ _ l (by omega))

theorem Earliest.strict (u : Earliest F b d n a) (v : Many F b d (n+1) x)
    (low : ∀ t ∈ F, t ≤ b) : a < x := by
  obtain ⟨r,e,w⟩ := v.earlier low
  exact (u.2 _ w).trans_lt e

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Earliest.roof_lt (m : Earliest F b D n a) (low : ∀ t ∈ F, t ≤ b)
    (u : Inside F b D x) (v : x ≤ a) (h : Fact [x,y,z] 1) : z < D := by
  by_contra! e
  have s := (least_blocks reg).stopped reg
  have yd : y < D := by
    by_contra! dy
    exact s _ u.2.1 ((triple h).trim u.2.1.le dy)
  have r : Reach D z := ⟨e,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  have t := low_type (F:={x,y}) s (by simp [u.2.1,yd]) r e le_rfl
  have j : TerminalType {x,y} z [x,y] 1 := ⟨by simp,h⟩
  rw [t] at j
  exact m.clear reg low u v _ j.2

/-- A certificate for the exact number of roofs, expressed without
any local segment bound on the upper estimate. -/
def ExactCount (x y : Ω) (n : ℕ) :=
  (∃ q : ℕ → Ω, (∀ i < n, Fact [x,y,q i] 1) ∧
    ∀ i j, i < j → j < n → q i < q j) ∧
  ¬∃ q : ℕ → Ω, (∀ i < n+1, Fact [x,y,q i] 1) ∧
    ∀ i j, i < j → j < n+1 → q i < q j

theorem tests_empty (x d : Ω) : Tests ∅ d x := by
  intro xs l w
  have e : xs = [] := List.eq_nil_iff_forall_not_mem.mpr (fun _ i => Finset.notMem_empty _ (w.1 _ i))
  have t := (fact_shape w.2).2
  simp [e] at t
  omega

theorem Earliest.exact (m : Earliest ∅ b D n a) (np : 0 < n) :
    ∃ y, a < y ∧ y < D ∧ ExactCount a y n := by
  obtain ⟨u,y,q,iy,w,t⟩ := m.1
  have e := (triple_shape (w _ np).2).1
  refine ⟨y,e,iy.2.1,⟨q,fun i l => (w _ l).2,t⟩,?_⟩
  rintro ⟨g,h,v⟩
  have k : Many ∅ b D (n+1) a := by
    refine ⟨u,y,g,iy,?_,v⟩
    intro i l
    have s := h i l
    exact ⟨⟨(u.1.trans e).trans (triple_shape s).2,
      m.roof_lt reg (by simp) u le_rfl s,tests_empty _ _⟩,s⟩
  exact lt_irrefl _ (m.strict k (by simp))

theorem exact_counts (v : b < D) :
    ∃ a : ℕ → Ω, StrictMono a ∧ ∀ n, b < a n ∧ a n < D ∧
      ∃ y, a n < y ∧ y < D ∧ ExactCount (a n) y (n+1) := by
  choose a t using fun n => exists_earliest reg (n+1) (F:=∅) (by simp) v
  exact ⟨a,strictMono_nat_of_lt_succ (fun n => (t n).strict (t (n+1)).1 (by simp)),
    fun n => ⟨(t n).1.1.1,(t n).1.1.2.1,(t n).exact reg (by omega)⟩⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Earliest.roof_lt
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Earliest.exact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.exact_counts
