import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitExtensions

/-!
# Root signs in a coherent limit

There is a fixed extra triple. Its pivot is either an old
pin gaining positive width, or a new pin forcing a single
old failed test at every ancestor.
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

open Filter
variable {U : Ultrafilter (Ω → Ω)}

theorem Coherent.root (h : Coherent d U) (s : Sparse d)
    (sub : ∀ y ∈ xs, y ∈ G) (hd : xs.head? = some d) (v : ExtraSign U xs l) :
    ∃ y ∈ G, ∃ z ∈ G, ExtraSign U [d,y,z] 1 := by
  obtain ⟨f,⟨k,_⟩,r,t⟩ := ((h G).and ((h.realize G).and v.2)).exists
  have a : RootExtra d G f := ⟨xs,l,sub,hd,t,v.1⟩
  obtain ⟨y,i,z,j,p,q⟩ := a.triple s k
  have m := sub d (List.mem_of_head? hd)
  exact ⟨y,i,z,j,q,(r [d,y,z] 1 (by simp [m,i,j])).mp p⟩

def TraceGain (d y : Ω) (U : Ultrafilter (Ω → Ω)) :=
  ∃ A, ToPivot d y A ∧ Through A (A.erase y) ∧ ¬ Echo d A (A.erase y) ∧
    ∀ᶠ f in U.toFilter, ∀ x, x = f d ∨ Pin x (f d) → Echo x A (A.erase y)

theorem Coherent.gain (reg : Reg Ω) (h : Coherent d U)
    (s : Cut d) (r : Reach d y) (dy : d < y) (no : ¬Pin d y)
    (v : ∀ᶠ f in U.toFilter, Pin (f d) (f y)) : TraceGain d y U := by
  obtain ⟨A,t,k,j⟩ := missing_pin reg s dy no
  refine ⟨A,t,k r,j,((h (insert d A)).and v).mono ?_⟩
  rintro f ⟨a,p⟩ x u
  exact echo_of_positive a.1 (u.elim Eq.le (fun e => e.lt.le)) (Finset.mem_insert_self ..)
    (Finset.subset_insert ..) t.1 t.2 (u.elim (fun e => e.symm ▸ p) (fun e => e.trans p))

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem Coherent.triple (h : Coherent D U) (v : ExtraSign U [D,y,z] 1) :
    (Pin D y ∧ ∀ᶠ f in U.toFilter, Width reg 1 (f D) (f y)) ∨
      (¬Pin D y ∧ TraceGain D y U) := by
  have dy := (List.pairwise_cons.mp (h.shape v.2).1).1 y (by simp)
  have t : ∀ᶠ f in U.toFilter, Fact [f D,f y,f z] 1 := v.2
  by_cases p : Pin D y
  · let G : Finset Ω := {y,z}
    let H := G ∪ G.image (stepUp reg)
    refine .inl ⟨p,((h H).and t).mono ?_⟩
    rintro f ⟨k,u⟩
    have m := keeps_gaps reg (G:=G) Finset.subset_union_left Finset.subset_union_right k.1
    have no : ¬ f y ⋖ f z := fun e => v.1 (p.at_succ (m y (by simp [G]) z (by simp [G]) e))
    have c := cov_step reg (f y)
    have a := (triple_shape u).2
    have gt := (le_of_not_gt fun l => c.2 a l).lt_of_ne (fun l => no (l ▸ c))
    exact ⟨f z,gt,u⟩
  have r : Reach D y := ⟨dy.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  exact .inr ⟨p,h.gain reg (cut_of_stopped ((least_blocks reg).stopped reg)) r dy p
    (t.mono fun _ u => ⟨_,u⟩)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.root
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.gain
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.triple

