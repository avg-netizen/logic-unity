import LogicUnity.CrossRepo.ImageCoreExchangeChain

/-!
# The reverse loss occurs locally or at an earlier unit step

Work below the first escaping roof of any head below the original cut.
The cut can be the supremum of the replies. The later cut used for
the sign matrix plays no role here.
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
variable {U V W : List Ω} {s t o : Ω}


def CleanAbove (c d : Ω) : Prop :=
  ∀ z, c < z → z < d → ∀ p < c, ¬ EscapeAt z p

theorem first_over_cut (h : EscapeAt d p) (v : p < c) (w : c < d) :
    ∃ z, c < z ∧ z ≤ d ∧ CleanAbove c z ∧ ∃ a < c, EscapeAt z a := by
  let T := {z | c < z ∧ ∃ a < c, EscapeAt z a}
  have i : d ∈ T := ⟨w,p,v,h⟩
  let z := wellFounded_lt.min T ⟨_,i⟩
  have m : z ∈ T := wellFounded_lt.min_mem _ _
  exact ⟨z,m.1,wellFounded_lt.min_le i,fun y u k a l r =>
    wellFounded_lt.not_lt_min T (show y ∈ T from ⟨u,a,l,r⟩) k,m.2⟩

theorem LostOn.long (u : LostOn a b d f xs n) (h : StrictMono f) : n+2 ≤ xs.length := by
  by_contra! k
  apply u.2.2.2
  apply (fact_iff_shape_of_len_lt (by simpa using k)).mpr
  exact (shape_map_iff_of_strictMonoOn (F:=xs.toFinset) (h:=f)
    (fun _ _ _ _ i => h i) (fun _ i => List.mem_toFinset.mpr i)).mp (fact_shape u.2.2.1)

variable (reg : Reg Ω)

/-- The old row is true at the successor that kills its shifted version.
The shifted row is still true at the predecessor. -/
def StepDefect (a b c d : Ω) (f : Ω → Ω) : Prop :=
  ∃ (xs : List Ω) (l : ℕ) (t z : Ω),
    t ⋖ z ∧ c ≤ t ∧ z < d ∧ UnitLoss reg c t ∧ Cut t ∧ Cut z ∧
    (∀ x ∈ xs, x < c) ∧ (∃ x ∈ xs, a ≤ x ∧ x < b ∧ x < f x) ∧
    Fact (xs ++ [z]) l ∧ Vanishes c z (xs.map f) l

theorem LostOn.localize (s : IntervalShift a t b f) (v : b ≤ c) (k : Cut c)
    (w : CleanAbove c d) (u : LostOn a b d f xs n) :
    (∃ ys, LostOn a b (stepUp reg c) f ys n) ∨ StepDefect reg a b c d f := by
  have long := u.long s.strict
  obtain ⟨x,i,ax,xb,xf⟩ := u.2.1
  have xc := xb.trans_le v
  have lo := k u.2.2.1 long ⟨_,i,xc⟩
  have ne := List.ne_nil_of_length_pos (show 0 < xs.length by omega)
  let z := xs.getLast ne
  let V := xs.dropLast
  have eq : V ++ [z] = xs := List.dropLast_append_getLast ne
  have zd := u.1 z (List.getLast_mem ne)
  have old : Fact (V ++ [z]) n := eq.symm ▸ u.2.2.1
  rcases le_or_gt z c with j|j
  · left
    refine ⟨xs,?_,u.2⟩
    intro y i
    rw [←eq] at i
    rcases List.mem_append.mp i with h|h
    · exact (lo _ h).trans (cov_step reg c).1
    exact (List.mem_singleton.mp h).trans_lt (j.trans_lt (cov_step reg c).1)
  have m : x ∈ V := (List.mem_append.mp (eq.symm ▸ i : x ∈ V ++ [z])).resolve_right
    (fun e => (xc.trans j).ne (List.mem_singleton.mp e))
  have fx : ∀ y, c ≤ y → f y = y := fun y l => s.fixed y (.inr (v.trans l))
  have off : ¬Fact (V.map f ++ [z]) n := by
    have tmp := u.2.2.2
    rwa [←eq,List.map_append,List.map_singleton,fx _ j.le] at tmp
  by_cases h : Fact (V.map f ++ [c]) n
  · right
    have low : ∀ y ∈ V.map f, y < c := by
      intro y r
      obtain ⟨o,i,rfl⟩ := List.mem_map.mp r
      exact (s.strict (lo _ i)).trans_eq (fx _ le_rfl)
    obtain ⟨y,cy,yz,l⟩ := first_vanish reg k low le_rfl j.le h off
    have nn : V.map f ≠ [] := List.ne_nil_of_mem (List.mem_map_of_mem (f:=f) m)
    let p := (V.map f).head nn
    have hd : (V.map f).head? = some p := List.head?_eq_some_head nn
    obtain h|⟨r,i,e,t,s₁,s₂⟩ := l.cases reg hd k
    · exact (w _ cy (yz.trans_lt zd) p (low _ (List.mem_of_head? hd)) h.1).elim
    exact ⟨V,n,r,y,i,e,yz.trans_lt zd,t,s₁,s₂,lo,⟨x,m,ax,xb,xf⟩,
      Cut.descend reg k cy.le yz lo old,l⟩
  left
  refine ⟨V ++ [c],?_,⟨x,List.mem_append_left _ m,ax,xb,xf⟩,
    Cut.descend reg k le_rfl j.le lo old,?_⟩
  · intro y i
    rcases List.mem_append.mp i with e|e
    · exact (lo _ e).trans (cov_step reg c).1
    exact (List.mem_singleton.mp e).trans_lt (cov_step reg c).1
  rwa [List.map_append,List.map_singleton,fx _ le_rfl]


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_over_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LostOn.long
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.LostOn.localize
