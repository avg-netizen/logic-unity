import LogicUnity.Lanes.AstraA8.WideExcess
import LogicUnity.Lanes.AstraA.Named

namespace LogicUnity.Lanes.AstraA8.Wide.Excess
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves
open RawRelativeClosure RawStableFrontier RawStableSweep Relation
open LogicUnity.Lanes.AstraA
variable {P Q : Pat}

def initChild : Pat := Named.init.dropLast ++
    [([3,5,6,7,8],2),([3,5,6,7,8,9],2)]

theorem init_valid : Valid Named.init := valid_iff_syntax.mpr (by decide)

theorem init_call : rawStep Named.init 0=some initChild := by decide

theorem init_child_trace : trace initChild=[(4,1),(6,2),(6,2)] := by decide

theorem init_prefix_trace : trace Named.init.dropLast=[(4,1),(6,2)] := by decide

theorem init_child_valid : Valid initChild := raw_call_valid init_valid init_call

theorem init_child_stable : Stable initChild :=
  M_stabilizes init_valid (by decide : M Named.init=some initChild)

theorem init_only (go : StepR rawStep Q Named.init) : Q=initChild := by
  obtain ⟨j,h⟩ := go
  have cs := Named.named_cases.2
  by_cases z : j=0
  · subst j; exact Option.some.inj (h.symm.trans init_call)
  simp [rawStep,cs,z] at h

theorem init_rank_iff : Ranked Named.init ↔ Ranked initChild := by
  constructor
  · intro r
    exact (ranked_iff_acc init_child_valid).mpr
      (((ranked_iff_acc init_valid).mp r).inv ⟨0,init_call⟩)
  · rintro ⟨x,h⟩
    exact ⟨x,.trans Named.named_cases.2 (by decide) h⟩

theorem trace_under_except {T : List (ℕ×ℕ)} (v : Valid P)
    (past : ∀ Z, Z<+:P → Z≠P → trace Z ⊆ T)
    (first : ∀ Z, StepR rawStep Z P → trace Z ⊆ T)
    (u : Under P Q) : Q=P ∨ trace Q ⊆ T := by
  induction u with
  | self => exact .inl rfl
  | @pre Y Z under sub _ ih =>
    rcases ih with eq|safe
    · subst Y
      by_cases e : Z=P
      · exact .inl e
      exact .inr (past _ sub e)
    exact .inr (fun _ m=>safe (trace_subset sub.subset m))
  | @step Y Z under go ih =>
    rcases ih with eq|safe
    · subst Y
      exact .inr (first _ go)
    exact .inr (fun _ m=>safe (trace_step (trace_under v under).1 go m))

/-- Only the initial caller has excess width eight. Neither a proper prefix
nor an actual recursive call can retain an eight-entry, step-three row. -/
theorem init_below (u : Under Named.init Q) (ne : Q≠Named.init) :
    trace Q ⊆ [(4,1),(6,2)] := by
  refine (trace_under_except init_valid ?_ ?_ u).resolve_left ne
  · intro Z p neq
    have l : Z.length<Named.init.length :=
      lt_of_le_of_ne p.length_le (fun e=>neq (p.eq_of_length e))
    have sub : Z<+:Named.init.dropLast :=
      List.prefix_of_prefix_length_le p (List.dropLast_prefix _) (by rw [List.length_dropLast];omega)
    rw [←init_prefix_trace]
    exact trace_subset sub.subset
  · intro Z go
    rw [init_only go,init_child_trace]
    intro x m
    simpa using m

/-- A rank proof of the named initial pattern need only treat transient
frontier tapes under its literal child with this two-shape excess alphabet. -/
theorem init_ranked_of_small_excess
    (h : ∀ Q, Under initChild Q → Valid Q → Stable Q → Raw.case Q=.M →
      trace Q ⊆ [(4,1),(6,2)] → Ranked Q.dropLast → Ranked Q) :
    Ranked Named.init := by
  apply init_rank_iff.mpr
  apply ranked_of_under init_child_valid init_child_stable
  intro Q u v s c r
  have sub := (trace_under init_child_valid u).2
  rw [init_child_trace] at sub
  exact h Q u v s c (fun _ m=>by simpa using sub m) r

#print axioms init_valid
#print axioms init_call
#print axioms init_child_trace
#print axioms init_prefix_trace
#print axioms init_child_valid
#print axioms init_child_stable
#print axioms init_only
#print axioms init_rank_iff
#print axioms trace_under_except
#print axioms init_below
#print axioms init_ranked_of_small_excess

theorem init_large_rows_balanced {r : Row×ℕ} (u : Under Named.init Q) (ne : Q≠Named.init)
    (m : r∈Q) (large : 8≤r.1.length) : r.1.length≤2*r.2+1 := by
  by_contra! bad
  have found : (r.1.length,r.2)∈trace Q :=
    List.mem_filterMap.mpr ⟨r,m,if_pos bad⟩
  have x := init_below u ne found
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at x
  omega

/-- The seven-row boundary example of A-R805 is an independent target.
It cannot be reached from the named pattern, even allowing prefix steps. -/
def outside805 : Pat :=
  [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),
   ([0,1,2,3,4,5],3),([0,1,2,5,6],2),
   ([0,1,2,3,4,5,6,7],3),([3,4,5,7,8],2)]

theorem outside805_separate : ¬ Under Named.init outside805 := by
  intro u
  have bad := init_large_rows_balanced
    (r:=([0,1,2,3,4,5,6,7],3)) u (by decide) (by decide) (by decide)
  norm_num at bad

#print axioms init_large_rows_balanced
#print axioms outside805_separate


/-- A high-step caller below p_init never uses its full number of name slots.
Large arity can still grow, but it must come from a balanced shape. -/
theorem init_large_step_fewer_slots {r : Row×ℕ} (u : Under Named.init Q) (ne : Q≠Named.init)
    (m : r∈Q) (step : 3≤r.2) : arity r<r.2 := by
  by_cases l : 8≤r.1.length
  · have size := init_large_rows_balanced u ne m l
    unfold arity
    omega
  unfold arity
  omega

#print axioms init_large_step_fewer_slots

end LogicUnity.Lanes.AstraA8.Wide.Excess

