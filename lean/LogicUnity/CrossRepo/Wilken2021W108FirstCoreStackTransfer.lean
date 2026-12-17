import LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
import LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing

namespace LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W106UnitSelectedHistorySuffix
open LogicUnity.CrossRepo.Wilken2021W107ActualReferencePruning
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W104MaximalDescentRebasing
open LogicUnity.CrossRepo.Wilken2021W38ScopedUniqueness
open LogicUnity.CrossRepo.Wilken2021W40ReferencePolicy
open LogicUnity.CrossRepo.Wilken2021W44CanonicalCallGuards
noncomputable section

theorem prune_eq_filter (z : O) {r : List Event} (S : r.Pairwise (fun a b => b.2 ≤ a.2)) :
    prune z r=r.filter (fun a => decide (a.2 ≤ z)) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨R,T⟩ := List.pairwise_cons.1 S
    by_cases lt : z < a.2
    · simp [prune,lt,lt.not_ge] at ih ⊢
      exact ih T
    · have A : a.2 ≤ z := le_of_not_gt lt
      have F : r.filter (fun a => decide (a.2 ≤ z))=r :=
        List.filter_eq_self.2 (fun b hb => decide_eq_true ((R b hb).trans A))
      simp [prune,lt,A,F]

theorem values_prune (z : O) (r : List Event) :
    values (prune z (compress r))=(values (compress r)).filter (fun a => decide (a ≤ z)) := by
  rw [prune_eq_filter z (compress_sorted _)]
  unfold values
  induction compress r with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a.2 ≤ z <;>
      simp [ha,List.reverse_cons,List.map_append,List.filter_append,ih]

private theorem ref_le_base {C : Block} {r : Stack C} (L : r.Legal) :
    ∀ a ∈ r.refs, a ≤ r.base := by
  induction r with
  | unit => simp [Stack.refs]
  | push t b ih =>
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact (ih L.1 a ha).trans L.2.2.1.le
    · simpa [Stack.base] using le_of_eq (List.mem_singleton.1 ha)

theorem filter_stack {C : Block} {r : Stack C} (L : r.Legal) (z : O) :
    ∃ t : Stack C, t.Legal ∧ Prunes z r t ∧
      t.refs=r.refs.filter (fun a => decide (a ≤ z)) := by
  induction r with
  | unit => exact ⟨.unit,L,.keep _,rfl⟩
  | push r a ih =>
    by_cases k : a ≤ z
    · refine ⟨.push r a,L,.keep _,Eq.symm (List.filter_eq_self.2 (fun b hb => ?_))⟩
      exact decide_eq_true ((ref_le_base L b hb).trans k)
    · obtain ⟨t,T,P,R⟩ := ih L.1
      exact ⟨t,T,.drop (lt_of_not_ge k) P,by simpa [Stack.refs,List.filter_append,k] using R⟩

theorem full_old_history (p : Grid) (r : List O) (j : ℕ) (len : r.length=j+1) :
    partialHistory (p++[r]) p.length (j-1)=historyAt 0 (p++[r]) := by
  have J : j-1+2 ≥ r.length := by omega
  have A : ((p++[r])[p.length]?).getD []=r := by simp
  rw [partialHistory,A,List.take_of_length_le J,historyAt_append]
  simp [historyAt]

theorem actual_transfer (p : Grid) (r : List O) (a : O) (j : ℕ)
    (len : r.length=j+1) (pos : 1 ≤ j)
    (nu : NuRegularRows (p++[r])) (ext : NuRegularRows ((p++[r])++[[a]]))
    (core : (initialSegment (p++[r])).1=0)
    (core' : (initialSegment ((p++[r])++[[a]])).1=0) :
    rs ((p++[r])++[[a]]) (p.length+2) 0 =
      (rs (p++[r]) (p.length+1) j).filter (fun b => decide (b ≤ tEnd a)) := by
  let g : Grid := p++[r]
  have lp : p.length < g.length := by simp [g]
  have row : rowAt g (p.length+1)=r := by simp [g,rowAt]
  obtain ⟨P,Z,_,R⟩ := actual_refs_pruned g nu p.length lp
  have X := R j pos (by rw [row,len]; omega)
  rw [Z core,List.nil_append,full_old_history p r j len] at X
  obtain ⟨Q,Y,B,_⟩ := actual_refs_pruned (g++[[a]]) ext g.length (by simp)
  have H : headArg (g++[[a]]) g.length=tEnd a := by simp [headArg,rowAt,headVal]
  have G : beforeHistory (g++[[a]]) g.length=historyAt 0 g := by simp [beforeHistory]
  rw [Y core',List.nil_append,H,G,values_prune,← X] at B
  simpa [g,List.length_append,List.length_singleton,Nat.add_assoc] using B
theorem actual_stack {C : Block} {s : Stack C} (legal : s.Legal)
    (p : Grid) (r : List O) (a : O) (j : ℕ)
    (len : r.length=j+1) (pos : 1 ≤ j)
    (nu : NuRegularRows (p++[r])) (ext : NuRegularRows ((p++[r])++[[a]]))
    (core : (initialSegment (p++[r])).1=0)
    (core' : (initialSegment ((p++[r])++[[a]])).1=0)
    (matchOld : s.refs=rs (p++[r]) (p.length+1) j) :
    ∃ t : Stack C, t.Legal ∧ Prunes (tEnd a) s t ∧
      t.refs=rs ((p++[r])++[[a]]) (p.length+2) 0 := by
  obtain ⟨t,T,P,E⟩ := filter_stack legal (tEnd a)
  refine ⟨t,T,P,?_⟩
  rw [E,matchOld,actual_transfer p r a j len pos nu ext core core']

theorem actual_transfer_length {C : Block} {s : Stack C} (legal : s.Legal)
    (p : Grid) (r : List O) (a : O) (j : ℕ)
    (len : r.length=j+1) (pos : 1 ≤ j)
    (nu : NuRegularRows (p++[r])) (ext : NuRegularRows ((p++[r])++[[a]]))
    (core : (initialSegment (p++[r])).1=0)
    (core' : (initialSegment ((p++[r])++[[a]])).1=0)
    (matchOld : s.refs=rs (p++[r]) (p.length+1) j)
    (inside : tEnd a < infOp s.base) :
    ∃ t : Stack C, t.Legal ∧ t.refs=rs ((p++[r])++[[a]]) (p.length+2) 0 ∧
      scopedLength (refScope s.bases) s.base (tEnd a) =
        scopedLength (refScope t.bases) t.base (tEnd a) := by
  obtain ⟨t,T,P,E⟩ := actual_stack legal p r a j len pos nu ext core core' matchOld
  exact ⟨t,T,E,prune_length legal inside P⟩

end
end LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
open LogicUnity.CrossRepo.Wilken2021W108FirstCoreStackTransfer
#print axioms prune_eq_filter
#print axioms actual_transfer
#print axioms actual_stack
#print axioms actual_transfer_length
