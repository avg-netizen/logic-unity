import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaAny
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal

/-- Restricted isolated shell. A row is entirely high, or an
ordinary native successor. Neither native limits nor mixed
low-header M rows are allowed. -/
inductive LeafHigh : Row×ℕ→Prop
  | high {r : Row×ℕ} : High r.1→LeafHigh r
  | leaf {z : Row} : z.length=2→High z→LeafHigh ([0,1,2]++z,2)

def LeafHighBody (D : Pat) : Prop := ∀ r∈D,LeafHigh r

theorem LeafHigh.shell {r : Row×ℕ} (h : LeafHigh r) : Shell r := by
  cases h with
  | high h=>exact .high h
  | leaf l h=>exact .root l h
theorem LeafHighBody.isolated {D : Pat} (h : LeafHighBody D) : Isolated D := fun r m=>(h r m).shell

theorem leafHigh_leaf {i : ℕ} (lo : 3≤ i) : LeafHigh (nodeRow 0 i) := by
  change LeafHigh ([0,1,2]++[i,i+1],2)
  apply LeafHigh.leaf (by simp)
  intro x m
  simp at m
  rcases m with rfl|rfl <;> omega

theorem shadowBody_high (P : Pat) : LeafHighBody (shadowBody P) := by
  intro r m
  rcases List.mem_append.mp m with l|hm
  · simp at l
    rcases l with rfl|rfl <;> exact leafHigh_leaf (by decide)
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    apply LeafHigh.high
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    omega

theorem high_rel {t : Row×ℕ} {i : ℕ} (u : RowAt i t) (ht : High t.1)
    {x y : Row} (rel : List.Forall₂ (fun a b=>apEntry t.1 t.2 a=some b) x y) (hx : High x) :
    High y := by
  induction rel with
  | nil => intro x m;contradiction
  | @cons x y xs ys xy rel ih =>
    intro z m
    rcases List.mem_cons.mp m with rfl|hm
    · exact sends_high u ht (hx _ (by simp)) xy
    · exact ih (fun z m=>hx z (by simp [m])) z hm

theorem remap_leafHigh {t s r : Row×ℕ} {i : ℕ} (u : RowAt i t) (ht : High t.1)
    (hs : LeafHigh s) (e : remap t s=some r) : LeafHigh r := by
  cases hs with
  | high hh =>
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp e
    exact .high (high_rel u ht (ap_rel hz) hh)
  | @leaf z len hh =>
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp e
    unfold ap at hw
    split at hw
    · contradiction
    have h0 := keep_low u ht (by decide : 0<3)
    have h1 := keep_low u ht (by decide : 1<3)
    have h2 := keep_low u ht (by decide : 2<3)
    change optMap _ (0::1::2::z)=some w at hw
    cases q : optMap (apEntry t.1 t.2) z with
    | none => simp [optMap,h0,h1,h2,q] at hw
    | some y =>
      have out : [0,1,2]++y=w := by simpa [optMap,h0,h1,h2,q] using hw
      subst w
      have rel := optMap_rel _ q
      exact .leaf (rel.length_eq.symm.trans len) (high_rel u ht rel hh)

theorem compBlock_high {r : Row×ℕ} (hi : High r.1) (i : ℕ) (lo : 3≤ i)
    (S : Row) (hs : High S) : ∀ t∈compBlock r i S,High t.1 := by
  have gen (T : Row) (ht : High T) (k : ℕ) :
      High (completedCore r T++List.range' (i+1) k) := by
    intro x m
    simp only [completedCore,List.mem_append] at m
    rcases m with ((a|b)|c)|d
    · exact hi _ (List.mem_of_mem_take a)
    · exact ht _ b
    · exact hi _ (List.mem_of_mem_drop (List.mem_of_mem_dropLast c))
    · obtain ⟨z,_,rfl⟩ := List.mem_range'.mp d
      omega
  intro t m
  unfold compBlock at m
  rcases List.mem_append.mp m with old|last
  · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp old
    exact gen _ (fun x m=>hs x (List.mem_of_mem_take m)) _
  · obtain rfl := List.mem_singleton.mp last
    exact gen _ hs _

theorem later_leafHigh {r : Row×ℕ} (hh : LeafHigh r) (i n : ℕ) (lo : 3≤ i) :
    LeafHigh (laterRow i n r) := by
  have h {s : Row} (hs : High s) : High (s.map (bump i n)) := by
    intro x m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have z := hs _ my
    unfold bump;split <;> omega
  cases hh with
  | high hh => exact .high (h hh)
  | @leaf z len hh =>
    have eq : ([0,1,2] : Row).map (bump i n)=[0,1,2] := by
      simp [bump,show ¬i<0 by omega,show ¬i<1 by omega,show ¬i<2 by omega]
    have q : LeafHigh ([0,1,2]++z.map (bump i n),2) := .leaf (by simpa only [List.length_map] using len) (h hh)
    simpa only [laterRow,List.map_append,eq] using q

theorem LeafHigh.high_of_inserted_ne {P : Pat} {r : Row×ℕ} (hr : LeafHigh r)
    (pp : predecessor P 2=1) (z : inserted P (gapLo r) (gapHi r)≠[]) : High r.1 := by
  cases hr with
  | high h=>exact h
  | @leaf Z len hz =>
    have g : gapLo ([0,1,2]++Z,2)=1 ∧ gapHi ([0,1,2]++Z,2)=2 := ⟨rfl,rfl⟩
    have triv := triv_of_predecessor (P:=P) (r:=([0,1,2]++Z,2))
      (by rw [g.1,g.2];omega) (by rw [g.1,g.2,pp])
    exact (z triv).elim

theorem leafHigh_complete_step {D Q : Pat} (v : Valid (base++D)) (hs : LeafHighBody D)
    (st : CompleteStep (base++D) Q) : ∃ E,Q=base++E ∧ LeafHighBody E := by
  cases st with
  | atRow i fit awake =>
    have lo := suitable_after_base v fit awake
    let j := i-2
    have jd : j<D.length := by simp [base] at fit;dsimp [j];omega
    let r := (base++D)[i]
    have atD : r=D[j]'(by simp [base] at fit;dsimp [j];omega) := by
      unfold r
      rw [List.getElem_append_right (by change 2≤ i;omega)]
      change D[i-2]'(by exact jd)=D[j]'jd
      rfl
    have hr := hs r (atD.symm ▸ List.getElem_mem _)
    have rv : RowAt (i+1) r := v.rows i fit
    let T := inserted (base++D) (gapLo r) (gapHi r)
    have full : fullcomp (base++D) (i+1)=comp (base++D) (i+1) T := by
      unfold fullcomp
      rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
      rfl
    by_cases z : T=[]
    · refine ⟨D,?_,hs⟩
      rw [full,z];simp [comp]
    have high : High r.1 := hr.high_of_inserted_ne (by rfl) z
    let S := T.insertionSort (·≤·)
    have hh : High S := by
      have hLo : 3≤gapLo r := high_getD high (by have :=rv.step_fits;omega)
      have g := (gap_bounds rv awake).2.1
      have bins := (inserted_sort v (lo:=gapLo r) (hi:=gapHi r) (by omega)).2
      intro x m
      exact hLo.trans (bins x m).1.le
    let E := D.take j++compBlock r (i+1) S++(D.drop (j+1)).map (laterRow (i+1) S.length)
    refine ⟨E,?_,?_⟩
    · rw [full,splice_relation i (List.getElem?_eq_getElem fit) z]
      have pre : (base++D).take i=base++D.take j := by
        rw [List.take_append,List.take_of_length_le (show base.length≤ i from lo)]
        rfl
      have post : (base++D).drop (i+1)=D.drop (j+1) := by
        rw [List.drop_append,List.drop_of_length_le (show base.length≤ i+1 by change 2≤ i+1;omega),List.nil_append]
        congr 1
        dsimp [j]
        change i+1-2=i-2+1
        omega
      unfold splice E
      rw [pre,post]
      simp only [List.append_assoc,S,r,T]
    · intro t m
      rcases List.mem_append.mp m with front|tail
      · rcases List.mem_append.mp front with first|middle
        · exact hs t (List.mem_of_mem_take first)
        · exact .high (compBlock_high high _ (by omega) S hh t middle)
      · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp tail
        exact later_leafHigh (hs q (List.mem_of_mem_drop mq)) _ _ (by omega)

theorem leafHigh_normalizes {D Q : Pat} (v : Valid (base++D)) (hs : LeafHighBody D)
    (st : Normalizes (base++D) Q) : ∃ E,Q=base++E ∧ LeafHighBody E := by
  induction st with
  | refl=>exact ⟨D,rfl,hs⟩
  | @tail X Y pre step ih=>
    obtain ⟨E,e,he⟩ := ih
    have vx := completes_valid pre v
    rw [e] at vx step
    exact leafHigh_complete_step vx he step

#print axioms leafHigh_complete_step
#print axioms leafHigh_normalizes
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
