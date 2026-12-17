import LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence

namespace LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
noncomputable section

theorem nth_head (g : Grid) (i : ℕ) : nth g i 1=headVal (rowAt g i) := by
  unfold nth entryAt headVal rowAt
  cases h : g[i-1]? with
  | none => rfl
  | some r => cases r <;> rfl

theorem early_endpoint (p : Grid) (r w : List O) {i : ℕ}
    (P : 1 ≤ i) (I : i ≤ p.length) (j : ℕ) :
    endpoint (p++[r]) i j=endpoint (p++[w]) i j := by
  unfold endpoint nth entryAt
  rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]

theorem early_critical (p : Grid) (r w : List O) {i : ℕ}
    (P : 1 ≤ i) (I : i ≤ p.length) :
    critical (p++[r]) i=critical (p++[w]) i ∧
      maxBase (p++[r]) i=maxBase (p++[w]) i ∧ lastEnd (p++[r]) i=lastEnd (p++[w]) i := by
  have ne : p ≠ [] := by intro x; simp [x] at I; omega
  have R : rowAt (p++[r]) i=rowAt (p++[w]) i := by rw [rowAt_append [r] P I,rowAt_append [w] P I]
  have U : unit (p++[r]) i=unit (p++[w]) i := by rw [unit_append ne [r] P I,unit_append ne [w] P I]
  have M : maxBase (p++[r]) i=maxBase (p++[w]) i := by
    change baseAt (p++[r]) i (rowAt (p++[r]) i).length=baseAt (p++[w]) i (rowAt (p++[w]) i).length
    rw [R]
    unfold baseAt
    rw [U,early_endpoint p r w P I]
  have E : lastEnd (p++[r]) i=lastEnd (p++[w]) i := by simp [lastEnd,R]
  exact ⟨by rw [critical,critical,R,early_endpoint p r w P I,U,M,E],M,E⟩

theorem kappa_same_head_append (p : Grid) (r : List O) (v : O) (R : r ≠ [])
    (K : KappaRegularRows (p++[r]))
    (entry : r.length=1 → (unit (p++[r]) (p.length+1)).value < endpoint (p++[r]) (p.length+1) 1) :
    KappaRegularRows (p++[r++[v]]) := by
  let g := p++[r]
  let h := p++[r++[v]]
  have len : h.length=g.length := by simp [g,h]
  have Lh : h.length=p.length+1 := by simp [h]
  have E : headVal r=headVal (r++[v]) := by cases r <;> simp_all [headVal]
  have U := same_head_unit p R (by simp) E
  have rwg : rowAt g (p.length+1)=r := by simp [g,rowAt]
  have rwh : rowAt h (p.length+1)=r++[v] := by simp [h,rowAt]
  have next : ∀ i,1 ≤ i → i ≤ h.length → nth h i 1=nth g i 1 := by
    intro i P I
    by_cases l : i ≤ p.length
    · rw [nth_head,nth_head]
      change headVal (rowAt (p++[r++[v]]) i)=headVal (rowAt (p++[r]) i)
      rw [rowAt_append [r++[v]] P l,rowAt_append [r] P l]
    · have B : i=p.length+1 := by omega
      rw [B,nth_head,nth_head,rwg,rwh,← E]
  constructor
  · intro i P I W
    have I' : i ≤ g.length := len ▸ I
    by_cases l : i ≤ p.length
    · have R' : rowAt h i=rowAt g i := by
        change rowAt (p++[r++[v]]) i=rowAt (p++[r]) i
        rw [rowAt_append [r++[v]] P l,rowAt_append [r] P l]
      have H := K.1 i P I' (R' ▸ W)
      have N : p ≠ [] := by intro x; simp [x] at l; omega
      have q : unit h i=unit g i := by
        change unit (p++[r++[v]]) i=unit (p++[r]) i
        rw [unit_append N [r++[v]] P l,unit_append N [r] P l]
      rw [q,endpoint,next i P I]
      exact H
    · have B : i=p.length+1 := by omega
      have H : 0<r.length := List.length_pos_iff.2 R
      have V : (unit g i).value < endpoint g i 1 := by
        by_cases eq : r.length=1
        · rw [B]; exact entry eq
        · apply K.1 i P I'
          rw [B,rwg]; omega
      rw [B,← U,endpoint,next (p.length+1) (by omega) (B ▸ I),← endpoint,← B]
      exact V
  · intro i P I
    have I' : i < g.length := len ▸ I
    have l : i ≤ p.length := by omega
    have H := K.2 i P I'
    obtain ⟨q,m,e⟩ := early_critical p (r++[v]) r P l
    change nth h (i+1) 1 < critical h i ∧ _
    have N : nth h (i+1) 1=nth g (i+1) 1 := next _ (by omega) (by omega)
    rw [N,q,m,e]
    exact H

theorem prefixLen_grows (l : O) (r : List O) (v : O) :
    prefixLen l r ≤ prefixLen l (r++[v]) :=
  (prefixLen_spec l (r++[v])).2 _ ((prefixLen_spec l r).1.trans ⟨[v],rfl⟩)

theorem segmented_nu_append (c c' : IndexChain) (p : Grid) (r : List O) (v : O)
    (shape : c.rows=p++[r]) (shape' : c'.rows=p++[r++[v]])
    (S : Segmented c) (NZ : c.rows ≠ [[0]]) (nv : v ≠ 0)
    (guard : firstVal c.rows ≠ upsilon (initialSegment c.rows).1) : Segmented c' := by
  have R := c.nonemptyRow r (by simp [shape])
  have E : headVal r=headVal (r++[v]) := by cases r <;> simp_all [headVal]
  have F : firstVal c.rows=firstVal c'.rows := by rw [shape,shape']; exact same_head_first p E
  have I : (initialSegment c.rows).1=(initialSegment c'.rows).1 := by simp only [initialSegment,F]
  have T : segLE (initialSegment c.rows) (initialSegment c'.rows) := by
    unfold segLE
    apply Prod.Lex.toLex_le_toLex.2
    refine .inr ⟨I,?_⟩
    unfold initialSegment
    rw [F]
    rw [shape,shape']
    cases p with
    | nil => exact prefixLen_grows _ _ _
    | cons => exact le_rfl
  have hs : headSegments c.rows.tail=headSegments c'.rows.tail := by
    rw [shape,shape']
    cases p <;> simp [headSegments,E]
  have hsa : headSegments (assoc c.rows).tail=headSegments (assoc c'.rows).tail := by
    rw [shape,shape']
    have HE : headVal (r.map tEnd)=headVal ((r++[v]).map tEnd) := by
      cases r <;> simp_all [headVal]
    cases p <;> simp [headSegments,assoc,HE]
  obtain ⟨lo,hi,_,nz,ps,ts⟩ := S
  refine ⟨?_,?_,?_,.inr ?_,?_,?_⟩
  · rwa [← F,← I]
  · rwa [← F,← I]
  · intro X; exact (guard (F.trans (X.trans (congrArg upsilon I).symm))).elim
  · have N := nz.resolve_left NZ
    intro row m a ha
    rw [shape'] at m
    rcases List.mem_append.1 m with m | m
    · exact N row (by rw [shape]; exact List.mem_append_left _ m) a ha
    · rw [List.mem_singleton.1 m] at ha
      rcases List.mem_append.1 ha with k | k
      · exact N r (by simp [shape]) a k
      · rw [List.mem_singleton.1 k]; exact nv
  · rw [← hs]
    obtain ⟨P,Q⟩ := List.pairwise_cons.1 ps
    exact List.pairwise_cons.2 ⟨fun a ha => (P a ha).trans T,Q⟩
  · rw [← hsa]
    obtain ⟨P,Q⟩ := List.pairwise_cons.1 ts
    exact List.pairwise_cons.2 ⟨fun a ha => (P a ha).trans T,Q⟩

theorem nu_regular_extension (c c' : IndexChain) (p : Grid) (r : List O) (v : O)
    (shape : c.rows=p++[r]) (shape' : c'.rows=p++[r++[v]])
    (K : KappaNuUpsilon c) (N : NuRegularRows c'.rows) (nz : c.rows ≠ [[0]]) (nv : v ≠ 0)
    (guard : firstVal c.rows ≠ upsilon (initialSegment c.rows).1)
    (entry : r.length=1 → (unit c.rows (p.length+1)).value < endpoint c.rows (p.length+1) 1) :
    KappaNuUpsilon c' := by
  refine ⟨N,segmented_nu_append c c' p r v shape shape' K.2.1 nz nv guard,?_⟩
  rw [shape']
  exact kappa_same_head_append p r v (c.nonemptyRow r (by simp [shape])) (shape ▸ K.2.2)
    (fun h => shape ▸ entry h)

end
end LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
#print axioms early_critical
#print axioms kappa_same_head_append
#print axioms segmented_nu_append
#print axioms nu_regular_extension
