import LogicUnity.CrossRepo.DotRankWidthCompressionBank

namespace LogicUnity.CrossRepo.DotRankWidthCompressionCharts
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableCopy
open LogicUnity.Lanes.AstraA2
open DotRankWidthUpperLive (pre pre_len pre_valid pre_stable Bounded)
open DotRankWidthCompressionBank (Bank)
def renameRow (f : ℕ→ℕ) (r : Row×ℕ) : Row×ℕ := (r.1.map f,r.2)

def chart (a n : ℕ) (keys : Row) (x : ℕ) : ℕ :=
  if x<a then 4+keys.idxOf x else 5+n+(x-a)

theorem chart_high (a n : ℕ) (keys : Row) (x : ℕ) : 4≤chart a n keys x := by
  unfold chart; split <;> omega

private theorem sorted_index_lt {keys : Row} (O : Increasing keys)
    {x y : ℕ} (X : x∈keys) (Y : y∈keys) (L : x<y) : keys.idxOf x<keys.idxOf y := by
  have I := List.idxOf_lt_length_iff.mpr X
  have J := List.idxOf_lt_length_iff.mpr Y
  have E := List.getElem_idxOf I
  have F := List.getElem_idxOf J
  by_contra! H
  rcases H.eq_or_lt with K|K
  · have Q : keys[keys.idxOf y]=keys[keys.idxOf x] := by congr 1
    rw [E,F] at Q
    omega
  · have Q := List.pairwise_iff_getElem.mp O _ _ J I K
    rw [E,F] at Q
    omega

theorem chart_strict {a n : ℕ} {keys : Row} (O : Increasing keys)
    (K : keys.length≤n+1) {x y : ℕ} (L : x<y)
    (X : x<a → x∈keys) (Y : y<a → y∈keys) :
    chart a n keys x<chart a n keys y := by
  unfold chart
  by_cases H : y<a
  · have H' : x<a := L.trans H
    rw [if_pos H',if_pos H]
    exact Nat.add_lt_add_left (sorted_index_lt O (X H') (Y H) L) _
  · rw [if_neg H]
    by_cases G : x<a
    · rw [if_pos G]
      have I := List.idxOf_lt_length_iff.mpr (X G)
      omega
    · rw [if_neg G]
      omega

theorem chart_at {a n j : ℕ} {keys : Row} {r : Row×ℕ}
    (O : Increasing keys) (K : keys.length≤n+1)
    (V : RowAt (a+j) r) (X : ∀ x∈r.1,x<a→x∈keys) :
    RowAt (5+n+j) (renameRow (chart a n keys) r) := by
  refine ⟨?_,by simpa [renameRow] using V.nontrivial,?_,?_,by simpa [renameRow] using V.step⟩
  · apply List.pairwise_iff_getElem.mpr
    intro p q P Q L
    simp only [renameRow,List.getElem_map]
    have P' : p<r.1.length := by simpa [renameRow] using P
    have Q' : q<r.1.length := by simpa [renameRow] using Q
    exact chart_strict O K (List.pairwise_iff_getElem.mp V.increasing p q P' Q' L)
      (X _ (List.getElem_mem P')) (X _ (List.getElem_mem Q'))
  · change fromEnd (r.1.map (chart a n keys)) 2=_
    rw [fromEnd_map _ _ (by decide) (by have := V.nontrivial;omega),V.own]
    simp [chart]
  · change fromEnd (r.1.map (chart a n keys)) 1=_
    rw [fromEnd_map _ _ (by decide) (by have := V.nontrivial;omega),V.next]
    simp [chart,Nat.add_assoc]

/-- A finite source chart may be wholly non-affine in its old external
addresses. Its external roles are assigned distinct fresh aliases in
increasing order and the donor's contiguous owners are translated.
The generated bank is a valid stable tape, without adding physical
width to any row of the donor. -/
theorem chart_bank {a n : ℕ} {keys : Row} {D : Pat}
    (O : Increasing keys) (K : keys.length≤n+1)
    (V : ∀ (j : ℕ) (J : j<D.length), RowAt (a+j) D[j])
    (U : ∀ r∈D,suitable r.1=false)
    (X : ∀ r∈D,∀ x∈r.1,x<a→x∈keys) :
    Bank n (D.map (renameRow (chart a n keys))) := by
  constructor
  · refine ⟨(pre_valid n).starts.trans (List.prefix_append ..),?_⟩
    intro i I
    by_cases L : i<(pre n).length
    · rw [List.getElem_append_left L]
      exact (pre_valid n).rows i L
    · let j := i-(pre n).length
      have J : j<D.length := by
        simp only [List.length_append,List.length_map] at I
        dsimp [j];omega
      rw [List.getElem_append_right (not_lt.mp L),List.getElem_map]
      have R := chart_at O K (V j J) (X _ (List.getElem_mem J))
      have E : i+1=5+n+j := by dsimp [j];rw [pre_len] at L ⊢;omega
      rw [E]
      exact R
  · intro T r M S
    rcases List.mem_append.mp M with Old|New
    · simpa only [List.append_assoc] using pre_stable n ((D.map (renameRow (chart a n keys)))++T) r Old S
    · obtain ⟨t,Mt,rfl⟩ := List.mem_map.mp New
      have B := U t Mt
      have E : suitable (renameRow (chart a n keys) t).1=false := by
        simpa only [renameRow,suitable,List.length_map] using B
      rw [E] at S
      contradiction
  · intro r M x Xr _
    obtain ⟨t,Mt,rfl⟩ := List.mem_map.mp M
    obtain ⟨v,V',rfl⟩ := List.mem_map.mp Xr
    exact Or.inr (Or.inr (chart_high a n keys v))

theorem chart_narrow {a n : ℕ} {keys : Row} {D : Pat} (N : Bounded 6 D) :
    Bounded 6 (D.map (renameRow (chart a n keys))) := by
  intro r M
  obtain ⟨t,T,rfl⟩ := List.mem_map.mp M
  simpa [renameRow] using N t T


private theorem entry_injective {r : Row×ℕ} {i x y z : ℕ} (V : RowAt i r)
    (A : apEntry r.1 r.2 x=some z) (B : apEntry r.1 r.2 y=some z) : x=y := by
  rcases lt_trichotomy x y with L|E|L
  · exact (lt_irrefl _ (apEntry_strict V.increasing V.step_pos V.step_fits L A B)).elim
  · exact E
  · exact (lt_irrefl _ (apEntry_strict V.increasing V.step_pos V.step_fits L B A)).elim

/-- The fresh chart on the copied output, using the unique original
preimage of each successful address. Outside the actual partial domain
its value is irrelevant. -/
noncomputable def targetChart (r : Row×ℕ) (a n : ℕ) (keys : Row) (bank : Pat) (y : ℕ) : ℕ := by
  classical
  exact if H : ∃ x,apEntry r.1 r.2 x=some y then
    DotRankWidthCompressionBank.registerMove n bank (chart a n keys (Classical.choose H))
  else 0

theorem target_eq {r : Row×ℕ} {i a n x y : ℕ} {keys : Row} {bank : Pat}
    (V : RowAt i r) (A : apEntry r.1 r.2 x=some y) :
    targetChart r a n keys bank y=DotRankWidthCompressionBank.registerMove n bank (chart a n keys x) := by
  classical
  unfold targetChart
  have H : ∃ x,apEntry r.1 r.2 x=some y := ⟨x,A⟩
  rw [dif_pos H,entry_injective V (Classical.choose_spec H) A]

theorem remap_chart {r s t : Row×ℕ} {i a n : ℕ} {keys : Row} {bank : Pat}
    (V : RowAt i r) (M : remap r s=some t) :
    renameRow (targetChart r a n keys bank) t=
      renameRow (DotRankWidthCompressionBank.registerMove n bank) (renameRow (chart a n keys) s) := by
  obtain ⟨u,A,E⟩ := Option.map_eq_some_iff.mp M
  obtain rfl := E.symm
  change ap s.1 r.1 r.2=some u at A
  have R := ap_rel A
  apply Prod.ext
  · simp only [renameRow,List.map_map]
    apply List.ext_getElem (by simp [R.length_eq])
    intro j J K
    rw [List.getElem_map,List.getElem_map,Function.comp_apply]
    exact target_eq V (R.get (by simpa using K) (by simpa using J))
  · rfl

/-- Each successful ordinary copy of a donor of width ≤6 whose rows
are nonsuitable can be reproduced literally in a fresh chart by a
width-six generator. The input and output charts can differ. This is
a row-data replay theorem, not a proof that arbitrary external prior
ancestry or its rank is preserved by the reindexing. -/
theorem two_chart_replay {P Q : Pat} {r : Row×ℕ}
    (VP : Valid P) (V : RowAt (P.length+1) r)
    (C : copied (P++[r])=some Q)
    (N : Bounded 6 (spanRows (P++[r]) r))
    (U : ∀ s∈spanRows (P++[r]) r,suitable s.1=false) :
    ∃ (A Z G D' : Pat) (f : ℕ→ℕ), Valid A ∧ Stable A ∧ Bounded 6 A ∧
      case A=.M ∧ M A=some G ∧
      (∃ T,copied G=some T ∧
        Q=P++D' ∧
        (D'.map (renameRow f)) <+:Z ∧ ∃ W,T=W++Z) := by
  let a := cutLo r
  let n := a+1
  let keys := List.range a
  let D := spanRows (P++[r]) r
  let B := D.map (renameRow (chart a n keys))
  have Pos := DotRankWidthCompressionNecessary.copy_positive VP.base_len C
  have O : Increasing keys := List.pairwise_lt_range
  have KL : keys.length≤n+1 := by simp [keys,n] <;> omega
  have VX : ∀ (j : ℕ) (J : j<D.length), RowAt (a+j) D[j] := by
    intro j J
    obtain ⟨I,E⟩ := span_get j J
    have T := (valid_snoc VP V).rows (a-1+j) I
    rw [←E] at T
    convert T using 1 <;> dsimp [a] at * <;> omega
  have X : ∀ t∈D,∀ x∈t.1,x<a→x∈keys := fun t _ x _ H=>List.mem_range.mpr H
  have BK : Bank n B := chart_bank O KL VX U X
  have BW : Bounded 6 B := chart_narrow N
  have K : Bank (a+1) B := BK
  obtain ⟨Z,G,E,C',F⟩ := DotRankWidthCompressionBank.actual_bank_replay K
  obtain ⟨D',M,MQ⟩ := DotRankWidthCompressionNecessary.copy_data VP.base_len C
  let f := targetChart r a n keys B
  have R := optMap_rel _ M
  have Same : D'.map (renameRow f)= B.map (renameRow (DotRankWidthCompressionBank.registerMove n B)) := by
    change D'.map (renameRow f)= (D.map (renameRow (chart a n keys))).map (renameRow (DotRankWidthCompressionBank.registerMove n B))
    rw [List.map_map]
    apply List.ext_getElem (by simp [←R.length_eq,D])
    intro j J J'
    simp only [List.getElem_map,Function.comp_apply]
    exact remap_chart V (R.get (by simpa using J') (by simpa using J))
  let Z' := D'.map (renameRow f)++[DotRankWidthCompressionInternal.imageRow
    (DotRankWidthCompressionBank.wide n B) (DotRankWidthUpperLive.bridge (DotRankWidthCompressionBank.b n B))]
  refine ⟨DotRankWidthCompressionBank.input n B,Z',DotRankWidthCompressionBank.child n B,D',f,
    DotRankWidthCompressionBank.input_valid K,DotRankWidthCompressionBank.input_stable K,
    DotRankWidthCompressionBank.input_width K BW,DotRankWidthCompressionBank.input_tag _ _,
    DotRankWidthCompressionBank.move K,⟨G,C',MQ,List.prefix_append ..,?_⟩⟩
  refine ⟨Z++[DotRankWidthCompressionInternal.imageRow (DotRankWidthCompressionBank.wide n B)
    (DotRankWidthUpperLive.rail (4+a) (5+a))],?_⟩
  rw [F]
  dsimp only [Z']
  rw [Same]
  simp only [List.append_assoc,n]
  rfl

#print axioms chart_strict
#print axioms chart_at
#print axioms chart_bank
#print axioms chart_narrow
#print axioms target_eq
#print axioms remap_chart
#print axioms two_chart_replay
end LogicUnity.CrossRepo.DotRankWidthCompressionCharts
