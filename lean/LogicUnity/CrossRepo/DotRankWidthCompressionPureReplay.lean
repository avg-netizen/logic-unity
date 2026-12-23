import LogicUnity.CrossRepo.DotRankWidthCompressionBalance
import LogicUnity.CrossRepo.RawPointerAccessible
import LogicUnity.CrossRepo.RawCompletionPrefix

namespace LogicUnity.CrossRepo.DotRankWidthCompressionPureReplay
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableFrontier
open LogicUnity.Lanes.AstraA2 RawNodeProjection RawPointerAccessible
open LogicUnity.Lanes.AstraA6.BlockAmplification
open DotRankWidthCompressionNecessary DotRankWidthCompressionPrune
open DotRankWidthCompressionFrozen

private theorem low_fixed {r : Row×ℕ} {i x : ℕ} (V : RowAt i r)
    (H : 3≤r.1.headD 0) (L : x<3) :
    apEntry r.1 r.2 x=some x := by
  have K := head_le_cut V.increasing V.step_fits
  have Hi := (cuts V).1
  have G : x≤fromEnd r.1 (r.2+1) := by change x≤cutHi r;change r.1.headD 0≤cutLo r at K;omega
  simp only [apEntry,if_neg (not_lt.mpr G),if_pos (L.trans_le H)]

/-- For a high-headed successful copy every pure node donor
remains a pure node, even when its parent is non-affinely moved. -/
theorem remap_pure {r t : Row×ℕ} {i a j k : ℕ} (V : RowAt i r)
    (High : 3≤r.1.headD 0) (H : a=0 ∨ 3≤a)
    (R : remap r (nodeRow a j)=some t) (W : RowAt k t) :
    ∃ b,(b=0 ∨ 3≤b) ∧ t=nodeRow b k := by
  have K := head_le_cut V.increasing V.step_fits
  have Safe : ¬(r.1.length<r.2+2 ∨ cutLo r=0) := by
    change r.1.headD 0≤cutLo r at K
    have := V.step_fits
    omega
  have Low : ∀ x:ℕ,x<3→apEntry r.1 r.2 x=some x := fun _ L=>low_fixed V High L
  unfold remap ap at R
  change (if r.1.length<r.2+2 ∨ cutLo r=0 then none else optMap (apEntry r.1 r.2) (nodeRow a j).1).map _=some t at R
  rw [if_neg Safe] at R
  rcases H with rfl|Ha
  · change (optMap (apEntry r.1 r.2) [0,1,2,j,j+1]).map (fun s=>(s,2))=some t at R
    cases B : apEntry r.1 r.2 j <;> cases C : apEntry r.1 r.2 (j+1) <;>
      simp only [optMap,Low 0 (by decide),Low 1 (by decide),Low 2 (by decide),B,C,Option.map_some,reduceCtorEq,Option.map_none] at R
    rename_i u v
    obtain rfl := Option.some.inj R
    have A := W.own
    have F := W.next
    simp [fromEnd] at A F
    exact ⟨0,.inl rfl,by simp [nodeRow,A,F]⟩
  · have NZ : a≠0 := by omega
    rw [show nodeRow a j=([0,1,2,a,j,j+1],3) by simp [nodeRow,NZ]] at R
    change (optMap (apEntry r.1 r.2) [0,1,2,a,j,j+1]).map (fun s=>(s,3))=some t at R
    cases A : apEntry r.1 r.2 a <;> cases B : apEntry r.1 r.2 j <;> cases C : apEntry r.1 r.2 (j+1) <;>
      simp only [optMap,Low 0 (by decide),Low 1 (by decide),Low 2 (by decide),A,B,C,Option.map_some,reduceCtorEq,Option.map_none] at R
    rename_i b u v
    obtain rfl := Option.some.inj R
    have Hb := Ha.trans (entry_inflates V A)
    have O := W.own
    have F := W.next
    simp [fromEnd] at O F
    exact ⟨b,.inr Hb,by simp [nodeRow,show b≠0 by omega,O,F]⟩

theorem copy_pure {P Q : Pat} {r : Row×ℕ} (VP : Valid P) (H : Pure P)
    (V : RowAt (P.length+1) r) (High : 3≤r.1.headD 0)
    (C : copied (P++[r])=some Q) : Pure Q := by
  have VQ := copied_valid (valid_snoc VP V) C
  obtain ⟨D,E,F⟩ := copy_data VP.base_len C
  subst Q
  have S := optMap_rel _ E
  have K := head_le_cut V.increasing V.step_fits
  change r.1.headD 0≤cutLo r at K
  apply (pure_rows VQ).mpr
  intro j J J2
  by_cases Old : j<P.length
  · rw [List.getElem_append_left Old]
    exact (pure_rows VP).mp H j Old J2
  · have G : j-P.length<D.length := by simp only [List.length_append] at J;omega
    have L : j-P.length<(spanRows (P++[r]) r).length := S.length_eq.symm ▸ G
    obtain ⟨I,Eq⟩ := span_get (j-P.length) L
    have Bound := cuts V
    have SpanLen := span_length (by omega : 0<cutLo r) (show cutHi r≤(P++[r]).length by simp;omega)
    have T : cutLo r-1+(j-P.length)<P.length := by
      rw [SpanLen] at L;omega
    have A := (pure_rows VP).mp H (cutLo r-1+(j-P.length)) T (by omega)
    obtain ⟨a,Ha,Data⟩ := A
    have Rem := S.get L G
    change remap r (spanRows (P++[r]) r)[j-P.length]=some D[j-P.length] at Rem
    rw [Eq,List.getElem_append_left T,Data] at Rem
    have Row := VQ.rows j J
    rw [List.getElem_append_right (not_lt.mp Old)] at Row
    obtain ⟨b,Hb,Out⟩ := remap_pure V High (Ha.elim Or.inl (fun t=>Or.inr t.1)) Rem Row
    rw [List.getElem_append_right (not_lt.mp Old)]
    have Before : b<j+1 := by
      rcases Hb with rfl|Hb
      · omega
      · rw [Out] at Row
        have O := Row.increasing
        simp [nodeRow,show b≠0 by omega,Increasing,List.pairwise_cons] at O
        omega
    exact ⟨b,Hb.elim Or.inl (fun t=>Or.inr ⟨t,Before⟩),Out⟩

/-- All successfully copying high-headed transient callers over a pure
prefix have rank exactly the rank of a width-six pure tape. This is
uniform in their width, excess, and moved external names. -/
theorem pure_replay {P Q : Pat} {r : Row×ℕ} (VP : Valid P) (H : Pure P)
    (V : RowAt (P.length+1) r) (High : 3≤r.1.headD 0)
    (C : copied (P++[r])=some Q) :
    Valid Q ∧ Pure Q ∧ (∀ t∈Q,t.1.length≤6) ∧
      ∃ a,HasRankRaw Q a ∧ HasRankRaw (P++[r]) a := by
  have VQ := copied_valid (valid_snoc VP V) C
  have PQ := copy_pure VP H V High C
  have St := pure_stable VQ PQ
  have Move : M (P++[r])=some Q := M_of_triv C (fun t T S=>by simpa only [List.append_nil] using St [] t T S)
  obtain ⟨a,A⟩ := pure_ranked Q VQ PQ
  refine ⟨VQ,PQ,?_,a,A,.trans (high_case_M VP High C) Move A⟩
  intro t T
  obtain ⟨j,J,F⟩ := List.getElem_of_mem T
  by_cases J2 : 2≤j
  · obtain ⟨b,H,E⟩ := (pure_rows VQ).mp PQ j J J2
    rw [←F,E]
    rcases H with rfl|⟨H,_⟩
    · simp [nodeRow]
    · simp [nodeRow,show b≠0 by omega]
  · have K : j<base.length := by change j<2;omega
    have E : Q[j]=base[j] := (VQ.starts.getElem K).symm
    rw [←F,E]
    have J0 : j=0 ∨ j=1 := by omega
    rcases J0 with rfl|rfl <;> simp [base]

#print axioms remap_pure
#print axioms copy_pure
#print axioms pure_replay
end LogicUnity.CrossRepo.DotRankWidthCompressionPureReplay
