import LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound
import LogicUnity.CrossRepo.DotRankWidthCompressionFrozen

namespace LogicUnity.CrossRepo.DotRankWidthCompressionNecessary
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open DotRankWidthCompressionExternal DotRankWidthCompressionExternalGeneral
open DotRankWidthCompressionPrune DotRankWidthCompressionLiveBound

theorem named_strict {r : Row×ℕ} {i x y : ℕ} (V : RowAt i r)
    (H : r.1.headD 0≤x) (L : x<cutLo r) (A : apEntry r.1 r.2 x=some y) : x<y := by
  have Pos := V.step_pos
  have Fit := V.step_fits
  have Bound := cuts V
  have M := external_named V H L A
  obtain ⟨j,J,E⟩ := List.getElem_of_mem M
  have Jlt : j<r.1.length-(r.2+2) := by
    simp only [List.length_take] at J; omega
  have I : j<r.1.length := by omega
  have F : r.1[j]=x := by simpa only [List.getElem_take] using E
  have Nm : x∈r.1 := F ▸ List.getElem_mem I
  change x<fromEnd r.1 (r.2+2) at L
  have Hi : x≤fromEnd r.1 (r.2+1) := L.le.trans Bound.1.le
  have Q : apEntry r.1 r.2 x=some (r.1.getD (r.1.idxOf x+r.2) 0) := by
    simp only [apEntry,if_neg (not_lt.mpr Hi),if_neg (not_lt.mpr H),if_pos L,if_pos Nm]
  have Z : r.1.idxOf x=j := by rw [←F,V.increasing.nodup.idxOf_getElem]
  rw [Z,List.getD_eq_getElem _ _ (by omega : j+r.2<r.1.length)] at Q
  have R := List.pairwise_iff_getElem.mp V.increasing _ _ I (by omega : j+r.2<r.1.length) (by omega : j<j+r.2)
  exact (F.symm.trans_lt R).trans_eq (Option.some.inj (Q.symm.trans A))

theorem copy_data {P Q : Pat} {r : Row×ℕ} (B : 2≤P.length)
    (C : copied (P++[r])=some Q) :
    ∃ D, optMap (remap r) (spanRows (P++[r]) r)=some D ∧ Q=P++D := by
  obtain ⟨t,l⟩ := r
  rw [copied_concat (by omega)] at C
  change (if t.length<l+2 ∨ cutLo (t,l)<1 then none else
    (optMap (remap (t,l)) (spanRows (P++[(t,l)]) (t,l))).map (P++[(t,l)]).dropLast.append)=some Q at C
  split at C
  · contradiction
  obtain ⟨D,E,F⟩ := Option.map_eq_some_iff.mp C
  rw [List.dropLast_concat] at F
  exact ⟨D,E,F.symm⟩

theorem copy_positive {P Q : Pat} {r : Row×ℕ} (B : 2≤P.length)
    (C : copied (P++[r])=some Q) : 0<cutLo r := by
  obtain ⟨t,l⟩ := r
  rw [copied_concat (by omega)] at C
  change (if t.length<l+2 ∨ cutLo (t,l)<1 then none else
    (optMap (remap (t,l)) (spanRows (P++[(t,l)]) (t,l))).map (P++[(t,l)]).dropLast.append)=some Q at C
  split at C
  · contradiction
  · rename_i N
    omega

/-- Equality of the physical copied tape, with the cuts fixed, forces
agreement of the actual partial application on every donor address. -/
theorem same_copy_action {P Q : Pat} {r s : Row×ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r)
    (C₁ : cutLo s=cutLo r) (C₂ : cutHi s=cutHi r)
    (Cr : copied (P++[r])=some Q) (Cs : copied (P++[s])=some Q) :
    ∀ x∈liveNames (P++[r]) r, ∃ y,
      apEntry r.1 r.2 x=some y ∧ apEntry s.1 s.2 x=some y := by
  have L := copy_positive B Cr
  have E := same_span V L C₁ C₂
  obtain ⟨D,R,H⟩ := copy_data B Cr
  obtain ⟨D',S,H'⟩ := copy_data B Cs
  have Z : D=D' := List.append_cancel_left (H.symm.trans H')
  subst D'
  rw [←E] at S
  have Rl := optMap_rel _ R
  have Sl := optMap_rel _ S
  intro x X
  obtain ⟨t,T,Xt⟩ := List.mem_flatMap.mp X
  obtain ⟨j,J,F⟩ := List.getElem_of_mem T
  have K : j<D.length := Rl.length_eq ▸ J
  have R' := Rl.get J K
  have S' := Sl.get J K
  change remap r (spanRows (P++[r]) r)[j]=some D[j] at R'
  change remap s (spanRows (P++[r]) r)[j]=some D[j] at S'
  rw [F] at R' S'
  obtain ⟨u,Ru,RD⟩ := Option.map_eq_some_iff.mp R'
  obtain ⟨v,Sv,SD⟩ := Option.map_eq_some_iff.mp S'
  have UV : u=v := congrArg Prod.fst (RD.trans SD.symm)
  subst v
  have Ra := ap_rel Ru
  have Sa := ap_rel Sv
  obtain ⟨k,Kt,Ex⟩ := List.getElem_of_mem Xt
  have Ku : k<u.length := Ra.length_eq ▸ Kt
  have Ar := Ra.get Kt Ku
  have As := Sa.get Kt Ku
  change apEntry r.1 r.2 t.1[k]=some u[k] at Ar
  change apEntry s.1 s.2 t.1[k]=some u[k] at As
  rw [Ex] at Ar As
  exact ⟨u[k],Ar,As⟩

/-- A same-cut same-copy replacement needs at least one column per live
external name. This lower bound is exact up to the constant reserve in
terminal_compress, and makes no assumption about its rank. -/
theorem width_necessary {P Q : Pat} {r s : Row×ℕ}
    (B : 2≤P.length) (V : RowAt (P.length+1) r)
    (W : RowAt (P.length+1) s)
    (C₁ : cutLo s=cutLo r) (C₂ : cutHi s=cutHi r)
    (Cr : copied (P++[r])=some Q) (Cs : copied (P++[s])=some Q) :
    (liveExternal P r).toFinset.card ≤ s.1.length/2-1 := by
  let pre := s.1.take (s.1.length-(s.2+2))
  have Map := same_copy_action B V C₁ C₂ Cr Cs
  have Sub : (liveExternal P r).toFinset ⊆ pre.toFinset := by
    intro x X
    have X' := List.mem_toFinset.mp X
    obtain ⟨L,E⟩ := List.mem_filter.mp X'
    have E' : r.1.headD 0≤x ∧ x<cutLo r := by simpa only [decide_eq_true_eq] using E
    obtain ⟨y,A,A'⟩ := Map x L
    have Y := named_strict V E'.1 E'.2 A
    have H : s.1.headD 0≤x := by
      by_contra! K
      unfold apEntry at A'
      split at A'
      · contradiction
      · skip
        exact Y.ne (Option.some.inj A')
    have L' : x<cutLo s := by rw [C₁];exact E'.2
    exact List.mem_toFinset.mpr (external_named W H L' A')
  have Card := Finset.card_le_card Sub
  have Card' := List.toFinset_card_le pre
  have U : pre.length≤s.1.length/2-1 := by
    unfold pre
    rw [List.length_take]
    exact (Nat.min_le_left ..).trans (names_capacity W le_rfl)
  exact Card.trans (Card'.trans U)

#print axioms named_strict
#print axioms same_copy_action
#print axioms width_necessary
end LogicUnity.CrossRepo.DotRankWidthCompressionNecessary
