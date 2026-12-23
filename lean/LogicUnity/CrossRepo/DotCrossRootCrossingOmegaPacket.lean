import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaHighRank
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaGeneral
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion RawRankCutCertificates RawPrefixRelativeRank RawStablePrefixAccess
open DotCrossRootCrossingCopy DotCrossRootLowBridge DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootUnstableOmegaMoves
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- An arbitrary stable packet, not a fixed three-row word. Its
pre-tail is made of high rows and native leaves and starts with a
leaf. Its genuine low-cut terminal M sends even address zero above
the preceding host. The M may read across ANY number of earlier
replicas. These are finite row conditions, not rank conditions. -/
structure CrossingPacket (D : Pat) (t : Row×ℕ) : Prop where
  valid : Valid (base++D++[t])
  stable : Stable (base++D++[t])
  tail : LeafHighBody D
  first : [nodeRow 0 3]<+:D
  positive : 0<cutLo t
  low : cutLo t<3
  sendsZero : ∃ y,3≤y ∧ apEntry t.1 t.2 0=some y
  isM : Raw.case (base++D++[t])=.M

theorem CrossingPacket.validBody {D : Pat} {t : Row×ℕ} (p : CrossingPacket D t) :
    Valid (base++(D++[t])) := by simpa only [List.append_assoc] using p.valid
theorem CrossingPacket.stableBody {D : Pat} {t : Row×ℕ} (p : CrossingPacket D t) :
    Stable (base++(D++[t])) := by simpa only [List.append_assoc] using p.stable
theorem CrossingPacket.case {H D : Pat} {t : Row×ℕ} (h : Valid H) (p : CrossingPacket D t) :
    Raw.case (inflate H (D++[t]))=.M := by
  rw [case_inflate_any h p.validBody (by simp),←List.append_assoc,p.isM]

theorem packet_zero_image {H D : Pat} {t : Row×ℕ} (h : Valid H) (p : CrossingPacket D t) :
    ∃ y,off H≤y ∧ apEntry (mapRow (sh 3 (H.length-2)) t).1 t.2 0=some y := by
  obtain ⟨y,hy,e⟩ := p.sendsZero
  have lo : 3≤(base++D).length+1 := by simp [base]
  have x := ap_entry_cross (d:=H.length-2) (rowAt_last p.valid) lo p.positive p.low 0
  rw [show sh 3 (H.length-2) 0=0 by rfl,e,Option.map_some] at x
  refine ⟨_,?_,x⟩
  have l := h.base_len
  unfold imageShift sh off
  split_ifs <;> omega

theorem rel_target_preimage {α β : Type} {R : α→β→Prop} {X : List α} {Y : List β}
    (r : List.Forall₂ R X Y) {y : β} (m : y∈Y) : ∃ x∈X,R x y := by
  induction r with
  | nil=>contradiction
  | @cons x z X Y hz tail ih=>
    rcases List.mem_cons.mp m with rfl|mt
    · exact ⟨x,by simp,hz⟩
    · obtain ⟨q,mq,e⟩ := ih mt
      exact ⟨q,by simp [mq],e⟩

theorem all_remapped_high {t r s : Row×ℕ} {i a y : ℕ}
    (v : RowAt i t) (zero : apEntry t.1 t.2 0=some y) (ay : a≤y)
    (run : remap t r=some s) : ∀ z∈s.1,a≤z := by
  obtain ⟨S,e,rfl⟩ := Option.map_eq_some_iff.mp run
  have rel := ap_rel e
  intro z hz
  change z∈S at hz
  obtain ⟨x,_,xw⟩ := rel_target_preimage rel hz
  by_cases eq : x=0
  · subst x
    rw [zero] at xw
    exact Option.some.inj xw ▸ ay
  · exact ay.trans (apEntry_strict v.increasing v.step_pos v.step_fits (Nat.pos_of_ne_zero eq) zero xw).le

def highDeflate (d : ℕ) (C : Pat) : Pat := C.map (mapRow (·-d))

theorem highDeflate_Lift {d : ℕ} {C : Pat} (h : ∀ r∈C,∀ x∈r.1,3+d≤x) :
    Lift d (highDeflate d C)=C := by
  unfold highDeflate Lift
  rw [List.map_map]
  have eq : C.map (mapRow (sh 3 d) ∘ mapRow (·-d))=C.map id := by
    apply List.map_congr_left
    intro r mr
    have row : (r.1.map (·-d)).map (sh 3 d)=r.1 := by
      rw [List.map_map]
      calc
        _ = r.1.map id := by
          apply List.map_congr_left
          intro x mx
          have e := h r mr x mx
          change sh 3 d (x-d)=x
          unfold sh
          rw [if_neg (by omega)]
          omega
        _ = r.1 := List.map_id _
    change ((r.1.map (·-d)).map (sh 3 d),r.2)=r
    rw [row]
  exact eq.trans (List.map_id _)

theorem highDeflate_leafHigh {d : ℕ} {C : Pat} (h : ∀ r∈C,∀ x∈r.1,3+d≤x) :
    LeafHighBody (highDeflate d C) := by
  intro r m
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  apply LeafHigh.high
  intro x hx
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hx
  have e := h q mq z mz
  omega

/-- There is a canonically factored actual M child, with a base-relative
leaf/high suffix and a native leaf still present at its start. -/
theorem packet_child {H D : Pat} {t : Row×ℕ} (h : Valid H) (p : CrossingPacket D t) :
    ∃ E,M (inflate H (D++[t]))=some (inflate (canonical H) E) ∧
      Valid (base++E) ∧ Stable (base++E) ∧ LeafHighBody E ∧ [nodeRow 0 3]<+:E := by
  let U := inflate H D
  let tag := mapRow (sh 3 (H.length-2)) t
  have v := inflate_valid h p.validBody
  have up : Valid U := by
    apply v.prefix (h.starts.trans (List.prefix_append ..))
    rw [inflate_snoc];exact List.prefix_append ..
  have v' : Valid (U++[tag]) := by simpa only [inflate_snoc] using v
  have pos : 0<cutLo tag := by
    change 0<cutLo (mapRow (sh 3 (H.length-2)) t)
    rw [cutLo_lift (rowAt_last p.valid),sh,if_pos p.low]
    exact p.positive
  have cp := copy_span v' pos up.base_len
  have cl : Raw.case (U++[tag])=.M := by simpa only [inflate_snoc] using p.case h
  cases eq : optMap (remap tag) (spanRows U tag) with
  | none =>
    rw [eq] at cp
    have none : copied (U++[tag])=none := cp
    rw [Raw.case,if_neg (by have:=up.base_len;simp;omega),none] at cl
    contradiction
  | some C =>
    rw [eq,Option.map_some] at cp
    obtain ⟨y,hy,ze⟩ := packet_zero_image h p
    have rel := optMap_rel _ eq
    have ch : ∀ r∈C,∀ x∈r.1,3+(H.length-2)≤x := by
      intro r m x mx
      obtain ⟨q,mq,qr⟩ := rel_target_preimage rel m
      have z := all_remapped_high (rowAt_last v') ze hy qr x mx
      have l := h.base_len
      unfold off at z
      omega
    let B := D++highDeflate (H.length-2) C
    have e : U++C=inflate H B := by
      unfold B U inflate
      rw [show Lift (H.length-2) (D++highDeflate (H.length-2) C)=Lift (H.length-2) D++Lift (H.length-2) (highDeflate (H.length-2) C) by simp [Lift],highDeflate_Lift ch,List.append_assoc]
    have vv := deflate_valid h (e ▸ copied_valid v' cp)
    have bh := leafHigh_append p.tail (highDeflate_leafHigh ch)
    obtain ⟨E,ee,ec⟩ := canonical_inflate_any h vv
    have vh := ee ▸ canon_valid vv
    have ss := ee ▸ canonical_stable vv
    obtain ⟨F,ef,hf⟩ := leafHigh_normalizes vv bh (canonical_path _)
    have rEF := List.append_cancel_left (ee.symm.trans ef)
    rw [←rEF] at hf
    have pre : base++[nodeRow 0 3]<+:base++B := by
      obtain ⟨R,e⟩ := p.first.trans (List.prefix_append D (highDeflate (H.length-2) C))
      exact ⟨R,by rw [List.append_assoc,e]⟩
    have vl : Valid (base++[nodeRow 0 3]) := valid_iff_syntax.mpr (by decide)
    have sl : Stable (base++[nodeRow 0 3]) := stable_of_local (by decide)
    obtain ⟨W,normal,keep,_⟩ := project_normalization vl pre (canonical_path _)
    rw [←stable_fixed sl normal,ee] at keep
    have epre : [nodeRow 0 3]<+:E := by
      obtain ⟨R,er⟩ := keep
      exact ⟨R,List.append_cancel_left (by simpa only [List.append_assoc] using er)⟩
    refine ⟨E,?_,vh,ss,hf,epre⟩
    rw [inflate_snoc]
    change (copied (U++[tag])).map canonical=_
    rw [cp,Option.map_some,e,ec]

/-- Arbitrary stable crossing packet: on every ranked inflated
instance its increase over the completed host is a positive
finite ordinal, even if the host was not ranked before completion. -/
theorem packet_rank_finite {H D : Pat} {t : Row×ℕ} (h : Valid H) (p : CrossingPacket D t) {x : O}
    (r : HasRankRaw (inflate H (D++[t])) x) :
    ∃ (b : O) (k : ℕ),HasRankRaw (canonical H) b ∧ 1≤k ∧ x=b+(k:O) := by
  obtain ⟨E,m,v,s,ee,first⟩ := packet_child h p
  have cx := (raw_rank_M_iff (p.case h) m).mp r
  obtain ⟨y,ry⟩ := erase_ranked (canon_valid h) (canonical_stable h) v ee.isolated ⟨_,cx⟩
  obtain ⟨k,hk⟩ := leafHigh_rank_nat ry E rfl v ee
  rw [hk] at ry
  have rel := attach_suffix_rank (canon_valid h) (canonical_stable h) ry rfl v ee.isolated
  obtain ⟨b,_,rb⟩ := rank_below_reaches cx (relative_reaches rel)
  have vl : Valid (base++[nodeRow 0 3]) := valid_iff_syntax.mpr (by decide)
  have pre : base++[nodeRow 0 3]<+:base++E := by
    obtain ⟨R,e⟩ := first
    exact ⟨R,by rw [List.append_assoc,e]⟩
  have path := complete_prefix_reached v s ⟨_,ry⟩ vl.base_len pre.length_le
  rw [←List.prefix_iff_eq_take.mp pre] at path
  obtain ⟨z,zle,rz⟩ := rank_below_reaches ry path
  have rr : HasRankRaw (base++[nodeRow 0 3]) 1 := by
    simpa only [leaf,show base.length+1=3 from rfl,zero_add] using leaf_rank (valid_iff_syntax.mpr (by decide) : Valid base) (HasRankRaw.zero (by decide) : HasRankRaw base 0)
  have eq : z=1 := hasRankRaw_unique rz rr
  rw [eq] at zle
  refine ⟨b,k,rb,?_,hasRankRaw_unique cx (rel.attach rb)⟩
  exact_mod_cast zle

#print axioms packet_child
#print axioms packet_rank_finite
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
