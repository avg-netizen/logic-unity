import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacket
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

def packetIter (H B : Pat) : ℕ→Pat
  | 0=>H
  | n+1=>inflate (packetIter H B n) B

theorem packetIter_valid {H B : Pat} (h : Valid H) (v : Valid (base++B)) :
    ∀ n,Valid (packetIter H B n)
  | 0=>h
  | n+1=>inflate_valid (packetIter_valid h v n) v

theorem packetIter_stable {H B : Pat} (h : Valid H) (s : Stable H) (v : Valid (base++B)) (sv : Stable (base++B)) :
    ∀ n,Stable (packetIter H B n)
  | 0=>s
  | n+1=>stable_after_copy v sv (packetIter_valid h v n).starts (packetIter_stable h s v sv n)

theorem packet_canonical {H D : Pat} {t : Row×ℕ} (h : Valid H) (p : CrossingPacket D t) :
    canonical (inflate H (D++[t]))=inflate (canonical H) (D++[t]) := by
  obtain ⟨E,e,f⟩ := canonical_inflate_any h p.validBody
  rw [canon_fixed p.stableBody] at e
  rw [f,←List.append_cancel_left e]

theorem packetIter_canonical {H D : Pat} {t : Row×ℕ} (h : Valid H) (p : CrossingPacket D t) :
    ∀ n,canonical (packetIter H (D++[t]) n)=packetIter (canonical H) (D++[t]) n
  | 0=>rfl
  | n+1=>by
    rw [packetIter,packet_canonical (packetIter_valid h p.validBody n) p,packetIter_canonical h p n,packetIter]

theorem packetIter_rank_finite_stable {H D : Pat} {t : Row×ℕ} (h : Valid H) (s : Stable H)
    (p : CrossingPacket D t) (n : ℕ) {x : O} (r : HasRankRaw (packetIter H (D++[t]) n) x) :
    ∃ b k,HasRankRaw H b ∧ n≤k ∧ x=b+(k:O) := by
  induction n generalizing x with
  | zero=>exact ⟨x,0,r,by simp,by simp⟩
  | succ n ih=>
    obtain ⟨a,k,ra,lk,eq⟩ := packet_rank_finite (packetIter_valid h p.validBody n) p r
    rw [canon_fixed (packetIter_stable h s p.validBody p.stableBody n)] at ra
    obtain ⟨b,j,rb,lj,ej⟩ := ih ra
    refine ⟨b,j+k,rb,by omega,?_⟩
    rw [eq,ej,Nat.cast_add,add_assoc]

/-- With an unstable host, the first nontrivial iteration uses the
completed host rank. Subsequent canonical prefixes are the stable
iterations over that completed host. No false commutation assumption
between M and prefix completion is needed. -/
theorem packetIter_rank_finite_any {H D : Pat} {t : Row×ℕ} (h : Valid H)
    (p : CrossingPacket D t) (n : ℕ) {x : O}
    (r : HasRankRaw (packetIter H (D++[t]) (n+1)) x) :
    ∃ b k,HasRankRaw (canonical H) b ∧ n+1≤k ∧ x=b+(k:O) := by
  obtain ⟨a,k,ra,lk,eq⟩ := packet_rank_finite (packetIter_valid h p.validBody n) p r
  rw [packetIter_canonical h p n] at ra
  obtain ⟨b,j,rb,lj,ej⟩ := packetIter_rank_finite_stable (canon_valid h) (canonical_stable h) p n ra
  refine ⟨b,j+k,rb,by omega,?_⟩
  rw [eq,ej,Nat.cast_add,add_assoc]

theorem lift_comp (B : Pat) (a b : ℕ) : Lift a (Lift b B)=Lift (a+b) B := by
  simp only [Lift,List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  unfold sh
  simp only [Function.comp_apply]
  split_ifs <;> omega

theorem packetIter_copies {H B : Pat} (h : Valid H) (n : ℕ) :
    packetIter H B n=inflate H (RawTransientClosure.copies 3 B n) := by
  have l := h.base_len
  induction n with
  | zero=>simp [packetIter,inflate,Lift,RawTransientClosure.copies]
  | succ n ih=>
    rw [packetIter,ih,RawTransientClosure.copies]
    have len : (inflate H (RawTransientClosure.copies 3 B n)).length-2=(H.length-2)+B.length*n := by
      simp only [inflate,Lift,List.length_append,List.length_map,copies_len];omega
    unfold inflate at len ⊢
    rw [len]
    change H++Lift (H.length-2) (RawTransientClosure.copies 3 B n)++Lift (H.length-2+B.length*n) B=
      H++Lift (H.length-2) (RawTransientClosure.copies 3 B n++Lift (B.length*n) B)
    rw [show Lift (H.length-2) (RawTransientClosure.copies 3 B n++Lift (B.length*n) B)=
      Lift (H.length-2) (RawTransientClosure.copies 3 B n)++Lift (H.length-2) (Lift (B.length*n) B) by simp [Lift],
      lift_comp,List.append_assoc]

def packetOmega (H B : Pat) : Pat := inflate H B++[nodeRow (off H) ((inflate H B).length+1)]

theorem packetOmega_valid {H B : Pat} (h : Valid H) (v : Valid (base++B)) (pos : 0<B.length) : Valid (packetOmega H B) := by
  apply valid_snoc (inflate_valid h v)
  let a := off H
  let i := (inflate H B).length+1
  have aa : 3≤a := by have :=h.base_len;unfold a off;omega
  have lt : a < i := by simp [a,i,off,inflate,Lift];omega
  change RowAt i (nodeRow a i)
  refine ⟨?_,by simp [nodeRow,show a≠0 by omega],?_,?_,by simp [nodeRow,StepAllowed,show a≠0 by omega]⟩
  · simp [nodeRow,show a≠0 by omega,Increasing,List.pairwise_cons,show 0<a by omega,show 1<a by omega,show 2<a by omega,
      show 0 < i by omega,show 1 < i by omega,show 2 < i by omega,lt,show a < i+1 by omega]
    all_goals omega
  · simp [nodeRow,show a≠0 by omega,fromEnd]
  · simp [nodeRow,show a≠0 by omega,fromEnd]

theorem packetOmega_case {H B : Pat} (h : Valid H) (v : Valid (base++B)) : Raw.case (packetOmega H B)=.limit := by
  obtain ⟨D,e⟩ := (inflate_valid h v).starts
  unfold packetOmega
  rw [←e,case_node,if_neg (by unfold off;omega)]

theorem packetOmega_child {H B : Pat} (h : Valid H) (v : Valid (base++B))
    (pos : 0<B.length) (n : ℕ) :
    E (packetOmega H B) (n+1)=some (packetIter H B (2^(n+1))) := by
  have vp := packetOmega_valid h v pos
  change Valid (inflate H B++[nodeRow (off H) ((inflate H B).length+1)]) at vp
  have l : 3≤off H := by have:=h.base_len;unfold off;omega
  have fit : off H≤(inflate H B).length := by simp [inflate,Lift,off];omega
  have step := node_step vp l fit n
  change rawStep (packetOmega H B) n=_ at step
  rw [rawStep,packetOmega_case h v] at step
  change E (packetOmega H B) (n+1)=_ at step
  rw [step,packetIter_copies h]
  have atH : off H-1=H.length := by simp [off]
  rw [atH]
  unfold inflate
  rw [List.take_left,List.drop_left]
  have e := copies_map (c:=3) (p:=3) (d:=H.length-2) le_rfl B (2^(n+1))
  have a : 3+(H.length-2)=off H := by have:=h.base_len;unfold off;omega
  rw [←a]
  unfold Lift
  rw [e]

/-- Exact rank on the ENTIRE ranked packet-omega domain.
The packet can have arbitrary width, arbitrary length and multiple
high rows, and its copy can cross arbitrarily many preceding
replica seams. Only the local leaf/high and M-tag tests restrict it.
No sampled child names, flat interpreter, or global rank-existence
hypothesis is used. -/
theorem packetOmega_ranked_exact {H D : Pat} {t : Row×ℕ} (h : Valid H)
    (p : CrossingPacket D t) {x : O} (r : HasRankRaw (packetOmega H (D++[t])) x) :
    ∃ b,HasRankRaw (canonical H) b ∧ x=b+ω := by
  have cl := packetOmega_case h p.validBody
  cases r with
  | zero c=>rw [cl] at c;contradiction
  | del c _=>rw [cl] at c;contradiction
  | succ c _=>rw [cl] at c;contradiction
  | trans c _ _=>rw [cl] at c;contradiction
  | lim f q c e rs=>
    have rankEach (n : ℕ) :
        ∃ (b : O) (k : ℕ),HasRankRaw (canonical H) b ∧ 2^(n+1)≤k ∧ f n=b+(k:O) := by
      have eq := Option.some.inj ((e n).symm.trans (packetOmega_child h p.validBody (by simp) n))
      have z := eq ▸ rs n
      obtain ⟨m,em⟩ := Nat.exists_eq_succ_of_ne_zero (by exact Nat.ne_of_gt (Nat.one_le_two_pow (n:=n+1)))
      rw [em] at z ⊢
      exact packetIter_rank_finite_any h p m z
    obtain ⟨b,k,rb,_,_⟩ := rankEach 0
    have each (n : ℕ) : ∃ k:ℕ,2^(n+1)≤k ∧ f n=b+(k:O) := by
      obtain ⟨c,k,rc,l,eq⟩ := rankEach n
      exact ⟨k,l,hasRankRaw_unique rc rb ▸ eq⟩
    choose K hK eK using each
    refine ⟨b,rb,?_⟩
    simp_rw [eK]
    rw [←Ordinal.iSup_add_natCast]
    apply le_antisymm
    · exact Ordinal.iSup_le fun n=>Ordinal.le_iSup (fun m:ℕ=>b+(m:O)) (K n)
    · apply Ordinal.iSup_le
      intro n
      have q : n≤2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1);omega
      have u : (n:O)≤(K n:O) := by exact_mod_cast q.trans (hK n)
      exact (add_le_add_right u b).trans (Ordinal.le_iSup _ n)

#print axioms packetIter_rank_finite_any
#print axioms packetOmega_child
#print axioms packetOmega_ranked_exact
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
