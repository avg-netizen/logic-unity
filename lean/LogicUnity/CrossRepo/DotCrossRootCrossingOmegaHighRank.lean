import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaHigh
import LogicUnity.CrossRepo.RawFrozenSuffixRank
import LogicUnity.CrossRepo.RawRankCutCertificates
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion RawRankCutCertificates RawPrefixRelativeRank
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem leafHigh_append {D E : Pat} (h : LeafHighBody D) (k : LeafHighBody E) : LeafHighBody (D++E) :=
  fun r m=>(List.mem_append.mp m).elim (h r) (k r)

theorem remap_leafHigh_list {i : ℕ} {t : Row×ℕ} (u : RowAt i t) (ht : High t.1)
    {D E : Pat} (run : optMap (remap t) D=some E) (h : LeafHighBody D) : LeafHighBody E := by
  have rel := optMap_rel _ run
  clear run
  induction rel with
  | nil => intro r m;contradiction
  | @cons x y X Y xy rel ih =>
    intro r m
    rcases List.mem_cons.mp m with rfl|mt
    · exact remap_leafHigh u ht (h x (by simp)) xy
    · exact ih (fun s ms=>h s (by simp [ms])) r mt

theorem leafHigh_copy_body {D E : Pat} {t : Row×ℕ} (v : Valid (base++D++[t]))
    (ht : High t.1) (h : LeafHighBody D) (e : copiedBody D t=some E) : LeafHighBody E := by
  have lo := active_cut (rowAt_last v) (.inl ht)
  have incl : ∀ r∈spanRows (base++D) t,r∈D := by
    unfold spanRows
    rw [List.drop_append,List.drop_of_length_le (by change 2≤cutLo t-1;omega),List.nil_append]
    exact fun r hit=>List.mem_of_mem_drop (List.mem_of_mem_take hit)
  exact remap_leafHigh_list (rowAt_last v) ht e (fun r m=>h r (incl r m))

theorem leafHigh_kind_high {P : Pat} {r : Row×ℕ} (v : Valid P) (h : High r.1) :
    Raw.kind (P++[r])=.M := by
  obtain ⟨s,l⟩ := r
  rw [kind_concat (by have :=v.base_len;omega)]
  have e : s.take 3≠[0,1,2] := by
    intro e
    have z : 0∈s.take 3 := by simp [e]
    have := h 0 (List.mem_of_mem_take z)
    omega
  simp [e]

theorem leafHigh_kind_leaf {P : Pat} {z : Row} (v : Valid P) (len : z.length=2) :
    Raw.kind (P++[([0,1,2]++z,2)])=.successor := by
  rw [kind_concat (by have :=v.base_len;omega)]
  simp [len]

theorem leafHigh_no_limit {D : Pat} (v : Valid (base++D)) (h : LeafHighBody D) :
    Raw.case (base++D)≠.limit := by
  rcases nil_or_last D with rfl|⟨E,r,rfl⟩
  · decide
  have vp : Valid (base++E) := by
    apply v.prefix (List.prefix_append ..)
    rw [←List.append_assoc];exact List.prefix_append ..
  rw [←List.append_assoc,Raw.case,if_neg (by simp [base])]
  split
  · decide
  · cases h r (by simp) with
    | high r=>rw [leafHigh_kind_high vp r];decide
    | leaf l h=>rw [leafHigh_kind_leaf vp l];decide

theorem leafHigh_M {D Q : Pat} (v : Valid (base++D)) (h : LeafHighBody D)
    (cl : Raw.case (base++D)=.M) (m : M (base++D)=some Q) :
    ∃ E,Q=base++E ∧ LeafHighBody E := by
  rcases nil_or_last D with rfl|⟨E,t,rfl⟩
  · simp [show Raw.case base=.zero by decide] at cl
  have vp : Valid (base++E) := by
    apply v.prefix (List.prefix_append ..)
    rw [←List.append_assoc];exact List.prefix_append ..
  have vv : Valid (base++E++[t]) := by simpa only [List.append_assoc] using v
  have high : High t.1 := by
    cases h t (by simp) with
    | high r=>exact r
    | leaf len hz=>
      rw [←List.append_assoc,Raw.case,if_neg (by simp [base])] at cl
      split at cl
      · contradiction
      · rw [leafHigh_kind_leaf vp len] at cl
        contradiction
  have lo := active_cut (rowAt_last vv) (.inl high)
  have c := copy_at_base vv lo
  have he : LeafHighBody E := fun r m=>h r (List.mem_append_left _ m)
  rw [←List.append_assoc] at m
  change (copied (base++E++[t])).map canonical=some Q at m
  rw [c] at m
  cases cp : copiedBody E t with
  | none => simp [cp] at m
  | some C =>
    have hc := leafHigh_copy_body vv high he cp
    have eq : canonical (base++E++C)=Q := by simpa only [cp,Option.map_some,Option.some.injEq] using m
    have cv : Valid (base++(E++C)) := by
      rw [←List.append_assoc]
      apply copied_valid vv
      rw [c,cp];rfl
    have e := leafHigh_normalizes cv (leafHigh_append he hc) (canonical_path _)
    rw [←List.append_assoc,eq] at e
    exact e

theorem leafHigh_drop {D : Pat} (ne : D≠[]) (h : LeafHighBody D) :
    ∃ E,(base++D).dropLast=base++E ∧ LeafHighBody E := by
  obtain ⟨E,t,rfl⟩ := (nil_or_last D).resolve_left ne
  exact ⟨E,by rw [←List.append_assoc,List.dropLast_concat],fun r m=>h r (List.mem_append_left _ m)⟩

/-- No limit case occurs anywhere in the actual call cone of a
leaf/high body. Thus if it is ranked, its rank is finite. This
does not impose a finite call bound in advance. -/
theorem leafHigh_rank_nat {P : Pat} {x : O} (r : HasRankRaw P x) :
    ∀ D,P=base++D→Valid P→LeafHighBody D→∃ n:ℕ,x=(n:O) := by
  induction r with
  | zero cl=>intro D e v h;exact ⟨0,by simp⟩
  | @del P a cl _ ih=>
    intro D e v h
    subst P
    have ne : D≠[] := by intro eq;subst D;simp [show Raw.case base=.zero by decide] at cl
    obtain ⟨E,s,he⟩ := leafHigh_drop ne h
    have run : rawStep (base++D) 0=some ((base++D).dropLast) := by rw [rawStep,cl];rfl
    exact ih E s (raw_call_valid v run) he
  | @succ P a cl _ ih=>
    intro D e v h
    subst P
    have ne : D≠[] := by intro eq;subst D;simp [show Raw.case base=.zero by decide] at cl
    obtain ⟨E,s,he⟩ := leafHigh_drop ne h
    have run : rawStep (base++D) 0=some ((base++D).dropLast) := by rw [rawStep,cl];rfl
    obtain ⟨n,hn⟩ := ih E s (raw_call_valid v run) he
    exact ⟨n+1,by rw [hn,Nat.cast_succ]⟩
  | @trans P Q a cl m _ ih=>
    intro D e v h
    subst P
    obtain ⟨E,s,he⟩ := leafHigh_M v h cl m
    have run : rawStep (base++D) 0=some Q := by rw [rawStep,cl];exact m
    exact ih E s (raw_call_valid v run) he
  | @lim P f q cl e rs ih=>
    intro D s v h
    subst P
    exact (leafHigh_no_limit v h cl).elim

/-- A relative execution has an actual path to its base cut. -/
theorem relative_reaches {U P : Pat} {a : O} (r : Relative U P a) : Reaches P U := by
  induction r with
  | cut=>exact .refl _
  | del _ cl _ ih=>exact (Reaches.call ⟨0,by simp [rawStep,cl]⟩).trans ih
  | succ _ cl _ ih=>exact (Reaches.call ⟨0,by simp [rawStep,cl]⟩).trans ih
  | trans _ cl m _ ih=>exact (Reaches.call ⟨0,by rw [rawStep,cl];exact m⟩).trans ih
  | lim f q _ cl e rs ih=>exact (Reaches.openAt cl (e 0)).trans (ih 0)

/-- General high/leaf shadow payoff: for ANY valid source and
stable valid host, rankedness of the actual shadow forces an
exact finite gain from the host, with no Flat or FlatAny
certificate hypothesis and no exclusion of low source cuts. -/
theorem shadow_rank_finite {H P : Pat} (h : Valid H) (sh : Stable H) (v : Valid P) {x : O}
    (r : HasRankRaw (shadow H P) x) :
    ∃ (b : O) (n : ℕ),HasRankRaw H b ∧ HasRankRaw (base++shadowBody P) (n:O) ∧ x=b+(n:O) := by
  let D := shadowBody P
  have hv : Valid (base++D) := shadowBase_eq P ▸ shadow_valid (valid_iff_syntax.mpr (by decide) : Valid base) v
  have hs := shadowBody_high P
  have e := shadow_inflate h P
  have rr := erase_ranked h sh hv hs.isolated ⟨x,e ▸ r⟩
  obtain ⟨a,ra⟩ := rr
  obtain ⟨n,eq⟩ := leafHigh_rank_nat ra _ rfl hv hs
  rw [eq] at ra
  have rel := attach_suffix_rank h sh ra rfl hv hs.isolated
  obtain ⟨b,_,rb⟩ := rank_below_reaches (e ▸ r) (relative_reaches rel)
  exact ⟨b,n,rb,ra,hasRankRaw_unique r (e.symm ▸ rel.attach rb)⟩

#print axioms leafHigh_rank_nat
#print axioms relative_reaches
#print axioms shadow_rank_finite
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
