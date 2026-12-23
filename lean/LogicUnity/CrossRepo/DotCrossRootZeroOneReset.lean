import LogicUnity.CrossRepo.DotCrossRootZeroOneBase
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketIter
import LogicUnity.CrossRepo.DotCrossRootCrossingCopyCases
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootZeroOne
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Whether a true M is ever encountered while removing the suffix
from the end, before the first such M (which performs full
completion). Native successors/limits cannot occur in a gap body. -/
def resetScan (H D : Pat) : Bool :=
  (List.range D.length).any (fun j=>Raw.case (H++D.take (j+1))==.M)

theorem gap_any_congr {α : Type} (L : List α) {f g : α → Bool}
    (h : ∀ x ∈ L,f x=g x) : L.any f=L.any g := by
  induction L with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.any_cons,h x (by simp),ih (fun y m=>h y (by simp [m]))]

theorem resetScan_snoc (H D : Pat) (t : Row×ℕ) :
    resetScan H (D++[t])=(resetScan H D || (Raw.case (H++D++[t])==.M)) := by
  unfold resetScan
  rw [List.length_append,List.length_singleton,List.range_succ,List.any_append]
  have e : (List.range D.length).any (fun j=>Raw.case (H++(D++[t]).take (j+1))==.M)=
      (List.range D.length).any (fun j=>Raw.case (H++D.take (j+1))==.M) := by
    apply gap_any_congr
    intro j m
    rw [List.take_append_of_le_length (by have :=List.mem_range.mp m;omega)]
  rw [e]
  have tt : (D++[t]).take (D.length+1)=D++[t] := List.take_of_length_le (by simp)
  simp only [List.any_cons,List.any_nil,Bool.or_false,tt,List.append_assoc]

theorem resetScan_append (H D E : Pat) :
    resetScan H (D++E)=(resetScan H D || resetScan (H++D) E) := by
  induction E using List.reverseRecOn with
  | nil=>simp [resetScan]
  | append_singleton E r ih=>
    rw [←List.append_assoc,resetScan_snoc,ih,resetScan_snoc,List.append_assoc,Bool.or_assoc]
    simp only [List.append_assoc]

theorem resetScan_inflate {H D : Pat} (h : Valid H) (v : Valid (base++D)) :
    resetScan H (Lift (H.length-2) D)=resetScan base D := by
  unfold resetScan Lift
  rw [List.length_map]
  apply gap_any_congr
  intro j m
  have fit := List.mem_range.mp m
  rw [←List.map_take]
  change (Raw.case (inflate H (D.take (j+1)))==.M)=(Raw.case (base++D.take (j+1))==.M)
  have pre : base++D.take (j+1)<+:base++D := by
    obtain ⟨E,e⟩ := List.take_prefix (j+1) D
    exact ⟨E,by rw [List.append_assoc,e]⟩
  have vp : Valid (base++D.take (j+1)) := v.prefix (List.prefix_append ..) pre
  have ne : D.take (j+1)≠[] := by
    intro e
    have z := congrArg List.length e
    simp [List.length_take,Nat.min_eq_left (show j+1 ≤ D.length by omega)] at z
  rw [case_inflate_any h vp ne]

theorem rank_del_iff {P : Pat} {x : O} (cl : Raw.case P=.del) :
    HasRankRaw P x ↔ HasRankRaw P.dropLast x := by
  constructor
  · intro r
    cases r with
    | zero c=>rw [cl] at c;contradiction
    | del c r=>exact r
    | succ c _=>rw [cl] at c;contradiction
    | trans c _ _=>rw [cl] at c;contradiction
    | lim _ _ c _ _=>rw [cl] at c;contradiction
  · exact HasRankRaw.del cl

/-- Exact reset choice even on UNSTABLE hosts, on every ranked
gap-body input. Scan the actual prefixes; either all rows are
deletions (raw host) or a genuine M occurs (completed host).
Once M occurs, the rest is rank-neutral. -/
theorem gap_rank_selected_pair {H D : Pat} (h : Valid H) (v : Valid (H++D)) (g : GapRows (off H) D)
    {x : O} (r : HasRankRaw (H++D) x) :
    GapPath (if resetScan H D then canonical H else H) (H++D) ∧
      HasRankRaw (if resetScan H D then canonical H else H) x := by
  induction D using List.reverseRecOn generalizing x with
  | nil=>
    simp only [resetScan,List.length_nil,List.range_zero,List.any_nil,Bool.false_eq_true,if_false,List.append_nil] at r ⊢
    exact ⟨.stop,r⟩
  | append_singleton D t ih=>
    have vv : Valid (H++D++[t]) := by simpa only [List.append_assoc] using v
    have vp : Valid (H++D) := vv.prefix (h.starts.trans (List.prefix_append ..)) (List.prefix_append ..)
    have gd : GapRows (off H) D := fun r m=>g r (List.mem_append_left _ m)
    have gt := g t (by simp)
    rcases gap_case h g (by simp : D++[t]≠[]) with cl|cl
    · have cl' : Raw.case (H++D++[t])=.del := by simpa only [List.append_assoc] using cl
      have rr := (rank_del_iff cl).mp r
      rw [←List.append_assoc,List.dropLast_concat] at rr
      rw [resetScan_snoc,cl']
      rw [show (Case.del == Case.M)=false by decide,Bool.or_false]
      obtain ⟨p,rk⟩ := ih vp gd rr
      exact ⟨.del cl (by simpa only [←List.append_assoc,List.dropLast_concat] using p),rk⟩
    · have cl' : Raw.case (H++D++[t])=.M := by simpa only [List.append_assoc] using cl
      have rr : HasRankRaw (H++D++[t]) x := by simpa only [List.append_assoc] using r
      have cp : ∃ Q,copied (H++D++[t])=some Q := by
        cases e : copied (H++D++[t]) with
        | some Q=>exact ⟨Q,rfl⟩
        | none=>
          rw [Raw.case,if_neg (by have:=h.base_len;simp;omega),e] at cl'
          contradiction
      obtain ⟨Q,cp⟩ := cp
      obtain ⟨E,e,ge⟩ := gap_copy_tag h vv gd gt cp
      have vc := e ▸ copied_valid vv cp
      have m : M (H++D++[t])=some (canonical (H++E)) := by
        change (copied (H++D++[t])).map canonical=_
        rw [cp,e];rfl
      have r' := (rank_M_iff_here cl' m).mp rr
      obtain ⟨F,ef,gf⟩ := gap_canonical_any h vc ge
      have res := gap_rank_neutral r' ef (canon_valid h) (canonical_stable h) (canon_valid vc) gf
      rw [resetScan_snoc,cl']
      have p := gap_rank_path r' ef (canon_valid h) (canonical_stable h) (canon_valid vc) gf
      exact ⟨by simpa [cl,cl',List.append_assoc] using (GapPath.trans cl' m p), by simpa using res⟩

theorem gap_rank_selected {H D : Pat} (h : Valid H) (v : Valid (H++D)) (g : GapRows (off H) D)
    {x : O} (r : HasRankRaw (H++D) x) :
    HasRankRaw (if resetScan H D then canonical H else H) x :=
  (gap_rank_selected_pair h v g r).2

theorem gap_selected_iff_run {H D : Pat} (h : Valid H) (v : Valid (H++D)) (g : GapRows (off H) D)
    (x : O) :
    HasRankRaw (H++D) x ↔
      (∃ n,gapRun (if resetScan H D then canonical H else H) n (H++D)=true) ∧
      HasRankRaw (if resetScan H D then canonical H else H) x :=
  ⟨fun r=>let p := gap_rank_selected_pair h v g r;⟨gapRun_complete p.1,p.2⟩,
    fun ⟨p,r⟩=>(gapRun_sound p.choose_spec).rank r⟩

theorem gap_rank_inflated {H D : Pat} (h : Valid H) (v : Valid (base++D)) (g : GapRows 3 D)
    {x : O} (r : HasRankRaw (inflate H D) x) :
    HasRankRaw (if resetScan base D then canonical H else H) x := by
  have a : 3+(H.length-2)=off H := by have:=h.base_len;unfold off;omega
  have gg : GapRows (off H) (Lift (H.length-2) D) := a ▸ lift_gap g
  have rr := gap_rank_selected h (inflate_valid h v) gg r
  rwa [resetScan_inflate h v] at rr

theorem gap_copies {D : Pat} (g : GapRows 3 D) : ∀ n,GapRows 3 (RawTransientClosure.copies 3 D n)
  | 0=>by intro r m;contradiction
  | n+1=>by
    rw [RawTransientClosure.copies]
    apply gap_append (gap_copies g n)
    intro r mr x mx
    have q := lift_gap (d:=D.length*n) g r mr x mx
    rcases q with q|q
    · exact Or.inl q
    · exact Or.inr (by omega)

theorem resetScan_copies {D : Pat} (v : Valid (base++D)) :
    ∀ n>0,resetScan base (RawTransientClosure.copies 3 D n)=resetScan base D := by
  intro n
  induction n with
  | zero=>intro p;omega
  | succ n ih=>
    intro _
    rw [RawTransientClosure.copies,resetScan_append]
    let H := base++RawTransientClosure.copies 3 D n
    have hv : Valid H := by
      change Valid (base++RawTransientClosure.copies 3 D n)
      rw [←inflate_base,←packetIter_copies (valid_iff_syntax.mpr (by decide) : Valid base)]
      exact packetIter_valid (valid_iff_syntax.mpr (by decide)) v n
    have len : H.length-2=D.length*n := by simp [H,base,RawTransientClosure.copies_len]
    change (resetScan base (RawTransientClosure.copies 3 D n) ||
      resetScan H (Lift (D.length*n) D))=resetScan base D
    rw [←len,resetScan_inflate hv v]
    by_cases z : n=0
    · subst n; simp [RawTransientClosure.copies,resetScan]
    · rw [ih (Nat.pos_of_ne_zero z),Bool.or_self]

/-- A native omega pointer over any gap body is exactly rank-neutral
or a single canonical reset, on every ranked target. Every actual
dyadic child has the same selected-prefix rank, even with crossing
low M, no need to materialize the children to name the limit. -/
theorem gapOmega_rank_exact {H D : Pat} (h : Valid H) (v : Valid (base++D)) (g : GapRows 3 D)
    (pos : 0 < D.length) {x : O} (r : HasRankRaw (packetOmega H D) x) :
    HasRankRaw (if resetScan base D then canonical H else H) x := by
  have cl := packetOmega_case h v
  cases r with
  | zero c=>rw [cl] at c;contradiction
  | del c _=>rw [cl] at c;contradiction
  | succ c _=>rw [cl] at c;contradiction
  | trans c _ _=>rw [cl] at c;contradiction
  | lim f q c e rs=>
    have each (n : ℕ) : HasRankRaw (if resetScan base D then canonical H else H) (f n) := by
      have eq := Option.some.inj ((e n).symm.trans (packetOmega_child h v pos n))
      have r := eq ▸ rs n
      rw [packetIter_copies h] at r
      have vb : Valid (base++RawTransientClosure.copies 3 D (2^(n+1))) := by
        rw [←inflate_base,←packetIter_copies (valid_iff_syntax.mpr (by decide) : Valid base)]
        exact packetIter_valid (valid_iff_syntax.mpr (by decide)) v _
      have z := gap_rank_inflated h vb (gap_copies g _) r
      rwa [resetScan_copies v _ (by positivity)] at z
    have re : ∀ n,f n=f 0 := fun n=>hasRankRaw_unique (each n) (each 0)
    have sup : (⨆ n,f n)=f 0 := by simp_rw [re]; simp
    rw [sup]
    exact each 0

theorem gapOmega_rank_iff_run {H D : Pat} (h : Valid H) (v : Valid (base++D)) (g : GapRows 3 D)
    (pos : 0 < D.length) (x : O) :
    HasRankRaw (packetOmega H D) x ↔
      HasRankRaw (if resetScan base D then canonical H else H) x ∧
      (∀ n : ℕ,∃ fuel,gapRun (if resetScan base D then canonical H else H) fuel
          (packetIter H D (2^(n+1)))=true) := by
  let K := if resetScan base D then canonical H else H
  have cl := packetOmega_case h v
  have child (n : ℕ) : E (packetOmega H D) (n+1)=some (packetIter H D (2^(n+1))) :=
    packetOmega_child h v pos n
  have paths (n : ℕ) {y : O} (r : HasRankRaw (packetIter H D (2^(n+1))) y) :
      GapPath K (packetIter H D (2^(n+1))) := by
    let C := RawTransientClosure.copies 3 D (2^(n+1))
    have vb : Valid (base++C) := by
      rw [←inflate_base,←packetIter_copies (valid_iff_syntax.mpr (by decide) : Valid base)]
      exact packetIter_valid (valid_iff_syntax.mpr (by decide)) v _
    have a : 3+(H.length-2)=off H := by have:=h.base_len;unfold off;omega
    have gg : GapRows (off H) (Lift (H.length-2) C) := a ▸ lift_gap (gap_copies g _)
    rw [packetIter_copies h] at r ⊢
    have p := (gap_rank_selected_pair h (inflate_valid h vb) gg r).1
    rw [resetScan_inflate h vb,resetScan_copies v _ (by positivity)] at p
    exact p
  constructor
  · intro r
    refine ⟨gapOmega_rank_exact h v g pos r,?_⟩
    cases r with
    | zero c=>rw [cl] at c;contradiction
    | del c _=>rw [cl] at c;contradiction
    | succ c _=>rw [cl] at c;contradiction
    | trans c _ _=>rw [cl] at c;contradiction
    | lim f q c e rs=>
      intro n
      have eq := Option.some.inj ((e n).symm.trans (child n))
      exact gapRun_complete (paths n (eq ▸ rs n))
  · intro hr
    have r : HasRankRaw (packetOmega H D) (⨆ _ : ℕ,x) :=
      .lim (fun _=>x) (fun n=>packetIter H D (2^(n+1))) cl child
        (fun n=>(gapRun_sound (hr.2 n).choose_spec).rank hr.1)
    simpa using r

#print axioms gap_rank_selected
#print axioms gap_rank_inflated
#print axioms gapOmega_rank_exact
#print axioms gap_selected_iff_run
#print axioms gapOmega_rank_iff_run
end LogicUnity.CrossRepo.DotCrossRootZeroOne

