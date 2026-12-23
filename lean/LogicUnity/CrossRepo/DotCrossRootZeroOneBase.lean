import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaHigh
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaComplete
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaFlatAny
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootZeroOne
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy
open scoped Ordinal

def Gap (a x : ℕ) : Prop := x ≤ 1 ∨ a ≤ x
def GapRows (a : ℕ) (D : Pat) : Prop := ∀ r ∈ D,∀ x ∈ r.1,Gap a x

theorem gap_append {a : ℕ} {D E : Pat} (h : GapRows a D) (k : GapRows a E) : GapRows a (D++E) :=
  fun r m=>(List.mem_append.mp m).elim (h r) (k r)

theorem gap_getD {a : ℕ} {s : Row} (h : ∀ x ∈ s,Gap a x) {i : ℕ} (fit : i < s.length) :
    Gap a (s.getD i 0) := by
  rw [List.getD_eq_getElem _ _ fit]
  exact h _ (List.getElem_mem _)

theorem gap_fromEnd {a : ℕ} {s : Row} (h : ∀ x ∈ s,Gap a x) {i : ℕ} (pos : 0 < i) (fit : i ≤ s.length) :
    Gap a (fromEnd s i) := gap_getD h (by omega)

theorem pred_gap {D : Pat} (v : Valid (base++D)) (h : GapRows 3 D) {x : ℕ} (lo : 3 ≤ x) (hi : x ≤ (base++D).length) :
    Gap 3 (predecessor (base++D) x) := by
  have fit : x-1 < (base++D).length := by omega
  have rr := v.rows (x-1) fit
  have k : base.length ≤ x-1 := by change 2 ≤ x-1;omega
  unfold predecessor
  rw [List.getD_eq_getElem _ _ fit,List.getElem_append_right k]
  have xd : x-1-base.length < D.length := by simp only [List.length_append] at fit; omega
  have hz : 3 ≤ (D[x-1-base.length]'xd).1.length := by simpa only [List.getElem_append_right k] using rr.nontrivial
  exact gap_fromEnd (h _ (List.getElem_mem _)) (by decide) hz

theorem gap_chain {D : Pat} (v : Valid (base++D)) (h : GapRows 3 D)
    {l : ℕ} (lo : 1 ≤ l) :
    ∀ fuel x, x ≤ (base++D).length → Gap 3 x → ∀ z ∈ chainXs (base++D) l fuel x,Gap 3 z := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hx ax z m
    simp [chainXs] at m
    exact m.symm ▸ ax
  | succ fuel ih =>
    intro x hx ax z m
    by_cases active : l < x
    · have a3 : 3 ≤ x := by rcases ax with a|a <;> omega
      have p := predecessor_lt v (by omega : 0 < x) hx
      have hp := pred_gap v h a3 hx
      rw [chainXs,if_pos active] at m
      change z ∈ x::chainXs (base++D) l fuel (predecessor (base++D) x) at m
      rcases List.mem_cons.mp m with rfl|mt
      · exact ax
      · exact ih _ (p.le.trans hx) hp z mt
    · simp [chainXs,active] at m
      exact m.symm ▸ ax

theorem gap_sorted_high {D : Pat} (v : Valid (base++D)) (h : GapRows 3 D)
    {l u : ℕ} (lo : 1 ≤ l) (fit : u ≤ (base++D).length) (gu : Gap 3 u) :
    High ((inserted (base++D) l u).insertionSort (· ≤ ·)) := by
  intro z m
  have inside := (inserted_sort v (lo:=l) (hi:=u) fit).2 z m
  have pp : ((inserted (base++D) l u).insertionSort (· ≤ ·)).Perm (inserted (base++D) l u) := List.perm_insertionSort ..
  have m' := pp.mem_iff.mp m
  have mc : z ∈ chainXs (base++D) l u u := by
    exact List.mem_of_mem_drop (List.mem_of_mem_dropLast m')
  have g := gap_chain v h lo u u fit gu z mc
  rcases g with g|g <;> omega

theorem gap_compBlock {r : Row×ℕ} (g : ∀ x ∈ r.1,Gap 3 x) (i : ℕ) (lo : 3 ≤ i)
    (S : Row) (hs : High S) : GapRows 3 (compBlock r i S) := by
  have gen (T : Row) (ht : High T) (k : ℕ) :
      ∀ x ∈ completedCore r T++List.range' (i+1) k,Gap 3 x := by
    intro x m
    simp only [completedCore,List.mem_append] at m
    rcases m with ((a|b)|c)|d
    · exact g _ (List.mem_of_mem_take a)
    · exact .inr (ht _ b)
    · exact g _ (List.mem_of_mem_drop (List.mem_of_mem_dropLast c))
    · obtain ⟨j,_,rfl⟩ := List.mem_range'.mp d
      exact .inr (by omega)
  intro t m
  unfold compBlock at m
  rcases List.mem_append.mp m with old|last
  · obtain ⟨j,mj,rfl⟩ := List.mem_map.mp old
    exact gen _ (fun x m=>hs x (List.mem_of_mem_take m)) _
  · obtain rfl := List.mem_singleton.mp last
    exact gen _ hs _

theorem gap_later {r : Row×ℕ} (h : ∀ x ∈ r.1,Gap 3 x) (i n : ℕ) (lo : 3 ≤ i) :
    ∀ x ∈ (laterRow i n r).1,Gap 3 x := by
  intro x m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  have g := h _ my
  unfold bump Gap at *
  rcases g with g|g <;> split_ifs <;> omega

theorem gap_complete_step {D Q : Pat} (v : Valid (base++D)) (h : GapRows 3 D)
    (st : CompleteStep (base++D) Q) : ∃ E,Q=base++E ∧ GapRows 3 E := by
  cases st with
  | atRow i fit awake =>
    have lo := suitable_after_base v fit awake
    let j := i-2
    have jd : j < D.length := by simp [base] at fit;dsimp [j];omega
    let r := (base++D)[i]
    have atD : r=D[j]'jd := by
      unfold r
      rw [List.getElem_append_right (by change 2 ≤ i;omega)]
      change D[i-2]'(by exact jd)=D[j]'jd
      rfl
    have hr := h r (atD.symm ▸ List.getElem_mem _)
    have rv : RowAt (i+1) r := v.rows i fit
    let T := inserted (base++D) (gapLo r) (gapHi r)
    have full : fullcomp (base++D) (i+1)=comp (base++D) (i+1) T := by
      unfold fullcomp
      rw [Nat.add_sub_cancel,List.getElem?_eq_getElem fit]
      rfl
    by_cases z : T=[]
    · refine ⟨D,?_,h⟩
      rw [full,z];simp [comp]
    let S := T.insertionSort (· ≤ ·)
    have hh : High S := by
      have l := suitable_gapLo_ge_one rv awake
      have hi := (gap_bounds rv awake).2.1
      have g : Gap 3 (gapHi r) := gap_getD hr (by have :=rv.step_fits;omega)
      exact gap_sorted_high v h l (by omega) g
    let E := D.take j++compBlock r (i+1) S++(D.drop (j+1)).map (laterRow (i+1) S.length)
    refine ⟨E,?_,?_⟩
    · rw [full,splice_relation i (List.getElem?_eq_getElem fit) z]
      have pre : (base++D).take i=base++D.take j := by
        rw [List.take_append,List.take_of_length_le (show base.length ≤ i from lo)]
        rfl
      have post : (base++D).drop (i+1)=D.drop (j+1) := by
        rw [List.drop_append,List.drop_of_length_le (show base.length ≤ i+1 by change 2 ≤ i+1;omega),List.nil_append]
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
        · exact h t (List.mem_of_mem_take first)
        · exact gap_compBlock hr (i+1) (by omega) S hh t middle
      · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp tail
        exact gap_later (h q (List.mem_of_mem_drop mq)) (i+1) S.length (by omega)

theorem gap_normalizes {D Q : Pat} (v : Valid (base++D)) (h : GapRows 3 D)
    (st : Normalizes (base++D) Q) : ∃ E,Q=base++E ∧ GapRows 3 E := by
  induction st with
  | refl=>exact ⟨D,rfl,h⟩
  | @tail X Y pre step ih=>
    obtain ⟨E,e,he⟩ := ih
    have vx := completes_valid pre v
    rw [e] at vx step
    exact gap_complete_step vx he step

#print axioms gap_complete_step
#print axioms gap_normalizes
end LogicUnity.CrossRepo.DotCrossRootZeroOne

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootZeroOne
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowCut DotCrossRootWideSeam
open scoped Ordinal
private abbrev O := Ordinal.{0}

def gapDeflate (d : ℕ) (D : Pat) : Pat :=
  D.map (mapRow fun x=>if x < 3 then x else x-d)

theorem gap_lift_deflate {d : ℕ} {D : Pat} (h : GapRows (3+d) D) :
    Lift d (gapDeflate d D)=D := by
  unfold gapDeflate Lift
  rw [List.map_map]
  have eq : D.map (mapRow (sh 3 d) ∘ mapRow (fun x=>if x < 3 then x else x-d))=D.map id := by
    apply List.map_congr_left
    intro r mr
    have row : (r.1.map fun x=>if x < 3 then x else x-d).map (sh 3 d)=r.1 := by
      rw [List.map_map]
      calc
        _ = r.1.map id := by
          apply List.map_congr_left
          intro x mx
          have e := h r mr x mx
          change sh 3 d (if x < 3 then x else x-d)=x
          unfold sh
          rcases e with e|e <;> split_ifs <;> omega
        _ = r.1 := List.map_id _
    change ((r.1.map fun x=>if x < 3 then x else x-d).map (sh 3 d),r.2)=r
    rw [row]
  exact eq.trans (List.map_id _)

theorem deflate_gap {d : ℕ} {D : Pat} (h : GapRows (3+d) D) :
    GapRows 3 (gapDeflate d D) := by
  intro r m x mx
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
  have e := h q mq z mz
  unfold Gap at *
  rcases e with e|e <;> split_ifs <;> omega

theorem lift_gap {d : ℕ} {D : Pat} (h : GapRows 3 D) : GapRows (3+d) (Lift d D) := by
  intro r m x mx
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
  have e := h q mq z mz
  unfold Gap sh at *
  rcases e with e|e <;> split_ifs <;> omega

/-- Actual full completion preserves the missing-base gap at
ANY seam. It may complete the old host, but all the new entries
remain either zero/one or above the new seam. -/
theorem gap_canonical_any {H D : Pat} (h : Valid H) (v : Valid (H++D)) (g : GapRows (off H) D) :
    ∃ E,canonical (H++D)=canonical H++E ∧ GapRows (off (canonical H)) E := by
  let d := H.length-2
  have a : 3+d=off H := by have :=h.base_len;unfold d off;omega
  let B := gapDeflate d D
  have gd : GapRows (3+d) D := a.symm ▸ g
  have e : H++D=inflate H B := by
    unfold inflate B
    rw [show H.length-2=d from rfl,gap_lift_deflate gd]
  have vb := deflate_valid h (e ▸ v)
  obtain ⟨F,ee,ec⟩ := canonical_inflate_any h vb
  obtain ⟨F',ee',gf⟩ := gap_normalizes vb (deflate_gap gd) (canonical_path _)
  have q := List.append_cancel_left (ee.symm.trans ee')
  rw [←q] at gf
  let d' := (canonical H).length-2
  have a' : 3+d'=off (canonical H) := by have :=(canon_valid h).base_len;unfold d' off;omega
  refine ⟨Lift d' F,?_,a' ▸ lift_gap (d:=d') gf⟩
  rw [e,ec]
  rfl

theorem gap_kind {H D : Pat} {r : Row×ℕ} (h : Valid H)
    (g : ∀ x ∈ r.1,Gap (off H) x) : Raw.kind (H++D++[r])=.M := by
  obtain ⟨s,l⟩ := r
  rw [kind_concat (by have :=h.base_len;simp;omega)]
  have e : s.take 3≠[0,1,2] := by
    intro eq
    have z : 2 ∈ s.take 3 := by simp [eq]
    have q := g 2 (List.mem_of_mem_take z)
    have hh := h.base_len
    unfold Gap off at q
    omega
  simp [e]

theorem gap_case {H D : Pat} (h : Valid H) (g : GapRows (off H) D) (ne : D≠[]) :
    Raw.case (H++D)=.del ∨ Raw.case (H++D)=.M := by
  obtain ⟨E,r,rfl⟩ := (nil_or_last D).resolve_left ne
  have gr := g r (by simp)
  rw [←List.append_assoc,Raw.case,if_neg (by have :=h.base_len;simp;omega)]
  split
  · exact .inl rfl
  · exact .inr (gap_kind h gr)

theorem gap_getD_default {a : ℕ} {s : Row} (g : ∀ x ∈ s,Gap a x) (i : ℕ) :
    Gap a (s.getD i 0) := by
  by_cases fit : i < s.length
  · exact gap_getD g fit
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr (not_lt.mp fit)]
    exact .inl (by decide)

theorem gap_apEntry {a i : ℕ} {t : Row×ℕ} (v : RowAt i t) (big : a ≤ i)
    (gt : ∀ x ∈ t.1,Gap a x) {x y : ℕ} (low : x < t.1.headD 0 → Gap a x)
    (hit : apEntry t.1 t.2 x=some y) : Gap a y := by
  unfold apEntry at hit
  split at hit
  · contradiction
  · split at hit
    · rename_i hl
      obtain rfl := Option.some.inj hit
      exact low hl
    · split at hit
      · split at hit
        · obtain rfl := Option.some.inj hit
          exact gap_getD_default gt _
        · contradiction
      · rename_i hl
        obtain rfl := Option.some.inj hit
        rw [v.own]
        exact .inr (by omega)

theorem rel_preimage {α β : Type} {R : α → β → Prop} {X : List α} {Y : List β}
    (r : List.Forall₂ R X Y) {y : β} (m : y ∈ Y) : ∃ x ∈ X,R x y := by
  induction r with
  | nil=>contradiction
  | @cons x z X Y hz tail ih=>
    rcases List.mem_cons.mp m with rfl|mt
    · exact ⟨x,by simp,hz⟩
    · obtain ⟨q,mq,e⟩ := ih mt
      exact ⟨q,by simp [mq],e⟩

theorem gap_copy_tag {H D : Pat} {t : Row×ℕ} {Q : Pat}
    (h : Valid H) (v : Valid (H++D++[t]))
    (g : GapRows (off H) D) (gt : ∀ x ∈ t.1,Gap (off H) x)
    (run : copied (H++D++[t])=some Q) :
    ∃ E,Q=H++E ∧ GapRows (off H) E := by
  let U := H++D
  have vu : Valid U := v.prefix (h.starts.trans (List.prefix_append ..)) (List.prefix_append ..)
  have rv := rowAt_last v
  have pos : 0 < cutLo t := by
    by_contra! e
    rw [copied_concat (by have b : 2 ≤ (H++D).length := vu.base_len; omega)] at run
    obtain ⟨s,l⟩ := t
    unfold copiedWith at run
    rw [if_pos (Or.inr (by change cutLo (s,l) < 1;omega))] at run
    contradiction
  have c := copy_span v pos vu.base_len
  rw [run] at c
  obtain ⟨C,runC,e⟩ := Option.map_eq_some_iff.mp c.symm
  have hh : Gap (off H) (t.1.headD 0) := by
    cases e : t.1 with
    | nil=>simp [e,Gap]
    | cons z zs=>simpa [e] using gt z (by simp [e])
  have cut : t.1.headD 0 ≤ cutLo t := head_le_cut rv.increasing rv.step_fits
  have rel := optMap_rel _ runC
  have image : GapRows (off H) C := by
    intro r mr y my
    obtain ⟨q,mq,qr⟩ := rel_preimage rel mr
    obtain ⟨S,es,rfl⟩ := Option.map_eq_some_iff.mp qr
    obtain ⟨x,mx,xy⟩ := rel_preimage (ap_rel es) my
    have low : x < t.1.headD 0 → Gap (off H) x := by
      intro b
      rcases hh with l|hi
      · exact .inl (by omega)
      · have inc : H.length ≤ cutLo t-1 := by unfold off at hi;omega
        unfold spanRows at mq
        rw [List.drop_append,List.drop_of_length_le inc,List.nil_append] at mq
        exact g q (List.mem_of_mem_drop (List.mem_of_mem_take mq)) x mx
    have a : off H ≤ (H++D).length+1 := by simp [off]
    exact gap_apEntry rv a gt low xy
  refine ⟨D++C,?_,gap_append g image⟩
  simpa only [List.append_assoc] using e.symm

theorem gap_M_child {H D : Pat} {t : Row×ℕ} {Q : Pat}
    (h : Valid H) (s : Stable H) (v : Valid (H++D++[t]))
    (g : GapRows (off H) D) (gt : ∀ x ∈ t.1,Gap (off H) x)
    (run : M (H++D++[t])=some Q) :
    ∃ E,Q=H++E ∧ GapRows (off H) E := by
  change (copied (H++D++[t])).map canonical=some Q at run
  obtain ⟨C,rc,e⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨F,f,gf⟩ := gap_copy_tag h v g gt rc
  have vc := f ▸ copied_valid v rc
  obtain ⟨E,eq,ge⟩ := gap_canonical_any h vc gf
  rw [canon_fixed s] at eq ge
  exact ⟨E,e.symm.trans (by simpa only [←f] using eq),ge⟩

/-- Every successful literal call before the stable host cut is an
uncharged deletion or M. Rank neutrality follows by induction on
the actual rank proof, not by assuming termination of this class. -/
theorem gap_rank_neutral {P : Pat} {x : O} (r : HasRankRaw P x) :
    ∀ {H D : Pat},P=H++D → Valid H → Stable H → Valid P → GapRows (off H) D → HasRankRaw H x := by
  induction r with
  | @zero P cl=>
    intro H D eq h s v g
    subst P
    rcases D with _|⟨d,D⟩
    · exact .zero (by simpa using cl)
    · have nd : (d::D)≠[] := by simp
      rcases gap_case h g nd with c|c <;> rw [cl] at c <;> contradiction
  | @del P x cl rr ih=>
    intro H D eq h s v g
    subst P
    rcases nil_or_last D with rfl|⟨E,t,rfl⟩
    · exact .del (by simpa using cl) (by simpa using rr)
    · have e : (H++(E++[t])).dropLast=H++E := by rw [←List.append_assoc,List.dropLast_concat]
      have call : rawStep (H++(E++[t])) 0=some ((H++(E++[t])).dropLast) := by rw [rawStep,cl];rfl
      exact ih e h s (raw_call_valid v call) (fun r m=>g r (List.mem_append_left _ m))
  | @succ P x cl rr ih=>
    intro H D eq h s v g
    subst P
    by_cases z : D=[]
    · subst D; exact .succ (by simpa using cl) (by simpa using rr)
    · rcases gap_case h g z with c|c <;> rw [cl] at c <;> contradiction
  | @trans P Q x cl m rr ih=>
    intro H D eq h s v g
    subst P
    rcases nil_or_last D with rfl|⟨E,t,rfl⟩
    · exact .trans (by simpa using cl) (by simpa using m) rr
    · have vv : Valid (H++E++[t]) := by simpa only [List.append_assoc] using v
      have mm : M (H++E++[t])=some Q := by simpa only [List.append_assoc] using m
      obtain ⟨F,e,gf⟩ := gap_M_child h s vv (fun r m=>g r (List.mem_append_left _ m)) (g t (by simp)) mm
      have call : rawStep (H++(E++[t])) 0=some Q := by rw [rawStep,cl];exact m
      exact ih e h s (raw_call_valid v call) gf
  | @lim P f q cl e rr ih =>
    intro H D eq h s v g
    subst P
    by_cases z : D=[]
    · subst D; exact .lim f q (by simpa using cl) (by simpa using e) rr
    · rcases gap_case h g z with c|c <;> rw [cl] at c <;> contradiction

#print axioms gap_canonical_any
#print axioms gap_copy_tag
#print axioms gap_M_child
#print axioms gap_rank_neutral
end LogicUnity.CrossRepo.DotCrossRootZeroOne

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootZeroOne
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawReplicaCompletion RawSpineCompletion
open DotCrossRootCrossingOmega DotCrossRootCrossingCopy DotCrossRootLowCut DotCrossRootWideSeam
open scoped Ordinal

/-- A finite certificate with only uncharged actual calls. -/
inductive GapPath (H : Pat) : Pat → Prop
  | stop : GapPath H H
  | del {P : Pat} : Raw.case P = .del → GapPath H P.dropLast → GapPath H P
  | trans {P Q : Pat} : Raw.case P = .M → M P = some Q → GapPath H Q → GapPath H P

theorem GapPath.rank {H P : Pat} (p : GapPath H P) {x : O} (h : HasRankRaw H x) :
    HasRankRaw P x := by
  induction p with
  | stop=>exact h
  | del c p ih=>exact HasRankRaw.del c ih
  | trans c m p ih=>exact HasRankRaw.trans c m ih

/-- On a stable host, the exact obstruction is finite termination
of the literal uncharged suffix traversal. A ranked suffix cannot
hide an infinite sequence of M/deletion steps. -/
theorem gap_rank_path {P : Pat} {x : O} (r : HasRankRaw P x) :
    ∀ {H D : Pat},P=H++D → Valid H → Stable H → Valid P → GapRows (off H) D → GapPath H P := by
  induction r with
  | @zero P cl=>
    intro H D eq h s v g
    subst P
    rcases D with _|⟨d,D⟩
    · simpa only [List.append_nil] using (GapPath.stop (H:=H))
    · have nd : (d::D)≠[] := by simp
      rcases gap_case h g nd with c|c <;> rw [cl] at c <;> contradiction
  | @del P x cl rr ih=>
    intro H D eq h s v g
    subst P
    rcases nil_or_last D with rfl|⟨E,t,rfl⟩
    · simpa only [List.append_nil] using (GapPath.stop (H:=H))
    · have e : (H++(E++[t])).dropLast=H++E := by rw [←List.append_assoc,List.dropLast_concat]
      have call : rawStep (H++(E++[t])) 0=some ((H++(E++[t])).dropLast) := by rw [rawStep,cl];rfl
      exact .del cl (ih e h s (raw_call_valid v call) (fun r m=>g r (List.mem_append_left _ m)))
  | @succ P x cl rr ih=>
    intro H D eq h s v g
    subst P
    by_cases z : D=[]
    · subst D
      simpa only [List.append_nil] using (GapPath.stop (H:=H))
    · rcases gap_case h g z with c|c <;> rw [cl] at c <;> contradiction
  | @trans P Q x cl m rr ih=>
    intro H D eq h s v g
    subst P
    rcases nil_or_last D with rfl|⟨E,t,rfl⟩
    · simpa only [List.append_nil] using (GapPath.stop (H:=H))
    · have vv : Valid (H++E++[t]) := by simpa only [List.append_assoc] using v
      have mm : M (H++E++[t])=some Q := by simpa only [List.append_assoc] using m
      obtain ⟨F,e,gf⟩ := gap_M_child h s vv (fun r m=>g r (List.mem_append_left _ m)) (g t (by simp)) mm
      have call : rawStep (H++(E++[t])) 0=some Q := by rw [rawStep,cl];exact m
      exact .trans cl m (ih e h s (raw_call_valid v call) gf)
  | @lim P f q cl e rr ih =>
    intro H D eq h s v g
    subst P
    by_cases z : D=[]
    · subst D
      simpa only [List.append_nil] using (GapPath.stop (H:=H))
    · rcases gap_case h g z with c|c <;> rw [cl] at c <;> contradiction

theorem gap_rank_iff_path {H D : Pat} (h : Valid H) (s : Stable H)
    (v : Valid (H++D)) (g : GapRows (off H) D) (x : O) :
    HasRankRaw (H++D) x ↔ GapPath H (H++D) ∧ HasRankRaw H x :=
  ⟨fun r=>⟨gap_rank_path r rfl h s v g,gap_rank_neutral r rfl h s v g⟩,
    fun ⟨p,r⟩=>p.rank r⟩

/-- The rank-free semidecision uses the actual calls and tests the
exact host before each step, including at fuel zero. -/
def gapRun (H : Pat) : ℕ → Pat → Bool
  | 0,P=>decide (P=H)
  | n+1,P=>if P=H then true else
    match Raw.case P with
    | .del=>gapRun H n P.dropLast
    | .M=>match M P with
      | none=>false
      | some Q=>gapRun H n Q
    | _=>false

theorem gapRun_sound {H P : Pat} {n : ℕ} (r : gapRun H n P=true) : GapPath H P := by
  induction n generalizing P with
  | zero=>
    simp [gapRun] at r
    subst P
    exact .stop
  | succ n ih=>
    by_cases z : P=H
    · subst P;exact .stop
    · cases c : Raw.case P <;> simp [gapRun,z,c] at r
      case del=>exact .del c (ih r)
      case M=>
        cases m : M P with
        | none=>simp [m] at r
        | some Q=>exact .trans c m (ih (by simpa only [m] using r))

theorem gapRun_complete {H P : Pat} (p : GapPath H P) : ∃ n,gapRun H n P=true := by
  induction p with
  | stop=>exact ⟨0,by simp [gapRun]⟩
  | @del P c _ ih=>
    obtain ⟨n,e⟩ := ih
    by_cases z : P=H
    · exact ⟨0,by simp [gapRun,z]⟩
    · exact ⟨n+1,by simp [gapRun,z,c,e]⟩
  | @trans P Q c m _ ih=>
    obtain ⟨n,e⟩ := ih
    by_cases z : P=H
    · exact ⟨0,by simp [gapRun,z]⟩
    · exact ⟨n+1,by simp [gapRun,z,c,m,e]⟩

theorem gap_rank_iff_run {H D : Pat} (h : Valid H) (s : Stable H)
    (v : Valid (H++D)) (g : GapRows (off H) D) (x : O) :
    HasRankRaw (H++D) x ↔ (∃ n,gapRun H n (H++D)=true) ∧ HasRankRaw H x :=
  ⟨fun r=>⟨gapRun_complete (gap_rank_path r rfl h s v g),gap_rank_neutral r rfl h s v g⟩,
    fun ⟨p,r⟩=>(gapRun_sound p.choose_spec).rank r⟩

#print axioms gap_rank_iff_path
#print axioms gap_rank_iff_run
end LogicUnity.CrossRepo.DotCrossRootZeroOne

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

theorem rank_M_iff_here {P Q : Pat} {x : Ordinal.{0}} (cl : Raw.case P=.M) (m : M P=some Q) :
    HasRankRaw P x ↔ HasRankRaw Q x := by
  constructor
  · intro r
    cases r with
    | zero c=>rw [cl] at c;contradiction
    | del c _=>rw [cl] at c;contradiction
    | succ c _=>rw [cl] at c;contradiction
    | trans c e r=>exact (Option.some.inj (e.symm.trans m)) ▸ r
    | lim _ _ c _ _=>rw [cl] at c;contradiction
  · exact HasRankRaw.trans cl m

theorem gap_optMap_eq_map {α β : Type} (f : α → Option β) (g : α → β) (L : List α)
    (h : ∀ x ∈ L,f x=some (g x)) : optMap f L=some (L.map g) := by
  induction L with
  | nil=>rfl
  | cons x xs ih=>
    simp only [optMap,List.map_cons,h x (by simp),ih (fun y m=>h y (by simp [m]))]

/-- General actual M whose appended image omits all old host names
except 0,1. The result has exactly the rank of the completed
prefix, whenever it is ranked. No rank-existence promise is added. -/
theorem gap_copy_rank {H C : Pat} {r : Row×ℕ} (h : Valid H)
    (v : Valid (H++[r])) (cl : Raw.case (H++[r])=.M)
    (cp : copied (H++[r])=some (H++C)) (g : GapRows (off H) C)
    {x : O} (rank : HasRankRaw (H++[r]) x) :
    HasRankRaw (canonical H) x := by
  have vc := copied_valid v cp
  have m : M (H++[r])=some (canonical (H++C)) := by
    change (copied (H++[r])).map canonical=_
    rw [cp];rfl
  have rr := (rank_M_iff_here cl m).mp rank
  obtain ⟨E,e,ge⟩ := gap_canonical_any h vc g
  exact gap_rank_neutral rr e (canon_valid h) (canonical_stable h) (canon_valid vc) ge

theorem gap_copy_rank_iff_run {H C : Pat} {r : Row×ℕ} (h : Valid H)
    (v : Valid (H++[r])) (cl : Raw.case (H++[r])=.M)
    (cp : copied (H++[r])=some (H++C)) (g : GapRows (off H) C) (x : O) :
    HasRankRaw (H++[r]) x ↔
      (∃ n,gapRun (canonical H) n (H++[r])=true) ∧ HasRankRaw (canonical H) x := by
  constructor
  · intro rank
    refine ⟨?_,gap_copy_rank h v cl cp g rank⟩
    have vc := copied_valid v cp
    have m : M (H++[r])=some (canonical (H++C)) := by
      change (copied (H++[r])).map canonical=_
      rw [cp];rfl
    have rr := (rank_M_iff_here cl m).mp rank
    obtain ⟨E,e,ge⟩ := gap_canonical_any h vc g
    have p := gap_rank_path rr e (canon_valid h) (canonical_stable h) (canon_valid vc) ge
    exact gapRun_complete (GapPath.trans cl m p)
  · intro ⟨p,rk⟩
    exact (gapRun_sound p.choose_spec).rank rk

def lowGrow (H : Pat) (a : ℕ) : Pat := H++[grow a (H.length+1)]
def growImage (a i x : ℕ) : ℕ := if x < a then x else i+x-a

theorem lowGrow_valid {H : Pat} (h : Valid H) {a : ℕ} (lo : a ≤ 2) : Valid (lowGrow H a) :=
  valid_snoc h (by
    let i := H.length+1
    have lt : a < i := by have:=h.base_len;dsimp [i];omega
    change RowAt i ([a,i,i+1],1)
    refine ⟨?_,by simp,rfl,rfl,by simp [StepAllowed]⟩
    simp [Increasing,List.pairwise_cons,lt,show a < i+1 by omega])

theorem grow_entry {a i x : ℕ} (aPos : 0 < a) (lt : a < i) (fit : x ≤ i) :
    apEntry (grow a i).1 1 x=some (growImage a i x) := by
  change apEntry [a,i,i+1] 1 x=_
  unfold apEntry fromEnd growImage
  by_cases b : x < a <;> simp [show ¬ i < x from not_lt.mpr fit,b]

theorem lowGrow_remap {a i : ℕ} {r : Row×ℕ} (pos : 0 < a) (lt : a < i) (bd : ∀ x ∈ r.1,x ≤ i) :
    remap (grow a i) r=some (mapRow (growImage a i) r) := by
  unfold remap ap
  change ((if 3 < 1+2 ∨ a=0 then none else optMap (apEntry (grow a i).1 1) r.1).map (fun s=>(s,r.2)))=_
  rw [if_neg (by omega)]
  have e := gap_optMap_eq_map (apEntry (grow a i).1 1) (growImage a i) r.1
    (fun x m=>grow_entry pos lt (bd x m))
  rw [e]
  rfl

theorem lowGrow_copy {H : Pat} (h : Valid H) {a : ℕ} (pos : 0 < a) (lo : a ≤ 2) :
    copied (lowGrow H a)=some (H++(H.drop (a-1)).map (mapRow (growImage a (H.length+1)))) := by
  have v := lowGrow_valid h lo
  have len := h.base_len
  have lt : a < H.length+1 := by omega
  change Valid (H++[grow a (H.length+1)]) at v
  unfold lowGrow
  rw [copy_span v (by change 0 < a;omega) len]
  have span : spanRows H (grow a (H.length+1))=H.drop (a-1) := by
    change ((H.drop (a-1)).take (H.length+1-a))=_
    rw [List.take_of_length_le (by simp;omega)]
  rw [span]
  have eq := gap_optMap_eq_map (remap (grow a (H.length+1))) (mapRow (growImage a (H.length+1)))
    (H.drop (a-1)) (fun r m=>?_)
  · rw [eq]
    rfl
  · apply lowGrow_remap pos lt
    intro x hx
    obtain ⟨j,jf,e⟩ := List.getElem_of_mem (List.mem_of_mem_drop m)
    have rv := h.rows j jf
    rw [e] at rv
    have b := rv.entry_le hx
    omega

theorem grow_image_gap {H : Pat} {a : ℕ} (lo : a ≤ 2) :
    GapRows (off H) ((H.drop (a-1)).map (mapRow (growImage a (H.length+1)))) := by
  intro r m x mx
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
  unfold growImage Gap off
  split_ifs <;> omega

theorem lowGrow_case {H : Pat} (h : Valid H) {a : ℕ} (pos : 0 < a) (lo : a ≤ 2) :
    Raw.case (lowGrow H a)=.M := by
  have c := lowGrow_copy h pos lo
  unfold lowGrow at *
  rw [Raw.case,if_neg (by have:=h.base_len;simp;omega),c]
  simp only [reduceCtorEq,if_false]
  rw [kind_concat (by have:=h.base_len;omega)]
  simp [grow,show a≠0 by omega]

/-- Width three, BOTH exceptional lower cuts.
Actual rank-neutrality even for unstable arbitrary hosts. -/
theorem lowGrow_rank {H : Pat} (h : Valid H) {a : ℕ} (pos : 0 < a) (lo : a ≤ 2) {x : O}
    (r : HasRankRaw (lowGrow H a) x) : HasRankRaw (canonical H) x :=
  gap_copy_rank h (lowGrow_valid h lo) (lowGrow_case h pos lo) (lowGrow_copy h pos lo) (grow_image_gap lo) r

theorem lowGrow_ranked_host {H : Pat} (h : Valid H) {a : ℕ} (pos : 0 < a) (lo : a ≤ 2) :
    Ranked (lowGrow H a) → Ranked (canonical H) :=
  fun ⟨x,r⟩=>⟨x,lowGrow_rank h pos lo r⟩

theorem lowGrow_rank_iff_run {H : Pat} (h : Valid H) {a : ℕ} (pos : 0 < a) (lo : a ≤ 2) (x : O) :
    HasRankRaw (lowGrow H a) x ↔
      (∃ n,gapRun (canonical H) n (lowGrow H a)=true) ∧ HasRankRaw (canonical H) x :=
  gap_copy_rank_iff_run h (lowGrow_valid h lo) (lowGrow_case h pos lo)
    (lowGrow_copy h pos lo) (grow_image_gap lo) x

#print axioms gap_copy_rank
#print axioms lowGrow_copy
#print axioms lowGrow_rank
#print axioms lowGrow_rank_iff_run
end LogicUnity.CrossRepo.DotCrossRootZeroOne

namespace LogicUnity.CrossRepo.DotCrossRootZeroOne
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open DotCrossRootCrossingOmega

/-- For a ranked stable cut, deciding rank EXISTENCE for arbitrary gap
suffixes is exactly totality of the literal uncharged evaluator. -/
theorem gap_ranked_iff_run {H D : Pat} (h : Valid H) (s : Stable H)
    (v : Valid (H++D)) (g : GapRows (off H) D) (rh : ∃ x : Ordinal.{0}, HasRankRaw H x) :
    (∃ x : Ordinal.{0}, HasRankRaw (H++D) x) ↔ ∃ n,gapRun H n (H++D)=true := by
  constructor
  · intro ⟨x,r⟩
    exact ((gap_rank_iff_run h s v g x).mp r).1
  · intro e
    obtain ⟨x,rh⟩ := rh
    exact ⟨x,(gap_rank_iff_run h s v g x).mpr ⟨e,rh⟩⟩

/-- In particular the rank-existence problem on the base-local gap
grammar reduces entirely to natural-number termination, with the
only possible ordinal value zero. -/
theorem base_gap_ranked_iff_run {D : Pat} (v : Valid (base++D)) (g : GapRows 3 D)
    (s : Stable base) :
    (∃ x : Ordinal.{0}, HasRankRaw (base++D) x) ↔ ∃ n,gapRun base n (base++D)=true := by
  have h : Valid base := valid_iff_syntax.mpr (by decide)
  exact gap_ranked_iff_run h s v g ⟨0,.zero (by decide)⟩

#print axioms gap_ranked_iff_run
#print axioms base_gap_ranked_iff_run
end LogicUnity.CrossRepo.DotCrossRootZeroOne
