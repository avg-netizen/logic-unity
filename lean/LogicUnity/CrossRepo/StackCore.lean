import LogicUnity.CrossRepo.MixedTranslation
import LogicUnity.CrossRepo.StackOperation
import LogicUnity.Lanes.OpusA2.PhiCommutes

/-! Finite forcing for retained marker depths and simultaneous path samples. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows} {n d D : ℕ}

/-- The floor bounds *all* retained coefficients. Below ω^ω each is a
finite shape and the entire context uses just the original marked powers. -/
theorem PowerContext.generated (C : PowerContext d D) (small : C.floor < ω^ω) :
    d ≤ D ∧ PowerTarget D C.prefix := by
  induction C with
  | hole d =>
    exact ⟨le_rfl,.const zero_le (fun R n _ _ => anchor_zero R n)⟩
  | @extend d D C c ih =>
    rw [PowerContext.floor,max_lt_iff] at small
    obtain ⟨le,gen⟩ := ih small.1
    have hd := (Nat.le_succ d).trans le
    obtain ⟨es,rfl⟩ := LogicUnity.Lanes.OpusA.exists_shape c small.2
    exact ⟨hd,gen.add ((PowerTarget.power hd).shape es)⟩

/-- The leading coefficient supplies the highest power and the last
omega multiple supplies the partner offset, even across empty levels. -/
theorem PowerContext.omega_forced (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (C : PowerContext d D) (small : C.floor < ω^ω) {c b : O} (cp : 0<c) (cs : c<ω^ω)
    (least : IsLeast (PowerTarget.sources (canon (· ≤ 1) true)
      (fun a => C.top c a + a^((d+1:ℕ):O)*ω)) b) :
    ForcedMinimum R n (fun a => C.top c a + a^((d+1:ℕ):O)*ω) b := by
  obtain ⟨hd,gen⟩ := C.generated small
  obtain ⟨es,rfl⟩ := LogicUnity.Lanes.OpusA.exists_shape c cs
  have hi := ((PowerTarget.power (le_refl D)).shape es).add gen
  have lo : PowerTarget D (fun a : O => a^((d+1:ℕ):O)) := by
    cases d with
    | zero => simp only [Nat.zero_add,Nat.cast_one,opow_one]; exact .base
    | succ j => exact .power ((Nat.le_succ j).trans hd)
  refine (hi.add lo.limit).forcedMinimum ?_ hR hn least
  intro a ea
  have high := mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (nestedPower a D)
  rw [mul_one] at high
  have exp : (1:O)≤((d+1:ℕ):O) := by exact_mod_cast (show 1≤d+1 by omega)
  have low : a ≤ a^((d+1:ℕ):O) := by
    simpa only [opow_one] using opow_le_opow_right (epsilon_pos ea) exp
  exact add_le_add (high.trans le_self_add) (low.trans (Ordinal.le_mul_left _ omega0_pos))

namespace DepthStack

theorem small_floor (s : DepthStack d D) : s.context.floor < ω^ω := by
  have h : (ω:O) ≤ ω^ω := by
    simpa only [opow_one] using opow_le_opow_right omega0_pos one_lt_omega0.le
  exact s.floor_lt_omega.trans_le h

private theorem zeros (d k : ℕ) :
    shapeOrd (List.replicate k 0)=(k:O) ∧
    ∀ l, highMarkersD d (List.replicate k 0) l = markerSeq (d+1) k l := by
  induction k with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ k ih =>
    constructor
    · rw [List.replicate_succ',shapeOrd_append,ih.1,Nat.cast_zero,opow_zero,Nat.cast_succ]
    · intro l
      rw [List.replicate_succ,highMarkersD,ih.2]
      rfl

/-- Remove zero leading blocks. A first occupied lower level becomes a
list of zero heights, preserving both the literal forest and the top. -/
theorem rebase (s : DepthStack d D) (es : List ℕ) :
    (es = [] ∧ s.bareCount = 0 ∧ s.forest es = .nil ∧ ∀ a, s.context.top (shapeOrd es) a = 0) ∨
    ∃ (D' : ℕ) (t : DepthStack d D') (fs : List ℕ), fs ≠ [] ∧ s.forest es = t.forest fs ∧
      shapeOrd es+(s.bareCount:O) = shapeOrd fs+(t.bareCount:O) ∧
      (es = [] → ∃ j : ℕ, shapeOrd fs = (j:O)) ∧
      ∀ a, s.context.top (shapeOrd es) a = t.context.top (shapeOrd fs) a := by
  induction s with
  | hole D =>
    by_cases he : es=[]
    · subst es
      exact Or.inl ⟨rfl,rfl,rfl,by simp [context,PowerContext.top,PowerContext.prefix,shapeOrd]⟩
    exact Or.inr ⟨D,.hole D,es,he,rfl,rfl,fun h=>(he h).elim,fun _=>rfl⟩
  | @extend d D s k ih =>
    rcases ih with ⟨nil,z,empty,top⟩ | ⟨D',t,fs,ne,eq,cnt,nat,h⟩
    · cases k with
      | zero =>
        exact Or.inl ⟨nil,z,empty,by intro a; simp only [context,PowerContext.top_extend,top,Nat.cast_zero,mul_zero,add_zero]⟩
      | succ j =>
        refine Or.inr ⟨d,.hole d,List.replicate (j+1) 0,by simp,?_,?_,?_,?_⟩
        · simp only [forest,empty,(zeros d _).2]
        · simp [nil,bareCount,z,shapeOrd,(zeros d _).1]
        · exact fun _=>⟨_,(zeros d _).1⟩
        · intro a
          simp only [context,PowerContext.top_extend,top,zero_add,(zeros d _).1]
          simp [PowerContext.top,PowerContext.prefix]
    · refine Or.inr ⟨D',t.extend k,fs,ne,?_,?_,nat,?_⟩
      · rw [forest,eq,forest]
      · simp only [bareCount,Nat.cast_add,←add_assoc,cnt]
      · intro a; simp only [context,PowerContext.top_extend,h]

theorem forced_minimum (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (s : DepthStack d D) (es : List ℕ) :
    ForcedMinimum R n (s.target es) (s.value es) := by
  rcases s.rebase es with ⟨_,_,empty,top⟩ | ⟨D',t,fs,ne,eq,_,_,h⟩
  · have H := (mixed_open_forced hR hn d [0] (by simp)).2
    have shape : shapeOrd [0] = (0:O)+1 := by simp [shapeOrd]
    have T : s.target es = mixedTarget d (0+1) := by
      funext a
      rw [target,top,mixedTarget_succ,mul_zero]
    rw [shape,mixedOpenValue,iter_succ,iter_zero] at H
    rw [T,value,empty]
    exact H
  · have T : s.target es = t.target fs := by
      funext a
      rw [target,h,target]
    rw [T,value,eq]
    exact t.context.omega_forced hR hn t.small_floor
      (LogicUnity.Lanes.OpusA.shapeOrd_pos fs ne) (LogicUnity.Lanes.OpusA.shapeOrd_lt fs)
      (t.minimum (presents_canon _ _) fs ne)

noncomputable def translate (s : DepthStack d D) (es : List ℕ) : MixedTranslation :=
  ⟨s.pattern es,s.value es,s.target es⟩

/-- At the first depth drop the stack translation agrees in all three
coordinates with the open-list translation. -/
theorem translate_hole (d : ℕ) (es : List ℕ) :
    (hole d).translate es = translateOpen d (es ++ [0]) := by
  have forest_eq (l : Forest) (fs : List ℕ) :
      highMarkersD d (fs ++ [0]) l = .mark (highMarkersD d fs l) (bare (d+1)) := by
    induction fs generalizing l with
    | nil => rfl
    | cons i fs ih => exact ih _
  have eq : (hole d).target es = mixedTarget d (shapeOrd es+1) := by
    funext a
    simp only [target,context,PowerContext.top,PowerContext.prefix,add_zero,mixedTarget_succ]
  simp only [translate,translateOpen,pattern,openRowsD,forest,forest_eq,shapeOrd_append,
    Nat.cast_zero,opow_zero,eq,value,highD_op,mixedOpenValue,iter_succ]
  rfl

/-- Each finite lower block consumes strictly less than the entire
omega iteration of the parent, including the index-zero block. -/
theorem extend_lt (s : DepthStack (d+1) D) (es : List ℕ) (k : ℕ) :
    (s.extend k).value es < s.value es := by
  let g := (s.forest es).eval.op
  have iter (j : ℕ) : it (B (d+1)) (j:O) g = (B (d+1))^[j] g := by
    induction j with
    | zero => exact iter_zero _ _
    | succ j ih => rw [Nat.cast_succ,iter_succ,ih,Function.iterate_succ_apply']
  have h := it_strict (raises_B (d+1)) (s.forest es).expansive.1 0 (natCast_lt_omega0 (k+1))
  change it (B (d+1)) ((k+1:ℕ):O) g 0 < it (B (d+1)) ω g 0 at h
  rw [iter,Function.iterate_succ_apply'] at h
  simp only [value,forest,markerSeq_op]
  change B (d+1) ((B (d+1))^[k] g) 0 < it (B (d+1)) (ω^ω^(0:O)) g 0
  simpa only [opow_zero,opow_one] using h

theorem value_lt_smallVeblen (s : DepthStack d D) (es : List ℕ) :
    s.value es < smallVeblenOrdinal := by
  induction s with
  | hole D =>
    change ((hole D).translate es).value < smallVeblenOrdinal
    rw [translate_hole]
    exact mixedOpenValue_lt_smallVeblen D _
  | extend s k ih => exact (s.extend_lt es k).trans ih

/-- In particular, both coordinates of every retained stack occur in
the actual signed additive order-two core. -/
theorem ii6_core (s : DepthStack d D) (es : List ℕ) :
    s.value es ∈ canonicalCore 2 true ∧ s.target es (s.value es) ∈ canonicalCore 2 true :=
  (s.forced_minimum (presents_canon (· ≤ 2) true) (by decide) es).core

end DepthStack

namespace MixedTranslation

/-- Both coordinates occur on the specified sample and the value is
simultaneously the raw rank and the least source for its endpoint. -/
def OnSample (R : Rows) (S : Finset O) (t : MixedTranslation) : Prop :=
  HasRankRaw t.rows t.value ∧ IsLeast (PowerTarget.sources R t.target) t.value ∧
    t.value ∈ S ∧ t.target t.value ∈ S

/-- A translated edge specifies all three child coordinates. The stack
rule starts exactly at height zero by `DepthStack.translate_hole`. -/
inductive Next : MixedTranslation → ℕ → MixedTranslation → Prop where
  | height (d : ℕ) (es : List ℕ) (e m : ℕ) :
      Next (translateOpen d (es ++ [e+1])) m (translateOpen d (es ++ List.replicate (2^m) e))
  | drop {d D : ℕ} (s : DepthStack (d+1) D) (es : List ℕ) (m : ℕ) :
      Next (s.translate es) m ((s.extend (2^m-1)).translate es)

/-- A literal run. Each index consumes an optional rank-preserving M
and exactly one E. The final node is also certified. -/
inductive Run (R : Rows) (S : Finset O) : MixedTranslation → List ℕ → Prop where
  | stop {t} (atNode : OnSample R S t) : Run R S t []
  | step {t u : MixedTranslation} {q : Pat} {m : ℕ} {w : List ℕ}
      (atNode : OnSample R S t)
      (norm : t.rows = q ∨ Raw.M t.rows = some q)
      (lim : Raw.case q = .limit) (rank : HasRankRaw q t.value)
      (next : Next t m u) (child : Raw.E q m = some u.rows) (decreases : u.value < t.value)
      (tail : Run R S u w) : Run R S t (m :: w)

theorem Run.mono {S T : Finset O} {t : MixedTranslation} {w : List ℕ}
    (r : Run R S t w) (h : S ⊆ T) : Run R T t w := by
  have up {u} (p : OnSample R S u) : OnSample R T u :=
    ⟨p.1,p.2.1,h p.2.2.1,h p.2.2.2⟩
  induction r with
  | stop p => exact .stop (up p)
  | step p norm lim rank edge child dec _ ih => exact .step (up p) norm lim rank edge child dec ih

/-- A run with an explicit last node, needed to append the closing move. -/
inductive Path (R : Rows) (S : Finset O) (last : MixedTranslation) : MixedTranslation → List ℕ → Prop where
  | stop (atNode : OnSample R S last) : Path R S last last []
  | step {t u : MixedTranslation} {q : Pat} {m : ℕ} {w : List ℕ}
      (atNode : OnSample R S t)
      (norm : t.rows = q ∨ Raw.M t.rows = some q)
      (lim : Raw.case q = .limit) (rank : HasRankRaw q t.value)
      (next : Next t m u) (child : Raw.E q m = some u.rows) (decreases : u.value < t.value)
      (tail : Path R S last u w) : Path R S last t (m :: w)

theorem Path.run {S : Finset O} {t last : MixedTranslation} {w : List ℕ}
    (r : Path R S last t w) : Run R S t w := by
  induction r with
  | stop p => exact .stop p
  | step p norm lim rank edge child dec _ ih => exact .step p norm lim rank edge child dec ih

theorem Path.mono {S T : Finset O} {t last : MixedTranslation} {w : List ℕ}
    (r : Path R S last t w) (h : S ⊆ T) : Path R T last t w := by
  have up {u} (p : OnSample R S u) : OnSample R T u :=
    ⟨p.1,p.2.1,h p.2.2.1,h p.2.2.2⟩
  induction r with
  | stop p => exact .stop (up p)
  | step p norm lim rank edge child dec _ ih => exact .step (up p) norm lim rank edge child dec ih

theorem Valid.sample {t : MixedTranslation} (p : t.Valid R n) :
    ∃ S : Finset O, Forces R n S ∧ OnSample R S t := by
  obtain ⟨S,a,b,F⟩ := p.2.2
  exact ⟨S,F,p.1,p.2.1,a,b⟩

/-- At the full length the last node is a depth-one marker. -/
def Span (R : Rows) (n : ℕ) (t : MixedTranslation) (w : List ℕ) (k : ℕ) : Prop :=
  ∃ (S : Finset O) (last : MixedTranslation), Forces R n S ∧ Path R S last t w ∧
    (w.length = k → ∃ (D : ℕ) (s : DepthStack 0 D) (es : List ℕ), last = s.translate es)

private theorem Valid.prepend {k : ℕ} {t u : MixedTranslation} {q : Pat} {m : ℕ} {w : List ℕ}
    (p : t.Valid R n) (norm : t.rows = q ∨ Raw.M t.rows = some q)
    (lim : Raw.case q = .limit) (rank : HasRankRaw q t.value)
    (next : Next t m u) (child : Raw.E q m = some u.rows) (decreases : u.value < t.value)
    (tail : Span R n u w k) :
    Span R n t (m :: w) (k+1) := by
  obtain ⟨S,F,H⟩ := p.sample
  obtain ⟨T,last,G,U,L⟩ := tail
  exact ⟨S∪T,last,forces_union F G,.step
    ⟨H.1,H.2.1,Finset.mem_union_left _ H.2.2.1,Finset.mem_union_left _ H.2.2.2⟩ norm lim
    rank next child decreases (U.mono (fun _ h=>Finset.mem_union_right _ h)),
    fun h=>L (Nat.succ.inj h)⟩

end MixedTranslation

/-- The literal translation works also for a completely empty leading block. -/
theorem DepthStack.valid (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (s : DepthStack d D) (es : List ℕ) : (s.translate es).Valid R n := by
  have F := s.forced_minimum hR hn es
  refine ⟨?_,F⟩
  have H := raw_markerSeq .nil .nil (s.forest es) (d+1) 1
  change HasRankRaw (s.translate es).rows ((0:O)+ω^ω^(s.value es)) at H
  have eps : (ω:O)^(s.value es) = s.value es := F.1.1.1
  simpa only [zero_add,eps,translate] using H

private theorem DepthStack.single_run (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (s : DepthStack d D) (es : List ℕ) (w : List ℕ) (hw : w.length ≤ d) :
    MixedTranslation.Span R n (s.translate es) w d := by
  induction w generalizing d with
  | nil =>
    obtain ⟨S,F,H⟩ := (s.valid hR hn es).sample
    refine ⟨S,_,F,.stop H,?_⟩
    rintro (rfl : 0 = d)
    exact ⟨D,s,es,rfl⟩
  | cons m w ih =>
    cases d with
    | zero => simp at hw
    | succ d =>
      have P := s.valid hR hn es
      let t := s.extend (2^m-1)
      let q := atUnit .nil .nil (.mark (s.forest es) (.node (bare (d+1)) .nil))
      obtain ⟨c,mv,lim,step⟩ := flat_to_markerSeq .nil (s.forest es) (d+1)
      have rank : HasRankRaw q.rows (s.translate es).value :=
        (hasRankRaw_unique (.trans c mv q.rank) P.1) ▸ q.rank
      have child : Raw.E q.rows m = some (t.translate es).rows := by
        have count : 2^m-1+1=2^m := Nat.sub_add_cancel Nat.one_le_two_pow
        have seq : markerSeq (d+1) (2^m) (s.forest es) =
            .mark (t.forest es) (bare (d+1)) := by
          conv => lhs; rw [←count,markerSeq,Term.rep_succ]
          rfl
        exact (step m).trans (congrArg (fun l=>some (atUnit .nil .nil l).rows) seq)
      exact P.prepend (.inr mv) lim rank (.drop s es m) child (s.extend_lt es _) (ih t (Nat.le_of_succ_le_succ hw))

theorem open_single_run (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) (e : ℕ) (w : List ℕ) (hw : w.length ≤ d+e) :
    MixedTranslation.Span R n (translateOpen d (es ++ [e])) w (d+e) := by
  induction e generalizing es w with
  | zero =>
    rw [←DepthStack.translate_hole]
    exact (DepthStack.hole d).single_run hR hn es w hw
  | succ e ih =>
    obtain ⟨P,_,lim,rank,H,_⟩ := translate_open_step hR hn d es (e+1)
    cases w with
    | nil =>
      obtain ⟨S,F,H⟩ := P.sample
      exact ⟨S,_,F,.stop H,by simp⟩
    | cons m w =>
      have step : Raw.E (readyRows d es (e+1)) m =
          some (translateOpen d (es ++ List.replicate (2^m) e)).rows := (H m).1
      have child : es ++ List.replicate (2^m) e = (es ++ List.replicate (2^m-1) e) ++ [e] := by
        have count : 2^m-1+1=2^m := Nat.sub_add_cancel Nat.one_le_two_pow
        rw [List.append_assoc,←List.replicate_succ',count]
      have dec : (translateOpen d (es ++ List.replicate (2^m) e)).value <
          (translateOpen d (es ++ [e+1])).value := by
        apply it_strict (raises_B (d+1)) (calibrates 0).expansive 0
        rw [LogicUnity.Lanes.OpusA2.shapeOrd_append',LogicUnity.Lanes.OpusA2.shapeOrd_replicate,
          shapeOrd_append,Nat.cast_succ,opow_add_one]
        exact (isNormal_add_right _).strictMono
          ((isNormal_mul_right (opow_pos _ omega0_pos)).strictMono (natCast_lt_omega0 _))
      have edge := MixedTranslation.Next.height d es e m
      rw [child] at step dec edge
      exact P.prepend (.inl rfl) lim rank edge step dec (ih _ w (Nat.le_of_succ_le_succ hw))

/-- A single finite sample certifies every intermediate and final state
on each requested path. The first e steps lower the final height. The
next d steps lower the marker depth, retaining all earlier blocks. -/
theorem translate_open_paths (hR : presents (· ≤ n) true R) (hn : 1≤n)
    (d : ℕ) (es : List ℕ) (e : ℕ) (W : Finset (List ℕ))
    (hw : ∀ w ∈ W, w.length ≤ d+e) :
    let p := translateOpen d (es ++ [e])
    ∃ S : Finset O, Forces R n S ∧ p.OnSample R S ∧ ∀ w ∈ W, MixedTranslation.Run R S p w := by
  dsimp only
  induction W using Finset.induction_on with
  | empty =>
    obtain ⟨S,F,H⟩ := (translate_open_step hR hn d es e).1.sample
    exact ⟨S,F,H,by simp⟩
  | @insert w W _ ih =>
    obtain ⟨S,F,H,U⟩ := ih (fun v hv=>hw v (Finset.mem_insert_of_mem hv))
    obtain ⟨T,_,G,V,_⟩ := open_single_run hR hn d es e w (hw w (Finset.mem_insert_self _ _))
    have left : S ⊆ S∪T := fun _ h=>Finset.mem_union_left _ h
    refine ⟨S∪T,forces_union F G,⟨H.1,H.2.1,left H.2.2.1,left H.2.2.2⟩,?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl|h
    · exact (V.mono (fun _ h=>Finset.mem_union_right _ h)).run
    · exact (U v h).mono left

end LogicUnity.CrossRepo
