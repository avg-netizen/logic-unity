import LogicUnity.Lanes.AstraA7.TwoCall
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawStablePrefixAccess

theorem strict (v : Valid (U++[t])) (s : Stable (U++[t])) (vu : Valid U)
    (r : Ranked (U++[t])) : Relation.TransGen (StepR rawStep) U (U++[t]) := by
  simpa using complete_proper_prefix_strict v s r vu.base_len (by simp)

theorem base_or_more (v : Valid P) : P=base ∨ ∃ U t,P=U++[t] ∧ Valid U := by
  have := v.base_len
  by_cases e : P.length=2
  · left
    exact (v.starts.eq_of_length (show base.length=P.length from e.symm)).symm
  obtain rfl|⟨U,t,rfl⟩ := nil_or_last P
  · simp at this
  exact .inr ⟨U,t,rfl,by simpa using v.dropLast (by omega)⟩

theorem image_base (V h b c) : image V (rename h b c) base=V++[Stages.pair h b c] := by
  simp [image,tr,base,mapRow,rename,Stages.pair]

theorem image_snoc (vu : Valid U) (V f t) :
    image V f (U++[t])=image V f U++[mapRow f t] := image_add (by have := vu.base_len;omega) V f _

theorem transRank (ca : Raw.case P=.M) (ma : M P=some Q) : Ranked P ↔ Ranked Q :=
  exists_congr fun _=>AstraA6.moves_rank_iff (k:=1) (by rw [moves,if_pos ca,ma];rfl)

theorem high (_w : Valid (Z++[mapRow f t])) (vz : Valid Z) (u : RowAt i t)
    (A : Assignment d f) (pos : 0<f 0) (cp : copied (Z++[mapRow f t])≠none) :
    Raw.case (Z++[mapRow f t])=.M := by
  have z := vz.base_len
  have neq : (mapRow f t).1.take 3≠[0,1,2] := by
    have l := u.nontrivial
    have r := A.mono.monotone (Nat.zero_le (t.1.headD 0))
    cases e : t.1 with
    | nil => simp [e] at l
    | cons x L =>
      simp [e] at r
      simp [mapRow,e,show f x≠0 by omega]
  rw [Raw.case,if_neg (by simp;omega),if_neg cp]
  generalize mapRow f t=r at neq ⊢
  obtain ⟨L,k⟩ := r
  rw [kind_concat (by omega)]
  simp only at neq
  simp [neq]

/-- A restricted part of Under. Even limit children are unnecessary. -/
inductive Route (P : Pat) : Pat → Prop
  | here : Route P P
  | pop {U : Pat} {t : R} : Route P (U++[t]) → Valid U → Route P U
  | call {U Q : Pat} {t : R} : Route P (U++[t]) → 2≤cutLo t → Raw.case (U++[t])=.M →
      M (U++[t])=some Q → Route P Q

theorem Route.under (x : Route P Q) : Under P Q := by
  induction x with
  | here => exact .self
  | pop _ v ih => exact .pre ih (List.prefix_append ..) v.starts
  | call _ _ ca ma ih => exact .step ih ⟨0,by erw [rawStep,ca];exact ma⟩

/-- Only translated terminals reaching below row 2, with the entire
receiving context unchanged. Both the old and new histories are actual. -/
def Boundary (P V : Pat) (f : ℕ → ℕ) :=
  ∀ U t,Valid U → Route P (U++[t]) → Valid (U++[t]) → Stable (U++[t]) →
    Ranked (U++[t]) → cutLo t<2 →
    Under (image V f P) (image V f U++[mapRow f t]) →
    Valid (image V f U++[mapRow f t]) → Stable (image V f U++[mapRow f t]) →
    Raw.case (image V f U++[mapRow f t])=.M → Ranked (image V f U) →
    Ranked (image V f U++[mapRow f t])

theorem Assignment.action (A : Assignment d f) (ad : V.length=d+1) (pos : 0<f 0)
    (v : Valid P) (s : Stable P) (r : Ranked P) (w : Valid (image V f P))
    (l : Stable (image V f P)) :
    Ranked (image V f P) ↔ Ranked (image V f base) ∧ Boundary P V f := by
  have baseV : base <+: image V f base := by
    obtain ⟨D,e⟩ := v.starts
    rw [←e,image_add (U:=base) (by decide)] at w
    exact List.prefix_of_prefix_length_le w.starts (List.prefix_append ..)
      (by rw [image_len (by decide) ad];change 2≤2+d;omega)
  constructor
  · intro rk
    refine ⟨?_,fun _ _ _ _ _ _ _ _ z _ _ _ _=>(under_rank w l rk z).2.2⟩
    apply (under_rank w l rk (Under.pre .self _ baseV)).2.2
    obtain ⟨D,e⟩ := v.starts
    rw [←e,image_add (U:=base) (by decide)]
    exact List.prefix_append ..
  rintro ⟨start,test⟩
  have a := acc_transGen_iff.mpr ((ranked_iff_acc v).mp r)
  suffices ∀ X,Acc (Relation.TransGen (StepR rawStep)) X → Route P X →
      Under (image V f P) (image V f X) → Ranked (image V f X) from this _ a .here .self
  intro X ax
  induction ax with
  | intro X below ih =>
    intro old new
    obtain ⟨vx,sx,rx⟩ := under_rank v s r old.under
    have post : ∀ Y,Under (image V f P) Y → Valid Y ∧ Stable Y := by
      intro Y q
      induction q with
      | self => exact ⟨w,l⟩
      | pre _ p b i => exact ⟨i.1.prefix b p,stable_prefix i.1 i.2 p⟩
      | step _ e i => exact ⟨raw_call_valid i.1 e.choose_spec,raw_stable i.1 i.2 e⟩
    obtain ⟨wy,ly⟩ := post _ new
    rcases base_or_more vx with rfl|⟨U,t,rfl,vu⟩
    · exact start
    rw [image_snoc vu] at wy ly new ⊢
    have pre := List.prefix_append (image V f U) [mapRow f t]
    have z : 2≤(image V f U).length := by
      have := vu.base_len
      rw [image_len (by omega) ad];omega
    have bv := List.prefix_of_prefix_length_le wy.starts pre (show base.length≤_ from z)
    have ru := ih U (strict vx sx vu rx) (.pop old vu)
      (.pre new pre bv)
    by_cases cp : copied (image V f U++[mapRow f t])=none
    · obtain ⟨α,rk⟩ := ru
      exact ⟨α,.del (by rw [Raw.case,if_neg (by simp;omega),if_pos cp]) (by simpa using rk)⟩
    have wv := wy.prefix bv pre
    have ca := high wy wv (rowAt_last vx) A pos cp
    by_cases lo : 2≤cutLo t
    · obtain ⟨Q,cc,mc,mq⟩ := A.call ad vx vu (stable_prefix vx sx (List.prefix_append ..))
        lo wy wv (stable_prefix wy ly pre) cp
      have e : StepR rawStep Q (U++[t]) := ⟨0,by erw [rawStep,cc];exact mc⟩
      exact (transRank ca mq).mpr (ih _ (.single e) (.call old lo cc mc)
        (.step new ⟨0,by erw [rawStep,ca];exact mq⟩))
    exact test U t vu old vx sx rx (by omega) new wy ly ca ru

#print axioms strict
#print axioms base_or_more
#print axioms image_base
#print axioms image_snoc
#print axioms transRank
#print axioms high
#print axioms Route.under
#print axioms Assignment.action
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
