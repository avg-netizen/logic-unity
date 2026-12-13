import LogicUnity.Lanes.AstraA7.OrbitHigherCompletion
import LogicUnity.Lanes.AstraA7.OrbitStackDonor

/-! The higher cap has four movable inputs from
the donor. The oldest live input is not an
unconstrained number: its predecessor is paid by
the W10 at the new aim. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawReplicaSweep
open LogicUnity.Lanes.AstraA
variable {l : Site} {a i h b c p : ℕ} {D U Z : Pat}

def capEleven (l : Site) (a i h b c p : ℕ) : R :=
  ([l.h,l.b,l.c,a,i,h,b,c,c+1,p,p+1],5)

private theorem launchWith_mono (la : l.c < a) (ai : a < i) (lh : l.h < h) (hb : h < b) (bc : b < c)
    (cp : c+1 < p) {u v : ℕ}
    (u0 : u < l.h ∨ u=l.h ∨ u=l.b ∨ u=l.c ∨ u=a ∨ i≤u)
    (v0 : v < l.h ∨ v=l.h ∨ v=l.b ∨ v=l.c ∨ v=a ∨ i≤v)
    (uv : u≤v) :
    launchWith l a i h b c p u≤launchWith l a i h b c p v := by
  obtain ⟨l0,l1,_⟩ := l.ord
  by_cases e : u=a
  · subst u
    rw [launchWith_job]
    rcases v0 with w|w|w|w|w|w
    · omega
    · omega
    · omega
    · omega
    · rw [w,launchWith_job]
    · rw [launchWith,if_neg (by omega),launch_after (la.trans ai) w];omega
  by_cases z : v=a
  · subst v
    rw [launchWith_job,launchWith,if_neg e]
    rcases u0 with w|rfl|rfl|rfl|rfl|w
    all_goals first
    | omega
    | contradiction
    | rw [show launch l i h b c p u=u from if_pos w];omega
    | rw [launch_h];omega
    | rw [launch_b];omega
    | rw [launch_c];omega
  rw [show launchWith l a i h b c p u=launch l i h b c p u from if_neg e,
    show launchWith l a i h b c p v=launch l i h b c p v from if_neg z]
  exact launch_mono_on (la.trans ai) lh hb bc (by omega)
    (u0.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (fun z=>z.resolve_left e)))))
    (v0.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (fun w=>w.resolve_left z)))))
    uv

private theorem cap_eleven_entry (la : l.c < a) (ai : a < i) (ih : i < h) (hb : h < b)
    (bc : b < c) (cp : c+1 < p) {u : ℕ} (bound : u≤h)
    (shape : u < l.h ∨ u=l.h ∨ u=l.b ∨ u=l.c ∨ u=a ∨ i≤u) :
    apEntry (capEleven l a i h b c p).1 5 u=some (launchWith l a i h b c p u) := by
  obtain ⟨l0,l1,_⟩ := l.ord
  rcases shape with lo|rfl|rfl|rfl|rfl|hi
  · rw [launchWith,if_neg (by omega),show launch l i h b c p u=u from if_pos lo]
    simp [capEleven,apEntry,fromEnd,List.getD,lo,not_lt.mpr bound]
  · rw [launchWith_h la]
    simp [capEleven,apEntry,fromEnd,List.getD,show ¬ h < l.h by omega,show l.h < i by omega]
  · rw [launchWith_b la]
    simp [capEleven,apEntry,fromEnd,List.getD,show ¬ h < l.b by omega,show ¬ l.b < l.h by omega,
      show l.b < i by omega,l0.ne]
  · rw [launchWith_c la]
    simp [capEleven,apEntry,fromEnd,List.getD,show ¬ h < l.c by omega,show ¬ l.c < l.h by omega,
      la.trans ai,(l0.trans l1).ne,l1.ne]
  · rw [launchWith_job]
    simp [capEleven,apEntry,fromEnd,List.getD,show ¬ h < u by omega,show ¬ u < l.h by omega,
      ai,(l0.trans (l1.trans la)).ne,(l1.trans la).ne,la.ne]
  · rw [launchWith,if_neg (by omega),launch_after (la.trans ai) hi]
    have ord : Increasing (capEleven l a i h b c p).1 := by simp [capEleven,Increasing,List.pairwise_cons];omega
    have e := entry_affine ord (by change 7≤11;decide) hi bound
    change _=some (p+u-i) at e
    rw [e,show p+u-i=p+(u-i) by omega]

theorem portable_eleven_literal (pin : U.length+1=i) (fit : i+D.length=h) (dst : Z.length+1=p)
    (pre : U++D<+:Z) (la : l.c < a) (ai : a < i) (ih : i < h) (hb : h < b) (bc : b < c)
    (cp : c+1 < p) (q : StackPortable l [a] i D) (high : ∀ t∈D,suitable t.1=true → l.c≤gapHi t)
    (old : predecessor Z l.c=l.b) (oldLive : predecessor Z a=l.c)
    (new : predecessor Z c=b) (newLive : predecessor Z (c+1)=c)
    (v : Valid (Z++[capEleven l a i h b c p])) (s : Stable Z) :
    Raw.case (Z++[capEleven l a i h b c p])=.M ∧
    M (Z++[capEleven l a i h b c p])=some (Z++tr (launchWith l a i h b c p) D) := by
  let r := capEleven l a i h b c p
  let f := launchWith l a i h b c p
  let B := fun u=>u < l.h ∨ u=l.h ∨ u=l.b ∨ u=l.c ∨ u=a ∨ i≤u
  obtain ⟨l0,l1,l2⟩ := l.ord
  have pl : U.length+D.length≤Z.length := by simpa only [List.length_append] using pre.length_le
  have vD : Valid (U++D) := by
    have pr := pre.trans (List.prefix_append Z [r])
    exact v.prefix (List.prefix_of_prefix_length_le v.starts pr
      (by change 2≤(U++D).length;simp only [List.length_append];omega)) pr
  have bounds := valid_suffix_bounds vD rfl pin
  have sup : ∀ t∈D,∀ u∈t.1,B u := by
    intro t ht u hu
    simpa only [B,List.mem_singleton] using q t ht u hu
  have apOut : optMap (fun t : R=>(ap t.1 r.1 r.2).map (fun w=>(w,t.2))) D=some (tr f D) := by
    apply optMap_eq_map
    intro t mt
    rw [ap_of_entries (g:=f)]
    · rfl
    · change ¬(11 < 7 ∨ i=0);omega
    · intro u mu
      exact cap_eleven_entry la ai ih hb bc cp (by have := bounds t mt u mu;omega) (sup t mt u mu)
  have pr := pre
  obtain ⟨W,e⟩ := pre
  have cc : copied (Z++[r])=some (Z++tr f D) := by
    rw [←e]
    exact copied_block (by change 7≤11;decide) pin (by change D.length=h-i;omega)
      (by simp only [←List.length_append,e];omega) apOut
  have tail : Tail i f := launchWith_tail la ai (by omega)
  have fi : f i=p := by
    change launchWith l a i h b c p i=p
    rw [launchWith,if_neg ai.ne',launch_after (la.trans ai) le_rfl]
    simp
  have vz : Valid Z := by simpa only [List.dropLast_concat] using
    (v.dropLast (by simp only [List.length_append,List.length_singleton];omega))
  have mon : ∀ u v,B u → B v → u≤v → f u≤f v :=
    fun _ _=>launchWith_mono la ai (by omega) hb bc cp
  have external : ∀ t∈D,suitable t.1=true → gapHi t < i →
      predecessor (Z++tr f D) (f (gapHi t))≤f (gapLo t) := by
    intro t mt st low
    have past : t∈Z := pr.sublist.subset (List.mem_append_right U mt)
    obtain ⟨n,nd,e⟩ := List.getElem_of_mem past
    have row : RowAt (n+1) t := e ▸ vz.rows n nd
    obtain ⟨lt,up,_,_⟩ := gap_bounds row st
    have slo : B (gapLo t) := sup _ mt _ (by unfold gapLo;rw [List.getD_eq_getElem _ _ (by have := row.step_fits;omega)];exact List.getElem_mem ..)
    have shi : B (gapHi t) := sup _ mt _ (by unfold gapHi;rw [List.getD_eq_getElem _ _ (by have := row.step_fits;omega)];exact List.getElem_mem ..)
    have orig := (triv_iff_predecessor vz lt (by omega)).mp
      (by simpa only [List.append_nil] using s [] t past st)
    have ext : gapHi t=l.c ∨ gapHi t=a := by
      have hd := high t mt st
      rcases shi with s|s|s|s|s|s <;> omega
    rcases ext with w|w
    · rw [w] at orig ⊢
      rw [old] at orig
      have gC : f l.c=c := launchWith_c la
      have gB : f l.b=b := launchWith_b la
      rw [gC]
      unfold predecessor at new ⊢
      rw [List.getD_append _ _ _ _ (by omega),new]
      have ace := mon _ _ (Or.inr (Or.inr (Or.inl rfl))) slo orig
      rwa [gB] at ace
    · rw [w] at orig ⊢
      rw [oldLive] at orig
      have ga : f a=c+1 := launchWith_job
      have gC : f l.c=c := launchWith_c la
      rw [ga]
      unfold predecessor at newLive ⊢
      rw [List.getD_append _ _ _ _ (by omega),newLive]
      have ace := mon _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) slo orig
      rwa [gC] at ace
  refine ⟨?_,higher_completion pin dst ⟨W,e⟩ tail fi (by omega) sup mon external v s cc⟩
  change Raw.case (Z++[r])=.M
  rw [Raw.case,if_neg (by simp;omega),cc,if_neg (by simp),
      show r=(r.1,r.2) from rfl,kind_concat (by omega)]
  simp [r,capEleven]

#print axioms portable_eleven_literal
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
