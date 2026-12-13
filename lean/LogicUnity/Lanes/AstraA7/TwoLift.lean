import LogicUnity.Lanes.AstraA7.TwoStem
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

theorem internal (vu : Valid U) (v : Valid (U++[t])) (s : Stable (U++[t]))
    (lo : 2≤cutLo t) (pre : ActsOn U)
    (next : ∀ Q,Raw.case (U++[t])=.M → M (U++[t])=some Q → ActsOn Q) :
    ActsOn (U++[t]) := by
  intro h b c
  refine ⟨by have := body_len v h b c;have := v.base_len;omega,fun f a D eq z=>?_⟩
  rw [body_map _ a]
  have hh := a.pos
  have hb := a.lt
  have bc := a.bc
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with x|x
    · exact (z.get hh hb).1 _ x
    exact safe_body v hb bc _ x
  apply Live.step
  intro W ad w sw
  let g := rename (f h) (f b) (f c)
  let V := W++D
  have e (P : Pat) : W++(D++body (f h) (f b) (f c) P)=image V g P :=
    (List.append_assoc ..).symm
  rw [e,image_snoc vu] at w sw
  have A := assignment hb bc
  have size : V.length=f c-2+1 := by rw [show V=W++D by rfl,List.length_append];omega
  have len := vu.base_len
  have n : 2≤(image V g U).length := by rw [image_len (by omega) size];omega
  have p := List.prefix_append (image V g U) [mapRow g t]
  have wv := w.prefix (List.prefix_of_prefix_length_le w.starts p (show base.length≤_ from n)) p
  by_cases cp : copied (image V g U++[mapRow g t])=none
  · have ca : Raw.case (image V g U++[mapRow g t])=.del := by
      rw [Raw.case,if_neg (by simp;omega),if_pos cp]
    have br : Branch (image V g U++[mapRow g t]) (fun _=>image V g U) := by
      refine ⟨fun _=>.single ⟨0,by simp [rawStep,ca]⟩,?_⟩
      simp only [forall_const]
      constructor
      · exact fun r=>RawLiteralReach.Reaches.ranked (.single ⟨0,by simp [rawStep,ca]⟩) r
      rintro ⟨α,r⟩
      exact ⟨α,.del ca (by simpa using r)⟩
    apply live_one _ (by rw [e,image_snoc vu];exact br)
    exact fun _=>⟨_,(e U).symm,(pre _ _ _).get z eq⟩
  have ca := high w wv (rowAt_last v) A (by change 0<f h;omega) cp
  obtain ⟨Q,m,ma,mb⟩ := A.call size v vu (stable_prefix v s (List.prefix_append ..))
    lo w wv (stable_prefix w sw p) cp
  have br : Branch (image V g U++[mapRow g t]) (fun _=>image V g Q) :=
    ⟨fun _=>.single ⟨0,by erw [rawStep,ca];exact mb⟩,by simp only [forall_const];exact transRank ca mb⟩
  apply live_one _ (by rw [e,image_snoc vu];exact br)
  exact fun _=>⟨_,(e Q).symm,(next Q m ma _ _ _).get z eq⟩

def LocalTest (P : Pat) :=
  ∀ U t,Route P (U++[t]) → Valid U → Valid (U++[t]) → Stable (U++[t]) →
    Ranked (U++[t]) → cutLo t<2 → t≠rt (U.length+1) → ActsOn U → ActsOn (U++[t])

theorem lift (v : Valid P) (s : Stable P) (r : Ranked P) (test : LocalTest P) :
    ActsOn P := by
  have a := acc_transGen_iff.mpr ((ranked_iff_acc v).mp r)
  suffices ∀ X,Acc (Relation.TransGen (StepR rawStep)) X → Route P X → ActsOn X from this _ a .here
  intro X ax
  induction ax with
  | intro X _ ih =>
    intro k
    obtain ⟨vx,sx,rx⟩ := under_rank v s r k.under
    rcases base_or_more vx with rfl|⟨U,t,rfl,vu⟩
    · exact base_acts
    have x := ih _ (strict vx sx vu rx) (.pop k vu)
    by_cases l : 2≤cutLo t
    · exact internal vu vx sx l x fun Q ca ma=>
        ih Q (.single ⟨0,by erw [rawStep,ca];exact ma⟩) (.call k l ca ma)
    by_cases g : t=rt (U.length+1)
    · subst t;exact root_acts x vu
    exact test U t k vu vx sx rx (by omega) g x

theorem simultaneous_child (v : Valid P) (s : Stable P) (r : Ranked P) (test : LocalTest P)
    (z : Good h b D) (ad : b+D.length=c) (y : Good c (c+(body h b c P).length) E) :
    Good h b (D++(body h b c P++E)) := acts_child (lift v s r test) z ad y

theorem acting_rank (x : ActsOn P) (hh : 3<h) (ad : U.length+1=h)
    (parent : Strong h S) (sz : h+S.length=b) (z : Good h b D) (eq : b+D.length=c)
    (v : Valid (image (U++S++D) (rename h b c) P))
    (s : Stable (image (U++S++D) (rename h b c) P)) (r : Ranked U) :
    Ranked (image (U++S++D) (rename h b c) P) := by
  have y := parent.child ((x h b c).get z eq) hh sz
  unfold image at v s ⊢
  rw [List.append_assoc,List.append_assoc] at v s ⊢
  exact y.apply ad v s r

#print axioms internal
#print axioms lift
#print axioms simultaneous_child
#print axioms acting_rank
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
