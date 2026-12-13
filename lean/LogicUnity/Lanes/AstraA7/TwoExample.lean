import LogicUnity.Lanes.AstraA7.TwoPoints
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- A complete history with a pair that redirects the 2 of a root.
The full image, including the leading pair, is mobile as a stem. -/
theorem one_acts : ActsOn (Stages.startTape 1) := by
  let A := base++[rt 3]
  let B := A++[pt 3 4]
  let C := B++[cap 4]
  let D := B++[Stages.pair 3 4 5]
  let E := B++[pt 4 5]
  have x : ActsOn A := root_acts base_acts (valid_iff_syntax.mpr (by decide))
  have y : ActsOn B := by
    intro h b c
    exact ((root h b c (c+1)).point (j:=c+2) rfl).get (leading _ _ _) rfl
  have z : ActsOn E := by
    intro h b c
    have w := (first_point h b c (c+1) (c+2)).point (k:=c+3) rfl
    exact (w.get (root h b c (c+1)) rfl).get (leading _ _ _) rfl
  have d : ActsOn D := by
    apply internal (valid_iff_syntax.mpr (by decide)) (valid_iff_syntax.mpr (by decide))
      (stable_of_local (by decide)) (by decide) y
    intro Q _ e
    have a : M D=some E := by decide
    exact Option.some.inj (a.symm.trans e) ▸ z
  have b : ActsOn C := by
    apply internal (valid_iff_syntax.mpr (by decide)) (valid_iff_syntax.mpr (by decide))
      (stable_of_local (by decide)) (by decide) y
    intro Q _ e
    have a : M C=some D := by decide
    exact Option.some.inj (a.symm.trans e) ▸ d
  change ActsOn (A++[Stages.pair 2 3 4])
  apply internal (valid_iff_syntax.mpr (by decide)) (valid_iff_syntax.mpr (by decide))
    (stable_of_local (by decide)) (by decide) x
  intro Q _ e
  have a : M (Stages.startTape 1)=some C := by decide
  exact Option.some.inj (a.symm.trans e) ▸ b

theorem acted_row (x : ActsOn P) (ad : P.length+1=a) (pre : P <+: U++S++D)
    (hh : 3<h) (l : U.length+1=h) (parent : Strong h S) (sz : h+S.length=b)
    (z : Good h b D) (eq : b+D.length=c)
    (shape : (t=largeCap h b ∧ a=h ∧ c=b+1) ∨ t=largeFace a h b c)
    (v : Valid (U++S++D++[t])) (s : Stable (U++S++D++[t])) (r : Ranked U) :
    Ranked (U++S++D++[t]) := by
  have e : (U++S++D).length+1=c := by simp only [List.length_append];omega
  obtain ⟨ca,ma⟩ := big_copy ad pre e v s shape
  apply (transRank ca ma).mpr
  exact acting_rank x hh l parent sz z eq (M_valid v ma)
    (raw_stable v s ⟨0,by erw [rawStep,ca];exact ma⟩) r

theorem one_cap :
    Ranked (Stages.startTape 1++[rt 5,pt 5 6,largeCap 5 6]) := by
  have r : Ranked (Stages.startTape 1) :=
    root_pair_ranked (X:=[]) (y:=3) (valid_iff_syntax.mpr (by decide)) (by simp [Four]) rfl
  exact acted_row one_acts (a:=5) rfl ((List.prefix_append ..).trans (List.prefix_append ..))
    (by decide : 3<5) rfl (strong_root (by decide)) rfl (pointer 5 6) (c:=7) rfl
    (.inl ⟨rfl,rfl,rfl⟩) (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) r

theorem one_face (hh : 5<h) (ad : U.length+1=h) (pre : Stages.startTape 1 <+: U)
    (z : Good h (h+1) D) (eq : h+1+D.length=c)
    (v : Valid (U++[rt h]++D++[largeFace 5 h (h+1) c]))
    (s : Stable (U++[rt h]++D++[largeFace 5 h (h+1) c])) (r : Ranked U) :
    Ranked (U++[rt h]++D++[largeFace 5 h (h+1) c]) :=
  acted_row one_acts (a:=5) rfl ((pre.trans (List.prefix_append ..)).trans (List.prefix_append ..))
    (by omega) ad (strong_root (by omega)) rfl z eq (.inr rfl) v s r

#print axioms one_acts
#print axioms acted_row
#print axioms one_cap
#print axioms one_face
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two

