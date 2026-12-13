import LogicUnity.Lanes.AstraA9.Foundations

/-! Every Under witness lifts. A source limit is matched by the two
calls from node_mirror. A source successor only requires truncation. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H B U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two (Assignment image placed)
open LogicUnity.Lanes.AstraA8 (node_run)
variable {b : ℕ}

theorem placed_pre (v : Valid U) (pre : U <+: P) (V h b) :
    placed U V h b <+: placed P V h b := by
  obtain ⟨D,rfl⟩ := pre
  unfold placed
  rw [Two.image_add (by have := v.base_len;omega)]
  exact List.prefix_append ..

theorem placed_step (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (g : G P) (w : G (placed P V h b)) (step : StepR rawStep Q P) :
    Under (placed P V h b) (placed Q V h b) := by
  have v := g.valid
  have a := (g.step step).valid
  have take (p : Q <+: P) : Under (placed P V h b) (placed Q V h b) := by
    have pre := placed_pre a p V h b
    exact .pre .self pre (List.prefix_of_prefix_length_le w.valid.starts pre
      (by change 2≤_;unfold placed image; simp;omega))
  obtain ⟨m,e⟩ := step
  cases c : Raw.case P with
  | zero => simp [rawStep,c] at e
  | del | successor =>
    have eq := (show m=0 ∧ P.dropLast=Q by simpa [rawStep,c] using e).2
    exact take (eq ▸ List.dropLast_prefix _)
  | limit =>
    obtain ⟨U,p,rfl,hp,le⟩ := limit_node v c
    have eq : nodeRow p (U.length+1)=pt p (U.length+1) := by
      simp [nodeRow,pt,show p≠0 by omega]
    rw [node_step v hp le m] at e
    obtain rfl := Option.some.inj e
    rw [eq] at v w ⊢
    have vu : Valid U := by simpa using v.dropLast (by simp;omega)
    rw [placed,Two.image_snoc vu] at w ⊢
    exact Two.under_call ((node_mirror hh hb ad vu hp le w.valid w.stable).call m)
  | M =>
    rcases Two.base_or_more v with rfl|⟨U,t,rfl,vu⟩
    · simp [Raw.case,base] at c
    have hi : 2≤cutLo t := by
      by_contra! lo
      rcases (g.low vu lo).2 with rfl|⟨p,hp,_,_,rfl⟩
      · exact (AstraA8.root_case vu.starts).1 c
      obtain ⟨T,d⟩ := vu.starts
      rw [show pt p (U.length+1)=nodeRow p (U.length+1) by
        simp [nodeRow,pt,show p≠0 by omega],←d,case_node,if_neg (by omega)] at c
      contradiction
    have ma := (show m=0 ∧ M (U++[t])=some Q by simpa [rawStep,c] using e).2
    exact .step .self ((Two.assignment hb (show b<b+1 by omega)).forward
      (V:=V++[pt h b]) (by simp;omega) (show 0<h by omega)
      v vu (g.strict (List.prefix_append ..) vu.starts (by simp)).stable hi c ma w.valid w.stable)

theorem placed_under (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (old : Under Floor.F P) (new : Under Floor.F (placed P V h b)) (u : Under P U) :
    Under (placed P V h b) (placed U V h b) := by
  induction u with
  | self => exact .self
  | @pre Y Z path pre bz ih =>
    have v := (under_floor _ (under_trans old path)).valid.prefix bz pre
    have q := placed_pre v pre V h b
    exact .pre ih q (List.prefix_of_prefix_length_le
      (under_floor _ (under_trans new ih)).valid.starts q
      (by change 2≤_;unfold placed image; simp;omega))
  | step path s ih =>
    exact under_trans ih (placed_step hh hb ad (under_floor _ (under_trans old path))
      (under_floor _ (under_trans new ih)) s)

theorem install_under (hh : 3<h) (u : Under Floor.F (block P h)) (a : Under P U) :
    Under (install P h P) (install P h U) := by
  obtain ⟨p,ad,_⟩ := block_info u
  obtain ⟨s,t,_⟩ := block_steps u
  exact placed_under hh (by omega) (by simp [ad])
    (.pre u ((List.prefix_append ..).trans (List.prefix_append ..)) p.starts)
    (.step (.step u s) t) a

theorem lift_bare (a : Under (Floor.bare (n+1)) U) :
    Under (Floor.bare (n+1+1)) (install (Floor.bare (n+1)) (5+2*n) U) := by
  have u := bare_under_block n
  obtain ⟨s,t,_⟩ := block_steps u
  have e : Floor.bare (n+1+1)=block (Floor.bare (n+1)) (5+2*n) := by
    rw [Two.bare_step,block,List.append_assoc]; rfl
  rw [e]
  exact under_trans (.step (.step .self s) t) (install_under (by omega) u a)

#print axioms placed_pre
#print axioms placed_step
#print axioms placed_under
#print axioms install_under
#print axioms lift_bare
end LogicUnity.Lanes.AstraA9
