import LogicUnity.Lanes.AstraA7.OrbitBorder
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}
variable {L : List ℕ}

theorem three_gap : Valid (Stages.startTape 3) ∧ Stable (Stages.startTape 3) ∧
    Raw.case (Stages.startTape 3)=.M ∧ ¬Affine (Stages.startTape 3) ∧
    Ranked (Stages.startTape 3).dropLast ∧ ¬Direct (Stages.startTape 3) := by
  refine ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),by decide,?_,
    two_ranked,fun h=>absurd ((start_direct_iff _).mp h) (by decide)⟩
  rintro ⟨r,e,_,q⟩
  obtain rfl := Option.some.inj (show some (Stages.pair 2 3 6)=some r from e)
  exact absurd (q (rowRoot .start 3) (by decide) 2 (by decide)) (by decide)

def nine : Pat := (Stages.stage 3 2).dropLast

theorem nine_gap :
    nine=nine.dropLast++[([0,1,2,3,6,9,10,11,12],4)] ∧
    Valid nine ∧ Stable nine ∧ Raw.case nine=.M ∧ ¬Affine nine ∧ ¬Direct nine ∧
    M nine=some (nine.dropLast++[([6,9,10,11,12],2),([10,11,12,13],1),([10,11,13,14],1)]) := by
  refine ⟨rfl,valid_iff_syntax.mpr (by decide),stable_of_local (by decide),by decide,?_,?_,by decide⟩
  · rintro ⟨r,e,_,q⟩
    obtain rfl := Option.some.inj (show some (([0,1,2,3,6,9,10,11,12],4) : R)=some r from e)
    exact absurd (q (rowRoot .start 3) (by decide) 2 (by decide)) (by decide)
  intro d
  have h := direct_band d (by decide) (by decide) ([0,1,2,3,6,9,10,11,12],4) (by decide)
  exact absurd h.2.1 (by decide)

theorem two_faces (l : Site) (i j k) :
    Allows (levels 2) l [j,i] k (Stages.evens [l.h,l.b,l.c,i] j k 2) :=
  (face_action l 2 i j k (k+1) []).bind (site_node l j k) rfl

/-- Keep the actual W6 and W8. Arbitrary replacement of this pair by
another layer would lose the predecessor at the last saved address. -/
def NineAction := ∀ (l : Site) (i j k : ℕ) (S : Pat),levels 2 l [j,i] S →
  l.c+S.length=k → Ready l (S++Stages.block [l.h,l.b,l.c,i] j k 2 0)

theorem nine_sound (h : NineAction) (y : levels 2 l [j,i] S)
    (ad : l.c+S.length=k) : Sound l (S++Stages.block [l.h,l.b,l.c,i] j k 2 0) := by
  have r := ((two_faces l i j k).more ad y).rich.get
  have e : Stages.block [l.h,l.b,l.c,i] j k 2 0 =
      Stages.evens [l.h,l.b,l.c,i] j k 2 ++ [Stages.cap [l.h,l.b,l.c,i] j k 2] := rfl
  have u := h l i j k S y ad
  rw [e,←List.append_assoc] at u ⊢
  obtain ⟨hb,bc,_⟩ := l.ord
  have ci := (y.source (i:=i) (by simp)).1
  have ij := y.2.1 i (by simp)
  have jk : j<k := by
    obtain ⟨_,_,_,B,rfl,e,_,a⟩ := y
    have := a.1
    rw [List.length_append] at ad;omega
  refine ⟨r.head.trans (List.prefix_append ..),?_,?_,u⟩
  · intro t m
    rcases List.mem_append.mp m with m|m
    · exact r.safe t m
    obtain rfl := List.mem_singleton.mp m
    simp [Stages.cap,List.range'_succ,suitable,gapHi];omega
  intro t m
  rcases List.mem_append.mp m with m|m
  · exact r.high t m
  obtain rfl := List.mem_singleton.mp m
  simp [Stages.cap,List.range'_succ,suitable,gapHi];omega

theorem flight_two (h : NineAction) : Flight 2 0 := by
  intro l L A b i p
  cases p with
  | add _ u =>
    cases u with
    | add _ v =>
      cases v
      refine ⟨by rw [Stages.size];decide,fun o f a t _ _ S e y=>?_⟩
      rw [stage_map _ t]
      simp only [List.map_append,List.map_cons,List.map_nil,a.h,a.b,a.c]
      exact nine_sound h y e

theorem flight_two_iff : Flight 2 0 ↔ NineAction := by
  refine ⟨fun a l i j k S y ad=>?_,flight_two⟩
  have q := a l _ _ _ k (.add j (.add i .nil))
  have jk : j<k := by
    obtain ⟨_,_,_,B,rfl,e,_,b⟩ := y
    have := b.1
    rw [List.length_append] at ad;omega
  exact (q.apply (y.1.trans jk) (by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact jk
    exact (y.2.1 x m).trans jk) ad y).ready

theorem stage_two_prefix (h : NineAction) : Ranked nine := by
  have a := flight_two h
  have b := flight_step flight_one a
  have d := flight_step (flight_step flight_zero flight_one) b
  have p := (a .start _ _ _ 9 (.add 6 (.add 3 .nil))).join
    (b _ _ _ _ 6 (.add 3 .nil)) rfl
  have z := p.join (d .start _ _ _ 3 .nil) rfl
  have r := (z.more (S:=[Stages.pair 0 1 2]) rfl ⟨rfl,seed .start⟩).rich
  exact r.get.ready nine_gap.2.1 nine_gap.2.2.1

theorem three_of_actions (h : NineAction) (g : Flight 3 0) :
    Ranked (Stages.startTape 3) := by
  apply start_ranked
  intro j u v
  interval_cases j
  · exact flight_two h
  · exact g

#print axioms three_gap
#print axioms nine_gap
#print axioms two_faces
#print axioms nine_sound
#print axioms flight_two_iff
#print axioms flight_two
#print axioms stage_two_prefix
#print axioms three_of_actions
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
