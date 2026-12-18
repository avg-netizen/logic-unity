import LogicUnity.CrossRepo.DotConeDialogueExact

set_option linter.unnecessarySimpa false
/-! Every actual continuation of the normalized gain-2 state stays in the
transported image, including intermediate raw words of neutral macros. -/
namespace LogicUnity.CrossRepo.DotConeDialogue
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open RawCallOrder RawLiteralReach
open DotConeForest (Placed Cursor Ctx Term)

def PortPacket (P : Pat) := ∃ (k : ℕ) (t : DeepRequests.Roots),
  t.Ok DotConeForest.Top 0 ∧ moves k P=some (embed t).rows

theorem PortPacket.term {t : DeepRequests.Roots} (h : t.Ok DotConeForest.Top 0) :
    PortPacket (embed t).rows := ⟨0,t,h,rfl⟩

theorem PortPacket.step {P Q : Pat} (h : PortPacket P) (e : StepR rawStep Q P) : PortPacket Q := by
  obtain ⟨j,ej⟩ := e
  obtain ⟨k,t,ok,h⟩ := h
  cases k with
  | succ k =>
    have tag : Raw.case P=.M := by by_contra z; rw [moves,if_neg z] at h; contradiction
    cases m : M P with
    | none => simp [moves,tag,m] at h
    | some R =>
      have eq : R=Q := by
        by_cases z : j=0 <;> simpa [rawStep,tag,m,z] using ej
      subst Q
      exact ⟨k,t,ok,by simpa [moves,tag,m] using h⟩
  | zero =>
    have eq : P=(embed t).rows := Option.some.inj h
    subst P
    have good : (embed t).Ok DotConeForest.Top 0 := (embed_ok _ _ _).2 ok
    rcases t.classify (fs:=[]) (own:=none) ok (fun r hr=>hr.elim) (by simp) with
      rfl | ⟨i,rfl⟩ | ⟨u,m⟩ | ⟨f,l⟩
    · have z : Raw.case (Term.nil : DotConeForest.Roots).rows=.zero := by decide
      change rawStep ((Term.nil : DotConeForest.Roots).rows) j=some Q at ej
      simp [rawStep,z] at ej
    · have ⟨tag,drop⟩ := DotConeForest.root_leaf_case (embed i)
      change rawStep ((embed i).node (.nil)).rows j=some Q at ej
      have q : (embed i).rows=Q := by
        by_cases z : j=0 <;> simpa [rawStep,tag,drop,z] using ej
      exact q ▸ PortPacket.term ok.1
    · have em : Term.Move [] none (embed t) (embed u) := embed_move m
      obtain ⟨k,pos,mv⟩ := em.raw Placed.root good (stable_of_local (by decide) : Stable base)
      rw [←DotConeForest.rows_eq,←DotConeForest.rows_eq] at mv
      have ok' := (embed_ok u DotConeForest.Top 0).1 (em.ok Ctx.root good)
      cases k with
      | zero => omega
      | succ k =>
        have tag : Raw.case (embed t).rows=.M := by
          by_contra z
          rw [moves,if_neg z] at mv
          contradiction
        cases m' : M (embed t).rows with
        | none => simp [moves,tag,m'] at mv
        | some R =>
          have eq : R=Q := by by_cases z : j=0 <;> simpa [rawStep,tag,m',z] using ej
          subst Q
          exact ⟨k,u,ok',by simpa [moves,tag,m'] using mv⟩
    · have ⟨tag,edge⟩ := (embed_lim l).raw Cursor.root Placed.root.zoned.bound
      rw [←DotConeForest.rows_eq] at tag
      have h' : E (embed t).rows (j+1)=some (embed (f (j+1))).rows := by
        simp only [DotConeForest.rows_eq]; exact edge (j+1)
      have q : (embed (f (j+1))).rows=Q := Option.some.inj
        (h'.symm.trans (by simpa [rawStep,tag] using ej))
      exact q ▸ PortPacket.term ((embed_ok _ _ _).1 ((embed_lim l).ok good (j+1)))

theorem PortPacket.reached {P Q : Pat} (h : PortPacket P) (reach : Reaches P Q) : PortPacket Q := by
  induction reach with
  | refl => exact h
  | tail _ edge ih => exact ih (h.step edge)

theorem gain_two_all_descendants {Q : Pat} (reach : Reaches (DotConeForest.compactRoot 2).rows Q) :
    PortPacket Q := by
  refine PortPacket.reached ⟨7,DeepRequests.Block.blockRoot,DeepRequests.Block.blockRoot_ok,?_⟩ reach
  exact block_opening

theorem PortPacket.scoped {P : Pat} (h : PortPacket P) : DotConeForest.Packet P := by
  obtain ⟨k,t,h,m⟩ := h
  exact ⟨k,embed t,(embed_ok _ _ _).2 h,m⟩

#print axioms PortPacket.step
#print axioms gain_two_all_descendants
end LogicUnity.CrossRepo.DotConeDialogue

