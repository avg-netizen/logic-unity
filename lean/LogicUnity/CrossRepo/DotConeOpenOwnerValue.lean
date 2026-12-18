import LogicUnity.CrossRepo.DotConeOpenOwnerReplay

namespace LogicUnity.CrossRepo.DotConeOpenOwner
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueReplay (replayMove replayLim)
open DotConeDialogueDirect (Thick frame)
open DotConeLocalDialogue (ScopedControl embedD L ext Shift OwnForm Free External Local L_shift_old L_shift_plain)
open O10Gain2 (S D dy rep)

inductive OpenValue (W : OwnForm) : Items → ScopedControl → Prop
  | nil : OpenValue W .nil .z
  | leaf {j t} : OpenValue W j t → OpenValue W (.node j .nil) (.s t)
  | lim {j g f} : Term.Lim j g → (∀ n, OpenValue W (g n) (f n)) → OpenValue W j (.lim f)
  | mv {j a t} : (∀ k, Shift k W j (fun _ => a)) → OpenValue W a t → OpenValue W j t
  | ask {j a f} : (∀ k, Shift k W j a) →
      (∀ {i s}, Presents i s → OpenValue W (a i) (f s)) → OpenValue W j (.askS f)
  | owner {j : Items} {a : Items → Items} {f : D → ScopedControl} :
      (∀ k, Shift k W j (fun _ => a k)) →
      (∀ {k v}, Thick k v → OpenValue W (a k) (f v)) → OpenValue W j (.askOwner 0 f)

theorem OpenValue.replay {j t} (p : OpenValue Local j t) : Replay j t := by
  induction p with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim l _ ih => exact .lim l ih
  | mv m _ ih => exact .move (fun k i fs => m k i fs [] _ rfl) ih
  | ask m _ ih => exact .ask (fun k i fs => m k i fs [] _ rfl) ih
  | owner m _ ih => exact .owner (fun k i fs => m k i fs [] _ rfl) ih

theorem OpenValue.restrict {W W' : OwnForm} {j t} (p : OpenValue W j t)
    (h : ∀ m n o, W' m n o → W m n o) : OpenValue W' j t := by
  induction p with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim l _ ih => exact .lim l ih
  | mv m _ ih => exact .mv (fun k i fs gs o s => m k i fs gs o (h _ _ _ s)) ih
  | ask m _ ih => exact .ask (fun k i fs gs o s => m k i fs gs o (h _ _ _ s)) ih
  | owner m _ ih => exact .owner (fun k i fs gs o s => m k i fs gs o (h _ _ _ s)) ih

theorem fromThick {j y} (h : Thick j y) : OpenValue External (j.lift 1 1) (embedD y) := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim m _ ih => exact .lim (DotConeLocalDialogue.liftLim m 1 1) ih
  | @ask j f a m _ ih =>
    refine .ask (a := fun i => (a i).lift 1 1) ?_ ih
    intro k i fs gs o e
    subst o
    let cuts := fs ++ [⟨some 0,k.lift 1 fs.length⟩] ++ gs
    have h := m i cuts
    rw [show cuts.length=fs.length+1+gs.length by simp [cuts]; omega] at h
    simpa only [L_shift_old,ext,cuts,List.append_assoc] using h
  | @mv j a y m _ ih =>
    refine .mv (a:=a.lift 1 1) ?_ ih
    intro k i fs gs o e
    subst o
    let cuts := fs ++ [⟨some 0,k.lift 1 fs.length⟩] ++ gs
    have h := m i cuts
    rw [show cuts.length=fs.length+1+gs.length by simp [cuts]; omega] at h
    simpa only [L_shift_old,ext,cuts,List.append_assoc] using h

def hangS (d : ScopedControl) : S → ScopedControl
  | .z => .s d
  | .s y => .lim (dy (fun x => hangS x y) d)
  | .lim f => .lim fun n => hangS d (f n)
termination_by structural y => y

theorem OpenValue.node {W} {p d q s} (h : OpenValue W p d) (u : Presents q s) :
    OpenValue W (.node p (q.lift 0 2)) (hangS d s) := by
  induction u generalizing p d with
  | nil => exact .leaf h
  | @leaf q y _ ih =>
    exact .lim (.nodeLeaf p (q.lift 0 2)) fun n => rep h (fun r => ih r) _
  | @move q a _ m _ ih =>
    refine .mv (a:=.node p (a.lift 0 2)) ?_ (ih h)
    intro k i fs gs o _
    apply Term.Move.node
    have e := replayMove m (ext k i fs gs)
    change Term.Move (ext k i fs gs) none (L fs.length gs.length (q.lift 0 2))
      (L fs.length gs.length (a.lift 0 2))
    simpa only [L_shift_plain,DotConeLocalDialogue.L_length] using e
  | lim l _ ih => exact .lim (.node (replayLim l 2)) (fun n => ih n h)

#print axioms OpenValue.replay
#print axioms OpenValue.restrict
#print axioms fromThick
#print axioms OpenValue.node
end LogicUnity.CrossRepo.DotConeOpenOwner
