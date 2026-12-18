import LogicUnity.CrossRepo.DotConeLocalDialogueSymbolic

/-! A subject-reduction relation for the open control language. An owner action
may depend on the current raw owner list; it is interpreted again when used
under a newly applied head. -/
namespace LogicUnity.CrossRepo.DotConeOpenOwner
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueDirect (Thick frame)
open DotConeLocalDialogue (ScopedControl embedD readCopy L ext Local)
open O10Gain2 (S D dy rep)
open O15Gain2 (U C)

abbrev StepFamily (k j : Items) (a : Items → Items) :=
  ∀ i fs, Term.Move (ext k i fs []) (some (fs.length+1))
    (L fs.length 0 j) (L fs.length 0 (a i))

inductive Replay : Items → ScopedControl → Prop
  | nil : Replay .nil .z
  | leaf {j t} : Replay j t → Replay (.node j .nil) (.s t)
  | lim {j g f} : Term.Lim j g → (∀ n, Replay (g n) (f n)) → Replay j (.lim f)
  | move {j a t} : (∀ k, StepFamily k j (fun _ => a)) → Replay a t → Replay j t
  | ask {j a f} : (∀ k, StepFamily k j a) →
      (∀ {i s}, Presents i s → Replay (a i) (f s)) → Replay j (.askS f)
  | owner {j : Items} {a : Items → Items} {f : D → ScopedControl} : (∀ k, StepFamily k j (fun _ => a k)) →
      (∀ {k v}, Thick k v → Replay (a k) (f v)) → Replay j (.askOwner 0 f)

open DotConeDialogueDirect (BA WA)

private theorem deepMove {k j : Items} {q : Items → Items}
    (w : StepFamily k j q) (b : Body) (l : Forest) :
    DotConeDialogueDirect.Shift (.unit k (.mark l (.copy b j)))
      (fun i => .unit k (.mark l (.copy b (q i)))) := by
  intro i fs
  apply Term.Move.unit
  apply Term.Move.mark
  apply Term.Move.deep
  have e := w i fs
  have h : (ext k i fs []).length-1=fs.length+1 := by simp;omega
  simp only [DotConeLocalDialogue.ext,List.append_nil,L,Term.lift_zero] at e
  rw [← h] at e
  simpa only [DotConeLocalDialogue.ext,List.append_nil] using e

theorem Replay.sound {j t} (p : Replay j t) {b c} (h : BA b c) :
    BA (.copy b j) (readCopy [] c t) := by
  induction p generalizing b c with
  | nil => exact DotConeDialogueDirect.nuOK h
  | @leaf j t _ ih =>
    intro l u w k v a
    rw [readCopy]
    exact .lim (.unit (.mark (.copyLeaf b j))) fun n =>
      rep (P:=BA) (f:=fun x => .copy x j) (g:=fun d=>readCopy [] d t)
        h (fun d=>ih d) (2^n) w a
  | lim e _ ih =>
    intro l u w k v a
    rw [readCopy]
    exact .lim (.unit (.mark (.deep e))) fun n => ih n h w a
  | @move j j' t m _ ih =>
    intro l u w k v a
    exact .mv (j:=.unit k (.mark l (.copy b j'))) (deepMove (m k) b l) (ih h w a)
  | @ask j q f m _ ih =>
    intro l u w k v a
    rw [readCopy]
    exact .ask (j:=fun i=>.unit k (.mark l (.copy b (q i)))) (deepMove (m k) b l)
      (fun p=>ih p h w a)
  | @owner j q f m _ ih =>
    intro l u w k v a
    change Thick (.unit k (.mark l (.copy b j))) (readCopy [] c (f v) u v)
    exact .mv (j:=.unit k (.mark l (.copy b (q k)))) (deepMove (m k) b l) (ih a h w a)

#print axioms Replay.sound
end LogicUnity.CrossRepo.DotConeOpenOwner
