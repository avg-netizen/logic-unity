import LogicUnity.CrossRepo.DotConeOpenOwnerRequest
import LogicUnity.CrossRepo.DotConeLocalDialogueForest

namespace LogicUnity.CrossRepo.DotConeOpenOwner
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueDirect (Thick frame)
open DotConeLocalDialogue (ScopedControl embedD L ext Shift Local External Free
  frame2 extra L_shift_plain3 L_old_double material0 material1 lift_extra liftLim)
open O10Gain2 (S D dy rep)
open DotConeDialogueReplay (replayMove replayLim)

abbrev CU := ScopedControl → ScopedControl
abbrev CC := CU → CU

def OWA (l : Forest) (u : CU) :=
  ∀ {p d}, OpenValue Local p d → OpenValue Local (.unit p l) (u d)
def OBA (b : Body) (c : CC) :=
  ∀ {l u}, OWA l u → OWA (.mark l b) (c u)

def woodS (u : CU) : S → CU
  | .z => fun d => .lim (dy u d)
  | .s y => fun d => .lim fun n => dy (fun a => woodS a y) u n d
  | .lim f => fun d => .lim fun n => woodS u (f n) d
termination_by structural y => y

def barkS (c : CC) : S → CC
  | .z => fun u d => .lim fun n => dy c u n d
  | .s y => fun u d => .lim fun n => dy (fun a => barkS a y) c n u d
  | .lim f => fun u d => .lim fun n => barkS c (f n) u d
termination_by structural y => y

@[simp] theorem extra_len (k i p : Items) (fs gs : List Cap) :
    (extra k i p fs gs).length=3+fs.length+gs.length := by simp;omega

theorem OWA.node {l u q y} (h : OWA l u) (p : Presents q y) :
    OWA (.node l (q.lift 0 3)) (woodS u y) := by
  induction p generalizing l u with
  | nil => intro j v a; rw [woodS]; exact .lim (.unitLeaf j l) fun n => rep a (fun d => h d) _
  | @leaf j y _ ih =>
    intro p v a; rw [woodS]; exact .lim (.unit (.nodeLeaf l (j.lift 0 3))) fun n =>
      rep (P := OWA) (f := fun z => .node z (j.lift 0 3)) (g := fun z => woodS z y) h
        (fun d => ih d) (2^n) a
  | @move q j _ m _ ih =>
    intro p v a; refine .mv (a := .unit p (.node l (j.lift 0 3))) ?_ (ih h a)
    intro k i fs gs o e; subst o
    apply Term.Move.unit; apply Term.Move.node
    have w := replayMove m (extra k i p fs gs)
    change Term.Move (extra k i p fs gs) none (L fs.length gs.length (q.lift 0 3))
      (L fs.length gs.length (j.lift 0 3))
    simpa only [L_shift_plain3,extra_len] using w
  | lim m _ ih =>
    intro p v a; rw [woodS]; exact .lim (.unit (.node (replayLim m 3))) fun n => ih n h a

theorem OBA.node {b c q y} (h : OBA b c) (p : Presents q y) :
    OBA (.node b (q.lift 0 3)) (barkS c y) := by
  induction p generalizing b c with
  | nil =>
    intro l u d p v a; rw [barkS]; exact .lim (.unit (.markLeaf l b)) fun n =>
      rep (P := OWA) (f := fun z => .mark z b) (g := c) d (fun r => h r) (2^n) a
  | @leaf j y _ ih =>
    intro l u d p v a; rw [barkS]; exact .lim (.unit (.mark (.nodeLeaf b (j.lift 0 3)))) fun n =>
      rep (P := OBA) (f := fun z => .node z (j.lift 0 3)) (g := fun z => barkS z y) h
        (fun r => ih r) (2^n) d a
  | @move q j _ m _ ih =>
    intro l u d p v a; refine .mv (a := .unit p (.mark l (.node b (j.lift 0 3)))) ?_ (ih h d a)
    intro k i fs gs o e; subst o
    apply Term.Move.unit; apply Term.Move.mark; apply Term.Move.node
    have w := replayMove m (extra k i p fs gs)
    change Term.Move (extra k i p fs gs) none (L fs.length gs.length (q.lift 0 3))
      (L fs.length gs.length (j.lift 0 3))
    simpa only [L_shift_plain3,extra_len] using w
  | lim m _ ih =>
    intro l u d p v a; rw [barkS]; exact .lim (.unit (.mark (.node (replayLim m 3)))) fun n => ih n h d a

#print axioms OWA.node
#print axioms OBA.node
end LogicUnity.CrossRepo.DotConeOpenOwner
