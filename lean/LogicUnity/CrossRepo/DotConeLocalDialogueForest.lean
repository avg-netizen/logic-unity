
import LogicUnity.CrossRepo.DotConeLocalDialogueRequest

namespace LogicUnity.CrossRepo.DotConeLocalDialogue
open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueDirect (frame Thick)
open O10Gain2 (S D dy rep)
open O15Gain2 (U C wood bark query queryB)
open DotConeDialogueReplay (replayMove replayLim)

def WA (k : Items) (l : Forest) (u : U) :=
  ∀ {p d}, Value k Local p d → Value k Local (.unit p l) (u d)
def BA (k : Items) (b : Body) (c : C) :=
  ∀ {l u}, WA k l u → WA k (.mark l b) (c u)

abbrev frame2 (fs gs : List Cap) (p : Items) : Cap :=
  ⟨some (fs.length+1), L fs.length gs.length p⟩
abbrev extra (k i p : Items) (fs gs : List Cap) : List Cap :=
  ext k i fs gs ++ [frame2 fs gs p]

theorem L_shift_plain3 (t : Term z) (m n : ℕ) :
    L m n (t.lift 0 3) = t.lift 0 (3+m+n) := by
  induction t with
  | req c l r hl hr =>
    simp only [L,Term.lift,Nat.not_lt_zero,if_false] at hl hr ⊢
    congr 1
    · split_ifs <;> omega
  | _ => simp_all [L,Term.lift]

theorem L_shift_new (t : Term z) (m n : ℕ) :
    L m n (t.lift 2 1) = L m (n+1) t := by
  unfold L
  congr 1
  induction t with
  | req c l r hl hr => simp only [Term.lift,hl,hr]; congr 1; split_ifs <;> omega
  | _ => simp_all [Term.lift]

theorem L_old_double (t : Term z) : (t.lift 1 1).lift 2 1=t.lift 1 2 := by
  induction t with
  | req c l r hl hr => simp only [Term.lift,hl,hr]; congr 1; split_ifs <;> omega
  | _ => simp_all [Term.lift]

theorem lift_extra {k j f} {W : OwnForm} (m : Shift k W j f)
    (i p : Items) (fs gs : List Cap) (o) (hw : W fs.length (gs.length+1) o) :
    Term.Move (extra k i p fs gs) o (L fs.length gs.length (j.lift 2 1))
      (L fs.length gs.length ((f i).lift 2 1)) := by
  have e := m i fs (gs++[frame2 fs gs p]) o (by simpa using hw)
  rw [L_shift_new,L_shift_new]
  rw [show ext k i fs (gs++[frame2 fs gs p])=extra k i p fs gs by
    unfold extra ext; simp only [List.append_assoc]] at e
  simpa only [List.length_append,List.length_singleton] using e

private theorem req0_L {z : Zone} (p : Term z) (q : Items) (m n : ℕ) :
  L m n (.req 0 p q)=.req 0 (L m n p) (L m n q) := rfl
private theorem req1_L {z : Zone} (p : Term z) (q : Items) (m n : ℕ) :
  L m n (.req 1 p q)=.req (m+1) (L m n p) (L m n q) := by simp [L,Term.lift,Nat.add_comm]

private theorem extra_len (k i p : Items) (fs gs : List Cap) :
    (extra k i p fs gs).length=3+fs.length+gs.length := by simp; omega

private theorem shift_cap {z : Zone} (k : Term z) (m n : ℕ) :
    (k.lift 1 m).lift (m+1) (2+n) = L m n (k.lift 1 2) := by
  rw [←L_old_double,L_shift_new,L_shift_old]
  induction k with
  | req c l r hl hr => simp only [Term.lift,hl,hr]; congr 1; split_ifs <;> omega
  | _ => simp_all [Term.lift]

theorem material0 {k} {z : Zone}
    (l : Term z) (i p : Items) (fs gs : List Cap) (o) :
    Term.Move (extra k i p fs gs) o (L fs.length gs.length (.req 0 l .nil))
      (DotConeForest.Term.X none (L fs.length gs.length l) (i.lift 0 (3+fs.length+gs.length))) := by
  have ix : 0<(extra k i p fs gs).length := by rw [extra_len];omega
  have e := Term.Move.reqLeaf (fs:=extra k i p fs gs) (own:=o) (c:=0)
    (i := L fs.length gs.length l) ix
  have key : (extra k i p fs gs)[0]'ix = (⟨none,i⟩ : Cap) := by simp [ext,frame]
  rw [key,extra_len,Nat.sub_zero] at e
  rw [req0_L]
  exact e

theorem material1 {k} {z : Zone}
    (l : Term z) (i p : Items) (fs gs : List Cap) (o) :
    Term.Move (extra k i p fs gs) o (L fs.length gs.length (.req 1 l .nil))
      (L fs.length gs.length (.req 0 l (k.lift 1 2))) := by
  have ix : fs.length+1<(extra k i p fs gs).length := by rw [extra_len];omega
  have e := Term.Move.reqLeaf (fs:=extra k i p fs gs) (own:=o) (c:=fs.length+1)
    (i := L fs.length gs.length l) ix
  have key : (extra k i p fs gs)[fs.length+1]'ix = (⟨some 0,k.lift 1 fs.length⟩ : Cap) := by
    rw [List.getElem_append_left (by rw [L_length];omega)]
    exact local_entry ..
  rw [key,extra_len,show 3+fs.length+gs.length-(fs.length+1)=2+gs.length by omega] at e
  rw [req1_L,req0_L]
  simpa only [Term.X,shift_cap,show L fs.length gs.length (.nil : Items)=.nil by rfl] using e

theorem WA.node {k l u q y} (h : WA k l u) (p : Presents q y) :
    WA k (.node l (q.lift 0 3)) (wood u y) := by
  induction p generalizing l u with
  | nil => intro j v a; rw [wood]; exact .lim (.unitLeaf j l) fun n => rep a (fun d => h d) _
  | @leaf j y _ ih =>
    intro p v a; rw [wood]; exact .lim (.unit (.nodeLeaf l (j.lift 0 3))) fun n =>
      rep (P := WA k) (f := fun z => .node z (j.lift 0 3)) (g := fun z => wood z y) h
        (fun d => ih d) (2^n) a
  | @move q j _ m _ ih =>
    intro p v a; refine .mv (a := .unit p (.node l (j.lift 0 3))) ?_ (ih h a)
    intro i fs gs o e; subst o
    apply Term.Move.unit; apply Term.Move.node
    have w := replayMove m (extra k i p fs gs)
    change Term.Move (extra k i p fs gs) none (L fs.length gs.length (q.lift 0 3))
      (L fs.length gs.length (j.lift 0 3))
    simpa only [L_shift_plain3,extra_len] using w
  | lim m _ ih =>
    intro p v a; rw [wood]; exact .lim (.unit (.node (replayLim m 3))) fun n => ih n h a

theorem BA.node {k b c q y} (h : BA k b c) (p : Presents q y) :
    BA k (.node b (q.lift 0 3)) (bark c y) := by
  induction p generalizing b c with
  | nil =>
    intro l u d p v a; rw [bark]; exact .lim (.unit (.markLeaf l b)) fun n =>
      rep (P := WA k) (f := fun z => .mark z b) (g := c) d (fun r => h r) (2^n) a
  | @leaf j y _ ih =>
    intro l u d p v a; rw [bark]; exact .lim (.unit (.mark (.nodeLeaf b (j.lift 0 3)))) fun n =>
      rep (P := BA k) (f := fun z => .node z (j.lift 0 3)) (g := fun z => bark z y) h
        (fun r => ih r) (2^n) d a
  | @move q j _ m _ ih =>
    intro l u d p v a; refine .mv (a := .unit p (.mark l (.node b (j.lift 0 3)))) ?_ (ih h d a)
    intro i fs gs o e; subst o
    apply Term.Move.unit; apply Term.Move.mark; apply Term.Move.node
    have w := replayMove m (extra k i p fs gs)
    change Term.Move (extra k i p fs gs) none (L fs.length gs.length (q.lift 0 3))
      (L fs.length gs.length (j.lift 0 3))
    simpa only [L_shift_plain3,extra_len] using w
  | lim m _ ih =>
    intro l u d p v a; rw [bark]; exact .lim (.unit (.mark (.node (replayLim m 3)))) fun n => ih n h d a

#print axioms L_shift_new
#print axioms WA.node
#print axioms BA.node
end LogicUnity.CrossRepo.DotConeLocalDialogue

