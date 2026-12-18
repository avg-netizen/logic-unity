
import LogicUnity.CrossRepo.DotConeLocalDialogueContext

namespace LogicUnity.CrossRepo.DotConeLocalDialogue

open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueDirect (frame Thick FreeThick)
open O10Gain2 (S D dy rep hang request send)
open DotConeDialogueReplay (replayMove replayLim)

private theorem req0_L (p q : Items) (m n : ℕ) : L m n (.req 0 p q)=.req 0 (L m n p) (L m n q) := rfl
private theorem req1_L (p q : Items) (m n : ℕ) : L m n (.req 1 p q)=.req (m+1) (L m n p) (L m n q) := by
  simp [L,Term.lift,Nat.add_comm]

theorem Value.node {k W p d q y} (h : Value k W p d) (u : Presents q y) :
    Value k W (.node p (q.lift 0 2)) (hang d y) := by
  induction u generalizing p d with
  | nil => rw [hang]; exact .leaf h
  | @leaf j y _ ih =>
    rw [hang]
    exact .lim (.nodeLeaf p (j.lift 0 2)) fun n => rep h (fun r => ih r) _
  | @move i j _ m _ ih =>
    refine .mv (a := .node p (j.lift 0 2)) ?_ (ih h)
    intro a fs gs o _
    apply Term.Move.node
    have v := replayMove m (ext k a fs gs)
    change Term.Move (ext k a fs gs) none (L fs.length gs.length (i.lift 0 2))
      (L fs.length gs.length (j.lift 0 2))
    simpa only [L_shift_plain,L_length] using v
  | lim m _ ih =>
    rw [hang]
    exact .lim (.node (replayLim m 2)) fun n => ih n h

theorem Value.reqExt {k W p d q y} (h : Value k W p d) (u : Value k External q y) :
    Value k W (.req 0 p q) (request d y) := by
  induction u generalizing p d with
  | nil =>
    rw [request]
    refine .ask (a := fun i => .node p (i.lift 0 2)) ?_ (fun v => h.node v)
    intro i fs gs own _
    have h0 : 0<(ext k i fs gs).length := by simp
    have key : (ext k i fs gs)[0]'h0 = (⟨none,i⟩ : Cap) := by
      simp [ext,frame]
    have e := Term.Move.reqLeaf (fs:=ext k i fs gs) (own:=own) (c:=0)
      (i := L fs.length gs.length p) h0
    rw [key,L_length,Nat.sub_zero] at e
    rw [req0_L]
    change Term.Move (ext k i fs gs) own (.req 0 (L fs.length gs.length p) .nil)
      (.node (L fs.length gs.length p) (L fs.length gs.length (i.lift 0 2)))
    rw [L_shift_plain]
    exact e
  | @leaf j y _ ih =>
    rw [request]
    exact .lim (.reqLeaf 0 p j) fun n => rep h (fun v => ih v) _
  | lim e _ ih => rw [request]; exact .lim (.req e) fun n => ih n h
  | @mv j j' y m _ ih =>
    refine .mv (a := .req 0 p j') ?_ (ih h)
    intro i fs gs o _
    rw [req0_L,req0_L]
    exact .req (m i fs gs (some 0) rfl)
  | @ask j f a m _ ih =>
    rw [request]
    refine .ask (a := fun i => .req 0 p (a i)) ?_ (fun v => ih v h)
    intro i fs gs o _
    rw [req0_L,req0_L]
    exact .req (m i fs gs (some 0) rfl)

/-- The local request's terminal case resolves a known D payload,
where the exterior request asks for a new first-class S. -/
def requestLocal (v d : D) : D → D
  | .z => request d v
  | .s y => .lim (dy (fun a => requestLocal v a y) d)
  | .lim f => .lim fun n => requestLocal v d (f n)
  | .ask f => .ask fun s => requestLocal v d (f s)
termination_by structural y => y

theorem local_entry (k i : Items) (fs gs : List Cap) :
    (ext k i fs gs)[fs.length+1]'(by simp [L_length];omega) = ⟨some 0,k.lift 1 fs.length⟩ := by
  unfold ext
  rw [List.getElem_append_left (by simp [frame]),List.getElem_append_right (by simp [frame])]
  simp [frame,Nat.add_comm]

theorem advance_lift {z : Zone} (x : Term z) (m n : ℕ) :
    (x.lift 1 m).lift (m+1) (n+1) = x.lift 1 (m+1+n) := by
  induction x with
  | req c j t hj ht => simp only [Term.lift,hj,ht]; congr 1; split_ifs <;> omega
  | _ => simp_all [Term.lift]

theorem Value.reqLocal {k W p d q y v} (K : Thick k v)
    (h : Value k W p d) (u : Value k Local q y) :
    Value k W (.req 1 p q) (requestLocal v d y) := by
  induction u generalizing p d with
  | nil =>
    rw [requestLocal]
    refine .mv (a := .req 0 p (k.lift 1 1)) ?_ (h.reqExt (old_into K))
    intro i fs gs o _
    have ix : fs.length+1<(ext k i fs gs).length := by rw [L_length];omega
    have m := Term.Move.reqLeaf (fs:=ext k i fs gs) (own:=o) (c:=fs.length+1)
      (i := L fs.length gs.length p) ix
    rw [local_entry,L_length,show 2+fs.length+gs.length-(fs.length+1)=gs.length+1 by omega] at m
    rw [req1_L,req0_L,L_shift_old]
    simpa only [Term.X,advance_lift,L,Term.lift] using m
  | @leaf j y _ ih =>
    rw [requestLocal]
    exact .lim (.reqLeaf 1 p j) fun n => rep h (fun w => ih w) _
  | lim l _ ih => rw [requestLocal]; exact .lim (.req l) fun n => ih n h
  | @mv j j' y m _ ih =>
    refine .mv (a := .req 1 p j') ?_ (ih h)
    intro i fs gs o _
    rw [req1_L,req1_L]
    exact .req (m i fs gs (some (fs.length+1)) rfl)
  | @ask j f a m _ ih =>
    rw [requestLocal]
    refine .ask (a := fun i => .req 1 p (a i)) ?_ (fun v => ih v h)
    intro i fs gs o _
    rw [req1_L,req1_L]
    exact .req (m i fs gs (some (fs.length+1)) rfl)

#print axioms Value.reqExt
#print axioms Value.reqLocal
end LogicUnity.CrossRepo.DotConeLocalDialogue

