import LogicUnity.CrossRepo.DotConeOpenOwnerValue

namespace LogicUnity.CrossRepo.DotConeOpenOwner
open DotConeForest (Term Items Cap)
open DotConeDialogueDirect (Thick frame)
open DotConeLocalDialogue (ScopedControl embedD L ext Free External Local L_shift_old
  L_shift_plain L_length local_entry advance_lift)
open O10Gain2 (S D dy rep)

def request0 (d : ScopedControl) : ScopedControl → ScopedControl
  | .z => .askS (hangS d)
  | .s t => .lim (dy (fun a => request0 a t) d)
  | .lim f => .lim fun n => request0 d (f n)
  | .askS f => .askS fun x => request0 d (f x)
  | .askOwner r f => .askOwner r fun v => request0 d (f v)
termination_by structural t => t

def request1 (d : ScopedControl) : ScopedControl → ScopedControl
  | .z => .askOwner 0 fun v => request0 d (embedD v)
  | .s t => .lim (dy (fun a => request1 a t) d)
  | .lim f => .lim fun n => request1 d (f n)
  | .askS f => .askS fun x => request1 d (f x)
  | .askOwner r f => .askOwner r fun v => request1 d (f v)
termination_by structural t => t

theorem req0_L (p q : Items) (m n : ℕ) :
    L m n (.req 0 p q)=.req 0 (L m n p) (L m n q) := rfl

theorem req1_L (p q : Items) (m n : ℕ) :
    L m n (.req 1 p q)=.req (m+1) (L m n p) (L m n q) := by
  simp [L, Term.lift, Nat.add_comm]

theorem OpenValue.req0 {W p d q t} (h : OpenValue W p d) (u : OpenValue External q t) :
    OpenValue W (.req 0 p q) (request0 d t) := by
  induction u generalizing p d with
  | nil =>
    rw [request0]
    refine .ask (a := fun i => .node p (i.lift 0 2)) ?_ (fun v => h.node v)
    intro k i fs gs own _
    have h0 : 0<(ext k i fs gs).length := by simp
    have key : (ext k i fs gs)[0]'h0 = (⟨none,i⟩ : Cap) := by simp [ext,frame]
    have e := Term.Move.reqLeaf (fs:=ext k i fs gs) (own:=own) (c:=0)
      (i := L fs.length gs.length p) h0
    rw [key,L_length,Nat.sub_zero] at e
    rw [req0_L]
    change Term.Move (ext k i fs gs) own (.req 0 (L fs.length gs.length p) .nil)
      (.node (L fs.length gs.length p) (L fs.length gs.length (i.lift 0 2)))
    rw [L_shift_plain]
    exact e
  | @leaf j y _ ih =>
    rw [request0]
    exact .lim (.reqLeaf 0 p j) fun n => rep h (fun v => ih v) _
  | lim e _ ih => rw [request0]; exact .lim (.req e) fun n => ih n h
  | @mv j j' y m _ ih =>
    refine .mv (a:=.req 0 p j') ?_ (ih h)
    intro k i fs gs o _
    rw [req0_L,req0_L]
    exact .req (m k i fs gs (some 0) rfl)
  | @ask j f a m _ ih =>
    rw [request0]
    refine .ask (a:=fun i => .req 0 p (f i)) ?_ (fun v => ih v h)
    intro k i fs gs o _
    rw [req0_L,req0_L]
    exact .req (m k i fs gs (some 0) rfl)
  | @owner j a f m _ ih =>
    rw [request0]
    refine .owner (a:=fun k => .req 0 p (a k)) ?_ (fun v => ih v h)
    intro k i fs gs o _
    rw [req0_L,req0_L]
    exact .req (m k i fs gs (some 0) rfl)

theorem OpenValue.req1 {W p d q t} (h : OpenValue W p d) (u : OpenValue Local q t) :
    OpenValue W (.req 1 p q) (request1 d t) := by
  induction u generalizing p d with
  | nil =>
    rw [request1]
    refine .owner (a:=fun k => .req 0 p (k.lift 1 1)) ?_ (fun v => h.req0 (fromThick v))
    intro k i fs gs o _
    have ix : fs.length+1<(ext k i fs gs).length := by rw [L_length];omega
    have m := Term.Move.reqLeaf (fs:=ext k i fs gs) (own:=o) (c:=fs.length+1)
      (i := L fs.length gs.length p) ix
    rw [local_entry,L_length,show 2+fs.length+gs.length-(fs.length+1)=gs.length+1 by omega] at m
    rw [req1_L,req0_L,L_shift_old]
    simpa only [Term.X,advance_lift,L,Term.lift] using m
  | @leaf j y _ ih =>
    rw [request1]
    exact .lim (.reqLeaf 1 p j) fun n => rep h (fun w => ih w) _
  | lim l _ ih => rw [request1]; exact .lim (.req l) fun n => ih n h
  | @mv j j' y m _ ih =>
    refine .mv (a:=.req 1 p j') ?_ (ih h)
    intro k i fs gs o _
    rw [req1_L,req1_L]
    exact .req (m k i fs gs (some (fs.length+1)) rfl)
  | @ask j a f m _ ih =>
    rw [request1]
    refine .ask (a:=fun i => .req 1 p (a i)) ?_ (fun v => ih v h)
    intro k i fs gs o _
    rw [req1_L,req1_L]
    exact .req (m k i fs gs (some (fs.length+1)) rfl)
  | @owner j a f m _ ih =>
    rw [request1]
    refine .owner (a:=fun k => .req 1 p (a k)) ?_ (fun v => ih v h)
    intro k i fs gs o _
    rw [req1_L,req1_L]
    exact .req (m k i fs gs (some (fs.length+1)) rfl)

#print axioms OpenValue.req0
#print axioms OpenValue.req1
end LogicUnity.CrossRepo.DotConeOpenOwner
