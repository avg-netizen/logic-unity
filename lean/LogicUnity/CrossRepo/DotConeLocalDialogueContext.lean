
import LogicUnity.CrossRepo.DotConeDialogueDirect

/-! Two independent named owners: the exterior ordinary frame 0 asks
for S, the active copy's local frame 1 already carries a D dialogue.
Neither owner is replaced by its height. -/
namespace LogicUnity.CrossRepo.DotConeLocalDialogue

open LogicUnity.Lanes.AstraA3 (Zone)
open DotConeForest (Term Items Forest Body Cap)
open DotConeDialogue (Presents)
open DotConeDialogueDirect (frame Thick FreeThick)
open O10Gain2 (S D dy rep hang request send)
open DotConeDialogueReplay (replayMove replayLim)

def L (m n : ℕ) (t : Term z) : Term z := (t.lift 2 n).lift 1 m
def ext (k i : Items) (fs gs : List Cap) : List Cap :=
    frame i ++ fs ++ [⟨some 0,k.lift 1 fs.length⟩] ++ gs

abbrev OwnForm := ℕ → ℕ → DotConeForest.Form → Prop
abbrev Free : OwnForm := fun _ _ _ => True
abbrev External : OwnForm := fun _ _ o => o=some 0
abbrev Local : OwnForm := fun m _ o => o=some (m+1)

def Shift (k : Items) (W : OwnForm) (j : Items) (f : Items → Items) :=
  ∀ i fs gs o, W fs.length gs.length o →
    Term.Move (ext k i fs gs) o (L fs.length gs.length j) (L fs.length gs.length (f i))

inductive Value (k : Items) (W : OwnForm) : Items → D → Prop
  | nil : Value k W .nil .z
  | leaf {j y} : Value k W j y → Value k W (.node j .nil) (.s y)
  | lim {j f} {v : ℕ → D} : Term.Lim j f → (∀ n, Value k W (f n) (v n)) → Value k W j (.lim v)
  | ask {j f a} : Shift k W j a → (∀ {i x}, Presents i x → Value k W (a i) (f x)) → Value k W j (.ask f)
  | mv {j a v} : Shift k W j (fun _ => a) → Value k W a v → Value k W j v

theorem Value.restrict {k W V j y} (h : Value k W j y) (sub : ∀ m n o, V m n o → W m n o) :
    Value k V j y := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim m _ ih => exact .lim m ih
  | mv m _ ih => exact .mv (fun i fs gs o h => m i fs gs o (sub _ _ _ h)) ih
  | ask m _ ih => exact .ask (fun i fs gs o h => m i fs gs o (sub _ _ _ h)) ih

@[simp] theorem L_zero (t : Term z) : L 0 0 t=t := by simp [L]
@[simp] theorem L_length (k i : Items) (fs gs : List Cap) :
  (ext k i fs gs).length=2+fs.length+gs.length := by simp [ext,frame]; omega

theorem L_shift_old (t : Term z) (m n : ℕ) :
    L m n (t.lift 1 1) = t.lift 1 (m+1+n) := by
  induction t with
  | req c l r hl hr =>
    simp only [L,Term.lift] at hl hr ⊢
    congr 1
    · split_ifs <;> omega
  | _ => simp_all [L,Term.lift]

theorem L_shift_plain (t : Term z) (m n : ℕ) :
    L m n (t.lift 0 2) = t.lift 0 (2+m+n) := by
  induction t with
  | req c l r hl hr =>
    simp only [L,Term.lift,Nat.not_lt_zero,if_false] at hl hr ⊢
    congr 1
    · split_ifs <;> omega
  | _ => simp_all [L,Term.lift]

private theorem repLift {z : Zone} (a n : ℕ) (f g : Term z → Term z)
    (h : ∀ i, (f i).lift a n = g (i.lift a n)) (m : ℕ) (t : Term z) :
    (Term.rep f m t).lift a n = Term.rep g m (t.lift a n) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Term.rep_succ,h,ih,Term.rep_succ]

theorem liftLim {z : Zone} {t : Term z} {f} (h : Term.Lim t f) (a n : ℕ) :
    Term.Lim (t.lift a n) (fun j => (f j).lift a n) := by
  induction h with
  | node _ ih => exact .node ih
  | req _ ih => exact .req ih
  | unit _ ih => exact .unit ih
  | mark _ ih => exact .mark ih
  | deep _ ih => exact .deep ih
  | nodeLeaf i k =>
    simp only [repLift a n (fun j => .node j k) (fun j => .node j (k.lift a n)) (fun _ => rfl)]
    exact .nodeLeaf ..
  | reqLeaf c i k =>
    simp only [repLift a n (fun j => .req c j k) (fun j => .req (if c < a then c else c+n) j (k.lift a n)) (fun _ => rfl) _ i]
    exact .reqLeaf ..
  | unitLeaf i k =>
    simp only [repLift a n (fun j => .unit j k) (fun j => .unit j (k.lift a n)) (fun _ => rfl)]
    exact .unitLeaf ..
  | markLeaf i k =>
    simp only [repLift a n (fun j => .mark j k) (fun j => .mark j (k.lift a n)) (fun _ => rfl)]
    exact .markLeaf ..
  | copyLeaf i k =>
    simp only [repLift a n (fun j => .copy j k) (fun j => .copy j (k.lift a n)) (fun _ => rfl)]
    exact .copyLeaf ..

private theorem shifted_ext_move {k j a : Items}
    (h : DotConeDialogueDirect.Shift j (fun _ => a)) :
    Shift k External (j.lift 1 1) (fun _ => a.lift 1 1) := by
  intro i fs gs o ext0
  subst o
  let cuts := fs ++ [⟨some 0,k.lift 1 fs.length⟩] ++ gs
  have m := h i cuts
  have e : cuts.length=fs.length+1+gs.length := by simp [cuts]; omega
  rw [e] at m
  simpa only [L_shift_old,ext,cuts,List.append_assoc] using m

theorem old_into {k j y} (h : Thick j y) : Value k External (j.lift 1 1) y := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | lim m _ ih => exact .lim (liftLim m 1 1) ih
  | mv m _ ih => exact .mv (shifted_ext_move m) ih
  | @ask j f a m _ ih =>
    refine .ask (a := fun i => (a i).lift 1 1) ?_ ih
    intro i fs gs o e
    subst o
    let cuts := fs ++ [⟨some 0,k.lift 1 fs.length⟩] ++ gs
    have h := m i cuts
    rw [show cuts.length=fs.length+1+gs.length by simp [cuts]; omega] at h
    simpa only [L_shift_old,ext,cuts,List.append_assoc] using h

theorem L_lim {t : Term z} {f} (h : Term.Lim t f) (m n : ℕ) :
    Term.Lim (L m n t) (fun j => L m n (f j)) := liftLim (liftLim h 2 n) 1 m

#print axioms Value.restrict
#print axioms L_shift_old
#print axioms old_into
end LogicUnity.CrossRepo.DotConeLocalDialogue
