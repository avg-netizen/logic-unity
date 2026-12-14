import LogicUnity.CrossRepo.ForeignItemsSyntax
import LogicUnity.CrossRepo.ForeignItemValue

namespace LogicUnity.CrossRepo.ForeignItems
open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators

open LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA3.Term (hier_approaches)

namespace Term

noncomputable def eval : Term z → Data
  | .nil => ⟨0,action 0,Delta⟩
  | .node i k => ⟨i.eval.val + ω^k.eval.val, Hier i.eval.op (ω^k.eval.val),i.eval.stem⟩
  | .unit i l => ⟨l.eval.op i.eval.val,i.eval.op,i.eval.stem⟩
  | .mark l b => ⟨0,b.eval.act l.eval.op,Delta⟩
  | .copy b => ⟨0,action 0,fun g s => it b.eval.stem (ω^(b.eval.val+ω^s)) g s⟩
  | .omega => ⟨smallVeblenOrdinal,action 0,Delta⟩

@[simp] theorem ofOld_eval (t : LogicUnity.Lanes.AstraA3.Term z) :
    (ofOld t).eval = t.eval := by
  induction t <;> simp_all only [ofOld,eval,LogicUnity.Lanes.AstraA3.Term.eval]

theorem ofOld_approx_val (d : ℕ) :
    (ofOld (.unit .nil (.mark .nil (LogicUnity.Lanes.AstraA3.bare d)))).eval.val =
      B d (action 0) 0 := by
  rw [ofOld_eval]
  change (LogicUnity.Lanes.AstraA3.bare d).eval.act (action 0) 0 = _
  rw [LogicUnity.Lanes.AstraA3.bare_act]

theorem expansive (t : Term z) : Exp t.eval.op ∧ Raises t.eval.stem := by
  induction t with
  | nil | omega => exact ⟨(calibrates 0).expansive,raises_B 0⟩
  | node i k hi hk => exact ⟨lt_Hier hi.1 _,hi.2⟩
  | unit i l hi hl => exact hi
  | mark l b hl hb => exact ⟨it_exp hb.2 hl.1 _,raises_B 0⟩
  | copy b hb =>
    refine ⟨(calibrates 0).expansive,fun g hg s => ?_⟩
    have h := it_strict hb.2 hg s (opow_pos (b.eval.val+ω^s) omega0_pos)
    simpa only [eval,iter_zero] using h

theorem nil_action (g : Op) : (nil : Body).eval.act g = Delta g := by
  change it Delta (ω^(0 : O)) g = _
  rw [opow_zero,iter_one]

theorem copy_action (b : Body) (g : Op) (s : O) :
    (copy b).eval.act g s = it b.eval.stem (ω^(b.eval.val+ω^s)) g s := by
  change it _ (ω^(0 : O)) g s = _
  rw [opow_zero,iter_one]
  rfl

abbrev Plain := LogicUnity.Lanes.AstraA3.Term.Plain

theorem plain_under (z : Zone) : Plain z.under := LogicUnity.Lanes.AstraA3.Term.plain_under z

/-- A transient move in a forest or body preserves what its enclosing unit reads
at the actual captured owner. -/
def Agree (s : Items) (t u : Term z) : Prop :=
  (Plain z → t.eval.val = u.eval.val) ∧
  (z = .forest → t.eval.op s.eval.val = u.eval.op s.eval.val) ∧
  (z = .body → ∀ g, t.eval.act g s.eval.val = u.eval.act g s.eval.val)

theorem Move.agree {s : Items} {t u : Term z} (h : Move s t u) : Agree s t u := by
  induction h with
  | @node s z i k k' h ih =>
    have e := ih.1 (plain_under _)
    exact ⟨fun _ => by simp only [eval,e],fun _ => by simp only [eval,e],
      fun _ g => by simp only [Data.act,eval,e]⟩
  | unit h ih => exact ⟨fun _ => ih.2.1 rfl,by simp,by simp⟩
  | mark h ih => exact ⟨fun _ => rfl,fun _ => ih.2.2 rfl _,by simp⟩
  | unit0 => exact ⟨fun _ => rfl,by simp,by simp⟩
  | mark0 =>
    refine ⟨fun h => (h.1 rfl).elim,fun _ => ?_,by simp⟩
    change (nil : Body).eval.act _ _ = _; rw [nil_action]; rfl
  | copy =>
    exact ⟨fun h => (h.2 rfl).elim,by simp,fun _ _ => copy_action ..⟩

theorem rep_node_val (i : Term z) (k : Term z.under) (n : ℕ) :
    (rep (fun j => node j k) n i).eval.val = i.eval.val + ω^k.eval.val*n := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ]; simp only [eval,ih,Nat.cast_succ,mul_add_one,add_assoc]

theorem rep_node_stem (i : Term z) (k : Term z.under) (n : ℕ) :
    (rep (fun j => node j k) n i).eval.stem = i.eval.stem := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ]; exact ih

theorem rep_node_op (i : Term z) (k : Term z.under) (n : ℕ) :
    (rep (fun j => node j k) n i).eval.op = Hier i.eval.op (ω^k.eval.val*n) := by
  induction n with
  | zero => simp [rep_zero,Hier_zero]
  | succ n ih =>
    rw [rep_succ]; simp only [eval,ih,Nat.cast_succ,mul_add_one]
    exact funext (fun _ => Hier_add i.expansive.1 ..)

theorem rep_unit_val (i : Items) (l : Forest) (n : ℕ) :
    (rep (fun j => unit j l) n i).eval.val = l.eval.op^[n] i.eval.val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ,Function.iterate_succ_apply']; exact congrArg l.eval.op ih

theorem rep_mark_op (l : Forest) (b : Body) (n : ℕ) :
    (rep (fun j => mark j b) n l).eval.op = it b.eval.stem (ω^b.eval.val*n) l.eval.op := by
  induction n with
  | zero => simp [rep_zero,iter_zero]
  | succ n ih =>
    rw [rep_succ]; simp only [eval,Data.act,ih,Nat.cast_succ,mul_add_one]
    exact iter_add b.expansive.2 l.expansive.1 ..

theorem node_leaf_val (k : Term z) : (node k .nil).eval.val = k.eval.val+1 := by simp [eval]

/-- For a limit of marker bodies, the earlier transformer remains fixed and the
ordinal of its trailing ordinary children varies continuously. -/
def Converges (t : Term z) (f : ℕ → Term z) : Prop :=
  (Plain z → Approaches (fun m => (f m).eval.val) t.eval.val) ∧
  (z = .forest → ∀ s, Approaches (fun m => (f m).eval.op s) (t.eval.op s)) ∧
  (z = .body → (∀ m, (f m).eval.stem = t.eval.stem) ∧
    Approaches (fun m => (f m).eval.val) t.eval.val)

theorem Lim.converges {t : Term z} {f : ℕ → Term z} (h : Lim t f) : Converges t f := by
  induction h with
  | @node z i k f h ih =>
    have pow := (ih.1 (plain_under z)).map (isNormal_opow one_lt_omega0)
    have add := pow.map (isNormal_add_right i.eval.val)
    exact ⟨fun _ => add,fun _ s => hier_approaches i.expansive.1 pow s,fun _ => ⟨fun _ => rfl,add⟩⟩
  | unit h ih => exact ⟨fun _ => ih.2.1 rfl _,by simp,by simp⟩
  | @mark l b f h ih =>
    refine ⟨fun hz => (hz.1 rfl).elim,fun _ s => ?_,by simp⟩
    obtain ⟨st,conv⟩ := ih.2.2 rfl
    change Approaches (fun m => it (f m).eval.stem (ω^(f m).eval.val) _ s) _
    simp only [st]
    exact (conv.map (isNormal_opow one_lt_omega0)).map (iter_normal b.expansive.2 l.expansive.1 s)
  | @nodeLeaf z i k =>
    have numeric : Approaches (fun m => (rep (fun j => Term.node j k) (2^m) i).eval.val)
        (Term.node i (Term.node k .nil)).eval.val := by
      simp only [rep_node_val]; change Approaches _ (i.eval.val+ω^(Term.node k .nil).eval.val)
      rw [node_leaf_val]; exact rep_approaches ..
    refine ⟨fun _ => numeric,fun _ s => ?_,fun _ => ⟨fun _ => rep_node_stem ..,numeric⟩⟩
    change Approaches (fun m => (rep _ _ _).eval.op s) (Hier _ (ω^(Term.node k .nil).eval.val) s)
    simp only [rep_node_op,node_leaf_val]
    exact hier_approaches i.expansive.1 (power_approaches _) s
  | unitLeaf i l =>
    refine ⟨fun _ => ?_,by simp,by simp⟩
    change Approaches (fun m => (rep _ _ _).eval.val) (Hier l.eval.op (ω^(0 : O)) i.eval.val)
    simp only [rep_unit_val,opow_zero,Hier_one]
    exact ⟨fun m => (iter_facts l.expansive.1 _).1 _,(iter_facts l.expansive.1 _).2⟩
  | markLeaf l b =>
    refine ⟨fun hz => (hz.1 rfl).elim,fun _ s => ?_,by simp⟩
    change Approaches (fun m => (rep _ _ _).eval.op s)
      (it b.eval.stem (ω^(Term.node b .nil).eval.val) l.eval.op s)
    simp only [rep_mark_op,node_leaf_val]
    exact (power_approaches _).map (iter_normal b.expansive.2 l.expansive.1 s)
  | omega =>
    refine ⟨fun _ => ?_,by simp,by simp⟩
    simp only [ofOld_approx_val,eval]
    exact LogicUnity.CrossRepo.ForeignItemValue.atom_approaches

end Term
end LogicUnity.CrossRepo.ForeignItems

#print axioms LogicUnity.CrossRepo.ForeignItems.Term.Move.agree
#print axioms LogicUnity.CrossRepo.ForeignItems.Term.Lim.converges

