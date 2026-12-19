import LogicUnity.CrossRepo.RealizeClosedShifts

/-!
# Laver's two-operation laws on the pointwise closure

The first-column calculation and downward induction on the middle row
follow Dougherty and Jech, §3. Composition here is ordinary composition
of functions on slots. It is recovered by the same finite table formula.
-/

namespace LogicUnity.CrossRepo.RealizeClosedShifts

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppDyadicCritical AppMovingObserver
open RealizeDyadicSlots RealizeDyadicApplication AppSourceSupply AppRibbonCopy
open Filter

variable {H : Leveled} {f g h : Map}

theorem Closed.represent (cf : Closed H f) (n : ℕ) :
    evalL n (representative f n) = table f n := by
  obtain ⟨p,b⟩ := cf.table_range n
  rw [representative,shiftWord_eval,Nat.sub_add_cancel p,positiveResidue_identity p b]

theorem table_id (n : ℕ) : table id n = 2^n := by
  rw [table,id_eq,undo,column_mark,level_mark,if_pos (by rfl),
    positiveResidue_identity (Nat.two_pow_pos _) le_rfl]

theorem Closed.unit_left (cf : Closed H f) : query id f = f := by
  apply ((unit H).product cf).ext cf
  intro n
  rw [(unit H).table_product cf,table_id]
  exact (value_source _).top (cf.table_range n).1 (cf.table_range n).2

theorem Closed.unit_right (cf : Closed H f) : query f id = id := by
  apply (cf.product (unit H)).ext (unit H)
  intro n
  rw [cf.table_product (unit H),table_id]
  exact dyadic_top n _ (cf.table_range n).1 (cf.table_range n).2

private theorem undo_range (n : ℕ) (w : LTerm) :
    0 < undo (mark n w) ∧ undo (mark n w) ≤ 2^n := by
  rw [undo,column_mark,level_mark]
  have := evalL_range n w
  split <;> omega

private theorem undo_spec (n : ℕ) (w : LTerm) :
    value (2^n) (undo (mark n w)) 1 = evalL n w := by
  rw [undo,column_mark,level_mark]
  have := evalL_range n w
  split
  · rw [(value_source _).top Nat.one_pos Nat.one_le_two_pow]
    omega
  · rw [(value_source _).first (by omega) (by omega)]
    omega

private theorem table_comp_word (H : Leveled) (a b : LTerm) (n : ℕ) :
    value (2^n) (table (move H a ∘ move H b) n) 1 = evalL n (.dot a (.dot b .gen)) := by
  let N := action H a (action H b n)
  let w := LTerm.dot a (.dot b .gen)
  let t := shiftWord (undo (mark N w) - 1)
  have tval : evalL N t = undo (mark N w) := by
    obtain ⟨p,r⟩ := undo_range N w
    unfold t
    rw [shiftWord_eval,Nat.sub_add_cancel p,positiveResidue_identity p r]
  have ht : evalL N (.dot t .gen) = evalL N w := by
    change value _ (evalL N t) 1 = _
    rw [tval,undo_spec]
  have le : n ≤ N := (action_mono H b).id_le n |>.trans ((action_mono H a).id_le _)
  have e : table (move H a ∘ move H b) n = evalL n t := by
    rw [table,Function.comp_apply,move_mark,move_mark,←evalL_residue le t,tval]
  rw [e]
  exact agree_below ht n le

theorem Closed.table_comp (cf : Closed H f) (cg : Closed H g) (n : ℕ) :
    value (2^n) (table (f ∘ g) n) 1 =
      value (2^n) (table f n) (value (2^n) (table g n) 1) := by
  obtain ⟨a,ha⟩ := cf
  obtain ⟨b,hb⟩ := cg
  obtain ⟨k,e,d,w,v⟩ := ((ha.table_eq n).and ((hb.table_eq n).and
    ((ha (g (mark n .gen))).and (hb (mark n .gen))))).exists
  have u : table (f ∘ g) n = table (move H (a k) ∘ move H (b k)) n := by
    rw [table,table,Function.comp_apply,Function.comp_apply,w,v]
  rw [e,d,u,table_comp_word]
  rfl

theorem Closed.comp_at_top (cf : Closed H f) (cg : Closed H g) {n : ℕ}
    (e : table f n = 2^n) : table (f ∘ g) n = table g n := by
  rw [←(cf.comp cg).represent n,←cg.represent n]
  apply first_injective
  change value _ (evalL _ _) 1 = value _ (evalL _ _) 1
  rw [(cf.comp cg).represent,cg.represent,cf.table_comp cg,e]
  obtain ⟨p,b⟩ := cg.table_range n
  have r := value_range p b Nat.one_pos Nat.one_le_two_pow
  exact (value_source _).top r.1 r.2.1

private theorem table_comp_term (cf : Closed H f) (cg : Closed H g) (n : ℕ) (t : LTerm) :
    evalL n (.dot (representative (f ∘ g) n) t) =
    evalL n (.dot (representative f n) (.dot (representative g n) t)) := by
  induction t with
  | gen =>
    change value _ (evalL _ _) 1 = value _ (evalL _ _) (value _ (evalL _ _) 1)
    rw [(cf.comp cg).represent,cf.represent,cg.represent,cf.table_comp cg]
  | dot x y hx hy =>
    rw [dyadicLD n (representative (f ∘ g) n)]
    change value _ (evalL _ _) (evalL _ _) = value _ (evalL _ _) (evalL _ _)
    rw [hx,hy,dyadicLD n (representative g n)]
    exact (dyadicLD n (representative f n) (.dot (representative g n) x)
      (.dot (representative g n) y)).symm

theorem Closed.comp_left (cf : Closed H f) (cg : Closed H g) (ch : Closed H h) :
    query (f ∘ g) h = query f (query g h) := by
  apply ((cf.comp cg).product ch).ext (cf.product (cg.product ch))
  intro n
  rw [(cf.comp cg).table_product ch,cf.table_product (cg.product ch),cg.table_product ch]
  rw [←(cf.comp cg).represent n,←cf.represent n,←cg.represent n,←ch.represent n]
  exact table_comp_term cf cg n _

theorem Closed.square (cf : Closed H f) (cg : Closed H g) : query f g ∘ f = f ∘ g :=
  funext (cf.intertwines cg)

private theorem comp_right_level {g h : Map} (cf : Closed H f) (cg : Closed H g) (ch : Closed H h) (n : ℕ) :
    table (query f (g ∘ h)) n = table (query f g ∘ query f h) n := by
  by_cases e : table g n = 2^n
  · have t : table (query f g) n = 2^n := by
      rw [cf.table_product cg,e]
      exact dyadic_top n _ (cf.table_range n).1 (cf.table_range n).2
    rw [cf.table_product (cg.comp ch),cg.comp_at_top ch e,
      (cf.product cg).comp_at_top (cf.product ch) t,cf.table_product ch]
  · rw [←cg.square ch,comp_right_level cf (cg.product ch) cg n,cf.ld cg ch,
      (cf.product cg).square (cf.product ch)]
termination_by 2^n - table g n
decreasing_by
  obtain ⟨p,b⟩ := cg.table_range n
  obtain ⟨q,d⟩ := ch.table_range n
  have lt := (value_range p b q d).2.2 (lt_of_le_of_ne b e)
  rw [cg.table_product ch]
  omega

theorem Closed.comp_right (cf : Closed H f) (cg : Closed H g) (ch : Closed H h) :
    query f (g ∘ h) = query f g ∘ query f h :=
  (cf.product (cg.comp ch)).ext ((cf.product cg).comp (cf.product ch))
    (comp_right_level cf cg ch)

theorem First.comp (cf : StrictMono f) (cg : StrictMono g) {i j : ℕ}
    (a : First f i) (b : First g j) : First (f ∘ g) (min i j) := by
  constructor
  · intro k hk
    simp only [Function.comp_apply,b.1 k (lt_min_iff.mp hk).2,a.1 k (lt_min_iff.mp hk).1]
  · rcases le_total i j with l|l
    · rw [min_eq_left l]
      exact a.2.trans_le (cf.monotone (cg.id_le i))
    · rw [min_eq_right l]
      exact b.2.trans_le (cf.id_le _)

abbrev Active (H : Leveled) := { f : Map // Closed H f ∧ f ≠ id }

noncomputable def cut (f : Active H) : ℕ := (first_of_ne f.prop.1.mono f.prop.2).choose

theorem first_cut (f : Active H) : First f.val (cut f) :=
  (first_of_ne f.prop.1.mono f.prop.2).choose_spec

theorem First.ne {i : ℕ} (h : First f i) : f ≠ id := fun e => by
  have := h.2
  rw [e,id_eq] at this
  exact this.false

def applyActive (f g : Active H) : Active H :=
  ⟨query f.val g.val, f.prop.1.product g.prop.1,
    (f.prop.1.first_product g.prop.1 (first_cut g)).ne⟩

def compose (f g : Active H) : Active H :=
  ⟨f.val ∘ g.val, f.prop.1.comp g.prop.1,
    (First.comp f.prop.1.mono g.prop.1.mono (first_cut f) (first_cut g)).ne⟩

noncomputable def system (H : Leveled) : EmbeddingAlgebra ℕ where
  A := Active H
  app := applyActive
  act := fun f => f.val
  crit := cut
  ld := fun f g h => Subtype.ext (f.prop.1.ld g.prop.1 h.prop.1)
  act_strictMono := fun f => f.prop.1.mono
  crit_lt := fun f => (first_cut f).2
  crit_fix := fun f => (first_cut f).1
  crit_app := fun f g =>
    (first_cut (applyActive f g)).unique (f.prop.1.first_product g.prop.1 (first_cut g))
  act_app := fun f g => f.prop.1.intertwines g.prop.1

noncomputable def compositions (H : Leveled) : ComposeLaws (system H) where
  comp := compose
  act_comp := fun _ _ _ => rfl
  crit_comp := fun f g => (first_cut (compose f g)).unique
    (First.comp ((system H).act_strictMono f)
      ((system H).act_strictMono g) (first_cut f) (first_cut g))

noncomputable def gen (H : Leveled) : Active H :=
  ⟨move H .gen,word H .gen,(first_word H .gen).ne⟩

end LogicUnity.CrossRepo.RealizeClosedShifts

#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.table_comp
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.comp_left
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.Closed.comp_right
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.system
#print axioms LogicUnity.CrossRepo.RealizeClosedShifts.compositions
