import LogicUnity.CrossRepo.O10Gain2Power
import LogicUnity.CrossRepo.O8Gain2Point

/-! Moving row targets in the epsilon band. Normalize only right extensions
by old constants and by one pure power; no multiplication of codes needed. -/
namespace LogicUnity.CrossRepo.O11Gain2
open Ordinal Order Proofs.Dec8 Proofs.N61 O6Gain2
open scoped Ordinal
abbrev Cost := O → O
noncomputable def bump (T U : Cost) : Cost := fun a => T a + ω ^ U a
noncomputable def shift (T : Cost) (i : O) : Cost := fun a => T a + i
variable {p q a i : O} {T U : Cost}

def Reps (p : O) (T : Cost) := ∃ t : BandTerm, ∀ ⦃a⦄, E a → p < a → t.Valid a ∧ t.val a = T a
structure Form (p : O) (T : Cost) : Prop where
  rep : Reps p T
  low : ∀ ⦃a⦄, E a → p < a → a ≤ T a

theorem anchor (p : O) : Form p id := ⟨⟨.root,fun _ _ _ => ⟨trivial,rfl⟩⟩,fun _ _ _ => le_rfl⟩

theorem Form.up (t : Form p T) (l : p ≤ q) : Form q T := by
  obtain ⟨v,h⟩ := t.rep
  exact ⟨⟨v,fun _ e u => h e (l.trans_lt u)⟩,fun _ e u => t.low e (l.trans_lt u)⟩

private theorem tailAdd (t : BandTerm) (h : ∀ ⦃a⦄, E a → p < a → t.Valid a) (l : ∀ ⦃a⦄, E a → p < a → i < a) :
    Reps p (fun a => t.val a + i) := by
  induction t with
  | old x => exact ⟨.old (x+i),fun _ e u => ⟨plus e (h e u) (l e u),rfl⟩⟩
  | root =>
    by_cases z : i = 0
    · subst i; exact ⟨.root,fun _ _ _ => ⟨trivial,(add_zero _).symm⟩⟩
    refine ⟨.node .root 1 (.old i),fun a e u => ?_⟩
    have eq : BandTerm.val a (.node .root 1 (.old i)) = a+i := by simp [BandTerm.val,e]
    exact ⟨⟨trivial,l e u,le_rfl,Nat.one_pos,(l e u).trans_eq e.symm,
      (lt_add_of_pos_right _ (pos_of_ne_zero z)).trans_eq eq.symm⟩,eq⟩
  | node v n r _ ih =>
    obtain ⟨s,g⟩ := ih (fun _ e u => (h e u).2.1)
    refine ⟨.node v n s,fun a e u => ?_⟩
    obtain ⟨hv,_,av,nn,lt,b⟩ := h e u
    have eq : BandTerm.val a (.node v n s) = BandTerm.val a (.node v n r) + i := by
      rw [BandTerm.val,BandTerm.val,(g e u).2,add_assoc]
    refine ⟨⟨hv,(g e u).1,av,nn,?_,(b.trans_le le_self_add).trans_eq eq.symm⟩,eq⟩
    rw [(g e u).2]; exact isPrincipal_add_omega0_opow _ lt ((l e u).trans_le
      (av.trans (right_le_opow _ one_lt_omega0)))

theorem Form.shifted (t : Form p T) (l : ∀ ⦃a⦄, E a → p < a → i < a) : Form p (shift T i) := by
  obtain ⟨v,h⟩ := t.rep
  obtain ⟨s,g⟩ := tailAdd v (fun _ e u => (h e u).1) l
  exact ⟨⟨s,fun _ e u => ⟨(g e u).1,(g e u).2.trans (congrArg (·+i) (h e u).2)⟩⟩,
    fun _ e u => (t.low e u).trans le_self_add⟩

private theorem pureRep (f : Form p U) : Reps p (fun a => ω ^ U a) := by
  obtain ⟨v,h⟩ := f.rep
  by_cases z : v = .root
  · subst v
    refine ⟨.root,fun a e u => ⟨trivial,?_⟩⟩
    change a = ω ^ U a
    rw [←(h e u).2]; exact e.symm
  refine ⟨.node v 1 (.old 0),fun a e u => ?_⟩
  have eq : BandTerm.val a (.node v 1 (.old 0)) = ω ^ U a := by
    rw [BandTerm.val,(h e u).2]; simp [BandTerm.val]
  have l : a < v.val a := lt_of_le_of_ne ((f.low e u).trans_eq (h e u).2.symm) fun w =>
    z (((BandTerm.compare_valid v .root (h e u).1 trivial).2).mp w.symm)
  exact ⟨⟨(h e u).1,ep e,l.le,Nat.one_pos,opow_pos _ omega0_pos,
    (e.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono (l.trans_eq (h e u).2))).trans_eq eq.symm⟩,eq⟩

private theorem pushPow (f : Form p U) (t : BandTerm)
    (h : ∀ ⦃a⦄, E a → p < a → t.Valid a) : Reps p (fun a => t.val a + ω ^ U a) := by
  obtain ⟨v,hv⟩ := f.rep
  have small (s : BandTerm) (l : ∀ ⦃a⦄, E a → p < a → s.val a < ω ^ U a) :
      Reps p (fun a => s.val a + ω ^ U a) := by
    obtain ⟨w,j⟩ := pureRep f
    exact ⟨w,fun _ e u => ⟨(j e u).1,(j e u).2.trans (add_omega0_opow (l e u)).symm⟩⟩
  have high {a} (e : E a) (u : p < a) : a ≤ ω ^ U a := (f.low e u).trans (right_le_opow _ one_lt_omega0)
  induction t with
  | old x => exact small _ fun _ e u => (show x < _ from h e u).trans_le (high e u)
  | root =>
    by_cases z : v = .root
    · subst v
      refine ⟨.node .root 2 (.old 0),fun a e u => ?_⟩
      have eq : BandTerm.val a (.node .root 2 (.old 0)) = a + ω ^ U a := by
        rw [←(hv e u).2,BandTerm.val,BandTerm.val,show (2:ℕ) = 1+1 from rfl,Nat.cast_add]
        simp only [BandTerm.val,e,Nat.cast_one,mul_add,mul_one,add_zero]
      exact ⟨⟨trivial,ep e,le_rfl,Nat.succ_pos _,opow_pos _ omega0_pos,
        (lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_eq eq.symm⟩,eq⟩
    apply small; intro a e u
    exact e.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono
      (lt_of_le_of_ne (f.low e u) fun w => z ((BandTerm.compare_valid v .root (hv e u).1 trivial).2.mp
        ((hv e u).2.trans w.symm))))
  | node w n r _ ih =>
    by_cases lt : w.lt v
    · apply small; intro a e u
      exact BandTerm.view_lt_pow_of_head_lt (BandTerm.view e (h e u) trivial)
        (((BandTerm.compare_valid w v (h e u).1 (hv e u).1).1.mpr lt).trans_eq (hv e u).2)
    by_cases eq : w = v
    · subst w
      refine ⟨.node v (n+1) (.old 0),fun a e u => ?_⟩
      obtain ⟨m,_,l,_,b,d⟩ := h e u
      have k : BandTerm.val a (.node v (n+1) (.old 0)) = BandTerm.val a (.node v n r) + ω ^ U a := by
        rw [←(hv e u).2,BandTerm.val,BandTerm.val,BandTerm.val,Nat.cast_succ,mul_add,mul_one,add_assoc
          (ω ^ v.val a * (n:O)) (r.val a),add_omega0_opow b]; simp
      exact ⟨⟨m,ep e,l,Nat.succ_pos _,opow_pos _ omega0_pos,(d.trans_le le_self_add).trans_eq k.symm⟩,k⟩
    obtain ⟨s,g⟩ := ih (fun _ e u => (h e u).2.1)
    refine ⟨.node w n s,fun a e u => ?_⟩
    obtain ⟨m,_,l,nn,b,d⟩ := h e u
    have k : BandTerm.val a (.node w n s) = BandTerm.val a (.node w n r) + ω ^ U a := by
      rw [BandTerm.val,BandTerm.val,(g e u).2,add_assoc]
    have c := BandTerm.compare_valid w v m (hv e u).1
    have z : U a < w.val a := (hv e u).2.symm.trans_lt (lt_of_not_ge fun j =>
      j.eq_or_lt.elim (fun y => eq (c.2.mp y)) (fun y => lt (c.1.mp y)))
    refine ⟨⟨m,(g e u).1,l,nn,?_,(d.trans_le le_self_add).trans_eq k.symm⟩,k⟩
    rw [(g e u).2]; exact isPrincipal_add_omega0_opow _ b ((isNormal_opow one_lt_omega0).strictMono z)

theorem Form.push (t : Form p T) (f : Form p U) : Form p (bump T U) := by
  obtain ⟨v,h⟩ := t.rep
  obtain ⟨s,g⟩ := pushPow f v (fun _ e u => (h e u).1)
  exact ⟨⟨s,fun _ e u => ⟨(g e u).1,(g e u).2.trans (congrArg (·+_) (h e u).2)⟩⟩,
    fun _ e u => (t.low e u).trans le_self_add⟩

theorem Form.step (t : Form p T) (e : E a) (pa : p < a)
    (co : ∀ x < a, ∃ b < a, x < b ∧ E b ∧ p < b ∧ Hit b (T b)) : Hit a (T a + 1) := by
  obtain ⟨v,h⟩ := t.rep
  have n : v.IsNew := by
    by_contra c
    obtain ⟨x,rfl⟩ := BandTerm.exists_old_of_not_new c
    exact (show x < a from (h e pa).1).not_ge ((t.low e pa).trans_eq (h e pa).2.symm)
  rw [←(h e pa).2,←succ_eq_add_one]
  apply rowOne_succ_of_cofinal_bandTerms hQ e (h e pa).1 n
  intro x hx
  obtain ⟨b,ba,xb,d,pb,r⟩ := co x hx
  exact ⟨b,ba,xb,d,(h d pb).1,by rw [(h d pb).2]; exact r⟩

#print axioms anchor
#print axioms Form.up
#print axioms Form.shifted
#print axioms Form.push
#print axioms Form.step
end LogicUnity.CrossRepo.O11Gain2
