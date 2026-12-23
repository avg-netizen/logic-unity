import LogicUnity.CrossRepo.RoadCrossRootComposeRTerm
/-!
# Indices, notes and the value of every ordinal below the limit
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace Tm

/-- The index of the largest epsilon number up to the value. -/
def top : Tm → Option NONote
  | z => none
  | pw e _ => top e
  | ep f _ => some f

/-- The interval between epsilon numbers named by an optional index. -/
def Zone : Option NONote → O → Prop
  | none,x => x < ε₀
  | some f,x => ε_ f.repr ≤ x ∧ x < ε_ (f.repr+1)

theorem climb {x a : O} (h : x < ε_ a) : (ω:O)^(x+1) ≤ ε_ a :=
  (opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr h)).trans_eq (eps_fix a)

theorem top_spec : ∀ {t : Tm}, Nf t → Zone (top t) (val t)
  | z,_ => epsilon_pos 0
  | pw e r,h => by
    have ih := top_spec h.1
    have l : val (pw e r) < ω^(val e+1) := by
      have := head_lt h.2.2.1
      rwa [val_cons] at this
    show Zone (top e) _
    cases q : top e with
    | none => rw [q] at ih; exact l.trans_le (climb ih)
    | some f =>
      rw [q] at ih
      exact ⟨ih.1.trans ((right_le_opow _ one_lt_omega0).trans le_self_add),l.trans_le (climb ih.2)⟩
  | ep f r,h => ⟨le_self_add,by
      have w := lt_by_head (t:=0) (base_step.normal.strictMono (lt_add_one f.repr)) h.2
      rwa [eps_fix,eps_fix,add_zero] at w⟩

theorem Zone.unique {g h : Option NONote} {x : O} (p : Zone g x) (q : Zone h x) : g = h := by
  have low : ∀ f : NONote, (ε₀:O) ≤ ε_ f.repr := fun f => base_step.normal.monotone zero_le
  have one : ∀ {f k : NONote}, (ε_ f.repr:O) ≤ x → x < ε_ (k.repr+1) → (f.repr:O) ≤ k.repr := fun u v =>
    (Order.lt_add_one_iff (α:=O)).mp
      (base_step.normal.strictMono.lt_iff_lt.mp (u.trans_lt v))
  cases g with
  | none => cases h with
    | none => rfl
    | some f => exact absurd ((low f).trans q.1) p.not_ge
  | some f => cases h with
    | none => exact absurd ((low f).trans p.1) q.not_ge
    | some k =>
      exact congrArg some (le_antisymm (show f ≤ k from one p.1 q.2) (show k ≤ f from one q.1 p.2))

/-- A natural number as a value. -/
def nat : Tm → Option ℕ
  | z => some 0
  | pw z r => (nat r).map (·+1)
  | _ => none

theorem nat_val : ∀ {t : Tm} {n : ℕ}, nat t = some n → val t = n
  | z,_,h => by obtain rfl := Option.some.inj h; simp [val]
  | pw z r,_,h => by
    obtain ⟨m,k,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [val,nat_val k,opow_zero]
    exact_mod_cast Nat.add_comm 1 m
  | pw (pw _ _) _,_,h => by cases h
  | pw (ep _ _) _,_,h => by cases h
  | ep _ _,_,h => by cases h

theorem nat_total : ∀ {t : Tm}, Nf t → val t < ω → ∃ n, nat t = some n
  | z,_,_ => ⟨0,rfl⟩
  | pw z r,h,l => by
    obtain ⟨n,k⟩ := nat_total h.2.1 (lt_of_le_of_lt le_add_self l)
    exact ⟨n+1,by simp [nat,k]⟩
  | pw (pw a b) r,h,l => by
    exfalso
    have p : (1:O) ≤ val (pw a b) := Order.one_le_iff_pos.mpr ((opow_pos _ omega0_pos).trans_le le_self_add)
    have w := opow_le_opow_right omega0_pos p
    rw [opow_one] at w
    exact (w.trans le_self_add).not_gt l
  | pw (ep f b) r,h,l => by
    exfalso
    have p : (1:O) ≤ val (ep f b) := Order.one_le_iff_pos.mpr ((epsilon_pos _).trans_le le_self_add)
    have w := opow_le_opow_right omega0_pos p
    rw [opow_one] at w
    exact (w.trans le_self_add).not_gt l
  | ep f r,h,l => absurd l (not_lt.mpr ((omega0_lt_epsilon _).le.trans le_self_add))

/-! ## Notes below epsilon zero -/

def rep (e : Tm) : ℕ → Tm → Tm
  | 0,r => r
  | n+1,r => cons e (rep e n r)

theorem rep_spec {e r : Tm} (h : Nf e) (k : Nf r) (l : val r < ω^(val e+1)) :
    ∀ n, Nf (rep e n r) ∧ val (rep e n r) = ω^val e*(n:O)+val r ∧ val (rep e n r) < ω^(val e+1)
  | 0 => ⟨k,by simp [rep],l⟩
  | n+1 => by
    obtain ⟨a,b,c⟩ := rep_spec h k l n
    refine ⟨nf_cons h a c,?_,head_lt c⟩
    rw [rep,val_cons,b,←add_assoc]
    congr 1
    have : ((n+1:ℕ):O) = 1+(n:O) := by exact_mod_cast Nat.add_comm n 1
    rw [this,mul_add,mul_one]

def ofNote : ONote → Tm
  | .zero => z
  | .oadd e n a => rep (ofNote e) n (ofNote a)

theorem ofNote_spec : ∀ {o : ONote}, o.NF → Nf (ofNote o) ∧ val (ofNote o) = o.repr
  | .zero,_ => ⟨trivial,rfl⟩
  | .oadd e n a,h => by
    obtain ⟨p,q⟩ := ofNote_spec h.fst
    obtain ⟨u,v⟩ := ofNote_spec h.snd
    have l : val (ofNote a) < ω^(val (ofNote e)+1) := by
      rw [v,q]
      exact (h.snd'.repr_lt).trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _))
    obtain ⟨x,y,_⟩ := rep_spec p u l n
    exact ⟨x,by rw [ofNote,y,q,v]; rfl⟩

theorem note_exists {x : O} (l : x < ε₀) : ∃ f : NONote, f.repr = x := by
  obtain ⟨P,v,p,r⟩ := pure_spectrum.mpr l
  exact ⟨_,hasRankRaw_unique (PointerCover.Stack.score_exact v p) r⟩

/-- **Every ordinal below the limit is the value of a normal term.** -/
theorem term_exists {x : O} (l : x < powerLimit) : ∃ t, Nf t ∧ val t = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl|nz
    · exact ⟨z,trivial,rfl⟩
    by_cases fx : (ω:O)^x = x
    · have e : ∃ a, ε_ a = x := by
        obtain ⟨a,h⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr fx
        exact ⟨a,(epsilon_eq_deriv _).trans h⟩
      obtain ⟨a,rfl⟩ := e
      have la : a < (ω:O)^ω := base_step.normal.strictMono.lt_iff_lt.mp l
      have small : (ω:O)^ω < ε₀ := by
        have h := (isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon 0)
        exact h.trans_eq (eps_fix 0)
      obtain ⟨f,rfl⟩ := note_exists (la.trans small)
      exact ⟨ep f z,nf_atom f,val_atom f⟩
    · set e := Ordinal.log ω x with he
      have lo : (ω:O)^e ≤ x := opow_log_le_self _ nz
      have hi : x < (ω:O)^(e+1) := lt_opow_succ_log_self one_lt_omega0 x
      have ex : e < x := by
        rcases ((right_le_opow e one_lt_omega0).trans lo).lt_or_eq with h|h
        · exact h
        · exact absurd (le_antisymm (by rwa [h] at lo) (right_le_opow x one_lt_omega0)) fx
      obtain ⟨r,hr⟩ : ∃ r, ω^e+r = x := ⟨x-ω^e,Ordinal.add_sub_cancel_of_le lo⟩
      have rx : r < x := by
        refine lt_of_le_of_ne (hr ▸ le_add_self) fun q => ?_
        rw [q] at hr
        have w := (add_eq_right_iff_mul_omega0_le).mp hr
        rw [←opow_add_one] at w
        exact w.not_gt hi
      obtain ⟨te,ne,ve⟩ := ih e ex (ex.trans l)
      obtain ⟨tr,nr,vr⟩ := ih r rx (rx.trans l)
      exact ⟨cons te tr,nf_cons ne nr (by rw [ve,vr]; exact rx.trans hi),by rw [val_cons,ve,vr,hr]⟩

end Tm
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.term_exists
