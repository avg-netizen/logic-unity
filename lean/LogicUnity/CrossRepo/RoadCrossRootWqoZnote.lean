import LogicUnity.CrossRepo.RoadCrossRootWqoZscr
import LogicUnity.CrossRepo.RoadCrossRootWqoLow

/-!
# CROSS-ROOT: notations as terms, and scripts as terms

`rS ρ s`: the literal reading of a script as a term, with `ρ p` for the letter `p`; nothing is normalised. `x·ω^y` is read as one power with the exponent `ex x + y`.

* `rS_pr`: dead parts do not matter. `cnt_len`: the number of live components is the number of summands.
* `cnf_read`: if `cnf a` has as many letters as `a`, then `a` is `Cl` and its literal reading is the term of `cnf a`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open PointerCover.Stack (Script)
open Wide (Tm At noteO place add)
local notation "Scr" => PointerCover.Stack.Script
namespace Sc
variable {s t a : Scr} {e r x y : Tm}

/-- The number of powers in a term without points. -/
def tN : Tm → ℕ
  | .z => 0
  | .pw e r => 1+tN e+tN r
  | .at _ r => 1+tN r
def Pl : Tm → Prop
  | .z => True
  | .pw e r => Pl e ∧ Pl r
  | .at _ _ => False
/-- The number of summands. -/
def tl : Tm → ℕ
  | .z => 0
  | .pw _ r => 1+tl r
  | .at _ r => 1+tl r
theorem tl_app : ∀ x y : Tm, tl (x.app y) = tl x+tl y
  | .z, _ => by rw [Tm.app,tl]; omega
  | .pw _ r, y => by rw [Tm.app,tl,tl,tl_app r y]; omega
  | .at _ r, y => by rw [Tm.app,tl,tl,tl_app r y]; omega
theorem cons_pl (h : Pl e) : Wide.cons e r = .pw e r := by
  cases e with
  | z => rfl
  | pw _ _ => rfl
  | «at» _ _ => exact h.elim
theorem place_pl (h : Pl e) : place e x = x ∨ place e x = .pw e x := by
  unfold Wide.place
  split
  · next q => obtain rfl := Wide.split_none q; exact .inr (cons_pl h)
  · split_ifs
    · exact .inl rfl
    · exact .inr (cons_pl h)
theorem pl_place (h : Pl e) (k : Pl x) : Pl (place e x) := by
  rcases place_pl (x:=x) h with q|q <;> rw [q]
  · exact k
  · exact ⟨h,k⟩
theorem add_app : ∀ {x : Tm} (y : Tm), Pl x → tN (add x y) ≤ tN x+tN y ∧ (tN (add x y) = tN x+tN y → add x y = x.app y)
  | .z, y, _ => ⟨by rw [Wide.add,tN]; omega,fun _ => rfl⟩
  | .at _ _, _, h => h.elim
  | .pw e r, y, h => by
    obtain ⟨a,b⟩ := add_app y h.2
    rw [Wide.add,tN]
    rcases place_pl (x:=add r y) h.1 with q|q
    · rw [q]; exact ⟨by omega,fun u => by omega⟩
    · rw [q,tN]; exact ⟨by omega,fun u => by rw [Tm.app,b (by omega)]⟩
theorem place_eq (h : e.Nf) (k : x.Nf) (l : x.val < ω^(e.val+1)) : place e x = Wide.cons e x := by
  obtain ⟨a,b⟩ := Wide.place_spec h k
  exact Tm.inj _ _ a (Wide.nf_cons h k l) (by rw [b,Wide.val_cons])
theorem rp_eq (h : e.Nf) (pe : Pl e) (k : x.Nf) (px : Pl x) (l : x.val < (ω:O)^e.val) : ∀ n : ℕ,
    Pl (Wide.rp e n x) ∧ tN (Wide.rp e n x) = n*(1+tN e)+tN x
  | 0 => ⟨px,by rw [Wide.rp]; omega⟩
  | n+1 => by
    obtain ⟨a,b⟩ := rp_eq h pe k px l n
    obtain ⟨c,d⟩ := Wide.rp_spec h k n
    have q : place e (Wide.rp e n x) = .pw e (Wide.rp e n x) := by
      rw [place_eq h c ?_,cons_pl pe]
      rw [d,opow_add_one]
      refine (add_lt_add_right l _).trans_le ?_
      rw [← mul_add_one]
      exact mul_le_mul_right (by exact_mod_cast (natCast_lt_omega0 (n+1)).le) _
    rw [Wide.rp,q]
    exact ⟨⟨pe,a⟩,by rw [tN,b,Nat.succ_mul]; omega⟩
theorem noteO_pl : ∀ {o : ONote}, o.NF → Pl (noteO o) ∧ tN (noteO o) = nN o
  | .zero, _ => ⟨trivial,rfl⟩
  | .oadd e n a, h => by
    obtain ⟨p1,c1⟩ := noteO_pl h.fst
    obtain ⟨p2,c2⟩ := noteO_pl h.snd
    obtain ⟨n1,v1⟩ := Wide.noteO_spec h.fst
    obtain ⟨n2,v2⟩ := Wide.noteO_spec h.snd
    obtain ⟨a,b⟩ := rp_eq n1 p1 n2 p2 (by rw [v1,v2]; exact h.snd'.repr_lt) n
    rw [noteO]
    exact ⟨a,by rw [b,c1,c2,nN]⟩
theorem note_app (f g : NONote) (h : nN (f+g).1 = nN f.1+nN g.1) : noteO (f+g).1 = (noteO f.1).app (noteO g.1) := by
  obtain ⟨n1,v1⟩ := Wide.noteO_spec f.2
  obtain ⟨n2,v2⟩ := Wide.noteO_spec g.2
  obtain ⟨n3,v3⟩ := Wide.noteO_spec (f+g).2
  obtain ⟨n4,v4⟩ := Wide.add_spec n1 n2
  have e : noteO (f+g).1 = add (noteO f.1) (noteO g.1) := Tm.inj _ _ n3 n4 (by
    rw [v3,v4,v1,v2]; exact NONote.repr_add f g)
  rw [e]
  refine (add_app _ (noteO_pl f.2).1).2 ?_
  rw [← e,(noteO_pl f.2).2,(noteO_pl g.2).2,(noteO_pl (f+g).2).2,h]
theorem noteO_pow (e : NONote) : noteO (PointerCover.Stack.pow e).1 = .pw (noteO e.1) .z := by
  change noteO (.oadd e.1 1 .zero) = _
  change place (noteO e.1) .z = _
  exact cons_pl (noteO_pl e.2).1
/-- A product of notations without waste. -/
theorem note_mul (x y : NONote) (px : 0 < x.repr) (py : 0 < y.repr) (h : nN (x*PointerCover.Stack.pow y).1 = nN x.1+nN y.1) :
    ∃ e : NONote, noteO x.1 = .pw (noteO e.1) .z ∧ noteO (x*PointerCover.Stack.pow y).1 = .pw ((noteO e.1).app (noteO y.1)) .z := by
  obtain ⟨e,l,lo,q⟩ := note_lead x px
  have m : x*PointerCover.Stack.pow y = PointerCover.Stack.pow (e+y) := note_inj (by
    rw [NONote.repr_mul,PointerCover.Stack.repr_pow,PointerCover.Stack.repr_pow,NONote.repr_add]
    exact mul_power_of_first q py)
  have c := nN_add e.1 y.1
  rw [m,nN_pow] at h
  change 1+nN (e.1+y.1) = _ at h
  have h1 : nN (e+y).1 = nN e.1+nN y.1 := by change nN (e.1+y.1) = _; omega
  have h2 : nN x.1 = 1+nN e.1 := by omega
  have ex : x = PointerCover.Stack.pow e := by
    obtain ⟨o,nf⟩ := x
    cases o with
    | zero => exact absurd px (lt_irrefl _)
    | oadd g n r =>
      have lo' : (ω:O)^g.repr ≤ (ONote.oadd g n r).repr := (Ordinal.le_mul_left _ (by exact_mod_cast n.pos)).trans le_self_add
      have hi : (ONote.oadd g n r).repr < (ω:O)^(g.repr+1) := by
        have up : (ONote.oadd g n r).repr = ω^g.repr*(n:O)+r.repr := rfl
        rw [up,opow_add_one]
        refine (add_lt_add_right nf.snd'.repr_lt _).trans_le ?_
        rw [← mul_add_one]
        exact mul_le_mul_right (by exact_mod_cast (natCast_lt_omega0 (n+1)).le) _
      have hi' : (ONote.oadd g n r).repr < (ω:O)^(e.repr+1) := by
        rw [opow_add_one,← q]; exact lt_mul_of_one_lt_right px one_lt_omega0
      have ge : (⟨g,nf.fst⟩ : NONote) = e := note_inj (le_antisymm
        (Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (lo'.trans_lt hi')))
        (Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp (lo.trans_lt hi))))
      subst ge
      change (n:ℕ)*(1+nN g)+nN r = 1+nN g at h2
      have n1 : (n:ℕ) = 1 := by
        rcases Nat.lt_or_ge 1 (n:ℕ) with k|k
        · have := Nat.mul_le_mul_right (1+nN g) k; omega
        · exact le_antisymm k n.pos
      rw [n1] at h2
      have r0 : r = .zero := by
        cases r with
        | zero => rfl
        | oadd u v w => have := Nat.mul_pos v.pos (show 0 < 1+nN u by omega); rw [nN] at h2; omega
      obtain rfl : n = 1 := PNat.coe_injective n1
      subst r0; rfl
  exact ⟨e,by rw [ex,noteO_pow],by rw [m,noteO_pow,note_app e y h1]⟩

/-! ## The literal reading -/

def oneT : Tm := .pw .z .z
/-- The exponent of the first summand. -/
def ex : Tm → Tm
  | .z => .z
  | .pw e _ => e
  | .at a _ => .at a .z
def rS (ρ : ℕ → Tm) : Scr → Tm
  | .nil => .z
  | .say p => ρ p
  | .seq s t => (rS ρ s).app (rS ρ t)
  | .loop s a => if Script.live s = true then .pw ((ex (rS ρ s)).app (rS (fun _ => oneT) a)) .z else .z
variable {ρ σ : ℕ → Tm}
theorem rS_dead (ρ : ℕ → Tm) : ∀ {s : Scr}, Script.live s = false → rS ρ s = .z
  | .nil, _ => rfl
  | .say _, h => by cases h
  | .seq s t, h => by
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp h
    rw [rS,rS_dead ρ h1,rS_dead ρ h2]; rfl
  | .loop s a, h => by
    change Script.live s = false at h
    simp [rS,h]
theorem rS_pr : ∀ (s : Scr) (ρ : ℕ → Tm), rS ρ (pr s) = rS ρ s
  | .nil, _ => rfl
  | .say _, _ => rfl
  | .seq s t, ρ => by
    cases h : Script.live s <;> cases k : Script.live t <;>
      simp only [pr,h,k,if_true,Bool.false_eq_true,if_false,rS,rS_pr s,rS_pr t]
    · rw [rS_dead ρ h]; rfl
    · rw [rS_dead ρ h]; rfl
    · rw [rS_dead ρ k,Tm.app_z]
  | .loop s a, ρ => by
    cases h : Script.live s <;> simp only [pr,h,if_true,Bool.false_eq_true,if_false,rS,live_pr s,rS_pr s,rS_pr a]
theorem cnt_len (h : ∀ p, tl (ρ p) = 1) : ∀ s : Scr, tl (rS ρ s) = cnt s
  | .nil => rfl
  | .say p => h p
  | .seq s t => by rw [rS,tl_app,cnt_len h s,cnt_len h t,cnt]
  | .loop s a => by rw [rS,cnt]; split_ifs <;> rfl

/-- The letters outside exponents. -/
def Ltr (P : ℕ → Prop) : Scr → Prop
  | .nil => True
  | .say p => P p
  | .seq s t => Ltr P s ∧ Ltr P t
  | .loop s _ => Ltr P s
variable {P Q' : ℕ → Prop}
theorem rS_congr (h : ∀ p, P p → ρ p = σ p) : ∀ {s : Scr}, Ltr P s → rS ρ s = rS σ s
  | .nil, _ => rfl
  | .say p, k => h p k
  | .seq s t, k => by rw [rS,rS,rS_congr h k.1,rS_congr h k.2]
  | .loop s a, k => by rw [rS,rS,rS_congr h (s:=s) k]
theorem Ltr.mono (h : ∀ p, P p → Q' p) : ∀ {s : Scr}, Ltr P s → Ltr Q' s
  | .nil, _ => trivial
  | .say p, k => h p k
  | .seq _ _, k => ⟨k.1.mono h,k.2.mono h⟩
  | .loop s _, k => Ltr.mono (s:=s) h k
theorem ltr_select {i : ℕ} : ∀ {s : Scr}, Ltr (fun p => p = i ∨ P p) s → Ltr P (Script.select i false s)
  | .nil, _ => trivial
  | .say p, k => by
    by_cases e : p = i
    · simp [Script.select,e,Ltr]
    · simp only [Script.select,beq_eq_false_iff_ne.mpr e,if_true]; exact k.resolve_left e
  | .seq _ _, k => ⟨ltr_select k.1,ltr_select k.2⟩
  | .loop s _, k => ltr_select (s:=s) k
theorem ltr_process {i : ℕ} : ∀ {t x : Scr}, Ltr P x → Ltr (fun p => p = i ∨ P p) t → Ltr P (Script.process i x t)
  | .nil, _, h, _ => h
  | .say p, _, h, k => by
    by_cases e : p = i
    · simp only [Script.process,e,if_true]; exact h
    · simp only [Script.process,e,if_false]; exact ⟨h,k.resolve_left e⟩
  | .seq s t, x, h, k => ltr_process (t:=t) (x:=Script.process i x s) (ltr_process (t:=s) h k.1) k.2
  | .loop s a, _, h, k => by
    simp only [Script.process]; split_ifs
    · exact ⟨h,ltr_select (s:=s) k⟩
    · exact ⟨h,ltr_select (s:=s) k⟩
    · exact ltr_process (t:=s) h k
theorem ltr_read : ∀ {w : List ℕ} {i : ℕ}, LowW i w → Ltr (fun p => p < i ∧ p ∈ w) (Script.read i w)
  | [], _, _ => trivial
  | q::t, i, h => ltr_process (P:=fun p => p < i ∧ p ∈ q::t) ⟨h.1,List.mem_cons_self⟩ ((ltr_read h.2).mono fun p k => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp k.1 with u|u
      · exact .inr ⟨u,List.mem_cons_of_mem _ k.2⟩
      · exact .inl u)

/-! ## Exponents -/

theorem size_pos (h : Script.live a = true) : 0 < (PointerCover.Stack.cnf a).repr := by
  rw [PointerCover.Stack.cnf_exact]; exact PointerCover.Stack.Script.pos h
/-- **The exponent of a script without waste is read literally.** -/
theorem cnf_read : ∀ (a : Scr), AL a → nN (PointerCover.Stack.cnf a).1 = wt a → Cl a ∧ rS (fun _ => oneT) a = noteO (PointerCover.Stack.cnf a).1
  | .nil, _, _ => ⟨trivial,rfl⟩
  | .say _, _, _ => ⟨trivial,rfl⟩
  | .seq s t, h, e => by
    have a := nN_cnf s
    have b := nN_cnf t
    have c := nN_add (PointerCover.Stack.cnf s).1 (PointerCover.Stack.cnf t).1
    rw [wt,PointerCover.Stack.cnf] at e
    have e' : nN ((PointerCover.Stack.cnf s).1+(PointerCover.Stack.cnf t).1) = wt s+wt t := e
    obtain ⟨c1,r1⟩ := cnf_read s h.1 (by omega)
    obtain ⟨c2,r2⟩ := cnf_read t h.2 (by omega)
    refine ⟨⟨c1,c2⟩,?_⟩
    rw [rS,r1,r2,PointerCover.Stack.cnf]
    exact (note_app _ _ (by change nN ((PointerCover.Stack.cnf s).1+(PointerCover.Stack.cnf t).1) = _; omega)).symm
  | .loop s a, h, e => by
    have hs := nN_cnf s
    have ha := nN_cnf a
    cases l : Script.live s with
    | false =>
      have z : PointerCover.Stack.cnf (.loop s a) = 0 := note_inj (by
        rw [PointerCover.Stack.cnf_exact]; exact (PointerCover.Stack.Script.dead (.loop s a)).mp l)
      exact ⟨cl_dead (s:=.loop s a) l,by rw [z,rS_dead _ (s:=.loop s a) l]; rfl⟩
    | true =>
      have ps := size_pos l
      have pa := size_pos h.1
      have m := nN_mul (b:=PointerCover.Stack.cnf a) ps (f:=PointerCover.Stack.cnf s*PointerCover.Stack.pow (PointerCover.Stack.cnf a))
        (by rw [NONote.repr_mul]; exact congrArg _ (PointerCover.Stack.repr_pow _))
      rw [PointerCover.Stack.cnf,wt] at e
      obtain ⟨c1,r1⟩ := cnf_read s h.2.1 (by omega)
      obtain ⟨c2,r2⟩ := cnf_read a h.2.2 (by omega)
      obtain ⟨g,q1,q2⟩ := note_mul _ _ ps pa (by omega)
      refine ⟨fun _ => ⟨?_,h.1,c1,c2⟩,?_⟩
      · rw [← cnt_len (ρ:=fun _ => oneT) (fun _ => rfl) s,r1,q1]; rfl
      · rw [rS,if_pos l,r1,r2,PointerCover.Stack.cnf,q2,q1]; rfl
end Sc
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Sc.cnf_read
