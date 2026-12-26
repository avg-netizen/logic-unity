import LogicUnity.CrossRepo.CodexCrossRootAlgebra

/-!
# CROSS-ROOT. Generators of the weak word algebra

The combinators of RoadCrossRoot.NOrdE apply to Tail.WL as well as
OutsideFour.Law. Here the coefficient can be any weak block already
generated, including one with deletion or an inserted epsilon index.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

namespace WeakWords

open RoadCrossRoot.NOrdE (SC Tools SL OS OkL Ob hd hd_computable nmL nmL_computable
  ok_none ok_one ok_two mk putR appH capR capR_computable lapR lapR_computable one_mem two_mem)
open RoadCrossRoot.CtoA (eq_of eq_self beq_comp low)
open RoadCrossRoot.NOrdE (clN clN_computable clN_spec nx lx nx_computable lx_computable
  evN evN_spec evN_computable SN ok_cl lim_congr Lim_congr cap_law lap_law omega_run)
variable {b : Tools} {l m' : List SC}

variable {K : Pat → Prop} {R S : Pat} {o : Ob} {ps : List Ob}

open OutsideFour (cat)
open RoadCrossRoot.NOrdE (run)

theorem place (w : Tail.WL 5 T F) {g : ℕ} (l : 4 < g) :
    T g = putR (T 5,g) := by
  have h := w.shift 5 5 le_rfl le_rfl (g-5)
  rw [show 5+(g-5) = g by omega] at h
  exact h.symm

def Apply (o : Ob) (ps : List Ob) : Prop :=
  ∃ p p', ps = [p,p'] ∧ (p.1 && !p'.1 && decide (p.2 ≠ [])) = true ∧ o = appH (p,p')

def Self (o : Ob) (ps : List Ob) : Prop := ps = [] ∧ o = (false,[stub 5])
def Coef (p : ℕ) (o : Ob) (ps : List Ob) : Prop :=
  ∃ v, ps = [v] ∧ (v.1 && decide (v.2 ≠ [])) = true ∧ o = (false,relabel p 1 v.2)
def Concat (o : Ob) (ps : List Ob) : Prop :=
  ∃ p p', ps = [p,p'] ∧ (!p.1 && !p'.1) = true ∧ o = (false,p.2++putR (p'.2,5+p.2.length))
def Close (f : Pat → Pat) (o : Ob) (ps : List Ob) : Prop :=
  ∃ v, ps = [v] ∧ (!v.1) = true ∧ o = (false,f v.2)

theorem op_apply (t : b.Good) : OpOk Sound Apply := by
  have h : Computable appH := by
    have c : Computable fun q : Ob × Ob => q.1.2++putR (q.2.2,slot q.1.2) := by unfold putR; comp
    exact (Computable.const true).pair c
  have c : Computable fun q : Ob × Ob => q.1.1 && !q.2.1 && decide (q.1.2 ≠ []) := by comp
  refine ok_two (b0:=[]) (t:=fun q => q.1.1 && !q.2.1 && decide (q.1.2 ≠ []))
    (g:=fun q => nmL (evN b (q.2,hd q.1))) c h
    (nmL_computable.comp ((evN_computable t).comp (Computable.snd.pair (hd_computable.comp .fst)))) ?_
  rintro ⟨a,U⟩ ⟨f,Q⟩ l r u e d
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at u
  obtain ⟨⟨rfl,rfl⟩,ne⟩ := u
  obtain ⟨x,bx,nx⟩ := e.bl
  obtain ⟨S,F,v,w,rfl,sl,ok,e⟩ := d.wo
  have p := List.length_pos_iff.mpr ne
  have o := weak_omega bx p
  have g : 4 < slot U := by rw [slot_eq]; omega
  refine .inl ⟨rfl,F x,?_,?_⟩
  · have h := w.act bx (one_lt_omega0.trans_le o) g
    rw [place w g] at h
    exact h
  rw [e x o]; exact evN_spec t sl ok o nx

theorem op_self : OpOk Sound Self :=
  ok_none (b0:=nmL (0,[])) (.inr ⟨rfl,_,_,[.self],Tail.WL.stub,rfl,.cons rfl .nil,
    fun s m => by rw [List.mem_singleton.mp m]; trivial,fun _ _ => rfl⟩)

theorem op_coef (h : p ≤ 1) : OpOk Sound (Coef p) := by
  have c : Computable fun v : Ob => v.1 && decide (v.2 ≠ []) := by comp
  have d : Computable fun v : Ob => ((false,relabel p 1 v.2) : Ob) := by comp
  refine ok_one (b0:=[]) (g:=fun l => [mk (p+1) (hd l)]) c d
    (Computable.list_cons.comp ((Computable.const (p+1)).pair
      (hd_computable.pair (Computable.const (0,0)))) (Computable.const [])) ?_
  rintro ⟨a,V⟩ l u r
  simp only [Bool.and_eq_true,decide_eq_true_eq] at u
  obtain ⟨rfl,ne⟩ := u
  obtain ⟨y,w,n⟩ := r.bl
  have q := List.length_pos_iff.mpr ne
  have o := one_lt_omega0.trans_le (weak_omega w q)
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · exact .inr ⟨rfl,_,_,[.mul y],Tail.WL.mul w q,rfl,.cons ⟨rfl,n⟩ .nil,
      fun s m => by rw [List.mem_singleton.mp m]; exact o.le,fun _ _ => rfl⟩
  exact .inr ⟨rfl,_,_,[.pow y],Tail.WL.pow w q,rfl,.cons ⟨rfl,n⟩ .nil,
    fun s m => by rw [List.mem_singleton.mp m]; exact o,fun _ _ => rfl⟩

theorem op_concat : OpOk Sound Concat := by
  have c : Computable fun q : Ob × Ob => !q.1.1 && !q.2.1 := by comp
  have d : Computable fun q : Ob × Ob => ((false,q.1.2++putR (q.2.2,5+q.1.2.length)) : Ob) := by
    unfold putR; comp
  refine ok_two (b0:=[]) (t:=fun q : Ob × Ob => !q.1.1 && !q.2.1)
    (g:=fun q => q.1++q.2) c d (Computable.list_append.comp .fst .snd) ?_
  rintro ⟨a,Q⟩ ⟨b,Q'⟩ l l' u r r'
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at u
  obtain ⟨rfl,rfl⟩ := u
  obtain ⟨S,F,v,w,rfl,sl,ok,e⟩ := r.wo
  obtain ⟨S',F',v',w',rfl,sl',ok',e'⟩ := r'.wo
  refine .inr ⟨rfl,_,_,v++v',w.cat w',?_,List.rel_append sl sl',
    fun s m => (List.mem_append.mp m).elim (ok s) (ok' s),fun x o => ?_⟩
  · unfold OutsideFour.cat; rw [place w' (show 4 < 5+(S 5).length by omega)]
  change F' (F x) = _
  rw [e x o,e' _ (omega_run ok o)]
  unfold RoadCrossRoot.NOrdE.run; rw [List.foldl_append]

theorem op_cap (t : b.Good) : OpOk Sound (Close capR) := by
  refine ok_one (b0:=[]) (t:=fun v : Ob => !v.1) (g:=clN b b.om nx)
    (Primrec.not.to_comp.comp .fst) ((Computable.const false).pair (capR_computable.comp .snd))
    (clN_computable t _ nx_computable) ?_
  rintro ⟨a,Q⟩ l u r
  obtain rfl : a = false := by simpa using u
  obtain ⟨S,F,v,w,rfl,sl,ok,e⟩ := r.wo
  exact .inr ⟨rfl,_,_,_,w.cap,rfl,clN_spec t t.hom nx sl,ok_cl ok omega0_ne_zero _,
    fun _ o => (lim_congr e (fun _ l => omega_run ok l) o).trans (cap_law ok o)⟩

theorem op_lap (t : b.Good) : OpOk Sound (Close lapR) := by
  refine ok_one (b0:=[]) (t:=fun v : Ob => !v.1) (g:=clN b b.oo lx)
    (Primrec.not.to_comp.comp .fst) ((Computable.const false).pair (lapR_computable.comp .snd))
    (clN_computable t _ lx_computable) ?_
  rintro ⟨a,Q⟩ l u r
  obtain rfl : a = false := by simpa using u
  obtain ⟨S,F,v,w,rfl,sl,ok,e⟩ := r.wo
  exact .inr ⟨rfl,_,_,_,w.lap,rfl,clN_spec t t.hoo lx sl,ok_cl ok (opow_pos _ omega0_pos).ne' _,
    fun _ o => (Lim_congr e (fun _ l => omega_run ok l) o).trans (lap_law ok o)⟩

end WeakWords
end LogicUnity.CrossRepo.CodexCrossRoot
