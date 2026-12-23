import LogicUnity.CrossRepo.RoadCrossRootPlainArith
import LogicUnity.CrossRepo.RoadCrossRootPlainMoreProof
import LogicUnity.CrossRepo.RoadCrossRootMainCompWide
import LogicUnity.CrossRepo.RoadCrossRootWqoVwide
import LogicUnity.CrossRepo.RoadCrossRootWqoLow
import LogicUnity.CrossRepo.RoadCrossRootWqoXops

/-! # Terms: product and power, and computability

`mulT_spec`, `opowT_spec`: product and power on the terms of the library for ranks of `OrdW`, as recursions that are `Computable`; the same recursions as for the terms of
`OrdP`. `ll_computable`: the embedding of terms. `tmOf`: the normal term of the rank of a tape of `OrdW`, by a search. `tapeOf`: a tape with a given term. -/
set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 400000
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith

open LogicUnity.TrackA
open LogicUnity.TrackA.Raw (Pat HasRankRaw hasRankRaw_unique)
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
open scoped Ordinal
open Ordinal

private abbrev O := Ordinal.{0}
section
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}

/-! ## Operations -/

theorem zero_of {t : Tm} (h : t.val = 0) : t = .z := Tm.val_eq_zero h
theorem pos_of {t : Tm} (h : t ≠ .z) : 0 < t.val := pos_iff_ne_zero.mpr fun e => h (zero_of e)

/-- t·s for t > 0. -/
def mulGo (t : Tm) : Tm → Tm
  | .z => .z
  | .pw e r => add (mulPow t e) (mulGo t r)
  | .at a r => add (mulPow t (.at a .z)) (mulGo t r)
/-- The product. -/
def mulT (t s : Tm) : Tm := if t = .z then .z else mulGo t s
theorem mulGo_spec {t : Tm} (h : t.Nf) (p : 0 < t.val) : ∀ {s : Tm}, s.Nf → (mulGo t s).Nf ∧ (mulGo t s).val = t.val * s.val
  | .z,_ => ⟨nz_z,by rw [mulGo,vz,mul_zero]⟩
  | .pw e r,k => by
    obtain ⟨a,b⟩ := mulPow_spec h k.1 p
    obtain ⟨c,d⟩ := mulGo_spec h p k.2.1
    obtain ⟨u,v⟩ := add_spec a c
    exact ⟨u,by rw [mulGo,v,b,d,Tm.val,mul_add]⟩
  | .at f r,k => by
    obtain ⟨a,b⟩ := mulPow_spec h (nf_atom k.1) p
    obtain ⟨c,d⟩ := mulGo_spec h p k.2.1
    obtain ⟨u,v⟩ := add_spec a c
    exact ⟨u,by rw [mulGo,v,b,d,vat,At.val_eps,Tm.val,mul_add]⟩
theorem mulT_spec {t s : Tm} (h : t.Nf) (k : s.Nf) : (mulT t s).Nf ∧ (mulT t s).val = t.val * s.val := by
  unfold mulT
  split_ifs with c
  · subst c; exact ⟨nz_z,by rw [vz,zero_mul]⟩
  · exact mulGo_spec h (pos_of c) k

/-- The y with 1 + y = e, for e > 0. -/
def unl : Tm → Tm
  | .pw .z r => r
  | e => e
theorem unl_spec {e : Tm} (h : e.Nf) (p : 0 < e.val) : (unl e).Nf ∧ 1+(unl e).val = e.val := by
  have big : ∀ {a s : O}, 0 < a → 1+(ω^a+s) = ω^a+s := fun {a s} q => by
    refine Ordinal.one_add_of_omega0_le (le_trans ?_ le_self_add)
    nth_rw 1 [← opow_one ω]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr q)
  unfold unl
  split
  · next r => exact ⟨h.2.1,by rw [Tm.val,vz,opow_zero]⟩
  · next q =>
    refine ⟨h,?_⟩
    cases e with
    | z => rw [vz] at p; exact absurd p (lt_irrefl _)
    | pw a r => rw [Tm.val]; exact big (pos_of fun e => q r (by rw [e]))
    | «at» a r =>
      rw [Tm.val,← a.val_eps]
      refine big (pos_iff_ne_zero.mpr fun z => ?_)
      have := a.val_eps; rw [z,opow_zero] at this; exact one_ne_zero this
/-- t^(ω^e) for t > 1. -/
def powStep (t e : Tm) : Tm := if e = .z then t else if lead t = .z then pow (pow (unl e)) else pow (mulPow (lead t) e)
theorem powStep_spec {t e : Tm} (h : t.Nf) (k : e.Nf) (p : 1 < t.val) : (powStep t e).Nf ∧ (powStep t e).val = t.val^((ω:O)^e.val) := by
  obtain ⟨nl,lo,hi⟩ := lead_spec h (zero_lt_one.trans p)
  unfold powStep
  split_ifs with c d
  · subst c; exact ⟨h,by rw [vz,opow_zero,opow_one]⟩
  · obtain ⟨a,b⟩ := unl_spec k (pos_of c)
    obtain ⟨u,v⟩ := pow_spec a
    obtain ⟨u',v'⟩ := pow_spec u
    refine ⟨u',?_⟩
    rw [d,vz,zero_add,opow_one] at hi
    rw [v',v,← b,Compose.Te.finite_opow p hi]
  · obtain ⟨a,b⟩ := mulPow_spec nl k (pos_of d)
    obtain ⟨u,v⟩ := pow_spec a
    exact ⟨u,by rw [v,b,Compose.Te.opow_lead lo hi (pos_of d) (pos_of c)]⟩
def powGo (t : Tm) : Tm → Tm
  | .z => oneT
  | .pw e r => mulT (powStep t e) (powGo t r)
  | .at a r => mulT (powStep t (.at a .z)) (powGo t r)
/-- The power. -/
def opowT (t s : Tm) : Tm := if s = .z then oneT else if t = .z then .z else if t = oneT then oneT else powGo t s
theorem powGo_spec {t : Tm} (h : t.Nf) (p : 1 < t.val) : ∀ {s : Tm}, s.Nf → (powGo t s).Nf ∧ (powGo t s).val = t.val^s.val
  | .z,_ => ⟨one_spec.1,by rw [powGo,one_spec.2,vz,opow_zero]⟩
  | .pw e r,k => by
    obtain ⟨a,b⟩ := powStep_spec h k.1 p
    obtain ⟨c,d⟩ := powGo_spec h p k.2.1
    obtain ⟨u,v⟩ := mulT_spec a c
    exact ⟨u,by rw [powGo,v,b,d,Tm.val,opow_add]⟩
  | .at f r,k => by
    obtain ⟨a,b⟩ := powStep_spec h (nf_atom k.1) p
    obtain ⟨c,d⟩ := powGo_spec h p k.2.1
    obtain ⟨u,v⟩ := mulT_spec a c
    exact ⟨u,by rw [powGo,v,b,d,vat,At.val_eps,Tm.val,opow_add]⟩
theorem opowT_spec {t s : Tm} (h : t.Nf) (k : s.Nf) : (opowT t s).Nf ∧ (opowT t s).val = t.val^s.val := by
  obtain ⟨n1,v1⟩ := one_spec
  unfold opowT
  split_ifs with a b c
  · subst a; exact ⟨n1,by rw [v1,vz,opow_zero]⟩
  · subst b; exact ⟨nz_z,by rw [vz,zero_opow (pos_of a).ne']⟩
  · subst c; exact ⟨n1,by rw [v1,one_opow]⟩
  · refine powGo_spec h (lt_of_le_of_ne (Order.one_le_iff_pos.mpr (pos_of b)) fun e => c (Tm.inj _ _ h n1 (by rw [v1,← e]))) k

@[rcomp] theorem c_mulGo : Computable fun p : Tm × Tm => mulGo p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomp] theorem c_mulT : Computable fun p : Tm × Tm => mulT p.1 p.2 := by comp
@[rcomp] theorem c_unl : Computable fun p : Tm => unl p := by comp
@[rcomp] theorem c_powStep : Computable fun p : Tm × Tm => powStep p.1 p.2 := by comp
@[rcomp] theorem c_powGo : Computable fun p : Tm × Tm => powGo p.1 p.2 := by comp_rec fun p => tsz p.2
@[rcomp] theorem c_opowT : Computable fun p : Tm × Tm => opowT p.1 p.2 := by comp

/-! ## The embedding -/

@[rcomp] theorem c_cuts : Computable fun p : Tm => Tm.cuts p := by comp_rec fun p => tsz p
theorem m_ll : (RC F (fun p : γ × (Tm × Tm) => I p.1) (fun p => R p.1) fun p => Tm.ll p.2.1 p.2.2) ∧
    (RC F (fun p : γ × (Tm × At) => I p.1) (fun p => R p.1) fun p => At.hl p.2.1 p.2.2) :=
  fix_two (fun p => tsz p.2.2) (fun p => tsz p.2.2) (by rel_mut) (by rel_mut)
theorem ll_computable : Computable fun p : Tm × Tm => Tm.ll p.1 p.2 :=
  RC.plain ((m_ll (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).1.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)
end

/-! ## Terms of tapes, tapes of terms -/

variable {P Q : Pat} {x y : O}

theorem valG_computable : Computable fun q : Pat × ℕ => valG lfW q.2 q.1 := by comp
/-- The normal term of the rank, with the budgets 0, 1, 2, … -/
def tmOf (P : Pat) : Part Tm := Nat.rfindOpt fun n => valG lfW n P
theorem tmOf_partrec : Partrec tmOf := Partrec.rfindOpt valG_computable
theorem valG_iff {t : Tm} {n : ℕ} (h : valG lfW n P = some t) : ∃ p : Wide.OrdW P, t = back (termW P p) := by
  rw [← valW_eq] at h
  obtain ⟨s,e,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨valW_in n e,by rw [(termW_spec (valW_in n e)).unique (valW_sound n e)]⟩
theorem tmOf_spec {t : Tm} (h : t ∈ tmOf P) : ∃ p : Wide.OrdW P, t = back (termW P p) := by
  obtain ⟨n,e⟩ := Nat.rfindOpt_spec h
  exact valG_iff e
theorem valG_some (p : Wide.OrdW P) : ∃ n, valG lfW n P = some (back (termW P p)) := by
  obtain ⟨n,h⟩ := p.some
  obtain ⟨s,e⟩ := Option.isSome_iff_exists.mp h
  have g : valG lfW n P = some (back s) := by rw [← valW_eq,e]; rfl
  exact ⟨n,by rw [g,(termW_spec p).unique (valW_sound n e)]⟩
theorem tmOf_dom (p : Wide.OrdW P) : (tmOf P).Dom := Nat.rfindOpt_dom.mpr ((valG_some p).imp fun _ h => ⟨_,h⟩)

/-- A candidate for a tape with the term t. -/
def cand (q : Tm × ℕ) : Option Pat := (Encodable.decode (α:=Pat × ℕ) q.2).bind fun r => if valG lfW r.2 r.1 = some q.1 then some r.1 else none
theorem cand_computable : Computable cand := by
  have t : Computable fun p : (Tm × (Pat × ℕ)) × Option Tm => if p.2 = some p.1.1 then some p.1.2.1 else none := by comp
  have s : Computable fun p : (Tm × ℕ) × (Pat × ℕ) => (((p.1.1,p.2),valG lfW p.2.2 p.2.1) : (Tm × (Pat × ℕ)) × Option Tm) :=
    ((Computable.fst.comp .fst).pair .snd).pair (valG_computable.comp .snd)
  exact Computable.option_bind (Computable.decode.comp .snd) (t.comp s).to₂
def tapeOf (t : Tm) : Part Pat := Nat.rfindOpt fun n => cand (t,n)
theorem tapeOf_partrec : Partrec tapeOf := Partrec.rfindOpt (f:=fun t n => cand (t,n)) cand_computable
theorem tapeOf_spec {t : Tm} (h : P ∈ tapeOf t) : ∃ p : Wide.OrdW P, t = back (termW P p) := by
  obtain ⟨n,e⟩ := Nat.rfindOpt_spec h
  obtain ⟨⟨R,k⟩,_,e⟩ := Option.bind_eq_some_iff.mp e
  dsimp only at e
  split at e
  · next v => obtain rfl := Option.some.inj e; exact valG_iff v
  · cases e
theorem tapeOf_dom (p : Wide.OrdW P) : (tapeOf (back (termW P p))).Dom := by
  obtain ⟨n,h⟩ := valG_some p
  refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode (P,n),P,?_⟩
  simp only [cand,Encodable.encodek,Option.bind_some,h,if_true]
  rfl
attribute [irreducible] tmOf tapeOf

/-- The terms of two tapes, an operation on them, and a tape with the resulting term. -/
def opRun (f : Tm → Tm → Tm) (q : Pat × Pat) : Part Pat := (tmOf q.1).bind fun a => (tmOf q.2).bind fun b => tapeOf (f a b)
theorem opRun_partrec {f : Tm → Tm → Tm} (hf : Computable fun p : Tm × Tm => f p.1 p.2) : Partrec (opRun f) := by
  have u1 : Computable fun r : ((Pat × Pat) × Tm) × Tm => r.1.2 := Computable.comp (f:=fun p : (Pat × Pat) × Tm => p.2) (g:=fun r : ((Pat × Pat) × Tm) × Tm => r.1) Computable.snd Computable.fst
  have u : Computable fun r : ((Pat × Pat) × Tm) × Tm => ((r.1.2,r.2) : Tm × Tm) := u1.pair Computable.snd
  have w : Computable fun r : ((Pat × Pat) × Tm) × Tm => f r.1.2 r.2 := Computable.comp (f:=fun p : Tm × Tm => f p.1 p.2) (g:=fun r : ((Pat × Pat) × Tm) × Tm => ((r.1.2,r.2) : Tm × Tm)) hf u
  have a : Partrec fun r : ((Pat × Pat) × Tm) × Tm => tapeOf (f r.1.2 r.2) := Partrec.comp (f:=tapeOf) (g:=fun r : ((Pat × Pat) × Tm) × Tm => f r.1.2 r.2) tapeOf_partrec w
  have c : Partrec fun r : (Pat × Pat) × Tm => tmOf r.1.2 := Partrec.comp (f:=tmOf) (g:=fun r : (Pat × Pat) × Tm => r.1.2) tmOf_partrec (Computable.comp (f:=fun p : Pat × Pat => p.2) (g:=fun r : (Pat × Pat) × Tm => r.1) Computable.snd Computable.fst)
  have b : Partrec fun r : (Pat × Pat) × Tm => (tmOf r.1.2).bind fun b => tapeOf (f r.2 b) := c.bind a.to₂
  have d : Partrec fun r : Pat × Pat => tmOf r.1 := tmOf_partrec.comp .fst
  exact d.bind b.to₂
/-- The terms of two tapes, and the embedding of the first in the second. -/
def llRun (q : Pat × Pat) : Part Bool := (tmOf q.1).bind fun a => (tmOf q.2).map fun b => Tm.ll a b
theorem llRun_partrec : Partrec llRun := by
  have u1 : Computable fun r : ((Pat × Pat) × Tm) × Tm => r.1.2 := Computable.comp (f:=fun p : (Pat × Pat) × Tm => p.2) (g:=fun r : ((Pat × Pat) × Tm) × Tm => r.1) Computable.snd Computable.fst
  have u : Computable fun r : ((Pat × Pat) × Tm) × Tm => ((r.1.2,r.2) : Tm × Tm) := u1.pair Computable.snd
  have a : Computable fun r : ((Pat × Pat) × Tm) × Tm => Tm.ll r.1.2 r.2 := Computable.comp (f:=fun p : Tm × Tm => Tm.ll p.1 p.2) (g:=fun r : ((Pat × Pat) × Tm) × Tm => ((r.1.2,r.2) : Tm × Tm)) ll_computable u
  have c : Partrec fun r : (Pat × Pat) × Tm => tmOf r.1.2 := Partrec.comp (f:=tmOf) (g:=fun r : (Pat × Pat) × Tm => r.1.2) tmOf_partrec (Computable.comp (f:=fun p : Pat × Pat => p.2) (g:=fun r : (Pat × Pat) × Tm => r.1) Computable.snd Computable.fst)
  have b : Partrec fun r : (Pat × Pat) × Tm => (tmOf r.1.2).map fun b => Tm.ll r.2 b := c.map a.to₂
  have d : Partrec fun r : Pat × Pat => tmOf r.1 := tmOf_partrec.comp .fst
  exact d.bind b.to₂
end LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainArith
