-- Origin: logic-lineages, module Proofs.Dec8.IV6EpsilonSupport; 107 of 142 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6EpsilonTermArithmetic
import Proofs.N61.EpsilonTriple

/-! # IV6EpsilonSupport

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8.EpsTerm:
`Proofs.Dec8.EpsilonAtom`, `code`, `code_valid`, `val_code`, `code_eps`, `support`, `restrict`,
`val_restrict`, `valid_restrict`, `val_congr_support`, `atom_le_val`, `val_lt_epsilon_of_support`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

set_option maxHeartbeats 2400000

universe u

abbrev EpsilonAtom := {a : Ord // (ω : Ord)^a=a}

namespace EpsTerm

variable {ι : Type u}

theorem exists_code (x : Ord) :
    ∃ t : EpsTerm EpsilonAtom, t.Valid Subtype.val ∧ t.val Subtype.val=x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hZ : x=0
    · exact ⟨.zero,trivial,hZ.symm⟩
    by_cases hE : (ω : Ord)^x=x
    · exact ⟨.eps ⟨x,hE⟩,trivial,rfl⟩
    let u := log ω x
    let r := x%ω^u
    have hu : u<x := by
      apply lt_of_le_of_ne (log_le_self _ _)
      intro E
      have fix : (ω : Ord)^x=x := by
        apply le_antisymm
        · exact (congrArg (fun t : Ord => ω^t) E).symm.le.trans (opow_log_le_self _ hZ)
        · exact right_le_opow _ one_lt_omega0
      exact hE fix
    have hr : r<x := mod_opow_log_lt_self _ hZ
    obtain ⟨t,ht,hTv⟩ := ih u hu
    obtain ⟨s,hs,hSv⟩ := ih r hr
    obtain ⟨n,hN⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt x one_lt_omega0)
    have np : 0<n := by
      have p : (0 : Ord)<x/ω^u := div_opow_log_pos _ hZ
      rw [hN] at p
      exact_mod_cast p
    have hV : (EpsTerm.node t n s).val Subtype.val=x := by
      change (ω : Ord)^t.val Subtype.val*n+s.val Subtype.val=x
      rw [hTv,hSv,←hN]
      exact Ordinal.div_add_mod _ _
    refine ⟨.node t n s,⟨ht,hs,np,?_,?_⟩,hV⟩
    · rw [hTv,hSv]
      exact Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    · rintro ⟨te,rfl,rfl⟩
      have e := (isAtom_iff_epsilon (fun a : EpsilonAtom => a.property) t ht).mp te
      have E : (ω : Ord)^t.val Subtype.val=x := by simpa [val] using hV
      exact hE (by rw [←E,e]; exact e)

noncomputable def code (x : Ord) : EpsTerm EpsilonAtom := (exists_code x).choose

theorem code_valid (x : Ord) : (code x).Valid Subtype.val := (exists_code x).choose_spec.1

@[simp] theorem val_code (x : Ord) : (code x).val Subtype.val=x := (exists_code x).choose_spec.2

theorem code_eps (a : EpsilonAtom) : code a.val=.eps a := by
  apply (compare_valid (f := Subtype.val) (fun _ _ h => h)
    (fun i : EpsilonAtom => i.property) (code a.val) (.eps a) (code_valid a.val) trivial).2.mp
  exact val_code a.val

def support [DecidableEq ι] : EpsTerm ι → Finset ι
  | .zero => ∅
  | .eps a => {a}
  | .node h _ r => h.support ∪ r.support

def restrict [DecidableEq ι] (t : EpsTerm ι) (B : Finset ι) (h : t.support ⊆ B) :
    EpsTerm {a : ι // a∈B} :=
  match t with
  | .zero => .zero
  | .eps a => .eps ⟨a,h (Finset.mem_singleton_self _)⟩
  | .node e n r =>
    .node (e.restrict B (fun _ m => h (Finset.mem_union_left _ m))) n
      (r.restrict B (fun _ m => h (Finset.mem_union_right _ m)))

@[simp] theorem restrict_isAtom [DecidableEq ι] (t : EpsTerm ι) (B : Finset ι) (h : t.support ⊆ B) :
    (t.restrict B h).IsAtom ↔ t.IsAtom := by
  cases t <;> rfl

@[simp] theorem restrict_zero_iff [DecidableEq ι] (t : EpsTerm ι) (B : Finset ι) (h : t.support ⊆ B) :
    t.restrict B h=.zero ↔ t=.zero := by
  cases t <;> simp [restrict]

theorem val_restrict [DecidableEq ι] (f : ι→Ord) (t : EpsTerm ι) (B : Finset ι) (h : t.support ⊆ B) :
    (t.restrict B h).val (fun p => f p.val)=t.val f := by
  induction t with
  | zero => rfl
  | eps a => rfl
  | node e n r ihE ihR => simp [restrict,val,ihE,ihR]

theorem valid_restrict [DecidableEq ι] (f : ι→Ord) (t : EpsTerm ι) (B : Finset ι) (h : t.support ⊆ B) :
    (t.restrict B h).Valid (fun p => f p.val) ↔ t.Valid f := by
  induction t with
  | zero => rfl
  | eps a => rfl
  | node e n r ihE ihR =>
    simp [restrict,Valid,ihE,ihR,val_restrict]

theorem val_congr_support [DecidableEq ι] {f g : ι→Ord} (t : EpsTerm ι)
    (hc : ∀ a∈t.support,f a=g a) : t.val f=t.val g := by
  induction t with
  | zero => rfl
  | eps a => exact hc a (Finset.mem_singleton_self _)
  | node e n r ihE ihR =>
    rw [val,val,ihE (fun a ha => hc a (Finset.mem_union_left _ ha)),
      ihR (fun a ha => hc a (Finset.mem_union_right _ ha))]

theorem atom_le_val [DecidableEq ι] {f : ι→Ord} (t : EpsTerm ι)
    (ht : t.Valid f) {a : ι} (ha : a∈t.support) : f a≤t.val f := by
  induction t with
  | zero => cases ha
  | eps x =>
    have h : a=x := Finset.mem_singleton.mp ha
    exact h ▸ le_rfl
  | node e n r ihE ihR =>
    rcases Finset.mem_union.mp ha with h|h
    · exact (ihE ht.1 h).trans <|
        (right_le_opow _ one_lt_omega0).trans (omega_term_ge_head _ ht.2.2.1 _)
    · exact (ihR ht.2.1 h).trans le_add_self

theorem val_lt_epsilon_of_support [DecidableEq ι] {f : ι→Ord} {b : Ord}
    (hb : (ω : Ord)^b=b) (t : EpsTerm ι) (ht : t.Valid f)
    (hB : ∀ a∈t.support,f a<b) : t.val f<b := by
  induction t with
  | zero => exact epsilon_pos hb
  | eps a => exact hB a (Finset.mem_singleton_self _)
  | node e n r ihE _ =>
    have hE := ihE ht.1 (fun a h => hB a (Finset.mem_union_left _ h))
    have hS := (epsilon_is_limit hb).isSuccPrelimit.succ_lt hE
    have pow := (Ordinal.isNormal_opow one_lt_omega0).strictMono hS
    exact (omega_term_lt_next_head _ _ ht.2.2.2.1).trans (pow.trans_eq hb)

end EpsTerm

end Proofs.Dec8
