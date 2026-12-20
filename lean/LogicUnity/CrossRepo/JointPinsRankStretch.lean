import LogicUnity.CrossRepo.JointPinsRankTail
import LogicUnity.CrossRepo.JointPinsRankPresentation

/-!
# Closure of presentations under adjoining omega

The tag of a supported function takes values in the naturals and
is constant on a large set by fusion. Tag zero reduces to the old
presentation and every other tag specifies a constant point.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}
variable {I J : Type}

namespace WithTail

open GenLos

universe v w z r
variable {Ω : Type v} [LinearOrder Ω] {X : Type w} {D : Type z}
  [SemilatticeSup D] [OrderBot D] {P : Type r} [LinearOrder P]
  (E : Pres Ω X D P)


def color (p : Plus Ω) := Sum.elim (fun _ => 0) Nat.succ (ofLex p)

def base (i : Ω) (p : Plus Ω) := Sum.elim id (fun _ => i) (ofLex p)

omit [LinearOrder Ω] in
theorem color_zero (i : Ω) (p : Plus Ω) (t : color p = 0) : lo (base i p) = p := by
  cases p with
  | inl => rfl
  | inr n => exact (Nat.succ_ne_zero n t).elim

omit [LinearOrder Ω] in
theorem color_succ (p : Plus Ω) (n : ℕ) (t : color p = n+1) : hi n = p := by
  cases p with
  | inl => exact (Nat.succ_ne_zero n t.symm).elim
  | inr j => exact congrArg hi (Nat.succ.inj t.symm)

theorem supported (d : D) (g : X → Plus Ω) :
    ∃ p, (∀ s t, E.Agr d s t → g s = g t) → E.AE {s | sample E p s = g s} := by
  by_cases k : ∀ s t, E.Agr d s t → g s = g t
  · obtain ⟨n,b⟩ := E.ae_nat_const (d:=d) (color ∘ g)
      (fun s t u => congrArg color (k s t u))
    cases n with
    | zero =>
      obtain ⟨i⟩ := E.ne
      let f := base i ∘ g
      have r : E.AE {s | E.val (E.ofFn d f) s = f s} :=
        E.val_ofFn fun s t u => congrArg (base i) (k s t u)
      exact ⟨lo (E.ofFn d f),fun _ => (r.inter b).mono fun s t =>
        (congrArg lo t.1).trans (color_zero _ _ t.2)⟩
    | succ n => exact ⟨hi n,fun _ => b.mono fun s t => color_succ _ _ t⟩
  exact ⟨hi 0,fun w => (k w).elim⟩

noncomputable def extend : Pres (Plus Ω) X D (Plus P) where
  Agr := E.Agr
  agr_mono := E.agr_mono
  agr_symm := E.agr_symm
  AE := E.AE
  ae_mono := E.ae_mono
  ae_inter := E.ae_inter
  ae_univ := E.ae_univ
  dich := E.dich
  fusion := E.fusion
  val := sample E
  sup := support E
  val_congr := sample_agree E
  lt_iff_ae := sample_lt_iff E
  eq_iff_ae := sample_eq_iff E
  ofFn d g := (supported E d g).choose
  val_ofFn := fun {d g} => (supported E d g).choose_spec
  ne := ⟨hi 0⟩

theorem no_end (x : Plus Ω) : ∃ y, x < y := by
  cases x with
  | inl x => exact ⟨hi 0,Sum.Lex.inl_lt_inr x 0⟩
  | inr n => exact ⟨hi (n+1),Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self n)⟩

end WithTail


end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.supported
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.extend
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.WithTail.no_end
