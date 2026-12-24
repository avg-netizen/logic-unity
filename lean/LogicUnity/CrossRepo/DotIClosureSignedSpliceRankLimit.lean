
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open Filter Order
universe u
variable {X : Type u} {U : Ultrafilter X}

private theorem bounded_some (U : Ultrafilter X) (F : X→Ordinal.{u}) :
    ∃ r : Ordinal.{u},∀ᶠ x in U.toFilter,F x≤r :=
  ⟨⨆ x,F x,Eventually.of_forall fun x=>Ordinal.le_iSup _ x⟩

/-- Least ordinary ordinal eventual upper bound of a family of
negative proof heights. No nonstandard ordinal order is used. -/
noncomputable def evBound (U : Ultrafilter X) (F : X→Ordinal.{u}) : Ordinal.{u} :=
  wellFounded_lt.min {r|∀ᶠ x in U.toFilter,F x≤r} (bounded_some U F)

theorem evBound_spec (U : Ultrafilter X) (F : X→Ordinal.{u}) :
    ∀ᶠ x in U.toFilter,F x≤evBound U F :=
  wellFounded_lt.min_mem _ (bounded_some U F)

theorem evBound_le {F : X→Ordinal.{u}} {r : Ordinal.{u}}
    (H : ∀ᶠ x in U.toFilter,F x≤r) : evBound U F≤r :=
  wellFounded_lt.min_le (s:={r|∀ᶠ x in U.toFilter,F x≤r}) H

theorem evBound_mono {F G : X→Ordinal.{u}}
    (H : ∀ᶠ x in U.toFilter,F x≤G x) : evBound U F≤evBound U G :=
  evBound_le ((H.and (evBound_spec U G)).mono fun _ h=>h.1.trans h.2)

theorem evBound_cofinal {F : X→Ordinal.{u}} {r : Ordinal.{u}}
    (H : r<evBound U F) : ∀ᶠ x in U.toFilter,r<F x :=
  (U.em (fun x=>F x≤r)).resolve_left (fun h=>H.not_ge (evBound_le h)) |>.mono
    (fun _ h=>lt_of_not_ge h)

/-- An infinite U-eventual strict descent of ordinary ordinal
ranks forces a nonzero limit bound. After finitely many decreases
all ordinary eventual upper bounds stabilize; thereafter every
rank is eventually BELOW the common bound and cofinal in it.
This identifies why a varying-image BadOne descent cannot be
dismissed by ordinary well-foundedness alone. -/
theorem infinite_ev_descent_limit (F : ℕ→X→Ordinal.{u})
    (D : ∀ n,∀ᶠ x in U.toFilter,F (n+1) x<F n x) :
    ∃ N r,0<r ∧ (∀ p,¬p⋖r) ∧
      ∀ n,N≤n→evBound U (F n)=r ∧
        (∀ᶠ x in U.toFilter,F n x<r) ∧
        ∀ p<r,∀ᶠ x in U.toFilter,p<F n x := by
  classical
  let R (n : ℕ) := evBound U (F n)
  have mono : Antitone R := antitone_nat_of_succ_le
    (fun n=>evBound_mono (D n |>.mono fun _ h=>h.le))
  let r := wellFounded_lt.min (Set.range R) (Set.range_nonempty R)
  obtain ⟨N,e⟩:=wellFounded_lt.min_mem (Set.range R) (Set.range_nonempty R)
  have lower (n : ℕ) : r≤R n := wellFounded_lt.min_le (s:=Set.range R) (Set.mem_range_self _)
  have eq (n : ℕ) (Nn : N≤n) : R n=r :=
    ((mono Nn).trans_eq e).antisymm (lower _)
  have Ebelow (n : ℕ) (Nn : N≤n) : ∀ᶠ x in U.toFilter,F (n+1) x<r :=
    ((D n).and (evBound_spec U (F n))).mono fun _ h=>h.1.trans_le (h.2.trans_eq (eq _ Nn))
  have pos : 0<r := by
    obtain ⟨x,h⟩:=(Ebelow N le_rfl).exists
    exact (zero_le (a:=F (N+1) x)).trans_lt h
  have lim (p : Ordinal.{u}) : ¬p⋖r := by
    intro h
    have bound : R (N+1)≤p := evBound_le ((Ebelow N le_rfl).mono
      fun _ j=>le_of_not_gt fun k=>h.2 k j)
    exact h.1.not_ge ((eq _ (by omega)).symm.trans_le bound)
  refine ⟨N+1,r,pos,lim,?_⟩
  intro n hn
  have e' := eq n (by omega)
  have L := Ebelow (n-1) (by omega)
  rw [show n-1+1=n by omega] at L
  exact ⟨e',L,fun p hp=>evBound_cofinal (hp.trans_eq e'.symm)⟩

#print axioms evBound_spec
#print axioms evBound_cofinal
#print axioms infinite_ev_descent_limit
end LogicUnity.CrossRepo.DotIClosureSignedSplice
