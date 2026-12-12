import LogicUnity.CrossRepo.OrdinarySpectrum

/-! Lower a single isolated epsilon atom and recover its original value
by any finite assignment with the prescribed action on the lower interval. -/
namespace LogicUnity.CrossRepo
open Ordinal Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

/-- Reify a valid assignment as a canonical term. The inverse evaluation
only needs to agree at atoms in the finite domain of the move. -/
private theorem reify_assignment {ι : Type*} (f : ι → EpsilonAtom) (s : ι → O)
    (t : EpsTerm ι) (ht : t.Valid (Subtype.val ∘ f)) :
    ∃ u : EpsTerm EpsilonAtom, u.Valid Subtype.val ∧
      u.val Subtype.val = t.val (Subtype.val ∘ f) ∧
      (u.IsAtom → t.IsAtom) ∧ (u = .zero → t = .zero) ∧
      ∀ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i ∈ E} → O),
        (∀ i (h : f i ∈ E), g ⟨f i,h⟩ = s i) → u.support ⊆ E →
          u.val (totalEpsilonMove E g) = t.val s := by
  induction t with
  | zero => exact ⟨.zero,trivial,rfl,id,fun _ => rfl,fun _ _ _ _ => rfl⟩
  | eps i =>
    refine ⟨.eps (f i),trivial,rfl,id,by simp,?_⟩
    intro E g inv sub
    have h : f i ∈ E := sub (Finset.mem_singleton_self _)
    exact (dif_pos h).trans (inv i h)
  | node e n r eh rh =>
    obtain ⟨u,uv,ue,ua,_,U⟩ := eh ht.1
    obtain ⟨v,vv,vr,_,vz,V⟩ := rh ht.2.1
    refine ⟨.node u n v,⟨uv,vv,ht.2.2.1,?_,?_⟩,?_,id,by simp,?_⟩
    · rw [vr,ue]
      exact ht.2.2.2.1
    · exact fun h => ht.2.2.2.2 ⟨ua h.1,h.2.1,vz h.2.2⟩
    · rw [EpsTerm.val,EpsTerm.val,ue,vr]
    · intro E g inv sub
      rw [EpsTerm.val,EpsTerm.val,U E g inv (fun _ h => sub (Finset.mem_union_left _ h)),
        V E g inv (fun _ h => sub (Finset.mem_union_right _ h))]

theorem single_substitution {p q x : O} (hp : (ω:O)^p=p) (hq : (ω:O)^q=q)
    (pq : p<q) (hx : ∀ i ∈ (EpsTerm.code x).support, i.val<p ∨ i.val=q) :
    ∃ y : O, y<q ∧ ∀ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i∈E} → O),
      (∀ i, i.val.val<p → g i=i.val.val) → (∀ i,i.val.val=p → g i=q) →
      (EpsTerm.code y).support ⊆ E → moveByEpsilon E g y=x := by
  let B := (EpsTerm.code x).support
  let I := {i : EpsilonAtom // i ∈ B}
  let s : I → O := fun i => i.val.val
  let f : I → EpsilonAtom := fun i => if s i < p then i.val else ⟨p,hp⟩
  have cases_f (i : I) : ((f i).val = s i ∧ s i < p) ∨ ((f i).val = p ∧ s i = q) := by
    rcases hx i.val i.property with h | h
    · exact .inl ⟨by rw [show f i = i.val from if_pos h],h⟩
    · have hi : ¬s i < p := (pq.trans_eq h.symm).not_gt
      exact .inr ⟨by rw [show f i = ⟨p,hp⟩ from if_neg hi],h⟩
  have fm : StrictMono (Subtype.val ∘ f) := by
    intro i j ij
    change s i < s j at ij
    change (f i).val < (f j).val
    rcases cases_f i with ⟨eq,lt⟩ | ⟨eq,hi⟩ <;>
      rcases cases_f j with ⟨eq',lt'⟩ | ⟨eq',hj⟩ <;> rw [eq,eq']
    · exact ij
    · exact lt
    · exact False.elim ((ij.trans (lt'.trans pq)).ne hi)
    · exact False.elim (ij.ne (hi.trans hj.symm))
  let t := (EpsTerm.code x).restrict B (Finset.Subset.refl _)
  have ts : t.Valid s := (EpsTerm.valid_restrict Subtype.val _ _ _).mpr (EpsTerm.code_valid x)
  have tf := EpsTerm.transfer_valid (f:=s) (fun _ _ h => h) fm
    (fun i => i.val.property) (fun i => (f i).property) t ts
  let y := t.val (Subtype.val ∘ f)
  have yq : y < q := by
    apply EpsTerm.val_lt_epsilon_of_support hq t tf
    intro i _
    rcases cases_f i with ⟨eq,lt⟩ | ⟨eq,_⟩
    · exact eq.trans_lt (lt.trans pq)
    · exact eq.trans_lt pq
  obtain ⟨u,uv,uy,_,_,U⟩ := reify_assignment f s t tf
  have code : EpsTerm.code y = u :=
    (EpsTerm.compare_valid (f:=Subtype.val) (fun _ _ h => h) (fun z => z.property) _ _
      (EpsTerm.code_valid _) uv).2.mp ((EpsTerm.val_code _).trans uy.symm)
  refine ⟨y,yq,?_⟩
  intro E g low high sub
  rw [moveByEpsilon_eval_total g sub,code]
  rw [code] at sub
  have inv (i : I) (h : f i ∈ E) : g ⟨f i,h⟩ = s i := by
    rcases cases_f i with ⟨eq,lt⟩ | ⟨eq,hi⟩
    · exact (low _ (eq.trans_lt lt)).trans eq
    · exact (high _ eq).trans hi.symm
  exact (U E g inv sub).trans ((EpsTerm.val_restrict Subtype.val _ B _).trans (EpsTerm.val_code x))

end LogicUnity.CrossRepo
