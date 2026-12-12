import LogicUnity.CrossRepo.OrdinarySpectrum

/-! Substitute epsilon atoms on the finite support of a term or tuple.
A later finite move recovers the original values if it inverts the substitution
on the atoms in its domain. -/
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

/-- Strict order preservation and the upper bound are needed only on the support.
The recovering assignment may have a different domain for each application. -/
theorem finite_substitution {q x : O} (hq : (ω:O)^q=q) (f : EpsilonAtom → EpsilonAtom)
    (fm : StrictMonoOn f ↑(EpsTerm.code x).support)
    (fq : ∀ i ∈ (EpsTerm.code x).support, (f i).val < q) :
    ∃ y : O, y<q ∧ ∀ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i∈E} → O),
      (∀ i ∈ (EpsTerm.code x).support, ∀ h : f i ∈ E, g ⟨f i,h⟩ = i.val) →
      (EpsTerm.code y).support ⊆ E → moveByEpsilon E g y=x := by
  let B := (EpsTerm.code x).support
  let I := {i : EpsilonAtom // i ∈ B}
  let s : I → O := fun i => i.val.val
  let F : I → EpsilonAtom := fun i => f i.val
  have mono : StrictMono (Subtype.val ∘ F) :=
    fun i j ij => fm i.property j.property ij
  let t := (EpsTerm.code x).restrict B (Finset.Subset.refl _)
  have ts : t.Valid s := (EpsTerm.valid_restrict Subtype.val _ _ _).mpr (EpsTerm.code_valid x)
  have tf := EpsTerm.transfer_valid (f:=s) (fun _ _ h => h) mono
    (fun i => i.val.property) (fun i => (F i).property) t ts
  let y := t.val (Subtype.val ∘ F)
  have yq : y < q :=
    EpsTerm.val_lt_epsilon_of_support hq t tf (fun i _ => fq i.val i.property)
  obtain ⟨u,uv,uy,_,_,U⟩ := reify_assignment F s t tf
  have code : EpsTerm.code y = u :=
    (EpsTerm.compare_valid (f:=Subtype.val) (fun _ _ h => h) (fun z => z.property) _ _
      (EpsTerm.code_valid _) uv).2.mp ((EpsTerm.val_code _).trans uy.symm)
  refine ⟨y,yq,?_⟩
  intro E g inv sub
  rw [moveByEpsilon_eval_total g sub,code]
  rw [code] at sub
  exact (U E g (fun i => inv i.val i.property) sub).trans
    ((EpsTerm.val_restrict Subtype.val _ B _).trans (EpsTerm.val_code x))

/-- All atoms used by any coordinate of a finite tuple. -/
noncomputable def tupleSupport {m : ℕ} (w : Fin m → O) : Finset EpsilonAtom :=
  Finset.univ.biUnion fun j => (EpsTerm.code (w j)).support

/-- One substitution works simultaneously on the tuple. Each coordinate can
be recovered by any move satisfying the relation and covering that coordinate. -/
theorem tuple_substitution {q : O} {m : ℕ} (hq : (ω:O)^q=q) (w : Fin m → O)
    (L : O → O → Prop) (f : EpsilonAtom → EpsilonAtom)
    (fm : StrictMonoOn f ↑(tupleSupport w))
    (fq : ∀ i ∈ tupleSupport w, (f i).val < q)
    (inv : ∀ i ∈ tupleSupport w, ∀ y, L (f i).val y → y=i.val) :
    ∃ w' : Fin m → O, (∀ j, w' j < q) ∧
      ∀ (j : Fin m) (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i∈E} → O),
        (∀ i, L i.val.val (g i)) → (EpsTerm.code (w' j)).support ⊆ E →
        moveByEpsilon E g (w' j)=w j := by
  have sub (j : Fin m) : (EpsTerm.code (w j)).support ⊆ tupleSupport w :=
    fun _ hi => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  choose w' lt recover using fun j => finite_substitution (x:=w j) hq f
    (fm.mono (fun _ hi => sub j hi)) (fun i hi => fq i (sub j hi))
  refine ⟨w',lt,?_⟩
  intro j E g hg
  exact recover j E g (fun i hi h => inv i (sub j hi) _ (hg ⟨f i,h⟩))

theorem single_substitution {p q x : O} (hp : (ω:O)^p=p) (hq : (ω:O)^q=q)
    (pq : p<q) (hx : ∀ i ∈ (EpsTerm.code x).support, i.val<p ∨ i.val=q) :
    ∃ y : O, y<q ∧ ∀ (E : Finset EpsilonAtom) (g : {i : EpsilonAtom // i∈E} → O),
      (∀ i, i.val.val<p → g i=i.val.val) → (∀ i,i.val.val=p → g i=q) →
      (EpsTerm.code y).support ⊆ E → moveByEpsilon E g y=x := by
  let f : EpsilonAtom → EpsilonAtom := fun i => if i.val < p then i else ⟨p,hp⟩
  have cases_f (i : EpsilonAtom) (hi : i ∈ (EpsTerm.code x).support) :
      ((f i).val = i.val ∧ i.val < p) ∨ ((f i).val = p ∧ i.val = q) := by
    rcases hx i hi with h | h
    · exact .inl ⟨by rw [show f i = i from if_pos h],h⟩
    · have lt : ¬i.val < p := (pq.trans_eq h.symm).not_gt
      exact .inr ⟨by rw [show f i = ⟨p,hp⟩ from if_neg lt],h⟩
  have fm : StrictMonoOn f ↑(EpsTerm.code x).support := by
    intro i hi j hj ij
    change i.val < j.val at ij
    change (f i).val < (f j).val
    rcases cases_f i hi with ⟨eq,lt⟩ | ⟨eq,ei⟩ <;>
      rcases cases_f j hj with ⟨eq',lt'⟩ | ⟨eq',ej⟩ <;> rw [eq,eq']
    · exact ij
    · exact lt
    · exact False.elim ((ij.trans (lt'.trans pq)).ne ei)
    · exact False.elim (ij.ne (ei.trans ej.symm))
  have fq (i : EpsilonAtom) (hi : i ∈ (EpsTerm.code x).support) : (f i).val < q := by
    rcases cases_f i hi with ⟨eq,lt⟩ | ⟨eq,_⟩
    · exact eq.trans_lt (lt.trans pq)
    · exact eq.trans_lt pq
  obtain ⟨y,yq,Y⟩ := finite_substitution (x:=x) hq f fm fq
  refine ⟨y,yq,?_⟩
  intro E g low high
  apply Y E g
  intro i hi h
  rcases cases_f i hi with ⟨eq,lt⟩ | ⟨eq,ei⟩
  · exact (low ⟨f i,h⟩ (eq.trans_lt lt)).trans eq
  · exact (high ⟨f i,h⟩ eq).trans ei.symm

end LogicUnity.CrossRepo
