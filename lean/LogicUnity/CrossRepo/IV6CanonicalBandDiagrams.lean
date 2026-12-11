import LogicUnity.CrossRepo.IV6CanonicalQuartetMove

/-! A finite diagram may contain several separate epsilon sources,
each with its own adjacent pair of canonical power cuts. Any cut
over an earlier epsilon lies below the next epsilon, so selected
comparisons from different source blocks do not interfere. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def canonicalBracketBlock (x : EpsilonAtom) (j : ℕ) : Finset O :=
  {x.val,multipleSuccessorPower x.val 2 (j+2),multipleSuccessorPower x.val 2 (j+3)}

noncomputable def canonicalBandDiagram (a : O) (X : Finset EpsilonAtom) (j : EpsilonAtom→ℕ) : Finset O :=
  insert a (X.biUnion (fun x=>canonicalBracketBlock x (j x)))

private theorem power_lt_later_epsilon {x y : EpsilonAtom} (xy : x<y) (j : ℕ) :
    multipleSuccessorPower x.val 2 j<y.val :=
  (multipleSuccessorPower_lt_next x.property 2 j).trans
    (omegaMultiplePower_lt_epsilon x.property y.property xy 3)

private theorem canonicalBlock_lt_later {x y : EpsilonAtom} (xy : x<y) {j : ℕ} {z : O}
    (zF : z∈canonicalBracketBlock x j) : z<y.val := by
  simp only [canonicalBracketBlock,Finset.mem_insert,Finset.mem_singleton] at zF
  rcases zF with rfl|rfl|rfl
  · exact xy
  · exact power_lt_later_epsilon xy _
  · exact power_lt_later_epsilon xy _

private theorem canonicalBlock_above {x : EpsilonAtom} {j : ℕ} {z : O}
    (zF : z∈canonicalBracketBlock x j) : x.val≤z := by
  simp only [canonicalBracketBlock,Finset.mem_insert,Finset.mem_singleton] at zF
  rcases zF with rfl|rfl|rfl
  · exact le_rfl
  · exact (epsilon_lt_multipleSuccessorPower x.property (by decide) _).le
  · exact (epsilon_lt_multipleSuccessorPower x.property (by decide) _).le

private theorem support_in_canonical_diagram {a : O} (ea : (ω:O)^a=a)
    (X : Finset EpsilonAtom) (j : EpsilonAtom→ℕ) {z : EpsilonAtom}
    (zs : z∈selectedEpsilonSupport a (canonicalBandDiagram a X j)) :
    z=⟨a,ea⟩ ∨ z∈X := by
  obtain ⟨w,hw,hz⟩ := Finset.mem_biUnion.mp zs
  simp only [canonicalBandDiagram,Finset.mem_insert] at hw
  rcases hw with rfl|rfl|hw
  · left
    simpa only [EpsTerm.code_eps (⟨w,ea⟩ : EpsilonAtom),EpsTerm.support,Finset.mem_singleton] using hz
  · left
    simpa only [EpsTerm.code_eps (⟨w,ea⟩ : EpsilonAtom),EpsTerm.support,Finset.mem_singleton] using hz
  · right
    obtain ⟨x,xX,hx⟩ := Finset.mem_biUnion.mp hw
    simp only [canonicalBracketBlock,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · have e : z=x := by simpa only [EpsTerm.code_eps x,EpsTerm.support,Finset.mem_singleton] using hz
      exact e.symm ▸ xX
    · have e : z=x := by
        simpa only [canonical_epsilon_code_power_support x (by decide : 0<(2:ℕ)),Finset.mem_singleton] using hz
      exact e.symm ▸ xX
    · have e : z=x := by
        simpa only [canonical_epsilon_code_power_support x (by decide : 0<(2:ℕ)),Finset.mem_singleton] using hz
      exact e.symm ▸ xX

theorem canonical_band_diagrams_with_enrichment_transfer (hR : presents (·≤1) true R)
    {a d : O} (ea : (ω:O)^a=a) (ed : (ω:O)^d=d)
    (G : Finset O) (hG : ∀ z∈G,z<a ∧ z<d)
    (X : Finset EpsilonAtom) (j : EpsilonAtom→ℕ)
    (K : Finset O)
    (hK : ∀ z∈K, ∃ x∈X, x.val≤z ∧ z<nextEpsLevel hR x.val 0 ∧
      (z≤multipleSuccessorPower x.val 2 (j x+2) ∨ multipleSuccessorPower x.val 2 (j x+3)≤z))
    (hKs : ∀ z∈K, ∀ x∈(EpsTerm.code z).support,
      (x.val<a ∧ x.val<d) ∨ x=⟨a,ea⟩ ∨ x∈X)
    (bands : ∀ x∈X,a < x.val ∧ x.val < nextEpsLevel hR a 1)
    (brackets : ∀ x∈X,
      multipleSuccessorPower x.val 2 (j x+2) ≤ insideCap hR a 1 x.val ∧
      insideCap hR a 1 x.val < multipleSuccessorPower x.val 2 (j x+3)) :
    ∃ g,EpsilonBandTransport R a d (nextEpsLevel hR d 1) (K∪(G∪canonicalBandDiagram a X j)) g := by
  classical
  let F := K∪(G∪canonicalBandDiagram a X j)
  let b := nextEpsLevel hR a 1
  have N := nextEpsLevel_isLeast hR a 1
  have E : (ω:O)^b=b := level_epsilon 1 N.1.1
  have hF (t : O) (tf : t∈F) : t<b := by
    rcases Finset.mem_union.mp tf with extra|base
    · obtain ⟨x,xX,_,tx,_⟩ := hK t extra
      exact tx.trans_le ((nextEpsLevel_isLeast hR x.val 0).2 ⟨E,(bands x xX).2⟩)
    rcases Finset.mem_union.mp base with old|later
    · exact (hG t old).1.trans N.1.2
    rcases Finset.mem_insert.mp later with rfl|rest
    · exact N.1.2
    obtain ⟨x,xX,tx⟩ := Finset.mem_biUnion.mp rest
    exact canonicalBlock_lt_later (y:=⟨b,E⟩) (bands x xX).2 tx
  have was_old (x : EpsilonAtom) (hx : x∈selectedEpsilonSupport a F) :
      (x.val<a ∧ x.val<d) ∨ x=⟨a,ea⟩ ∨ x∈X := by
    obtain ⟨t,ht,S⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp ht with rfl|ht
    · right
      have H := support_le_selectedEpsilonSupport
        (a:=t) (F:=canonicalBandDiagram t X j) (Finset.mem_insert_self _ _) S
      exact support_in_canonical_diagram ea X j H
    rcases Finset.mem_union.mp ht with extra|base
    · exact hKs t extra x S
    rcases Finset.mem_union.mp base with old|later
    · left
      have le := EpsTerm.atom_le_val (EpsTerm.code t) (EpsTerm.code_valid t) S
      rw [EpsTerm.val_code] at le
      exact ⟨le.trans_lt (hG t old).1,le.trans_lt (hG t old).2⟩
    · exact Or.inr (support_in_canonical_diagram ea X j
        (support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem later) S))
  have old (x : EpsilonAtom) (xF : x∈selectedEpsilonSupport a F) (xa : x.val<a) : x.val<d := by
    rcases was_old x xF with ⟨_,xd⟩|rfl|xX
    · exact xd
    · exact (lt_irrefl _ xa).elim
    · exact (xa.not_ge (bands x xX).1.le).elim
  have can : HasCanonicalFiniteBrackets hR a F := by
    intro i
    let x : EpsilonAtom := i.val.val
    have ax : a<x.val := i.property
    have xm : x∈selectedEpsilonSupport a F := i.val.property
    have xX : x∈X := by
      rcases was_old x xm with ⟨xa,_⟩|ea|xX
      · exact (ax.not_ge xa.le).elim
      · have e : x.val=a := congrArg Subtype.val ea
        exact (ax.ne' e).elim
      · exact xX
    let lo := multipleSuccessorPower x.val 2 (j x+2)
    let hi := multipleSuccessorPower x.val 2 (j x+3)
    have xl : x.val<lo := epsilon_lt_multipleSuccessorPower x.property (by decide) _
    have xh : x.val<hi := epsilon_lt_multipleSuccessorPower x.property (by decide) _
    have Q := brackets x xX
    have loF : lo∈F := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,xX,by simp [canonicalBracketBlock,lo]⟩)))
    have hiF : hi∈F := Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,xX,by simp [canonicalBracketBlock,hi]⟩)))
    refine ⟨j x,?_,?_⟩
    · intro z zF _ zc top
      have lz : lo≤z := top lo loF Q.1
      rcases Finset.mem_union.mp zF with extra|base
      · obtain ⟨y,_,yz,zy,side⟩ := hK z extra
        rcases lt_trichotomy y x with yx|rfl|xy
        · have ce := (nextEpsLevel_isLeast hR y.val 0).2 ⟨x.property,yx⟩
          exact (((zy.trans_le ce).trans xl).not_ge lz).elim
        · exact side.elim (fun L=>le_antisymm L lz)
            (fun U=>((Q.2.trans_le U).not_ge zc).elim)
        · have hy : hi<y.val := power_lt_later_epsilon xy _
          exact ((Q.2.trans (hy.trans_le yz)).not_ge zc).elim
      rcases Finset.mem_union.mp base with zold|zlate
      · exact (((hG z zold).1.trans (ax.trans xl)).not_ge lz).elim
      rcases Finset.mem_insert.mp zlate with rfl|rest
      · exact ((ax.trans xl).not_ge lz).elim
      obtain ⟨y,yX,yz⟩ := Finset.mem_biUnion.mp rest
      rcases lt_trichotomy y x with yx|rfl|xy
      · exact ((canonicalBlock_lt_later yx yz).trans xl).not_ge lz |>.elim
      · simp only [canonicalBracketBlock,Finset.mem_insert,Finset.mem_singleton] at yz
        rcases yz with rfl|rfl|rfl
        · exact (xl.not_ge lz).elim
        · rfl
        · exact (Q.2.not_ge zc).elim
      · have hy : hi<y.val := power_lt_later_epsilon xy _
        exact (Q.2.trans (hy.trans_le (canonicalBlock_above yz))).not_ge zc |>.elim
    · intro z zF _ cz close first
      rcases Finset.mem_union.mp zF with extra|base
      · obtain ⟨y,_,yz,zy,side⟩ := hK z extra
        rcases lt_trichotomy y x with yx|rfl|xy
        · have ce := (nextEpsLevel_isLeast hR y.val 0).2 ⟨x.property,yx⟩
          exact (cz.not_ge ((zy.trans_le ce).le.trans (xl.le.trans Q.1))).elim
        · exact side.elim (fun L=>(cz.not_ge (L.trans Q.1)).elim)
            (fun U=>le_antisymm (first hi hiF Q.2) U)
        · have H : nextEpsLevel hR x.val 0≤y.val :=
            (nextEpsLevel_isLeast hR x.val 0).2 ⟨y.property,xy⟩
          exact (close.not_ge (H.trans yz)).elim
      rcases Finset.mem_union.mp base with zold|zlate
      · exact (cz.not_ge ((hG z zold).1.le.trans (ax.le.trans (xl.le.trans Q.1)))).elim
      rcases Finset.mem_insert.mp zlate with rfl|rest
      · exact (cz.not_ge (ax.le.trans (xl.le.trans Q.1))).elim
      obtain ⟨y,yX,yz⟩ := Finset.mem_biUnion.mp rest
      rcases lt_trichotomy y x with yx|rfl|xy
      · exact (cz.not_ge ((canonicalBlock_lt_later yx yz).le.trans (xl.le.trans Q.1))).elim
      · simp only [canonicalBracketBlock,Finset.mem_insert,Finset.mem_singleton] at yz
        rcases yz with rfl|rfl|rfl
        · exact (cz.not_ge (xl.le.trans Q.1)).elim
        · exact (cz.not_ge Q.1).elim
        · rfl
      · have H : nextEpsLevel hR x.val 0≤y.val :=
          (nextEpsLevel_isLeast hR x.val 0).2 ⟨y.property,xy⟩
        -- A later epsilon contributes no close upper endpoint.
        exact (close.not_ge (H.trans (canonicalBlock_above yz))).elim
  obtain ⟨f,M⟩ := selected_brackets_of_canonical_finite_tests hR ed hF old can
  exact ⟨_,(higherBandCapBrackets_of_selectedAssignment hR 1 ea hF (M.to_selected ea)).to_transport
    hR hF (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))⟩

theorem canonical_band_diagrams_with_old_transfer (hR : presents (·≤1) true R)
    {a d : O} (ea : (ω:O)^a=a) (ed : (ω:O)^d=d)
    (G : Finset O) (hG : ∀ z∈G,z<a ∧ z<d)
    (X : Finset EpsilonAtom) (j : EpsilonAtom→ℕ)
    (bands : ∀ x∈X,a < x.val ∧ x.val < nextEpsLevel hR a 1)
    (brackets : ∀ x∈X,
      multipleSuccessorPower x.val 2 (j x+2) ≤ insideCap hR a 1 x.val ∧
      insideCap hR a 1 x.val < multipleSuccessorPower x.val 2 (j x+3)) :
    ∃ g,EpsilonBandTransport R a d (nextEpsLevel hR d 1) (G∪canonicalBandDiagram a X j) g := by
  simpa only [Finset.empty_union] using canonical_band_diagrams_with_enrichment_transfer
    hR ea ed G hG X j ∅ (by simp) (by simp) bands brackets

theorem canonical_band_diagrams_transfer (hR : presents (·≤1) true R)
    {a d : O} (ea : (ω:O)^a=a) (ed : (ω:O)^d=d)
    (X : Finset EpsilonAtom) (j : EpsilonAtom→ℕ)
    (bands : ∀ x∈X,a < x.val ∧ x.val < nextEpsLevel hR a 1)
    (brackets : ∀ x∈X,
      multipleSuccessorPower x.val 2 (j x+2) ≤ insideCap hR a 1 x.val ∧
      insideCap hR a 1 x.val < multipleSuccessorPower x.val 2 (j x+3)) :
    ∃ g,EpsilonBandTransport R a d (nextEpsLevel hR d 1) (canonicalBandDiagram a X j) g := by
  simpa only [Finset.empty_union] using canonical_band_diagrams_with_old_transfer hR ea ed
    ∅ (by simp) X j bands brackets

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.canonical_band_diagrams_transfer

#print axioms LogicUnity.CrossRepo.canonical_band_diagrams_with_old_transfer

#print axioms LogicUnity.CrossRepo.canonical_band_diagrams_with_enrichment_transfer
