import LogicUnity.CrossRepo.IV6AdmissibleCapSupply

/-!
Test each selected cap bracket when the last epsilon atom of the
endpoint is assigned. Only a bounded chain of earlier sources can
still have a test at this step, regardless of the size of the diagram.
-/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

/-- Every strict link raises the level of the earlier point. -/
theorem interior_reach_chain_card (hR : presents (·≤1) true R)
    {a : O} {n k : ℕ} (S : Finset O)
    (band : ∀ x∈S, a<x ∧ x<nextEpsLevel hR a n)
    (lev : ∀ x∈S, x∈level R k)
    (chain : ∀ x∈S, ∀ y∈S, x<y → R 1 x y) :
    S.card ≤ n-k := by
  induction S using Finset.induction_on_max generalizing k with
  | empty => simp
  | insert z S largest ih =>
    have zm := Finset.mem_insert_self z S
    have kn : k<n := by
      by_contra! nk
      exact (band z zm).2.not_ge ((nextEpsLevel_isLeast hR a n).2
        ⟨level_antitone R nk (lev z zm),(band z zm).1⟩)
    have sub : S⊆insert z S := fun _ h=>Finset.mem_insert_of_mem h
    have raised (x : O) (hx : x∈S) : x∈level R (k+1) :=
      reach_level_raises hR k (largest x hx) (lev z zm)
        (chain x (sub hx) z zm (largest x hx))
    have smaller := ih (fun x hx=>band x (sub hx)) raised
      (fun x hx y hy=>chain x (sub hx) y (sub hy))
    rw [Finset.card_insert_of_notMem (fun h=>(largest z h).false)]
    omega

/-- Before assigning atom u, discard every earlier epsilon source
for which an upper endpoint has already appeared below u. -/
noncomputable def priorBracketSources (hR : presents (·≤1) true R)
    (n : ℕ) (a : O) (F : Finset O) (u : O) : Finset O :=
  F.filter fun x => a<x ∧ x<u ∧ (ω:O)^x=x ∧
    ∀ t∈F, t<u → t ≤ insideCap hR a n x

/-- Only these earlier sources may impose a lower test in u's gap. -/
noncomputable def crossingBracketSources (hR : presents (·≤1) true R)
    (n : ℕ) (a : O) (F : Finset O) (u : O) : Finset O :=
  (priorBracketSources hR n a F u).filter fun x => u ≤ insideCap hR a n x

theorem higher_bracket_source_bounds (hR : presents (·≤1) true R)
    {n : ℕ} {a u : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a n)
    {k : ℕ} (hu : u∈level R k) :
    (priorBracketSources hR n a F u).card ≤ n ∧
    (crossingBracketSources hR n a F u).card ≤ n-(k+1) := by
  let S := priorBracketSources hR n a F u
  let T := crossingBracketSources hR n a F u
  have band (x : O) (hx : x∈S) : a<x ∧ x<nextEpsLevel hR a n :=
    ⟨(Finset.mem_filter.mp hx).2.1,hF x (Finset.mem_filter.mp hx).1⟩
  have cap (x : O) (hx : x∈S) :=
    (insideCap_spec hR a n (band x hx).1 (band x hx).2).2
  have chain (x : O) (hx : x∈S) (y : O) (hy : y∈S) (xy : x<y) : R 1 x y :=
    ((cap x hx).2 y xy.le).mpr ((Finset.mem_filter.mp hx).2.2.2.2 y
      (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.2.1)
  have sub : T⊆S := Finset.filter_subset _ _
  have raised (x : O) (hx : x∈T) : x∈level R (k+1) := by
    have xu := (Finset.mem_filter.mp (sub hx)).2.2.1
    exact reach_level_raises hR k xu hu (((cap x (sub hx)).2 u xu.le).mpr
      (Finset.mem_filter.mp hx).2)
  exact ⟨interior_reach_chain_card hR (k:=0) S band
    (fun _ hx=>(Finset.mem_filter.mp hx).2.2.2.1) chain,
    interior_reach_chain_card hR T (fun x hx=>band x (sub hx)) raised
      (fun x hx y hy=>chain x (sub hx) y (sub hy))⟩

/-- A trial sees only its own ordinary gap. An earlier source can
supply either bracket if it reaches u, and only the first missed
endpoint otherwise. No outgoing cap code is added to the diagram. -/
def higherTrialBrackets (hR : presents (·≤1) true R) (n : ℕ) (a d : O) (F : Finset O)
    (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O) (y : O) : Prop :=
  let u := i.val.val.val
  let H := localTrialAtoms a d F i prev y
  let C := insideCap hR a n
  let D := fun x => insideCap hR d n ((EpsTerm.code x).val H)
  ∀ z∈F, u≤z → z<nextEpsLevel hR u 0 →
    (∀ x∈F, x=u ∨ x∈crossingBracketSources hR n a F u →
      z≤C x → (∀ t∈F, t≤C x → t≤z) → (EpsTerm.code z).val H ≤ D x) ∧
    (∀ x∈F, x=u ∨ x∈priorBracketSources hR n a F u →
      C x<z → (∀ t∈F, C x<t → z≤t) → D x < (EpsTerm.code z).val H)

private theorem endpoint_gap (hR : presents (·≤1) true R)
    {a x z : O} {F : Finset O} (xf : x∈F) (ax : a<x) (ex : (ω:O)^x=x)
    (zf : z∈F) (xz : x≤z) :
    ∃ i : SelectedAbove a F, x ≤ i.val.val.val ∧ i.val.val.val≤z ∧
      z<nextEpsLevel hR i.val.val.val 0 := by
  let E := selectedEpsilonSupport a F
  let X : EpsilonAtom := ⟨x,ex⟩
  have xe : X∈E := by
    apply support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem xf)
    rw [show x=X.val from rfl,EpsTerm.code_eps]
    exact Finset.mem_singleton_self _
  let S := E.filter (fun i=>i.val≤z)
  have xm : X∈S := Finset.mem_filter.mpr ⟨xe,xz⟩
  let u := S.max' ⟨X,xm⟩
  have um := Finset.mem_filter.mp (S.max'_mem ⟨X,xm⟩)
  have xu : x≤u.val := S.le_max' X xm
  refine ⟨⟨⟨u,um.1⟩,ax.trans_le xu⟩,xu,um.2,?_⟩
  apply (epsilon_support_le_iff_below_next hR).mp
  intro v hv
  have vz := EpsTerm.atom_le_val _ (EpsTerm.code_valid z) hv
  rw [EpsTerm.val_code] at vz
  exact S.le_max' v (Finset.mem_filter.mpr
    ⟨support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem zf) hv,vz⟩)

/-- The staged tests are exact for a fixed ordered epsilon assignment. -/
theorem selected_assignment_iff_higher_trials (hR : presents (·≤1) true R)
    {n : ℕ} {a d : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a n)
    {move : {i : EpsilonAtom // i∈selectedEpsilonSupport a F}→O}
    (mono : StrictMono move) (eps : ∀ i,(ω:O)^move i=move i)
    (fixes : ∀ i : {x : EpsilonAtom // x∈selectedEpsilonSupport a F},i.val.val<a → move i=i.val.val)
    (old : ∀ i : {x : EpsilonAtom // x∈selectedEpsilonSupport a F},i.val.val<a → i.val.val<d)
    (anchor : ∀ i : {x : EpsilonAtom // x∈selectedEpsilonSupport a F},i.val.val=a → move i=d)
    (below : ∀ i : {x : EpsilonAtom // x∈selectedEpsilonSupport a F},a ≤ i.val.val → move i<nextEpsLevel hR d n) :
    SelectedEpsilonBracketAssignment hR n a d F move ↔
      ∀ i : SelectedAbove a F,
        higherTrialBrackets hR n a d F i (fun j=>move j.val.val) (move i.val) := by
  let E := selectedEpsilonSupport a F
  let H (i : SelectedAbove a F) :=
    localTrialAtoms a d F i (fun j=>move j.val.val) (move i.val)
  have trial (i : SelectedAbove a F) (z : O) (zf : z∈F) (close : z<nextEpsLevel hR i.val.val.val 0) :
      moveByEpsilon (selectedEpsilonSupport a F) move z=(EpsTerm.code z).val (H i) := by
    have S := support_le_selectedEpsilonSupport (a:=a) (F:=F) (x:=z) (Finset.mem_insert_of_mem zf)
    let full (j : EpsilonAtom) := if h : j∈E then move ⟨j,h⟩ else j.val
    have expand : moveByEpsilon (selectedEpsilonSupport a F) move z=(EpsTerm.code z).val full := by
      rw [moveByEpsilon_apply S,←EpsTerm.val_restrict full _ E S]
      congr 1
      funext j
      simp [full]
    rw [expand]
    apply EpsTerm.val_congr_support
    intro j hj
    have je := S hj
    have ji := (epsilon_support_le_iff_below_next hR).mpr close j hj
    rw [show full j=move ⟨j,je⟩ from dif_pos je]
    unfold H localTrialAtoms
    rcases ji.lt_or_eq with lt|eq
    · rw [dif_neg lt.ne]
      rcases lt_trichotomy j.val a with ha|ha|ha
      · rw [dif_neg (fun e=>ha.not_gt e.2.1),if_neg ha.ne,fixes ⟨j,je⟩ ha]
      · rw [dif_neg (fun e=>ha.not_gt e.2.1),if_pos ha,anchor ⟨j,je⟩ ha]
      · rw [dif_pos ⟨je,ha,lt⟩]
    · have J : j=i.val.val := Subtype.ext eq
      subst j
      rw [dif_pos rfl]
  constructor
  · intro A i z zf _ close
    have basic (x : O) (p : x=i.val.val.val ∨ x∈priorBracketSources hR n a F i.val.val.val) :
        a<x ∧ (ω:O)^x=x ∧ x<nextEpsLevel hR i.val.val.val 0 := by
      rcases p with rfl|px
      · exact ⟨i.property,i.val.val.property,(nextEpsLevel_isLeast hR _ _).1.2⟩
      obtain ⟨_,ax,xu,ex,_⟩ := Finset.mem_filter.mp px
      exact ⟨ax,ex,xu.trans (nextEpsLevel_isLeast hR _ _).1.2⟩
    constructor
    · intro x xf p zc last
      obtain ⟨ax,ex,cx⟩ := basic x (p.imp_right fun h=>(Finset.mem_filter.mp h).1)
      have L := A.epsilon_lower x xf ax ex z zf zc last
      rw [trial i z zf close,trial i x xf cx] at L
      exact L
    · intro x xf p cz first
      obtain ⟨ax,ex,cx⟩ := basic x p
      have U := A.epsilon_upper x xf ax ex z zf cz first
      rw [trial i z zf close,trial i x xf cx] at U
      exact U
  · intro tests
    refine ⟨mono,eps,fixes,old,anchor,below,?_,?_⟩
    · intro x xf ax ex z zf zc last
      have xz := last x xf (insideCap_spec hR a n ax (hF x xf)).2.1
      obtain ⟨i,xu,uz,close⟩ := endpoint_gap hR xf ax ex zf xz
      rw [trial i z zf close,trial i x xf (xz.trans_lt close)]
      refine (tests i z zf uz close).1 x xf ?_ zc last
      rcases xu.eq_or_lt with e|l
      · exact Or.inl e
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨xf,ax,l,ex,fun _ _ tu=>tu.le.trans (uz.trans zc)⟩,uz.trans zc⟩)
    · intro x xf ax ex z zf cz first
      have xz := (insideCap_spec hR a n ax (hF x xf)).2.1.trans cz.le
      obtain ⟨i,xu,uz,close⟩ := endpoint_gap hR xf ax ex zf xz
      rw [trial i z zf close,trial i x xf (xz.trans_lt close)]
      refine (tests i z zf uz close).2 x xf ?_ cz first
      rcases xu.eq_or_lt with e|l
      · exact Or.inl e
      · exact Or.inr (Finset.mem_filter.mpr ⟨xf,ax,l,ex,fun t tf tu=>
          le_of_not_gt (fun ct=>(tu.trans_le uz).not_ge (first t tf ct))⟩)

/-- A policy may reserve space for future crossings. Only histories
following that policy need a continuation. -/
def HigherBracketSupply (hR : presents (·≤1) true R) (n : ℕ) (a d : O) (F : Finset O) : Prop :=
  let B := nextEpsLevel hR d n
  ∃ policy : ∀ i : SelectedAbove a F, ({j : SelectedAbove a F // j < i}→O) → O → Prop,
    let P (i : SelectedAbove a F) prev y :=
      d<y ∧ (ω:O)^y=y ∧ higherTrialBrackets hR n a d F i prev y ∧ policy i prev y
    ∀ i prev, OrderedHistoryValid B P i prev → ∃ y<B, (∀ j,prev j<y) ∧ P i prev y

theorem selected_assignment_of_higher_bracket_supply (hR : presents (·≤1) true R)
    {n : ℕ} {a d : O} {F : Finset O} (ed : (ω:O)^d=d)
    (hF : ∀ x∈F,x<nextEpsLevel hR a n)
    (old : ∀ i∈selectedEpsilonSupport a F,i.val<a → i.val<d)
    (supply : HigherBracketSupply hR n a d F) :
    ∃ move, SelectedEpsilonBracketAssignment hR n a d F move := by
  obtain ⟨policy,ext⟩ := supply
  let I := SelectedAbove a F
  let P (i : SelectedAbove a F) prev y :=
    d<y ∧ (ω:O)^y=y ∧ higherTrialBrackets hR n a d F i prev y ∧ policy i prev y
  obtain ⟨D,Dm,Db,Dp⟩ := ordered_assignment_of_valid_extension (nextEpsLevel hR d n) P ext
  let E := selectedEpsilonSupport a F
  let move (i : {x : EpsilonAtom // x∈E}) : O :=
    if hi : a < i.val.val then D ⟨i,hi⟩ else if i.val.val=a then d else i.val.val
  have nm (i : {x : EpsilonAtom // x∈E}) (h : a < i.val.val) : move i=D ⟨i,h⟩ := dif_pos h
  have am (i : {x : EpsilonAtom // x∈E}) (h : i.val.val=a) : move i=d := by
    unfold move
    rw [dif_neg (by rw [h]; exact lt_irrefl _),if_pos h]
  have om (i : {x : EpsilonAtom // x∈E}) (h : i.val.val < a) : move i=i.val.val := by
    unfold move
    rw [dif_neg h.not_gt,if_neg h.ne]
  have mono : StrictMono move := by
    intro x y xy
    change x.val.val < y.val.val at xy
    rcases lt_trichotomy y.val.val a with yp|ye|ya
    · rw [om x (xy.trans yp),om y yp]
      exact xy
    · rw [om x (xy.trans_eq ye),am y ye]
      exact old x.val x.property (xy.trans_eq ye)
    · rw [nm y ya]
      rcases lt_trichotomy x.val.val a with xp|xe|xa
      · rw [om x xp]
        exact (old x.val x.property xp).trans (Dp ⟨y,ya⟩).1
      · rw [am x xe]
        exact (Dp ⟨y,ya⟩).1
      · rw [nm x xa]
        exact Dm (show (⟨x,xa⟩ : I) < ⟨y,ya⟩ from xy)
  have eps (x : {i : EpsilonAtom // i∈E}) : (ω:O)^move x=move x := by
    rcases lt_trichotomy x.val.val a with xp|xe|xa
    · simpa only [om x xp] using x.val.property
    · rw [am x xe]
      exact ed
    · rw [nm x xa]
      exact (Dp ⟨x,xa⟩).2.1
  have below (x : {i : EpsilonAtom // i∈E}) (hax : a ≤ x.val.val) :
      move x<nextEpsLevel hR d n := by
    rcases hax.eq_or_lt with he|ha
    · rw [am x he.symm]
      exact (nextEpsLevel_isLeast hR d n).1.2
    · rw [nm x ha]
      exact Db ⟨x,ha⟩
  refine ⟨move,(selected_assignment_iff_higher_trials hR hF mono eps om
    (fun i h=>old i.val i.property h) am below).mpr ?_⟩
  intro i
  have hist : (fun j : {j : SelectedAbove a F // j < i}=>move j.val.val) =
      (fun j=>D j.val) := funext fun j=>nm j.val.val j.val.property
  rw [hist,nm i.val i.property]
  exact (Dp i).2.2.1

theorem level_succ_closed_at_of_higher_bracket_supply (hR : presents (·≤1) true R)
    {n : ℕ} {a : O} (ha : a∈level R n)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R (n+1))
    (supply : ∀ F : Finset O, a∈F → (∀ x∈F,x<nextEpsLevel hR a n) → ∀ p<a,
      ∃ d,p<d ∧ d<a ∧ d∈level R (n+1) ∧ HigherBracketSupply hR n a d F) :
    a∈level R (n+1) := by
  apply level_succ_closed_at_of_selected_assignments hR n ha cof
  intro F aF hF p pa
  let E := (selectedEpsilonSupport a F).filter (fun i=>i.val<a)
  let b : O := E.sup Subtype.val
  have ba : b<a := (Finset.sup_lt_iff (epsilon_pos (level_epsilon n ha))).mpr
    (fun i hi=>(Finset.mem_filter.mp hi).2)
  obtain ⟨d,pd,da,dl,S⟩ := supply F aF hF (max p b) (max_lt pa ba)
  have old (i : EpsilonAtom) (ie : i∈selectedEpsilonSupport a F) (ia : i.val<a) : i.val<d :=
    (Finset.le_sup (f:=Subtype.val) (Finset.mem_filter.mpr ⟨ie,ia⟩)).trans_lt
      ((le_max_right _ _).trans_lt pd)
  exact ⟨d,(le_max_left _ _).trans_lt pd,da,dl,
    selected_assignment_of_higher_bracket_supply hR (level_epsilon (n+1) dl) hF old S⟩

/-- Prior sources missing u all have the same first missed selected
endpoint, if any. Their target caps can be computed before choosing y. -/
noncomputable def missedBracketSources (hR : presents (·≤1) true R)
    (n : ℕ) (a : O) (F : Finset O) (u : O) : Finset O :=
  (priorBracketSources hR n a F u).filter fun x => insideCap hR a n x<u

noncomputable def missedBracketCap (hR : presents (·≤1) true R)
    (n : ℕ) (a d : O) (F : Finset O) (i : SelectedAbove a F)
    (prev : {j : SelectedAbove a F // j < i}→O) : O :=
  (missedBracketSources hR n a F i.val.val.val).sup fun x =>
    insideCap hR d n ((EpsTerm.code x).val (localTrialAtoms a d F i prev 0))

/-- For a level-two band this retains the current source, at most
one earlier source, and a single strict comparison to a fixed cap. -/
def compressedHigherTrial (hR : presents (·≤1) true R) (n : ℕ) (a d : O) (F : Finset O)
    (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O) (y : O) : Prop :=
  let u := i.val.val.val
  let H := localTrialAtoms a d F i prev y
  let C := insideCap hR a n
  let D := fun x => insideCap hR d n ((EpsTerm.code x).val H)
  ∀ z∈F, u≤z → z<nextEpsLevel hR u 0 →
    (∀ x∈F, x=u ∨ x∈crossingBracketSources hR n a F u →
      (z≤C x → (∀ t∈F, t≤C x → t≤z) → (EpsTerm.code z).val H ≤ D x) ∧
      (C x<z → (∀ t∈F, C x<t → z≤t) → D x < (EpsTerm.code z).val H)) ∧
    ((missedBracketSources hR n a F u).Nonempty →
      (∀ t∈F, u≤t → z≤t) → missedBracketCap hR n a d F i prev < (EpsTerm.code z).val H)

theorem higher_trial_iff_compressed (hR : presents (·≤1) true R) (n : ℕ) (a d : O)
    (F : Finset O) (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O)
    (y : O) : higherTrialBrackets hR n a d F i prev y ↔
      compressedHigherTrial hR n a d F i prev y := by
  let u := i.val.val.val
  let M := missedBracketSources hR n a F u
  let H := localTrialAtoms a d F i prev y
  let D (x : O) := insideCap hR d n ((EpsTerm.code x).val H)
  let D₀ (x : O) := insideCap hR d n ((EpsTerm.code x).val (localTrialAtoms a d F i prev 0))
  have stable (x : O) (xm : x∈M) : D₀ x=D x := by
    obtain ⟨_,_,xu,ex,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp xm).1
    let X : EpsilonAtom := ⟨x,ex⟩
    unfold D₀ D H
    rw [show x=X.val from rfl,EpsTerm.code_eps]
    simp only [EpsTerm.val,localTrialAtoms,dif_neg (show X.val≠i.val.val.val from xu.ne)]
  constructor
  · intro A z zf uz close
    obtain ⟨lo,hi⟩ := A z zf uz close
    constructor
    · intro x xf p
      exact ⟨lo x xf p,hi x xf (p.imp_right fun h=>(Finset.mem_filter.mp h).1)⟩
    · intro nonempty first
      have upper (x : O) (xm : x∈M) : D₀ x < (EpsTerm.code z).val H := by
        obtain ⟨xp,cx⟩ := Finset.mem_filter.mp xm
        obtain ⟨xf,_,_,_,past⟩ := Finset.mem_filter.mp xp
        rw [stable x xm]
        apply hi x xf (Or.inr xp) (cx.trans_le uz)
        intro t tf ct
        exact first t tf (le_of_not_gt fun tu=>ct.not_ge (past t tf tu))
      obtain ⟨x,xm⟩ := nonempty
      exact (Finset.sup_lt_iff (zero_le.trans_lt (upper x xm))).mpr upper
  · intro A z zf uz close
    obtain ⟨both,first⟩ := A z zf uz close
    refine ⟨fun x xf p=>(both x xf p).1,?_⟩
    intro x xf p cz last
    rcases p with e|xp
    · exact (both x xf (Or.inl e)).2 cz last
    rcases lt_or_ge (insideCap hR a n x) u with cx|uc
    · have xm : x∈M := Finset.mem_filter.mpr ⟨xp,cx⟩
      have L := first ⟨x,xm⟩ (fun t tf ut=>last t tf (cx.trans_le ut))
      change D x < (EpsTerm.code z).val H
      rw [←stable x xm]
      exact (Finset.le_sup (f:=D₀) xm).trans_lt L
    · exact (both x xf (Or.inr (Finset.mem_filter.mpr ⟨xp,uc⟩))).2 cz last

private theorem moved_atom_le (t : EpsTerm EpsilonAtom) (valid : t.Valid Subtype.val)
    (f : EpsilonAtom→O) {i : EpsilonAtom} (hi : i∈t.support) : f i≤t.val f := by
  induction t with
  | zero => cases hi
  | eps j =>
    obtain rfl := Finset.mem_singleton.mp hi
    exact le_rfl
  | node e n r ih ir =>
    rcases Finset.mem_union.mp hi with h|h
    · exact (ih valid.1 h).trans ((right_le_opow _ one_lt_omega0).trans
        (omega_term_ge_head _ valid.2.2.1 _))
    · exact (ir valid.2.1 h).trans le_add_self

private theorem trial_moves_ordinary_gap (hR : presents (·≤1) true R)
    {a d y z : O} {F : Finset O} {i : SelectedAbove a F}
    {prev : {j : SelectedAbove a F // j < i}→O}
    (old : ∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d)
    (dy : d<y) (larger : ∀ j,prev j<y)
    (zf : z∈F) (uz : i.val.val.val≤z) (close : z<nextEpsLevel hR i.val.val.val 0) :
    let v := (EpsTerm.code z).val (localTrialAtoms a d F i prev y)
    y≤v ∧ v<nextEpsLevel hR y 0 := by
  let u := i.val.val
  let H := localTrialAtoms a d F i prev y
  have support := (epsilon_support_le_iff_below_next hR).mpr close
  constructor
  · have occurs : u∈(EpsTerm.code z).support := by
      by_contra absent
      apply uz.not_gt
      have lt := EpsTerm.val_lt_epsilon_of_support u.property _ (EpsTerm.code_valid z)
        (fun j hj=>lt_of_le_of_ne (support j hj) (fun e=>absent ((Subtype.ext e : j=u) ▸ hj)))
      rwa [EpsTerm.val_code] at lt
    have hu : H u=y := dif_pos rfl
    exact hu.symm.le.trans (moved_atom_le _ (EpsTerm.code_valid z) H occurs)
  · have N := (nextEpsLevel_isLeast hR y 0).1
    apply EpsTerm.val_below_epsilon_of_atoms _ N.1
    intro j hj
    have je := support_le_selectedEpsilonSupport (a:=a) (F:=F) (x:=z) (Finset.mem_insert_of_mem zf) hj
    unfold localTrialAtoms
    rcases (support j hj).eq_or_lt with eq|lt
    · rw [dif_pos eq]
      exact N.2
    rw [dif_neg lt.ne]
    by_cases aj : a<j.val
    · rw [dif_pos ⟨je,aj,lt⟩]
      exact (larger _).trans N.2
    rw [dif_neg (fun h=>aj h.2.1)]
    rcases (le_of_not_gt aj).eq_or_lt with e|l
    · rw [if_pos e]
      exact dy.trans N.2
    rw [if_neg l.ne]
    exact (old j je l).trans (dy.trans N.2)

private theorem missed_bracket_cap_lt (hR : presents (·≤1) true R)
    {n : ℕ} {a d : O} {F : Finset O} {i : SelectedAbove a F}
    {prev : {j : SelectedAbove a F // j < i}→O}
    (bounded : ∀ j,prev j<nextEpsLevel hR d n) :
    missedBracketCap hR n a d F i prev < nextEpsLevel hR d n := by
  have pos := epsilon_pos (level_epsilon n (nextEpsLevel_isLeast hR d n).1.1)
  apply (Finset.sup_lt_iff pos).mpr
  intro x xm
  obtain ⟨xf,ax,xu,ex,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp xm).1
  let X : EpsilonAtom := ⟨x,ex⟩
  have xe : X∈selectedEpsilonSupport a F := by
    apply support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem xf)
    rw [show x=X.val from rfl,EpsTerm.code_eps]
    exact Finset.mem_singleton_self _
  let j : {j : SelectedAbove a F // j < i} := ⟨⟨⟨X,xe⟩,ax⟩,xu⟩
  have eval : (EpsTerm.code x).val (localTrialAtoms a d F i prev 0)=prev j := by
    rw [show x=X.val from rfl,EpsTerm.code_eps]
    change localTrialAtoms a d F i prev 0 X=prev j
    unfold localTrialAtoms
    rw [dif_neg (show X.val≠i.val.val.val from xu.ne),dif_pos ⟨xe,ax,xu⟩]
  rw [eval]
  by_cases dy : d<prev j
  · exact (insideCap_spec hR d n dy (bounded j)).1
  · simpa [insideCap,dy] using bounded j

private theorem level_one_gap_covered (hR : presents (·≤1) true R)
    {a u : O} (au : a<u) (ub : u<nextEpsLevel hR a 2) (l : u∈level R 1) :
    nextEpsLevel hR u 0 ≤ insideCap hR a 2 u := by
  obtain ⟨_,b,B,r⟩ := l
  have N := nextEpsLevel_isLeast hR u 0
  exact (B.unique N) ▸ ((insideCap_spec hR a 2 au ub).2.2 _ B.1.2.le).mp r

/-- In a level-two band, every level-one atom has a continuation
above any bounded finite history. The same applies to an atom
that has neither its own tests nor an earlier crossing source. -/
theorem free_level_three_trial (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a 2)
    (old : ∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d)
    (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O)
    (bounded : ∀ j,prev j<nextEpsLevel hR d 2)
    (free : i.val.val.val∈level R 1 ∨
      (i.val.val.val∉F ∧ crossingBracketSources hR 2 a F i.val.val.val=∅)) :
    ∃ y<nextEpsLevel hR d 2, (∀ j,prev j<y) ∧ d<y ∧ y∈level R 1 ∧
      compressedHigherTrial hR 2 a d F i prev y := by
  let u := i.val.val.val
  have none : crossingBracketSources hR 2 a F u=∅ := by
    rcases free with l|no
    · exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
        (higher_bracket_source_bounds hR hF l).2)
    · exact no.2
  have B := (nextEpsLevel_isLeast hR d 2).1
  let b := nextEpsLevel hR d 2
  let q := Finset.univ.sup prev
  have qb : q<b := (Finset.sup_lt_iff (epsilon_pos (level_epsilon 2 B.1))).mpr
    (fun j _=>bounded j)
  obtain ⟨y,yb,high,yl⟩ := level_succ_cofinal hR (n:=1) B.1 _
    (max_lt (max_lt B.2 qb) (missed_bracket_cap_lt hR bounded))
  have dy : d<y := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt high
  have larger (j) : prev j<y := ((Finset.le_sup (f:=prev) (Finset.mem_univ j)).trans
    ((le_max_right _ _).trans (le_max_left _ _))).trans_lt high
  refine ⟨y,yb,larger,dy,yl,?_⟩
  intro z zf uz close
  have gap := trial_moves_ordinary_gap hR old dy larger zf uz close
  constructor
  · intro x xf p
    have eq : x=u := p.resolve_right (by rw [none]; exact Finset.notMem_empty _)
    subst x
    have ul : u∈level R 1 := free.resolve_right (fun H=>H.1 xf)
    have cap := level_one_gap_covered hR i.property (hF u xf) ul
    have yt := level_one_gap_covered hR dy yb yl
    have moved : (EpsTerm.code u).val (localTrialAtoms a d F i prev y)=y := by
      rw [show u=i.val.val.val from rfl,EpsTerm.code_eps]
      exact dif_pos rfl
    refine ⟨fun _ _=>?_,fun cz _=>((close.trans_le cap).not_ge cz.le).elim⟩
    dsimp only
    rw [moved]
    exact gap.2.le.trans yt
  · exact fun _ _=>((le_max_right _ _).trans_lt high).trans_le gap.1

/-- Keep level-one choices at level one so a missed future crossing
cannot be attributed merely to lowering their level. -/
def LevelThreeBracketStep (hR : presents (·≤1) true R) (a d : O) (F : Finset O)
    (i : SelectedAbove a F) (prev : {j : SelectedAbove a F // j < i}→O) (y : O) : Prop :=
  d<y ∧ (ω:O)^y=y ∧ compressedHigherTrial hR 2 a d F i prev y ∧
    (i.val.val.val∈level R 1 → y∈level R 1)

/-- On a finite linear order it suffices that each reachable stage
has some extendible history. Earlier choices may be revised. -/
theorem ordered_assignment_of_stage_extension {I : Type u} [LinearOrder I] [Fintype I]
    (B : O) (P : ∀ i : I, ({j : I // j < i}→O) → O → Prop)
    (ext : ∀ i, (∃ prev, OrderedHistoryValid B P i prev) →
      ∃ prev, OrderedHistoryValid B P i prev ∧ ∃ y<B,(∀ j,prev j<y) ∧ P i prev y) :
    ∃ f : I→O, StrictMono f ∧ (∀ i,f i < B) ∧ ∀ i,P i (fun j=>f j.val) (f i) := by
  let good (f : I→O) (i : I) :=
    f i<B ∧ (∀ j < i, f j<f i) ∧ P i (fun j=>f j.val) (f i)
  have build (S : Finset I) (down : ∀ i∈S,∀ j < i,j∈S) :
      ∃ f,∀ i∈S,good f i := by
    induction S using Finset.induction_on_max with
    | empty => exact ⟨fun _=>0,by simp⟩
    | insert i S lt ih =>
      have before (j : I) (ji : j < i) : j∈S :=
        (Finset.mem_insert.mp (down i (Finset.mem_insert_self _ _) j ji)).resolve_left ji.ne
      obtain ⟨f,H⟩ := ih (fun j hj k kj=>before k (kj.trans (lt j hj)))
      have valid : OrderedHistoryValid B P i (fun j=>f j.val) :=
        ⟨fun _ k jk=>(H k.val (before _ k.property)).2.1 _ jk,
          fun j=>(H j.val (before _ j.property)).1,
          fun j=>(H j.val (before _ j.property)).2.2⟩
      obtain ⟨prev,V,y,yb,larger,ok⟩ := ext i ⟨_,valid⟩
      let g (j : I) := if h : j < i then prev ⟨j,h⟩ else y
      have eq (j : I) (ji : j < i) : g j=prev ⟨j,ji⟩ := dif_pos ji
      refine ⟨g,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · unfold good
        rw [show g j=y from dif_neg (lt_irrefl _),
          show (fun k : {k : I // k < j}=>g k.val)=prev from funext fun k=>eq _ k.property]
        exact ⟨yb,fun k h=>(eq k h).trans_lt (larger _),ok⟩
      · have ji := lt j h
        unfold good
        rw [eq j ji,show (fun k : {k : I // k < j}=>g k.val)=
          (fun k=>prev ⟨k.val,k.property.trans ji⟩) from funext fun k=>eq _ (k.property.trans ji)]
        exact ⟨V.2.1 _,fun k h=>(eq k (h.trans ji)).trans_lt
          (V.1 (show (⟨k,h.trans ji⟩ : {j : I // j < i}) < ⟨j,ji⟩ from h)),V.2.2 ⟨j,ji⟩⟩
  obtain ⟨f,H⟩ := build Finset.univ (fun _ _ _ _=>Finset.mem_univ _)
  exact ⟨f,fun _ j h=>(H j (Finset.mem_univ _)).2.1 _ h,
    fun i=>(H i (Finset.mem_univ _)).1,fun i=>(H i (Finset.mem_univ _)).2.2⟩

def BlockedLevelThreeStage (hR : presents (·≤1) true R) (a d : O) (F : Finset O)
    (i : SelectedAbove a F) : Prop :=
  let B := nextEpsLevel hR d 2
  (∃ prev,OrderedHistoryValid B (LevelThreeBracketStep hR a d F) i prev) ∧
    i.val.val.val∉level R 1 ∧
    (i.val.val.val∈F ∨ (crossingBracketSources hR 2 a F i.val.val.val).Nonempty) ∧
    (crossingBracketSources hR 2 a F i.val.val.val).card≤1 ∧
    ∀ prev, OrderedHistoryValid B (LevelThreeBracketStep hR a d F) i prev →
      ¬∃ y<B, (∀ j,prev j<y) ∧ d<y ∧ (ω:O)^y=y ∧ compressedHigherTrial hR 2 a d F i prev y

def BlockedLevelThreeTrial (hR : presents (·≤1) true R) (a d : O) (F : Finset O) : Prop :=
  ∃ i : SelectedAbove a F, BlockedLevelThreeStage hR a d F i

theorem higher_bracket_supply_of_no_block (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a 2)
    (old : ∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d)
    (ok : ¬BlockedLevelThreeTrial hR a d F) : HigherBracketSupply hR 2 a d F := by
  let P := LevelThreeBracketStep hR a d F
  let B := nextEpsLevel hR d 2
  have ext (i : SelectedAbove a F) (ready : ∃ prev,OrderedHistoryValid B P i prev) :
      ∃ prev, OrderedHistoryValid B P i prev ∧ ∃ y<B,(∀ j,prev j<y) ∧ P i prev y := by
    let u := i.val.val.val
    by_cases free : u∈level R 1 ∨ (u∉F ∧ crossingBracketSources hR 2 a F u=∅)
    · obtain ⟨prev,past⟩ := ready
      obtain ⟨y,yb,larger,dy,yl,T⟩ := free_level_three_trial hR hF old i prev past.2.1 free
      exact ⟨prev,past,y,yb,larger,dy,level_epsilon 1 yl,T,fun _=>yl⟩
    have low : u∉level R 1 := fun h=>free (Or.inl h)
    have active : u∈F ∨ (crossingBracketSources hR 2 a F u).Nonempty := by
      by_cases uf : u∈F
      · exact Or.inl uf
      exact Or.inr (Finset.nonempty_iff_ne_empty.mpr fun h=>free (Or.inr ⟨uf,h⟩))
    have width := (higher_bracket_source_bounds hR hF
      (show u∈level R 0 from i.val.val.property)).2
    by_contra no
    apply ok
    refine ⟨i,ready,low,active,width,?_⟩
    rintro prev past ⟨y,yb,larger,dy,ye,T⟩
    exact no ⟨prev,past,y,yb,larger,dy,ye,T,fun L=>(low L).elim⟩
  obtain ⟨f,mono,bound,steps⟩ := ordered_assignment_of_stage_extension B P ext
  refine ⟨fun i _ y=>y=f i,?_⟩
  intro _ i prev valid
  have eq : prev=(fun j=>f j.val) := funext fun j=>(valid.2.2 j).2.2.2
  rw [eq]
  exact ⟨f i,bound i,fun j=>mono j.property,(steps i).1,(steps i).2.1,
    (higher_trial_iff_compressed hR 2 a d F i _ _).mpr (steps i).2.2.1,rfl⟩

/-- For every sufficiently high level-three target, one fixed finite
diagram has a reachable stage where all legal histories are blocked.
The stage may depend on the target. -/
theorem level_three_failure_requires_blocked_trial (hR : presents (·≤1) true R)
    {a : O} (ha : a∈level R 2)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R 3) (fail : a∉level R 3) :
    ∃ F : Finset O, a∈F ∧ (∀ x∈F,x<nextEpsLevel hR a 2) ∧
      (∀ x∈F,a<x → (ω:O)^x=x → x∉level R 1 → insideCap hR a 2 x∈F) ∧ ∃ p<a,
      ∀ d,p<d → d<a → d∈level R 3 →
        (∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d) ∧
        BlockedLevelThreeTrial hR a d F := by
  by_contra no
  apply fail
  apply level_succ_closed_at_of_cap_brackets hR 2 ha cof
  intro G aG hG p pa
  let S := G.filter fun x=>a<x ∧ (ω:O)^x=x ∧ x∉level R 1
  let F := G ∪ S.image (insideCap hR a 2)
  have sub : G⊆F := Finset.subset_union_left
  have hF (x : O) (xf : x∈F) : x<nextEpsLevel hR a 2 := by
    rcases Finset.mem_union.mp xf with h|h
    · exact hG x h
    obtain ⟨y,ys,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨yg,ay,_⟩ := Finset.mem_filter.mp ys
    exact (insideCap_spec hR a 2 ay (hG y yg)).1
  have closed (x : O) (xf : x∈F) (ax : a<x) (ex : (ω:O)^x=x) (low : x∉level R 1) :
      insideCap hR a 2 x∈F := by
    have xg : x∈G := by
      rcases Finset.mem_union.mp xf with h|h
      · exact h
      obtain ⟨y,ys,e⟩ := Finset.mem_image.mp h
      obtain ⟨yg,ay,_,yl⟩ := Finset.mem_filter.mp ys
      have C := (insideCap_spec hR a 2 ay (hG y yg)).2
      rcases (C.1.trans e.le).eq_or_lt with eq|lt
      · exact eq ▸ yg
      · exact (yl (reach_level_raises hR 0 lt ex ((C.2 x lt.le).mpr e.ge))).elim
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨xg,ax,ex,low⟩))
  let E := (selectedEpsilonSupport a F).filter (fun i=>i.val<a)
  let b := E.sup Subtype.val
  have ba : b<a := (Finset.sup_lt_iff (epsilon_pos (level_epsilon 2 ha))).mpr
    (fun i hi=>(Finset.mem_filter.mp hi).2)
  by_contra none
  apply no
  refine ⟨F,sub aG,hF,closed,max p b,max_lt pa ba,?_⟩
  intro d pd da dl
  have old (i : EpsilonAtom) (ie : i∈selectedEpsilonSupport a F) (ia : i.val<a) : i.val<d :=
    (Finset.le_sup (f:=Subtype.val) (Finset.mem_filter.mpr ⟨ie,ia⟩)).trans_lt
      ((le_max_right _ _).trans_lt pd)
  refine ⟨old,?_⟩
  by_contra ok
  obtain ⟨move,A⟩ := selected_assignment_of_higher_bracket_supply hR
    (level_epsilon 3 dl) hF old (higher_bracket_supply_of_no_block hR hF old ok)
  have T := higherBandCapBrackets_of_selectedAssignment hR 2 (level_epsilon 2 ha) hF A
  refine none ⟨d,moveByEpsilon _ move,(le_max_left _ _).trans_lt pd,da,dl,
    fun x hx=>T.old x (sub hx),fun x hx=>T.new x (sub hx),T.anchor,
    fun x hx y hy=>T.order x (sub hx) y (sub hy),
    fun x hx y hy z hz=>T.add x (sub hx) y (sub hy) z (sub hz),?_,?_⟩
  · intro x hx ax y hy yc _
    exact (T.compares hR (sub hx) (sub hy) ax).mp yc
  · intro x hx ax y hy cy _
    exact lt_of_not_ge fun h=>cy.not_ge ((T.compares hR (sub hx) (sub hy) ax).mpr h)

/-- The stage can be fixed on a cofinal set of targets. -/
theorem level_three_failure_fixed_stage_cofinally (hR : presents (·≤1) true R)
    {a : O} (ha : a∈level R 2)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R 3) (fail : a∉level R 3) :
    ∃ F : Finset O, a∈F ∧ (∀ x∈F,x<nextEpsLevel hR a 2) ∧
      (∀ x∈F,a<x → (ω:O)^x=x → x∉level R 1 → insideCap hR a 2 x∈F) ∧
      ∃ i : SelectedAbove a F, ∀ p<a, ∃ d<a, p<d ∧ d∈level R 3 ∧
        (∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d) ∧
        BlockedLevelThreeStage hR a d F i := by
  obtain ⟨F,aF,hF,closed,q,qa,all⟩ := level_three_failure_requires_blocked_trial hR ha cof fail
  refine ⟨F,aF,hF,closed,?_⟩
  by_contra! none
  choose p pa miss using none
  have bound : Finset.univ.sup p<a :=
    (Finset.sup_lt_iff (epsilon_pos (level_epsilon 2 ha))).mpr (fun i _=>pa i)
  obtain ⟨d,da,high,dl⟩ := cof _ (max_lt qa bound)
  obtain ⟨old,i,block⟩ := all d ((le_max_left _ _).trans_lt high) da dl
  have pd := (Finset.le_sup (f:=p) (Finset.mem_univ i)).trans_lt
    ((le_max_right _ _).trans_lt high)
  exact miss i d da pd dl old block

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.interior_reach_chain_card
#print axioms LogicUnity.CrossRepo.higher_bracket_source_bounds
#print axioms LogicUnity.CrossRepo.selected_assignment_iff_higher_trials
#print axioms LogicUnity.CrossRepo.higher_trial_iff_compressed
#print axioms LogicUnity.CrossRepo.level_succ_closed_at_of_higher_bracket_supply
#print axioms LogicUnity.CrossRepo.ordered_assignment_of_stage_extension
#print axioms LogicUnity.CrossRepo.free_level_three_trial
#print axioms LogicUnity.CrossRepo.level_three_failure_requires_blocked_trial
#print axioms LogicUnity.CrossRepo.level_three_failure_fixed_stage_cofinally
