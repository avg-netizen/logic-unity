import LogicUnity.CrossRepo.EffectiveEpsilonAlphabet

/-! One exact, effective transfinite step beyond the natural-index
epsilon alphabet. The alphabet of the outer grammar is itself the
certified first-band normal form, with executable ordering. -/
namespace LogicUnity.CrossRepo.EffectiveTransfiniteEpsilon
open Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal

private abbrev O := Ordinal.{0}
abbrev Index := {i : EffectiveEpsilonCore.Code // i.Valid EffectiveEpsilonCore.atomVal}
noncomputable abbrev indexVal (i : Index) : O := EffectiveEpsilonCore.eval i.1

theorem index_inj : Function.Injective indexVal := by
  intro i j e
  exact Subtype.ext ((EpsTerm.compare_valid EffectiveEpsilonCore.mono_atoms EffectiveEpsilonCore.eps_atoms _ _ i.2 j.2).2.mp e)

/-- The propositions are Boolean comparisons of actual syntax, not
undecidable ordinal comparisons with a classical instance. -/
instance : LinearOrder Index where
  le i j := EffectiveEpsilonCore.leCode i.1 j.1=true
  lt i j := EffectiveEpsilonCore.less i.1 j.1=true
  le_refl i := (EffectiveEpsilonCore.leCode_eval i.2 i.2).mpr le_rfl
  le_trans i j k u v := (EffectiveEpsilonCore.leCode_eval i.2 k.2).mpr
    (((EffectiveEpsilonCore.leCode_eval i.2 j.2).mp u).trans ((EffectiveEpsilonCore.leCode_eval j.2 k.2).mp v))
  le_antisymm i j u v := index_inj (le_antisymm ((EffectiveEpsilonCore.leCode_eval i.2 j.2).mp u) ((EffectiveEpsilonCore.leCode_eval j.2 i.2).mp v))
  lt_iff_le_not_ge i j := (EffectiveEpsilonCore.less_eval i.2 j.2).trans
    ((lt_iff_le_not_ge (a:=indexVal i) (b:=indexVal j)).trans
      (and_congr (EffectiveEpsilonCore.leCode_eval i.2 j.2).symm (EffectiveEpsilonCore.leCode_eval j.2 i.2).not.symm))
  le_total i j := (le_total (indexVal i) (indexVal j)).imp
    (EffectiveEpsilonCore.leCode_eval i.2 j.2).mpr (EffectiveEpsilonCore.leCode_eval j.2 i.2).mpr
  toDecidableLE i j := inferInstanceAs (Decidable (EffectiveEpsilonCore.leCode i.1 j.1=true))
  toDecidableLT i j := inferInstanceAs (Decidable (EffectiveEpsilonCore.less i.1 j.1=true))

abbrev Code := EpsTerm Index
noncomputable def atomVal (i : Index) : O := ε_ (indexVal i)
noncomputable abbrev eval (t : Code) : O := t.val atomVal

local notation "ev" => EpsTerm.val atomVal

theorem mono_atoms : StrictMono atomVal :=
  fun a b h=>(isNormal_veblen 1).strictMono ((EffectiveEpsilonCore.less_eval a.2 b.2).mp h)

theorem eps_atoms (a : Index) : ω^atomVal a=atomVal a := omega0_opow_epsilon (indexVal a)

noncomputable def segmentTop : O := ε_ EffectiveEpsilonCore.segmentTop

theorem eval_below_top {t : Code} (h : t.Valid atomVal) : ev t<segmentTop :=
  EpsilonAlphabet.eval_below_fixed (omega0_opow_epsilon EffectiveEpsilonCore.segmentTop)
    (fun a=>(isNormal_veblen 1).strictMono (EffectiveEpsilonCore.eval_below_top a.2)) h

theorem represent_below_top (x : O) (small : x<segmentTop) :
    ∃ t : Code,t.Valid atomVal ∧ ev t=x := by
  apply EpsilonAlphabet.represent_from_atoms eps_atoms segmentTop x small
  intro y below fix
  obtain ⟨i,eq⟩ := epsilon_in_range fix
  have low : i<EffectiveEpsilonCore.segmentTop := (isNormal_veblen 1).strictMono.lt_iff_lt.mp (eq.symm ▸ below)
  obtain ⟨t,h,e⟩ := EffectiveEpsilonCore.represent_below_top i low
  refine ⟨⟨t,h⟩,?_⟩
  change ε_ (EffectiveEpsilonCore.eval t)=y
  rw [e]
  exact eq

def natIndex (n : ℕ) : Index :=
  if z : n=0 then ⟨.zero,trivial⟩ else
    ⟨.node .zero n .zero,⟨trivial,trivial,Nat.pos_of_ne_zero z,by simp [EpsTerm.val],by simp [EpsTerm.IsAtom]⟩⟩

theorem natIndex_eval (n : ℕ) : indexVal (natIndex n)=n := by
  unfold natIndex
  split
  · next h => subst n; rfl
  · change (ω : O)^(0:O)*(n:O)+0=(n:O)
    rw [opow_zero,one_mul,add_zero]

def liftBase : EffectiveEpsilonCore.Code→Code
  | .zero=>.zero
  | .eps n=>.eps (natIndex n)
  | .node e k r=>.node (liftBase e) k (liftBase r)

theorem liftBase_atom (t : EffectiveEpsilonCore.Code) : (liftBase t).IsAtom ↔ t.IsAtom := by cases t <;> rfl

theorem liftBase_spec (t : EffectiveEpsilonCore.Code) (h : t.Valid EffectiveEpsilonCore.atomVal) :
    (liftBase t).Valid atomVal ∧ ev (liftBase t)=EffectiveEpsilonCore.eval t := by
  induction t with
  | zero => exact ⟨trivial,rfl⟩
  | eps n => exact ⟨trivial,by simp only [liftBase,EpsTerm.val,atomVal,natIndex_eval,EffectiveEpsilonCore.atomVal]⟩
  | node e n r ihE ihR =>
    obtain ⟨hE,eE⟩ := ihE h.1
    obtain ⟨hR,eR⟩ := ihR h.2.1
    have tail : ev (liftBase r)<ω^ev (liftBase e) := by
      rw [eE,eR]
      exact h.2.2.2.1
    have nonsingle : ¬((liftBase e).IsAtom ∧ n=1 ∧ liftBase r=.zero) := by
      rintro ⟨ea,en,er⟩
      have r0 : r=.zero := by
        cases r with
        | zero => rfl
        | eps i => simp [liftBase] at er
        | node a b c => simp [liftBase] at er
      exact h.2.2.2.2 ⟨(liftBase_atom e).mp ea,en,r0⟩
    have w : (liftBase (.node e n r)).Valid atomVal := ⟨hE,hR,h.2.2.1,tail,nonsingle⟩
    refine ⟨w,?_⟩
    simp only [liftBase,EpsTerm.val]
    change ω^ev (liftBase e)*n+ev (liftBase r)=ω^EffectiveEpsilonCore.eval e*n+EffectiveEpsilonCore.eval r
    rw [eE,eR]

def cap : Code→Code
  | .zero=>.zero
  | .eps i => EpsilonAlphabet.plus (EpsilonAlphabet.plus (.eps i) (.eps i)) (liftBase (EffectiveEpsilonCore.finalExponent i.1))
  | .node e n r => if n=1 ∧ r=.zero ∧ e≠.zero then EpsilonAlphabet.plus (.node e n r) (EpsilonAlphabet.finalExponent e) else .node e n r

theorem kth_tail_valid (i : Index) : (EffectiveEpsilonCore.finalExponent i.1).Valid EffectiveEpsilonCore.atomVal := by
  by_cases z : i.1=.zero
  · rw [z]
    exact trivial
  have info := EpsTerm.trailingCode_spec EffectiveEpsilonCore.eps_atoms _ i.2
    (EpsTerm.val_pos_of_ne_zero EffectiveEpsilonCore.eps_atoms i.2 z)
  exact (EffectiveEpsilonCore.finalExponent_eq i.1).symm ▸ info.1

theorem cap_valid {t : Code} (h : t.Valid atomVal) : (cap t).Valid atomVal := by
  cases t with
  | zero => exact trivial
  | eps i =>
    exact (EpsilonAlphabet.plus_spec mono_atoms eps_atoms _ _
      (EpsilonAlphabet.plus_spec mono_atoms eps_atoms _ _ h h).1 (liftBase_spec _ (kth_tail_valid i)).1).1
  | node e n r =>
    rw [cap]
    split
    next active =>
      have b := EpsTerm.trailingCode_spec eps_atoms e h.1
        (EpsTerm.val_pos_of_ne_zero eps_atoms h.1 active.2.2)
      exact (EpsilonAlphabet.plus_spec mono_atoms eps_atoms _ _ h ((EpsilonAlphabet.finalExponent_eq e).symm ▸ b.1)).1
    exact h

theorem cap_eps (i : Index) : ev (cap (.eps i))=EffectiveIndexedCaps.indexedCap (indexVal i) := by
  have h : (EpsTerm.eps i).Valid atomVal := trivial
  have twice := EpsilonAlphabet.plus_spec mono_atoms eps_atoms _ _ h h
  have offset := liftBase_spec _ (kth_tail_valid i)
  rw [cap,(EpsilonAlphabet.plus_spec mono_atoms eps_atoms _ _ twice.1 offset.1).2,twice.2,offset.2,
    EffectiveIndexedCaps.indexedCap]
  change (ε_ (indexVal i))+(ε_ (indexVal i))+EffectiveEpsilonCore.eval (EffectiveEpsilonCore.finalExponent i.1)=_
  by_cases zero : i.1=.zero
  · have sem : indexVal i=0 := (EpsTerm.val_zero_iff EffectiveEpsilonCore.eps_atoms i.2).mpr zero
    rw [if_pos sem]
    have e : EffectiveEpsilonCore.eval (EffectiveEpsilonCore.finalExponent i.1)=0 := by rw [zero];rfl
    rw [e,add_zero]
  have nonzero : indexVal i≠0 := fun eq=>zero ((EpsTerm.val_zero_iff EffectiveEpsilonCore.eps_atoms i.2).mp eq)
  have tailEq : EffectiveEpsilonCore.eval i.1.trailingCode=trailingPower (indexVal i) :=
    (EpsTerm.trailingCode_spec EffectiveEpsilonCore.eps_atoms _ i.2 (pos_of_ne_zero nonzero)).2
  rw [if_neg nonzero,EffectiveEpsilonCore.finalExponent_eq,tailEq]

theorem cap_non_atom {t : Code} (ok : t.Valid atomVal) (non : ¬t.IsAtom) :
    ev (cap t)=nonEpsilonCap (ev t) := by
  cases t with
  | eps i => exact (non trivial).elim
  | zero =>
    change 0=nonEpsilonCap 0
    unfold nonEpsilonCap
    rw [dif_neg (fun ⟨u,_,e⟩=>(opow_ne_zero u omega0_ne_zero) e.symm)]
  | node e n r =>
    rw [EpsTerm.node_cap_spec eps_atoms ok,cap]
    split
    next h =>
      have tailCert := EpsTerm.trailingCode_spec eps_atoms e ok.1
        (EpsTerm.val_pos_of_ne_zero eps_atoms ok.1 h.2.2)
      rw [(EpsilonAlphabet.plus_spec mono_atoms eps_atoms _ _ ok ((EpsilonAlphabet.finalExponent_eq e).symm ▸ tailCert.1)).2,EpsilonAlphabet.finalExponent_eq]
    rfl

def rowOne (x y : Code) : Bool := EpsilonAlphabet.leCode x y && EpsilonAlphabet.leCode y (cap x)

theorem rowOne_spec {R : Rows} (hR : presents (·≤1) true R)
    {x y : Code} (hx : x.Valid atomVal) (hy : y.Valid atomVal) :
    rowOne x y=true ↔ R 1 (ev x) (ev y) := by
  rw [rowOne,Bool.and_eq_true,EpsilonAlphabet.leCode_eval mono_atoms eps_atoms hx hy,
    EpsilonAlphabet.leCode_eval mono_atoms eps_atoms hy (cap_valid hx)]
  cases x with
  | eps i =>
    rw [cap_eps]
    exact (EffectiveIndexedCaps.exact_cap_for_coded_index hR i.2 (ev y)).symm
  | zero =>
    rw [cap_non_atom hx (by simp [EpsTerm.IsAtom])]
    exact (rowOne_iff_nonEpsilonCap hR
      (fun h=>(show ¬(.zero : Code).IsAtom from by simp [EpsTerm.IsAtom])
        ((EpsTerm.isAtom_iff_epsilon eps_atoms _ hx).mpr h))).symm
  | node e n r =>
    rw [cap_non_atom hx (by simp [EpsTerm.IsAtom])]
    exact (rowOne_iff_nonEpsilonCap hR
      (fun h=>(show ¬(EpsTerm.node e n r : Code).IsAtom from by simp [EpsTerm.IsAtom])
        ((EpsTerm.isAtom_iff_epsilon eps_atoms _ hx).mpr h))).symm

def indexPool (n : ℕ) : List Index :=
  (EffectiveEpsilonCore.window n).attach.map fun q=>
    ⟨q.1,(EffectiveEpsilonCore.mem_window.mp q.2).2⟩

theorem eventual_index (i : Index) : ∃ n,i∈indexPool n := by
  obtain ⟨n,m⟩ := EffectiveEpsilonCore.eventual_code i.1 i.2
  exact ⟨n,List.mem_map.mpr ⟨⟨i.1,m⟩,List.mem_attach _ _,Subtype.ext rfl⟩⟩

def syntaxPool : ℕ → List Code
  | 0=>[.zero]
  | n+1=> let P := syntaxPool n
    P++(indexPool n).map EpsTerm.eps++P.flatMap (fun e=>(List.range (n+1)).flatMap
      (fun k=>P.map (fun r=>.node e (k+1) r)))

def window (n : ℕ) : List Code := (syntaxPool n).filter EpsilonAlphabet.valid

theorem mem_window {n : ℕ} {t : Code} :
    t∈window n ↔ t∈syntaxPool n ∧ t.Valid atomVal := by
  rw [window,List.mem_filter,EpsilonAlphabet.valid_iff mono_atoms eps_atoms]

theorem syntax_mono {n m : ℕ} (h : n≤m) : syntaxPool n⊆syntaxPool m := by
  induction m generalizing n with
  | zero =>
    have e : n=0 := by omega
    subst n
    exact fun _ e=>e
  | succ m ih =>
    rcases h.eq_or_lt with rfl|lt
    · exact fun _ e=>e
    intro t mt
    rw [syntaxPool]
    exact List.mem_append_left _ (List.mem_append_left _ (ih (by omega) mt))

theorem eventual_code (t : Code) (h : t.Valid atomVal) : ∃ n,t∈window n := by
  have enumerate : ∃ n,t∈syntaxPool n := by
    induction t with
    | zero => exact ⟨0,by simp [syntaxPool]⟩
    | eps a =>
      obtain ⟨n,m⟩ := eventual_index a
      refine ⟨n+1,?_⟩
      rw [syntaxPool]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))
    | node e k r ihE ihR =>
      obtain ⟨i,mi⟩ := ihE h.1
      obtain ⟨j,mj⟩ := ihR h.2.1
      let n := max i (max j k)
      have ei : e∈syntaxPool n := syntax_mono (by unfold n;omega) mi
      have ri : r∈syntaxPool n := syntax_mono (by unfold n;omega) mj
      have kpos := h.2.2.1
      refine ⟨n+1,?_⟩
      rw [syntaxPool]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      have kn : k≤n := by unfold n;omega
      refine ⟨e,ei,List.mem_flatMap.mpr ⟨k-1,List.mem_range.mpr (by omega),?_⟩⟩
      exact List.mem_map.mpr ⟨r,ri,congrArg (fun c=>EpsTerm.node e c r) (by omega)⟩
  obtain ⟨n,m⟩ := enumerate
  exact ⟨n,mem_window.mpr ⟨m,h⟩⟩

theorem window_covers (a : O) (small : a<segmentTop) :
    ∃ t n, (∀ m≥n,t∈window m) ∧ ev t=a := by
  obtain ⟨t,ok,e⟩ := represent_below_top a small
  obtain ⟨n,mt⟩ := eventual_code t ok
  exact ⟨t,n,fun m mn=>mem_window.mpr ⟨syntax_mono mn (mem_window.mp mt).1,ok⟩,e⟩

theorem eventual_signed_diagram {R : Rows} (hR : presents (·≤1) true R)
    {k : ℕ} (a : Fin k→O) (inside : ∀ i,a i<segmentTop) :
    ∃ (n : ℕ) (t : Fin k→Code),
      (∀ m≥n,∀ i,t i∈window m) ∧ (∀ i,ev (t i)=a i) ∧
      (∀ i j,EpsilonAlphabet.leCode (t i) (t j)=true ↔ a i≤a j) ∧
      (∀ i j,rowOne (t i) (t j)=true ↔ R 1 (a i) (a j)) ∧
      (∀ i j l,EpsilonAlphabet.addBit (t i) (t j) (t l)=true ↔ a i+a j=a l) := by
  choose t width giv eq using fun i=>window_covers (a i) (inside i)
  let n := Finset.univ.sup width
  have all (m : ℕ) (h : n≤m) (i : Fin k) : t i∈window m :=
    giv i m ((Finset.le_sup (Finset.mem_univ i)).trans h)
  have ok (i : Fin k) : (t i).Valid atomVal := (mem_window.mp (all n le_rfl i)).2
  refine ⟨n,t,all,eq,?_,?_,?_⟩
  · intro i j
    exact (EpsilonAlphabet.leCode_eval mono_atoms eps_atoms (ok i) (ok j)).trans (by rw [eq,eq])
  · intro i j
    exact (rowOne_spec hR (ok i) (ok j)).trans (by rw [eq,eq])
  intro i j l
  exact (EpsilonAlphabet.addBit_eval mono_atoms eps_atoms (ok i) (ok j) (ok l)).trans (by rw [eq,eq,eq])

#print axioms eventual_signed_diagram
#print axioms rowOne_spec
#print axioms represent_below_top
end LogicUnity.CrossRepo.EffectiveTransfiniteEpsilon
