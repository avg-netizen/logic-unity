import LogicUnity.Lanes.AstraA7.UniformShift
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- An arbitrary strictly increasing assignment to 0,1 and a translation from 2. -/
structure Assignment (d : ℕ) (f : ℕ → ℕ) : Prop where
  mono : StrictMono f
  up : ∀ x,2≤x → f x=x+d

theorem assignment (hb : h<b) (bc : b<c) : Assignment (c-2) (rename h b c) := by
  constructor
  · intro x y lt
    change x<y at lt
    unfold rename
    split_ifs <;> omega
  intro x hx
  unfold rename
  split_ifs <;> omega

theorem mapped (L : Row) (f : ℕ → ℕ) (z : i<L.length) :
    (L.map f).getD i 0=f (L.getD i 0) := by
  rw [List.getD_eq_getElem _ _ z,List.getD_eq_getElem _ _ (by simpa),List.getElem_map]

theorem ending (L : Row) (f : ℕ → ℕ) (p : 0< i) (z : i≤L.length) :
    fromEnd (L.map f) i=f (fromEnd L i) := by
  rw [fromEnd,List.length_map,mapped _ _ (by omega)];rfl

theorem index_map (L : Row) (inj : Function.Injective f) (x) :
    (L.map f).idxOf (f x)=L.idxOf x := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    by_cases e : y=x
    · subst y;simp
    simp only [List.map_cons,List.idxOf_cons_ne _ e,List.idxOf_cons_ne _ (inj.ne e),ih]

theorem Assignment.entry (A : Assignment d f) (u : RowAt i t) (lo : 2≤cutLo t) (x) :
    apEntry (t.1.map f) t.2 (f x)=(apEntry t.1 t.2 x).map f := by
  have sz := u.step_fits
  have inc := A.mono
  have bd := cuts u
  have mem : f x ∈ t.1.map f ↔ x∈t.1 := by simp [inc.injective.eq_iff]
  have head : (t.1.map f).headD 0=f (t.1.headD 0) := by
    rw [head_getD,head_getD,mapped _ _ (by omega)]
  unfold cutLo at lo
  unfold cutLo cutHi at bd
  unfold apEntry
  rw [ending _ _ (by omega) (by omega),head,ending _ _ (by omega) sz,
    ending _ _ (by omega) (by omega)]
  simp only [inc.lt_iff_lt,mem,index_map _ inc.injective]
  split_ifs <;> try rfl
  · have l : t.1.idxOf x<t.1.length-(t.2+2) := by
      have e := List.idxOf_lt_length_of_mem (show x∈t.1 by assumption)
      have q : x<fromEnd t.1 (t.2+2) := by assumption
      rw [fromEnd,List.getD_eq_getElem _ _ (by omega)] at q
      by_contra! le
      rcases le.eq_or_lt with eq|lt
      · simp only [eq,List.getElem_idxOf] at q;omega
      have w := List.pairwise_iff_getElem.mp u.increasing _ _ (by omega) e lt
      rw [List.getElem_idxOf] at w
      omega
    rw [mapped _ _ (by omega)];rfl
  · rw [u.own,A.up i (by omega),A.up x (by omega),A.up _ lo,Option.map_some,A.up _ (by omega)]
    congr 1;omega

theorem Assignment.span (A : Assignment d f) (v : Valid U) (u : RowAt i t)
    (lo : 2≤cutLo t) (ad : V.length=d+1) :
    spanRows (V++tr f (U.drop 1)) (mapRow f t)=tr f (spanRows U t) := by
  have sz := u.step_fits
  have bd := cuts u
  have l : cutLo (mapRow f t)=cutLo t+d :=
    (ending t.1 f (i:=t.2+2) (by omega) sz).trans (A.up _ lo)
  have z : cutHi (mapRow f t)=cutHi t+d :=
    (ending t.1 f (i:=t.2+1) (by omega) (by omega)).trans (A.up (cutHi t) (by omega))
  have := v.base_len
  rw [spanRows,l,z,List.drop_append,List.drop_of_length_le (by omega),List.nil_append,
    show cutLo t+d-1-V.length=cutLo t-2 by omega,Nat.add_sub_add_right]
  simp only [tr,spanRows,List.map_take,List.map_drop,List.drop_drop]
  rw [show 1+(cutLo t-2)=cutLo t-1 by omega]

theorem Assignment.copy (A : Assignment d f) (v : Valid (U++[t])) (vu : Valid U)
    (lo : 2≤cutLo t) (ad : V.length=d+1)
    (w : Valid (V++tr f (U.drop 1)++[mapRow f t])) (wv : Valid (V++tr f (U.drop 1)))
    (ok : copied (V++tr f (U.drop 1)++[mapRow f t])≠none) :
    ∃ B,copied (U++[t])=some (U++B) ∧
      copied (V++tr f (U.drop 1)++[mapRow f t])=some (V++tr f (U.drop 1)++tr f B) := by
  have u := rowAt_last v
  have l : 1≤cutLo (mapRow f t) := by
    rw [Five.map_cut u,A.up _ lo];omega
  have s := A.span vu u lo ad
  have fit := Five.fits_of_copy w wv l ok
  rw [s] at fit
  have fit' : Fits t (spanRows U t) := by
    intro r hr x hx
    obtain ⟨z,e⟩ := fit (mapRow f r) (List.mem_map_of_mem hr) (f x) (List.mem_map_of_mem hx)
    rw [mapRow,A.entry u lo] at e
    exact ⟨_,(Option.map_eq_some_iff.mp e).choose_spec.1⟩
  refine ⟨_,Five.copied_of_fits v vu (by omega) fit',?_⟩
  rw [Five.copied_of_fits w wv l (by rw [s];exact fit),s]
  simp only [tr,List.map_map]
  congr 2
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x hx
  obtain ⟨y,e⟩ := fit' r hr x hx
  simp only [Function.comp_apply,act_eq u e]
  exact act_eq (rowAt_last w) (by change apEntry (t.1.map f) t.2 (f x)=_;rw [A.entry u lo,e];rfl)

#print axioms assignment
#print axioms mapped
#print axioms ending
#print axioms index_map
#print axioms Assignment.entry
#print axioms Assignment.span
#print axioms Assignment.copy
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
