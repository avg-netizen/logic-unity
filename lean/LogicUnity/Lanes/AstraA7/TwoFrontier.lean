import LogicUnity.Lanes.AstraA7.TwoWindow
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- The possible shapes of the leading pair and of all translated
external calls. At most the head lies before the lower cut. -/
def Small (h b : ℕ) (r : R) :=
  (r.1.length=3 ∧ (hd r=h ∨ hd r=b)) ∨
  (hd r=h ∧ cutLo r=b ∧
    ((r.1.length=4 ∧ r.2=1) ∨ (r.1.length=5 ∧ r.2=2) ∨ (r.1.length=6 ∧ r.2=3)))

theorem small (u : RowAt i t) (l : cutLo t<2) :
    Small h b (mapRow (rename h b c) t) := by
  let j := t.1.length-(t.2+2)
  have fit := u.step_fits
  have z : j<t.1.length := by unfold j;omega
  have e : cutLo t=t.1[j] := List.getD_eq_getElem _ _ z
  have step := u.step
  unfold StepAllowed at step
  have n := u.nontrivial
  have x := u.step_pos
  have p := List.pairwise_iff_getElem.mp u.increasing
  have hdmap : hd (mapRow (rename h b c) t)=rename h b c t.1[0] := by
    rw [hd,mapRow,head_getD,mapped _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
  unfold Small
  rw [hdmap,Five.map_cut u]
  simp only [mapRow,List.length_map]
  by_cases q : j=0
  · have a : cutLo t=t.1[0] := e.trans (by congr 1)
    left
    refine ⟨by unfold j at q;omega,?_⟩
    unfold rename;split_ifs <;> omega
  have w := p 0 j (by omega) z (by omega)
  have r : j=1 := by
    by_contra ne
    have := p 0 1 (by omega) (by omega) (by omega)
    have := p 1 j (by omega) z (by omega)
    omega
  right
  rw [show t.1[0]=0 by omega,show cutLo t=1 by omega]
  refine ⟨rfl,rfl,?_⟩
  unfold j at r
  omega

theorem Small.one (z : Small h b t) (u : RowAt i t)
    {x : ℕ} (ok : Dom t x) (lo : hd t≤x) (lt : x<cutLo t) : x=hd t := by
  obtain ⟨y,e⟩ := ok lt
  have m : x∈t.1 := by
    unfold apEntry at e
    erw [if_neg (show ¬cutHi t<x by have := cuts u;omega),if_neg (not_lt.mpr lo),if_pos lt] at e
    split at e
    · assumption
    contradiction
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem m
  have sz := u.step_fits
  have ix : t.1.length-(t.2+2)≤1 := by
    unfold Small at z
    have := u.step_pos
    omega
  rw [cutLo,fromEnd,List.getD_eq_getElem _ _ (by omega)] at lt
  have a : j=0 := by
    by_contra ne
    rcases (show t.1.length-(t.2+2)≤j by omega).eq_or_lt with eq|p
    · exact lt.ne (by congr 1;omega)
    exact lt.asymm (List.pairwise_iff_getElem.mp u.increasing _ _ (by omega) jl p)
  rw [hd,head_getD,List.getD_eq_getElem _ _ (by omega)]
  congr 1

def Check (K : Pat → Prop) (Z : Pat) (t : R) :=
  K (Z++[t]) → Valid (Z++[t]) → Stable (Z++[t]) → Raw.case (Z++[t])=.M →
    Ranked Z → Ranked (Z++[t])

theorem reduce (K : Pat → Prop) (cl : CallClosed K) (head : hd t=0) (l : cutLo t=2)
    (single : ∀ Z r h b,2≤h → h<b → b≤V.length → Small h b r → V <+: Z → Check K Z r) :
    Check K V t := by
  intro k v s m r
  have vv : Valid V := by
    have a := v.base_len
    have ne : (V++[t]).length≠2 := by intro e;simp [Raw.case,e] at m
    simpa using v.dropLast (by omega)
  have sv := stable_prefix v s (List.prefix_append ..)
  obtain ⟨U,h,b,p,ad,hh,hb,bc,ma⟩ := from_two v vv sv m head l
  have := cuts (rowAt_last v)
  have vu := vv.prefix (List.prefix_of_prefix_length_le vv.starts p (by change 2≤_;omega)) p
  have e : StepR rawStep (image V (rename h b (V.length+1)) U) (V++[t]) :=
    ⟨0,by erw [rawStep,m];exact ma⟩
  have y := cl.step k e
  have wy := M_valid v ma
  have sy := raw_stable v s e
  apply (window v s r m p vu (by omega) hb bc rfl ma).mpr
  constructor
  · have pre : V++[Stages.pair h b (V.length+1)] <+: image V (rename h b (V.length+1)) U := by
      obtain ⟨D,a⟩ := vu.starts
      rw [←a,image_add (U:=base) (by decide),image_base]
      exact List.prefix_append ..
    have vp := vv.starts.trans (List.prefix_append V [Stages.pair h b (V.length+1)])
    have w := wy.prefix vp pre
    apply pair_rank w vv r
    exact fun ca=>single V _ h b hh hb (by omega) (Or.inr ⟨rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩)
      (List.prefix_rfl) (cl.pre y pre vp) w (stable_prefix wy sy pre) ca r
  intro X u _ _ vx _ _ lo a w sw ca rx
  have k' : ∀ Q,Under (image V (rename h b (V.length+1)) U) Q → K Q := by
    intro Q q
    induction q with
    | self => exact y
    | step _ e ih => exact cl.step ih e
    | pre _ pre b ih => exact cl.pre ih pre b
  exact single _ _ _ _ hh hb (by omega) (small (rowAt_last vx) lo) (List.prefix_append ..)
    (k' _ a) w sw ca rx

def Other (K : Pat → Prop) := ∀ Z t, (hd t≠0 ∨ cutLo t≠2) → Check K Z t

theorem other_iff (v : Valid P) (s : Stable P) :
    Ranked P ↔ Other (Under P) := by
  constructor
  · exact fun r _ _ _ y _ _ _ _=>(under_rank v s r y).2.2
  intro o
  apply ranked_of_under v s
  intro X y vx sx ca rx
  rcases base_or_more vx with rfl|⟨Z,t,rfl,_⟩
  · contradiction
  rw [List.dropLast_concat] at rx
  by_cases e : hd t≠0 ∨ cutLo t≠2
  · exact o Z t e y vx sx ca rx
  push Not at e
  refine reduce _ (under_closed P) e.1 e.2 ?_ y vx sx ca rx
  intro W u h b hh hb _ a _
  exact o W u (.inl (by unfold Small at a;omega))

def Remainder (N : ℕ) := ∀ V n,Stock N V n → ∀ m,N≤m → Other (Under (shifted V n m))

theorem frontier_remainder (N) : FrontierTest N ↔ Remainder N := by
  rw [←frontier_iff]
  unfold ShiftTest Remainder
  exact forall_congr' fun V=>forall_congr' fun n=>forall_congr' fun x=>
    forall_congr' fun m=>forall_congr' fun _=>by
      obtain ⟨w,l⟩ := (limit_branch (shift_step x)).post (stock_path x).1 (stock_path x).2 m
      exact other_iff w l

theorem two_remainder (N) : Ranked (Stages.startTape 2) ↔ Remainder N :=
  (two_frontier N).trans (frontier_remainder N)

theorem remainder_bo (t : Remainder N) : Ranked AstraA.Named.bo :=
  frontier_bo ((frontier_remainder N).mpr t)

theorem direct_bo : Ranked AstraA.Named.bo ↔ Other (Under AstraA.Named.bo) :=
  other_iff (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))

theorem direct_floor : Ranked AstraA.Named.bo ↔ Other (Under Floor.F) :=
  (exists_congr (fun α=>(Floor.floor_bo α).symm)).trans
    (other_iff (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)))

#print axioms small
#print axioms Small.one
#print axioms reduce
#print axioms other_iff
#print axioms frontier_remainder
#print axioms two_remainder
#print axioms remainder_bo
#print axioms direct_bo
#print axioms direct_floor
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
