import LogicUnity.Lanes.AstraA7.OrbitHigherCompletion
import LogicUnity.CrossRepo.RawSpineCompletion

/-! Ordinal-free interpretation of the actual copy
table of a cap, with no width bound. Native completion
is silent exactly when its moved *external* predecessor
edges still fit through the copied gaps. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawAffineTransient
open RawStableCopy RawPersistentPrefix RawSpineCompletion RawCallOrder RawStableFrontier
open RawMacroLeaves LogicUnity.Lanes.AstraA

def CapMap (t : R) (x : ℕ) : ℕ :=
  if x<hd t then x
  else if x<cutLo t then t.1.getD (t.1.idxOf x+t.2) 0
  else fromEnd t.1 2+x-cutLo t

def Admitted (t : R) (x : ℕ) : Prop :=
  x  ≤  cutHi t ∧ (x<hd t ∨ x∈t.1 ∨ cutLo t  ≤  x)

def AdmittedBody (t : R) (D : Pat) : Prop := ∀ s∈D,∀ x∈s.1,Admitted t x

theorem actual_table_entry {t : R} {x : ℕ} (ok : Admitted t x) :
    apEntry t.1 t.2 x=some (CapMap t x) := by
  rcases ok with ⟨hi,l⟩
  change x ≤ fromEnd t.1 (t.2+1) at hi
  by_cases low : x<hd t
  · have h : x<t.1.headD 0 := low
    simp only [apEntry,CapMap,if_neg (not_lt.mpr hi),if_pos low,if_pos h]
  · have h : ¬x<t.1.headD 0 := low
    simp only [apEntry,CapMap,if_neg (not_lt.mpr hi),if_neg low,if_neg h]
    by_cases before : x<cutLo t
    · have contains : x∈t.1 := by
        rcases l with a|m|h
        · contradiction
        · exact m
        · omega
      have b : x<fromEnd t.1 (t.2+2) := before
      simp only [if_pos before,if_pos b,if_pos contains]
    · have b : ¬x<fromEnd t.1 (t.2+2) := before
      simp only [if_neg b,cutLo]

theorem table_mono_on {t : R} {p x y : ℕ} (u : RowAt p t)
    (a : Admitted t x) (b : Admitted t y) (h : x ≤ y) : CapMap t x ≤ CapMap t y := by
  rcases h.lt_or_eq with h|rfl
  · exact (apEntry_strict u.increasing u.step_pos u.step_fits h
      (actual_table_entry a) (actual_table_entry b)).le
  · rfl

theorem table_tail {t : R} {p : ℕ} (u : RowAt p t) :
    CapMap t (cutLo t)=p ∧ Tail (cutLo t) (CapMap t) := by
  have h : hd t ≤ cutLo t := head_le_cut u.increasing u.step_fits
  have xp : cutLo t ≤ p := (cuts u).1.le.trans (cuts u).2
  have eq (x : ℕ) (e : cutLo t ≤ x) : CapMap t x=p+x-cutLo t := by
    rw [CapMap,if_neg (by omega),if_neg (not_lt.mpr e),u.own]
  have dest := eq (cutLo t) le_rfl
  rw [Nat.add_sub_cancel] at dest
  refine ⟨dest,⟨by rwa [dest],fun x hx=>?_⟩⟩
  rw [eq _ hx,dest]
  omega

variable {U Z D : Pat} {t : R}

theorem actual_table_copy (pre : U++D<+:Z) (atLo : cutLo t=U.length+1)
    (atHi : cutHi t=U.length+D.length+1) (pos : 3 ≤ cutLo t)
    (fit : AdmittedBody t D) (v : Valid (Z++[t])) :
    copied (Z++[t])=some (Z++tr (CapMap t) D) := by
  have nz : Z.length≠1 := by have l := pre.length_le; simp only [List.length_append] at l;omega
  have row := rowAt_last v
  have all : optMap (remap t) D=some (tr (CapMap t) D) := by
    apply optMap_eq_map
    intro r hr
    unfold remap
    rw [ap_of_entries (g:=CapMap t) (s:=r.1) (by
      have := row.step_fits
      change ¬(t.1.length<t.2+2 ∨ cutLo t=0)
      omega) (fun x mx=>actual_table_entry (fit r hr x mx))]
    rfl
  obtain ⟨E,e⟩ := pre
  rw [←e]
  exact copied_block row.step_fits atLo.symm (by omega : D.length=cutHi t-cutLo t)
    (by have l := congrArg List.length e; simp only [List.length_append] at l;omega) all

/-- If no rows were inserted, every scheduled row was already
stable in the copied tape. The descent of earliest changed
widths rules out later passes undoing an earlier insertion. -/
theorem copied_fixed_trivial {P C : Pat} (v : Valid P)
    (cp : copied P=some C) (m : M P=some C) :
    ∀ r∈C,suitable r.1=true → Triv C r := by
  have vc := copied_valid v cp
  unfold M at m
  rw [cp,Option.map_some] at m
  have exactEq := Option.some.inj m
  let is := (List.range C.length).reverse.filter (fun k=>suitable (C.getD k ([],0)).1)
  have fixed : C.take C.length=(is.foldl (fun X i=>fullcomp X (i+1)) C).take C.length := by rw [exactEq]
  intro r mem su
  obtain ⟨k,hk,eq⟩ := List.getElem_of_mem mem
  have tag := vc.rows k hk
  rw [eq] at tag
  have hi : gapHi r ≤ C.length := (gap_bounds tag su).2.1.le.trans (Nat.succ_le_of_lt hk)
  have here : C[k]?=some r := (List.getElem?_eq_getElem hk).trans (congrArg some eq)
  have schedule : k∈is := by
    refine List.mem_filter.mpr ⟨List.mem_reverse.mpr (List.mem_range.mpr hk),?_⟩
    simpa only [List.getD_eq_getElem _ _ hk,eq] using su
  exact fold_checked vc le_rfl is rfl fixed k schedule hk here hi

/-- Only copied suitable rows that look strictly outside the
copied interval require an additional predecessor test. -/
def ExternalStops (t : R) (Z D : Pat) : Prop :=
  ∀ r∈D,suitable r.1=true → gapHi r<cutLo t →
    predecessor (Z++tr (CapMap t) D) (CapMap t (gapHi r))  ≤  CapMap t (gapLo r)

theorem cap_replay_iff (pre : U++D<+:Z) (atLo : cutLo t=U.length+1)
    (atHi : cutHi t=U.length+D.length+1) (pos : 3 ≤ cutLo t)
    (fit : AdmittedBody t D) (v : Valid (Z++[t])) (st : Stable Z) :
    M (Z++[t])=some (Z++tr (CapMap t) D) ↔ ExternalStops t Z D := by
  have cp := actual_table_copy pre atLo atHi pos fit v
  have q := rowAt_last v
  constructor
  · intro m r hr su _
    let y := mapRow (CapMap t) r
    have mem : y∈Z++tr (CapMap t) D := List.mem_append_right _ (List.mem_map_of_mem hr)
    have sy : suitable y.1=true := by simpa [y,mapRow,suitable] using su
    have vc := copied_valid v cp
    obtain ⟨k,hk,e⟩ := List.getElem_of_mem mem
    have yrow : RowAt (k+1) y := e ▸ vc.rows k hk
    have lim := gap_bounds yrow sy
    have ylo : gapLo y=CapMap t (gapLo r) := by
      change (r.1.map (CapMap t)).getD (r.2-1) 0=CapMap t (r.1.getD (r.2-1) 0)
      exact map_getD _ _ (by have := yrow.step_fits; simp [y,mapRow] at this;omega)
    have yhi : gapHi y=CapMap t (gapHi r) := by
      change (r.1.map (CapMap t)).getD r.2 0=CapMap t (r.1.getD r.2 0)
      exact map_getD _ _ (by have := yrow.step_fits; simp [y,mapRow] at this;omega)
    have ok := (triv_iff_predecessor vc lim.1 (lim.2.1.le.trans (Nat.succ_le_of_lt hk))).mp
      (copied_fixed_trivial v cp m _ mem sy)
    rwa [ylo,yhi] at ok
  · intro external
    have eq := table_tail q
    exact higher_completion atLo.symm rfl pre eq.2 eq.1 pos fit
      (fun x y ox oy le=>table_mono_on q ox oy le) external v st cp

def admittedBit (t : R) (u : ℕ) : Bool :=
  decide (u ≤ cutHi t) && (decide (u<hd t) || decide (u∈t.1) || decide (cutLo t ≤ u))

def bodyBit (t : R) (D : Pat) : Bool :=
  D.all fun r=>r.1.all (admittedBit t)

theorem bodyBit_iff (t : R) (D : Pat) : bodyBit t D=true ↔ AdmittedBody t D := by
  simp only [bodyBit,List.all_eq_true,admittedBit,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_eq,AdmittedBody,Admitted]
  exact forall₂_congr fun _ _=>forall₂_congr fun _ _=>
    and_congr_right (fun _=>or_assoc)

def outsideTable (t : R) (Z D : Pat) : List (ℕ×ℕ×ℕ) :=
  (D.filter fun r=>suitable r.1 && decide (gapHi r<cutLo t)).map fun r=>
    (CapMap t (gapLo r), CapMap t (gapHi r), predecessor (Z++tr (CapMap t) D) (CapMap t (gapHi r)))

def stopBit (t : R) (Z D : Pat) : Bool :=
  (outsideTable t Z D).all fun (lo,_,before)=>decide (before ≤ lo)

theorem stopBit_iff (t : R) (Z D : Pat) : stopBit t Z D=true ↔ ExternalStops t Z D := by
  simp only [stopBit,outsideTable,List.all_map,List.all_eq_true,Function.comp_apply,List.mem_filter,
    Bool.and_eq_true,decide_eq_true_eq,ExternalStops]
  constructor
  · exact fun h r m s hl=>h r ⟨m,s,hl⟩
  · exact fun h r k=>h r k.1 k.2.1 k.2.2

#print axioms cap_replay_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
