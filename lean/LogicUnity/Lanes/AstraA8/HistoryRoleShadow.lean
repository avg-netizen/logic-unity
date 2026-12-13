import LogicUnity.Lanes.AstraA8.HistoryStraddlingCopy

/-! A shadow maps actual row owners and semantic references.
The final coordinate is a successor marker and is rebuilt
from its mapped owner. It is not an ordinary reference. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
variable {r t : R} {g f : ℕ→ℕ} {i j x : ℕ}

def roleRow (g : ℕ→ℕ) (r : R) : R :=
  (r.1.dropLast.map g++[g (fromEnd r.1 2)+1],r.2)

theorem role_core : (roleRow g r).1.dropLast=r.1.dropLast.map g := by
  unfold roleRow
  rw [List.dropLast_append_of_ne_nil (by simp)]
  simp

theorem role_length (h : 0<r.1.length) : (roleRow g r).1.length=r.1.length := by
  simp only [roleRow,List.length_append,List.length_map,List.length_dropLast,List.length_singleton]
  omega

theorem role_get (ix : j < r.1.length-1) :
    (roleRow g r).1.getD j 0=g (r.1.getD j 0) := by
  have jp : j < r.1.length := by omega
  change (r.1.dropLast.map g++[g (fromEnd r.1 2)+1]).getD j 0=_
  rw [List.getD_append _ _ _ _ (by rw [List.length_map,List.length_dropLast];exact ix),
    List.getD_eq_getElem _ _ (by rw [List.length_map,List.length_dropLast];exact ix),
    List.getElem_map,List.getElem_dropLast,List.getD_eq_getElem _ _ jp]

theorem role_end (a : 2≤j) (b : j≤r.1.length) :
    fromEnd (roleRow g r).1 j=g (fromEnd r.1 j) := by
  unfold fromEnd
  rw [role_length (by omega)]
  exact role_get (by omega)

theorem role_head (row : RowAt i r) : hd (roleRow g r)=g (hd r) := by
  simp only [hd,head_getD]
  exact role_get (by have := row.nontrivial;omega)

theorem role_cuts (row : RowAt i r) :
    cutLo (roleRow g r)=g (cutLo r) ∧ cutHi (roleRow g r)=g (cutHi r) := by
  have step := row.step_pos
  have fits := row.step_fits
  change fromEnd (roleRow g r).1 (r.2+2)=g (fromEnd r.1 (r.2+2)) ∧
    fromEnd (roleRow g r).1 (r.2+1)=g (fromEnd r.1 (r.2+1))
  exact ⟨role_end (by omega) (by omega),role_end (by omega) (by omega)⟩

theorem role_core_le_owner (row : RowAt i r) (m : x∈r.1.dropLast) : x ≤ i := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  have h := row.nontrivial
  rw [List.getElem_dropLast,←row.own,fromEnd,List.getD_eq_getElem _ _ (by omega)]
  rw [List.length_dropLast] at hj
  rcases eq_or_lt_of_le (show j≤r.1.length-2 by omega) with same|lt
  · subst j;exact le_rfl
  exact (List.pairwise_iff_getElem.mp row.increasing _ _ _ _ lt).le

theorem role_rowAt (mono : StrictMono g) (row : RowAt i r) :
    RowAt (g i) (roleRow g r) := by
  have long : 0<r.1.length := by have := row.nontrivial;omega
  have len := role_length (g:=g) long
  have positive : 3≤(roleRow g r).1.length := by rw [len];exact row.nontrivial
  refine ⟨?_,positive,?_,?_,?_⟩
  · change List.Pairwise (·<·) (r.1.dropLast.map g++[g (fromEnd r.1 2)+1])
    refine List.pairwise_append.mpr ⟨(row.increasing.sublist (List.dropLast_sublist _)).map g (fun _ _ lt=>mono lt),by simp,?_⟩
    intro a ma b mb
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp ma
    obtain rfl := List.mem_singleton.mp mb
    rw [row.own]
    exact Nat.lt_succ_of_le (mono.monotone (role_core_le_owner row m))
  · rw [role_end (by decide) (by have := row.nontrivial;omega),row.own]
  · unfold fromEnd
    rw [len]
    change (r.1.dropLast.map g++[g (fromEnd r.1 2)+1]).getD (r.1.length-1) 0=_
    rw [List.getD_append_right _ _ _ _ (by rw [List.length_map,List.length_dropLast]),
      List.length_map,List.length_dropLast,Nat.sub_self,List.getD_cons_zero,row.own]
  change StepAllowed (roleRow g r).1.length r.2
  rw [len]
  exact row.step

theorem role_eq_of_core (row : RowAt i r) (eq : ∀ x ≤ i,g x=f x) :
    roleRow g r=roleRow f r := by
  unfold roleRow
  rw [row.own,eq i le_rfl,List.map_congr_left (fun _ m=>eq _ (role_core_le_owner row m))]

/-- Raw successor markers are the sole discrepancy from
ordinary pointwise renaming at a jump in owner positions. -/
theorem role_eq_map (row : RowAt i r) (adjacent : g (i+1)=g i+1) :
    roleRow g r=mapRow g r := by
  have last : r.1=r.1.dropLast++[i+1] := by
    have e := row_split_last row
    conv_lhs => rw [e]
    conv_rhs =>
      enter [1,1]
      rw [e]
    rw [List.dropLast_append_of_ne_nil (by simp)]
    simp [List.append_assoc]
  apply Prod.ext
  · change r.1.dropLast.map g++[g (fromEnd r.1 2)+1]=r.1.map g
    rw [row.own,←adjacent]
    conv_rhs => rw [last,List.map_append,List.map_singleton]
  · rfl

theorem role_arity (row : RowAt i r) : arity (roleRow g r)=arity r := by
  change (roleRow g r).1.length-(r.2+2)=arity r
  rw [role_length (by have := row.nontrivial;omega)]
  rfl

private theorem role_named_entry (row : RowAt i r) (mono : StrictMono g) (h : j<arity r) :
    let a := r.1.getD j 0
    let b := r.1.getD (r.2+j) 0
    apEntry r.1 r.2 a=some b ∧ apEntry (roleRow g r).1 r.2 (g a)=some (g b) ∧ b < i := by
  intro a b
  have marked := named row h
  have h' : j<arity (roleRow g r) := role_arity row ▸ h
  have result := named (role_rowAt mono row) h'
  have fa : (roleRow g r).1.getD j 0=g a := by
    apply role_get
    unfold arity at h
    have := row.step_fits
    omega
  have fb : (roleRow g r).1.getD ((roleRow g r).2+j) 0=g b := by
    change (roleRow g r).1.getD (r.2+j) 0=_
    apply role_get
    unfold arity at h
    have := row.step_fits
    omega
  have entry := result.2.2.2.2.2.2
  rw [fa,fb] at entry
  exact ⟨marked.2.2.2.2.2.2,entry,marked.2.2.2.1⟩

theorem role_old_action (row : RowAt i r) (mono : StrictMono g)
    (before : x<cutLo r) (fits : Dom r x) :
    act (roleRow g r) (g x)=g (act r x) ∧ Dom (roleRow g r) (g x) := by
  have q := role_rowAt mono row
  obtain ⟨y,e⟩ := fits before
  have upper : g x<cutLo (roleRow g r) := by rw [(role_cuts row).1];exact mono before
  rcases lt_or_ge x (hd r) with low|high
  · have low' : g x<hd (roleRow g r) := by rw [role_head row];exact mono low
    refine ⟨by rw [Loose.fix row low,Loose.fix q low'],fun _=>⟨g x,?_⟩⟩
    have cuts := (cuts q).1
    unfold apEntry
    erw [if_neg (show ¬cutHi (roleRow g r)<g x by omega),
      if_pos (show g x<(roleRow g r).1.headD 0 from low')]
  have inside : x∈inputs r :=
    ((dispatch row).mp e).1.2.resolve_left (not_lt.mpr high) |>.resolve_right before.not_ge
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem inside
  have idx : j<arity r := by simpa only [(lengths row).1] using hj
  have take : r.1.getD j 0=x := by
    have jlen : j<r.1.length := by unfold arity at idx;omega
    rw [List.getD_eq_getElem _ _ jlen,←eq]
    exact (List.getElem_take (h:=hj)).symm
  obtain ⟨a,b,_⟩ := role_named_entry row mono idx
  rw [take] at a b
  exact ⟨(act_eq q b).trans (congrArg g (act_eq row a).symm),fun _=>⟨_,b⟩⟩

theorem role_dom_iff (row : RowAt i r) (mono : StrictMono g) :
    Dom (roleRow g r) (g x) ↔ Dom r x := by
  have q := role_rowAt mono row
  have lowEq := (role_cuts (g:=g) row).1
  constructor
  · intro actual before
    have upper : g x<cutLo (roleRow g r) := by rw [lowEq];exact mono before
    obtain ⟨y,e⟩ := actual upper
    rcases lt_or_ge x (hd r) with low|high
    · refine ⟨x,?_⟩
      have cuts := (cuts row).1
      unfold apEntry
      erw [if_neg (show ¬cutHi r<x by omega),if_pos (show x<r.1.headD 0 from low)]
    have high' : hd (roleRow g r)≤g x := by rw [role_head row];exact mono.monotone high
    have m : g x∈inputs (roleRow g r) :=
      ((dispatch q).mp e).1.2.resolve_left (not_lt.mpr high') |>.resolve_right upper.not_ge
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem m
    have idx : j<arity r := by simpa only [(lengths q).1,role_arity row] using hj
    have jlen : j<r.1.length-1 := by unfold arity at idx;have := row.step_fits;omega
    have mapped :
        (roleRow g r).1.getD j 0=g x := by
      have l : j<(roleRow g r).1.length := by
        rw [role_length (by have := row.nontrivial;omega)];omega
      rw [List.getD_eq_getElem _ _ l,←eq]
      exact (List.getElem_take (h:=hj)).symm
    have raw : r.1.getD j 0=x := mono.injective ((role_get jlen).symm.trans mapped)
    have e := (role_named_entry row mono idx).1
    rw [raw] at e
    exact ⟨_,e⟩
  intro dom upper
  have before : x<cutLo r := mono.lt_iff_lt.mp (lowEq ▸ upper)
  exact (role_old_action row mono before dom).2 upper

/-- Reindex both the retained part and the new copy. The
native copied coordinate y uses the receiving address of
the original donor coordinate c+(y-i), measured from
the actual receiving cut. -/
def continueRole (g : ℕ→ℕ) (c i : ℕ) (x : ℕ) : ℕ :=
  if x < i then g x else g i+(g (c+(x-i))-g c)

theorem continueRole_mono (mono : StrictMono g) : StrictMono (continueRole g x i) := by
  intro a b lt
  unfold continueRole
  split_ifs with left right right
  · exact mono lt
  · have h := mono left
    omega
  · omega
  have both := mono (show x+(a-i)<x+(b-i) by omega)
  have low := mono.monotone (show x≤x+(a-i) by omega)
  omega

theorem role_copy_action (row : RowAt i r) (mono : StrictMono g) (fit : Dom r x) :
    act (roleRow g r) (g x)=continueRole g (cutLo r) i (act r x) := by
  by_cases before : x<cutLo r
  · have b := (role_old_action row mono before fit).1
    have small : act r x < i := by
      obtain ⟨y,e⟩ := fit before
      rcases lt_or_ge x (hd r) with low|high
      · rw [Loose.fix row low]
        have := (cuts row).1
        have := (cuts row).2
        omega
      have mb := ((dispatch row).mp e).1.2.resolve_left (not_lt.mpr high) |>.resolve_right before.not_ge
      obtain ⟨j,hj,eq⟩ := List.getElem_of_mem mb
      have idx : j<arity r := by simpa only [(lengths row).1] using hj
      have jlen : j<r.1.length := by unfold arity at idx;omega
      have ent : r.1.getD j 0=x := by
        rw [List.getD_eq_getElem _ _ jlen,←eq]
        exact (List.getElem_take (h:=hj)).symm
      have fitEntry := (role_named_entry row mono idx).1
      rw [ent] at fitEntry
      rw [act_eq row fitEntry]
      exact (role_named_entry row mono idx).2.2
    rw [continueRole,if_pos small]
    exact b
  have q := role_rowAt mono row
  have c := (role_cuts (g:=g) row).1
  have p := (cuts row).1.le.trans (cuts row).2
  have moved : ¬g x<cutLo (roleRow g r) := by rw [c];exact not_lt.mpr (mono.monotone (by omega))
  unfold act continueRole
  rw [if_neg before,if_neg moved,row.own,q.own,c,if_neg (by omega)]
  rw [show cutLo r+(x+(i-cutLo r)-i)=x by omega]
  have lc := mono.monotone p
  have xg := mono.monotone (le_of_not_gt before)
  omega

#print axioms role_rowAt
#print axioms role_dom_iff
#print axioms role_copy_action
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
