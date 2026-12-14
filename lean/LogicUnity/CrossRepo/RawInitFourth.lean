import LogicUnity.CrossRepo.RawNativeMissesInit
import LogicUnity.CrossRepo.RawUnderExact
import LogicUnity.CrossRepo.RawSeatedRoots
import LogicUnity.Lanes.AstraA7.OrbitPair
import LogicUnity.Lanes.AstraA7.OrbitReplay

/-! The fourth row of Qi's initial pattern and its relocations (note A-R967).

`rootAt h b c k = (h,b,c,k,k+1)/2` and `fourthAt h b c k = (h,b,c,k,k+1,k+2)/2`.
The prefix of p_init is the base followed by `rootAt 0 1 2 3`, `fourthAt 0 1 2 3`,
and the first M child of p_init ends with the same two rows relocated to
`(3,5,6)` at 7. In the vocabulary of the rooted interpreter a fourth row is a
cap row `(h,b,c,i,k,n,n+1)/3` whose pointer `i` has been collapsed onto `c`.

`fbare2` is the first tape under p_init in which a relocated fourth row is the
last row of a tape not otherwise known to be ranked: it is the first limit
child of the five-row prefix of p_init. Its M child is the six-row prefix of
p_BO followed by a root and a fourth row at the site `(2,5,6)`. -/
namespace LogicUnity.CrossRepo.RawInitFourth
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA8.Wide.Excess
open LogicUnity.CrossRepo RawBLPWellFormed RawCallOrder RawMacroLeaves RawRelativeClosure
open RawNativeMissesInit

def rootAt (h b c k : ℕ) : Row×ℕ := ([h,b,c,k,k+1],2)
def fourthAt (h b c k : ℕ) : Row×ℕ := ([h,b,c,k,k+1,k+2],2)

theorem prefix4_shape : Named.prefix4=base++[rootAt 0 1 2 3,fourthAt 0 1 2 3] := by decide

theorem init_child_shape :
    initChild=Named.prefix4++[([0,1,2,3,5,6],3),([0,1,2,3,5,6,7],3),rootAt 3 5 6 7,
      fourthAt 3 5 6 7] := by decide

/-- Two root-and-fourth pairs over the base. -/
def fbare2 : Pat := Named.prefix4++[rootAt 0 1 2 5,fourthAt 0 1 2 5]

theorem fbare2_valid : Valid fbare2 := valid_iff_syntax.mpr (by decide)

/-- It is the first limit child of the five-row prefix of p_init. -/
theorem fbare2_call : rawStep (Named.init.take 5) 0=some fbare2 := by decide

theorem fbare2_under_init : Under Named.init fbare2 :=
  .step (.pre .self (List.take_prefix 5 Named.init) (by decide)) ⟨0,fbare2_call⟩

/-- The call of the relocated fourth row: rows 2 to 4 are copied with 0 sent to 2
and 1 sent to 5. The result is the six-row prefix of p_BO followed by a root and
a fourth row at the site `(2,5,6)`. -/
theorem fbare2_child :
    Raw.case fbare2=.M ∧
      M fbare2=some (Named.bo.dropLast++[rootAt 2 5 6 7,fourthAt 2 5 6 7]) := by decide

theorem fbare2_rank_iff :
    Ranked fbare2 ↔ Ranked (Named.bo.dropLast++[rootAt 2 5 6 7,fourthAt 2 5 6 7]) :=
  RawUnderExact.ranked_iff_child fbare2_valid fbare2_child.1 fbare2_child.2

theorem fbare2_not_native (k : ℕ) : ¬ Under (Stages.startTape k) fbare2 :=
  not_native_of_six (by decide) k

/-- A rank for p_init gives one for `fbare2`. -/
theorem fbare2_ranked_of_init (r : Ranked Named.init) : Ranked fbare2 :=
  (RawUnderExact.under_ranked init_valid (LogicUnity.Lanes.AstraA2.stable_of_local (by decide)) r
    _ fbare2_under_init).2.2

/-! ### The call of a fourth row, in general

A fourth row `(h,b,c,k,k+1,k+2)/2` at row `k+1` that copies makes the rows
`c … k-1` again, with every name `u` replaced by `sub h b c k u`: names below
`h` stay, `h` goes to `c`, `b` goes to `k`, names from `c` on are translated
to the top. This is `substAt l l.c k (k+1)` at a site with `(h,b,c)`. -/

def sub (h b c k u : ℕ) : ℕ := if u<h then u else if u=b then k else if u<c then c else k+1+u-c

theorem fourth_entry {h b c k x y : ℕ} (hb : h<b) (bc : b<c) (ck : c<k)
    (e : apEntry [h,b,c,k,k+1,k+2] 2 x=some y) : y=sub h b c k x := by
  unfold sub
  simp [apEntry,fromEnd] at e
  obtain ⟨_,e⟩ := e
  by_cases x1 : x<h
  · rw [if_pos x1] at e ⊢
    exact (Option.some.inj e).symm
  rw [if_neg x1] at e ⊢
  by_cases x2 : x<c
  · rw [if_pos x2] at e
    by_cases xh : x=h
    · subst xh
      simp at e
      rw [if_neg (by omega),if_pos x2]
      omega
    by_cases xb : x=b
    · subst xb
      have : List.idxOf x [h,x,c,k,k+1,k+2]=1 := by
        simp [Ne.symm xh]
      simp [this] at e
      rw [if_pos rfl]
      omega
    · rw [if_neg (by omega)] at e
      cases e
  · rw [if_neg x2] at e
    rw [if_neg (by omega),if_neg x2]
    exact (Option.some.inj e).symm

theorem map_of_rel {f : ℕ→ℕ} {g : ℕ→Option ℕ} (sound : ∀ x y,g x=some y → y=f x) :
    ∀ {s r : Row},List.Forall₂ (fun x y=>g x=some y) s r → r=s.map f
  | [],_,h => by cases h; rfl
  | x::s,_,h => by
    obtain ⟨y,u,gx,rest,rfl⟩ := List.forall₂_cons_left_iff.mp h
    rw [List.map_cons,sound x y gx,map_of_rel sound rest]

/-- The copy made by a fourth row in last position. -/
theorem fourth_copy {A C : Pat} {h b c k : ℕ} (v : Valid (A++[fourthAt h b c k]))
    (len : A.length=k) (hc : copied (A++[fourthAt h b c k])=some C) :
    C=A++((A.drop (c-1)).take (k-c)).map (fun r=>(r.1.map (sub h b c k),r.2)) := by
  have tag : RowAt (A.length+1) (fourthAt h b c k) := by simpa using v.rows A.length (by simp)
  have inc := tag.increasing
  simp [fourthAt,RawOrderedCopy.Increasing] at inc
  have big : 2≤A.length := by have := v.base_len; simp at this; omega
  obtain ⟨pos,D,rfl,lenD,desc⟩ := RawSeatedRoots.copied_desc big tag hc
  have lo : cutLo (fourthAt h b c k)=c := by simp [fourthAt,cutLo,fromEnd]
  have hi : cutHi (fourthAt h b c k)=k := by simp [fourthAt,cutHi,fromEnd]
  rw [lo,hi] at lenD
  congr 1
  apply List.ext_getElem
  · simp [lenD]; omega
  intro j h1 h2
  obtain ⟨inA,row,img,eq⟩ := desc j h1
  simp only [lo] at inA img eq
  rw [eq,List.getElem_map,List.getElem_take,List.getElem_drop]
  have e := map_of_rel (f:=sub h b c k) (fun x y=>fourth_entry (by omega) (by omega) (by omega))
    (ap_rel img)
  rw [e]

/-- Its case is M. -/
theorem fourth_case {A C : Pat} {h b c k : ℕ} (big : 2≤A.length)
    (hc : copied (A++[fourthAt h b c k])=some C) : Raw.case (A++[fourthAt h b c k])=.M := by
  unfold Raw.case
  rw [if_neg (by simp; omega),hc,if_neg (by simp),
    show A++[fourthAt h b c k]=A++[([h,b,c,k,k+1,k+2],2)] from rfl,kind_concat (by omega)]
  simp

/-! ### The same call in the interpreter's vocabulary

With `S` the rows 2 to 4 of the prefix of p_init, the child of `fbare2` is
`firstRow ++ S ++ [rowRoot .start 5] ++ tr (substAt .start 2 5 6) S`: the replay
form of `Rich.replay` with the pointer `i` equal to the top name `c = 2` of the
start site, which that theorem excludes (`l.c < i`). After the projection of
note A-R967 (each fourth row of span one replaced by the four-entry row it
becomes) the same holds with `S` the tail of the one-pair native tape. -/
section
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform (tr)

/-- Rows 2 to 4 of the prefix of p_init. -/
def book4 : Pat := [Stages.pair 0 1 2,rootAt 0 1 2 3,fourthAt 0 1 2 3]

theorem fbare2_book : fbare2=firstRow++book4++[rowRoot .start 5,fourthAt 0 1 2 5] := by decide

theorem fbare2_child_replay :
    M fbare2=some (firstRow++book4++[rowRoot .start 5]++tr (substAt .start 2 5 6) book4) := by
  decide

/-- At a site, the substitution is the replay substitution with the pointer on
the top name. -/
theorem sub_eq_substAt (l : Site) (k : ℕ) : sub l.h l.b l.c k=substAt l l.c k (k+1) := by
  funext u
  simp [sub,substAt]

/-- The projected child: the one-pair native tape, a root, and the same tape
relocated by the boundary substitution. -/
def projectedChild : Pat :=
  Floor.bare 2++[([2,5,6,7,8],2),([6,7,8,9],1)]

theorem projected_replay :
    projectedChild=firstRow++([Stages.pair 0 1 2]++duo .start 3)++[rowRoot .start 5]++
      tr (substAt .start 2 5 6) ([Stages.pair 0 1 2]++duo .start 3) := by decide

end

end LogicUnity.CrossRepo.RawInitFourth

#print axioms LogicUnity.CrossRepo.RawInitFourth.fbare2_under_init
#print axioms LogicUnity.CrossRepo.RawInitFourth.fbare2_rank_iff
#print axioms LogicUnity.CrossRepo.RawInitFourth.fbare2_ranked_of_init
#print axioms LogicUnity.CrossRepo.RawInitFourth.fbare2_child_replay
#print axioms LogicUnity.CrossRepo.RawInitFourth.projected_replay
#print axioms LogicUnity.CrossRepo.RawInitFourth.fourth_copy
#print axioms LogicUnity.CrossRepo.RawInitFourth.sub_eq_substAt
