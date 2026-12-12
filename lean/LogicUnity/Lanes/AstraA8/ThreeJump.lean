import LogicUnity.Lanes.AstraA8.Residual

/-! A literal width-six extension with an arbitrary ranked history. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {Z : Pat} {r : R} {c d p n : ℕ}

theorem three_external (a : 3<c) (b : c<d) (e : d<p) (h : p<n)
    (eq : r=([3,c,d,p,n,n+1],3)) {x : ℕ} (s : Dom r x) (l : x<c) :
    x≤3 ∧ (act r x≤2 ∨ act r x=p) := by
  subst r
  obtain ⟨y,g⟩ := s l
  have le : x≤3 := by
    by_contra! hi
    unfold apEntry at g
    erw [if_neg (show ¬d<x by omega),if_neg (show ¬x<3 by omega),if_pos l] at g
    split at g
    · rename_i mem
      simp at mem;omega
    contradiction
  refine ⟨le,?_⟩
  rcases le.eq_or_lt with rfl|lt
  · right
    simp [act,cutLo,fromEnd,apEntry,List.getD,l,show ¬d<3 by omega]
  left
  simp [act,cutLo,fromEnd,apEntry,List.getD,l,lt,show ¬d<x by omega]
  omega

theorem three_jump (eq : r=([3,c,d,p,n,n+1],3)) (s : Six (Z++[r])) (a : Ranked Z)
    (clear : ClearAt 4 p Z) (old : ∀ y∈Z.drop (p-1), ¬WideAt 4 y) :
    Ranked (Z++[r]) := by
  have u := rowAt_last s.1
  have hi : 3≤hd r := by rw [eq];exact le_rfl
  have own : n=Z.length+1 := by have := u.own;rw [eq] at this;exact this
  have inc := u.increasing
  rw [eq] at inc
  simp [Increasing,List.pairwise_cons] at inc
  have lt : 3<c := by omega
  have lo : cutLo r=c := by rw [eq];rfl
  have vz : Valid Z := by simpa using s.1.dropLast (by simp;omega)
  apply (ranked_iff_acc s.1).mpr
  by_contra fail
  have bad : Failure Z r := ⟨vz,s,(ranked_iff_acc vz).mp a,fail⟩
  obtain ⟨test,out,no⟩ := bad.copy hi
  have op : (copyOp Z r).H.length+1=c := by
    change (Z.take (cutLo r-1)).length+1=c
    rw [lo,List.length_take];omega
  have ext := fun {x} (sx : Dom r x) (lx : x<c)=>
    three_external lt (by omega) (by omega) (by omega) eq sx lx
  have gate : Gate (copyOp Z r) 4 p := by
    refine ⟨by decide,by omega,by change p≤Z.length;omega,earlier_four,?_,?_,clear,
      fun _ m w=>(old _ m w).elim,?_⟩
    · intro x sx le
      change act r x≤4 ∨ act r x=p
      have := (ext sx (by omega)).2
      omega
    · intro x z sx _ _ h
      change act r x=4 at h
      by_cases sm : x<c
      · have := (ext sx sm).2;omega
      have shift := (act_ren u hi).shift x (by omega)
      omega
    intro V t
    rw [show V=spanRows Z r from t.allowed];exact out.2.2
  apply no
  refine jump_red (gate.short ?_) _ test
  intro V g t m le _
  obtain ⟨i,ut⟩ := row_mem g.valid (List.mem_append_right _ m)
  have dom := g.supported _ m _ (src_mem ut)
  have cap := (ext dom (by omega)).1
  by_cases h : hd t<3
  · exact .inl h
  have hh := hd_src ut
  rw [src,if_neg h] at cap hh
  exact .inr (by rw [head_cut_short ut (by omega)];decide)

#print axioms three_jump
end LogicUnity.Lanes.AstraA8.Transform

namespace LogicUnity.Lanes.AstraA8.Transform.Example
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo
open RawBLPWellFormed RawCallOrder RawMacroLeaves
open LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8.Tests

theorem low_append {Z : Pat} {q : R} (v : Valid Z) (a : Ranked Z) (s : Six (Z++[q]))
    (lo : src q≤4) (short : hd q<3 ∨ q.1.length≤4) : Ranked (Z++[q]) := by
  apply (ranked_iff_acc s.1).mpr
  by_contra no
  have f : Failure Z q := ⟨v,s,(ranked_iff_acc v).mp a,no⟩
  obtain ⟨hi,_,len⟩ := f.wide (fun _ lt=>earlier_four _ (by omega))
  omega

def X := return0++[nodeRow 3 9]
def Y := X++[([3,10,11],1)]
def Z := Y++[([3,4,11,12],1)]
def start := Z++[([3,9,10,11,12,13],3)]
def moved := Z++[nodeRow 11 12]

set_option maxRecDepth 4096 in
theorem over_return :
    Six start ∧ ¬Colored Z ∧ Ranked start ∧ rawStep start 0=some moved ∧
      Raw.case moved=.limit := by
  have sx : Six X := ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have sy : Six Y := ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have sz : Six Z := ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have ss : Six start := ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩
  have ax : Ranked X := low_append (q:=nodeRow 3 9) old_return.1 old_return.2.2.1 sx
    (by decide) (by decide)
  have ay : Ranked Y := low_append (q:=([3,10,11],1)) sx.1 ax sy (by decide) (by decide)
  have az : Ranked Z := low_append (q:=([3,4,11,12],1)) sy.1 ay sz (by decide) (by decide)
  refine ⟨ss,by decide,?_,by decide,by decide⟩
  exact three_jump (c:=9) (d:=10) (p:=11) (n:=12) rfl ss az
    (by unfold ClearAt OnRows;decide) (by unfold WideAt;decide)

#print axioms over_return
end LogicUnity.Lanes.AstraA8.Transform.Example
