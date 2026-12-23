import LogicUnity.CrossRepo.DotCrossRootJunkWord
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep
open RawNodeProjection RawCallOrder RawMacroLeaves RawTransientClosure

/-- A syntactic label: genuine successor, genuine limit, or an
otherwise inert row. The last category is sound only on an M-free cone. -/
def label (r : Row×ℕ) : ℕ :=
  let n := fromEnd r.1 2
  let p := fromEnd r.1 3
  if r=nodeRow 0 n then 0 else if 3≤p ∧ r=nodeRow p n then p else 1

def color (r : Row×ℕ) : Row×ℕ :=
  if fromEnd r.1 2≤2 then r else tag (label r) (fromEnd r.1 2)

def colored (P : Pat) : Pat := P.map color

theorem label_root (n : ℕ) : label (nodeRow 0 n)=0 := by simp [label,nodeRow,fromEnd]

theorem label_limit {p n : ℕ} (P : 3≤p) : label (nodeRow p n)=p := by
  have N : nodeRow p n≠nodeRow 0 n := by
    intro E
    have L := congrArg (fun r : Row×ℕ=>r.1.length) E
    simp [nodeRow,show p≠0 by omega] at L
  simp [label,nodeRow,show p≠0 by omega,fromEnd,P]

theorem color_root {n : ℕ} (N : 3≤n) : color (nodeRow 0 n)=nodeRow 0 n := by
  rw [color,show fromEnd (nodeRow 0 n).1 2=n by simp [nodeRow,fromEnd],if_neg (by omega),label_root,tag,if_neg (by decide)]

theorem color_limit {p n : ℕ} (P : 3≤p) (N : 3≤n) : color (nodeRow p n)=nodeRow p n := by
  rw [color,show fromEnd (nodeRow p n).1 2=n by simp [nodeRow,fromEnd,show p≠0 by omega],if_neg (by omega),label_limit P,tag,if_neg (by omega)]

theorem color_base : colored base=base := by decide

theorem label_shift {a d : ℕ} (A : 3≤a) (r : Row×ℕ) (N : a≤fromEnd r.1 2) :
    label (mapRow (sh a d) r)=sh a d (label r) := by
  let f := sh a d
  let n := fromEnd r.1 2
  let p := fromEnd r.1 3
  have f0 : f 0=0 := if_pos (by omega)
  have f1 : f 1=1 := if_pos (by omega)
  have fn : f n=n+d := if_neg (by omega)
  have T (x : ℕ) : 3≤f x↔3≤x := by unfold f sh;split <;> omega
  unfold label
  dsimp only
  rw [mapped_fromEnd _ f0 r 2,mapped_fromEnd _ f0 r 3]
  change (if mapRow f r=nodeRow 0 (f n) then 0 else if 3≤f p ∧ mapRow f r=nodeRow (f p) (f n) then f p else 1)=
    f (if r=nodeRow 0 n then 0 else if 3≤p ∧ r=nodeRow p n then p else 1)
  have root : mapRow f (nodeRow 0 n)=nodeRow 0 (f n) := by
    rw [mapped_node A N (.inl rfl),show sh a d 0=0 from f0]
  have mono : StrictMono f := by intro x y H;unfold f sh;split_ifs <;> omega
  have inj := mapRow_injective mono
  have eq : mapRow f r=nodeRow 0 (f n)↔r=nodeRow 0 n := by rw [←root,inj.eq_iff]
  simp only [eq,T]
  by_cases R : r=nodeRow 0 n
  · simp [R,f0]
  rw [if_neg R,if_neg R]
  by_cases L : 3≤p
  · have E : mapRow f (nodeRow p n)=nodeRow (f p) (f n) := mapped_node A N (.inr L)
    simp only [←E,inj.eq_iff]
    by_cases J : r=nodeRow p n <;> simp [L,J,f1]
  · simp [L,f1]

theorem label_good (r : Row×ℕ) : label r=0 ∨ label r=1 ∨ 3≤label r := by
  unfold label
  dsimp only
  split
  · exact .inl rfl
  split
  · rename_i H
    exact .inr (.inr H.1)
  · exact .inr (.inl rfl)

theorem color_shift {a d : ℕ} (A : 3≤a) (r : Row×ℕ) (N : a≤fromEnd r.1 2) :
    color (mapRow (sh a d) r)=mapRow (sh a d) (color r) := by
  have F : sh a d 0=0 := if_pos (by omega)
  have G : sh a d (fromEnd r.1 2)=fromEnd r.1 2+d := if_neg (by omega)
  rw [color,mapped_fromEnd _ F,G,if_neg (by omega),label_shift A r N,color,if_neg (by omega)]
  exact (tag_shift A N (label_good r)).symm

theorem junk_valid {n : ℕ} (N : 3≤n) : RowAt n (junkRow n) := by
  change RowAt n ([0,n,n+1],1)
  exact ⟨by simp [Increasing,List.pairwise_cons];omega,by simp,by rfl,by rfl,by simp [StepAllowed]⟩

theorem color_at {n : ℕ} {r : Row×ℕ} (V : RowAt n r) : RowAt n (color r) := by
  unfold color
  rw [V.own]
  split
  · exact V
  rename_i N
  unfold label
  dsimp only
  rw [V.own]
  split
  · exact root_row (by omega)
  split
  · rename_i H
    rw [tag,if_neg (by omega : fromEnd r.1 3≠1),←H.2]
    exact V
  · exact junk_valid (by omega)

theorem colored_valid {P : Pat} (V : Valid P) : Valid (colored P) := by
  refine ⟨?_,?_⟩
  · rw [←color_base]
    exact V.starts.map color
  · intro i H
    simp only [colored,List.getElem_map]
    exact color_at (V.rows i (by simpa [colored] using H))

theorem colored_len (P : Pat) : (colored P).length=P.length := List.length_map ..

theorem colored_snoc (P : Pat) (r : Row×ℕ) : colored (P++[r])=colored P++[color r] := by simp [colored]

theorem colored_dropLast (P : Pat) : (colored P).dropLast=colored P.dropLast := by simp [colored,List.map_dropLast]

theorem label_allowed {n : ℕ} {r : Row×ℕ} (V : RowAt n r) (N : 3≤n) :
    label r=0 ∨ label r=1 ∨ 3≤label r ∧ label r<n := by
  unfold label
  dsimp only
  rw [V.own]
  split
  · exact .inl rfl
  split
  · rename_i H
    right;right
    refine ⟨H.1,?_⟩
    let p := fromEnd r.1 3
    have E : r=nodeRow p n:=H.2
    have inc : (nodeRow p n).1.Pairwise (·<·) := E ▸ V.increasing
    have Z : p≠0 := by dsimp [p];omega
    simp [nodeRow,Z,List.pairwise_cons] at inc
    dsimp [p] at inc
    omega
  · exact .inr (.inl rfl)

def colorWord (P : Pat) : Word := (P.drop 2).map label

theorem colorWord_allowed {P : Pat} (V : Valid P) : Allowed (colorWord P) := by
  intro j H
  have J : j+2<P.length := by simp [colorWord] at H;omega
  have A := label_allowed (V.rows (j+2) J) (by omega : 3≤j+2+1)
  simp only [colorWord,List.getElem_map,List.getElem_drop]
  simpa only [Nat.add_comm 2 j] using A

theorem colorWord_tape {P : Pat} (V : Valid P) : tape (colorWord P)=colored P := by
  have N := V.base_len
  have L : (tape (colorWord P)).length=(colored P).length := by rw [tape_len,colored_len];simp [colorWord];omega
  apply List.ext_getElem L
  intro j H J
  by_cases K : j<2
  · have K' : j<base.length := by simpa [base] using K
    exact ((List.prefix_append base (rows 3 (colorWord P))).getElem K').symm.trans ((colored_valid V).starts.getElem K')
  · obtain ⟨i,rfl⟩ : ∃ i,j=i+2 := ⟨j-2,by omega⟩
    have F : i<(colorWord P).length := by rw [tape_len] at H;omega
    rw [tape_row F]
    have Jp : i+2<P.length := by simpa only [colored_len] using J
    have T : (colorWord P)[i]=label P[i+2] := by
      simp only [colorWord,List.getElem_map,List.getElem_drop,Nat.add_comm 2 i]
    have A := V.rows (i+2) Jp
    have own := A.own
    rw [T]
    simp only [colored,List.getElem_map]
    rw [color,own,if_neg (by omega)]

#print axioms label_shift
#print axioms colorWord_allowed
#print axioms colorWord_tape
end LogicUnity.CrossRepo.DotCrossRootJunkWord
