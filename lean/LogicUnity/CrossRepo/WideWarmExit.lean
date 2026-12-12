import LogicUnity.CrossRepo.WideWarmArchive

/-! The last four raw moves return through old native rows.
The next limit does not have two ordinary children: its older
row still begins at the translated head. -/
namespace LogicUnity.CrossRepo.WideWarmExit

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadCompletion WideNormalizationTrace
open LogicUnity.CrossRepo.WideCleanupLocal WideCleanupMiddle
open LogicUnity.CrossRepo.WideArchive (Slice)

def firstRow (u v a c : ℕ) : Row×ℕ := X_head u v (v+1) a c
def lastRow (u v a c : ℕ) : Row×ℕ :=
  ([u,v,v+1,v+2,a,c,c+1,c+2],4)

def mixedLimit (P : Pat) (u v a c : ℕ) : Pat :=
  (P++[firstRow u v a c])++[nodeRow c (c+1)]

theorem bottom_shape (u v a c : ℕ) :
    evens [u,v,v+1] [v+2] a c=[firstRow u v a c,lastRow u v a c] := by
  simp [evens,evenHead,List.range_succ,List.range',firstRow,lastRow,X_head]

theorem one_copy {Q : Pat} {r s t : Row×ℕ} {i : ℕ}
    (begin : fromEnd t.1 (t.2+2)=i) (finish : fromEnd t.1 (t.2+1)=i+1)
    (wide : t.2+2≤t.1.length) (size : Q.length≠1)
    (read : (⟨i,[r]⟩ : Slice).Present Q)
    (map : ap r.1 t.1 t.2=some s.1) (index : r.2=s.2) :
    copied (Q++[t])=some (Q++[s]) := by
  obtain ⟨F,D,addr,rfl⟩ := read
  have c := copied_block (pre:=F) (blk:=[r]) (mid:=D) (blk':=[s]) (t:=t.1) (l:=t.2)
    wide (addr.trans begin.symm) (by simp [begin,finish])
    (by simpa only [List.length_append] using size) (by
      rcases s with ⟨s,l⟩
      simp only [optMap,map,Option.map_some,index])
  cases t
  exact c

theorem case_of_copy {Q : Pat} {t : Row×ℕ} {B : Pat}
    (l : Q.length≠1) (h : copied (Q++[t])=some B)
    (notlim : ¬(t.1.take 3=[0,1,2] ∧ t.1.length=6 ∧ t.2=3))
    (notsucc : t.1.length≠5) : case (Q++[t])=.M := by
  have len : (Q++[t]).length≠2 := by simp; omega
  rw [case,if_neg len,h,if_neg (Option.some_ne_none _),kind,if_neg len,
    List.getLast?_append,List.getLast?_singleton]
  simp [notlim,notsucc]

private theorem lastRow_map {u v a c : ℕ} (lo : 3<u) (uv : u<v) :
    ap ([0,1,2,3,u,v,v+1,v+2] : Row) (lastRow u v a c).1 4 =
      some (short a c).1 := by
  have e (z : ℕ) (hz : z≤3) : apEntry (lastRow u v a c).1 4 z=some z := by
    simp [apEntry,lastRow,fromEnd,show ¬v+2<z by omega,show z<u by omega]
  have eu : apEntry (lastRow u v a c).1 4 u=some a := by
    simp [apEntry,lastRow,fromEnd,show ¬v+2<u by omega,show u<v+1 by omega]
  have ev : apEntry (lastRow u v a c).1 4 v=some c := by
    simp [apEntry,lastRow,fromEnd,show ¬v+2<v by omega,show ¬v<u by omega,
      show v<v+1 by omega,show v≠u by omega,show u≠v by omega]
  have ev1 : apEntry (lastRow u v a c).1 4 (v+1)=some (c+1) := by
    simp [apEntry,lastRow,fromEnd,show ¬v+1<u by omega]
  have ev2 : apEntry (lastRow u v a c).1 4 (v+2)=some (c+2) := by
    simp [apEntry,lastRow,fromEnd,show ¬v+2<u by omega,show ¬v+2<v+1 by omega]
    omega
  rw [ap,if_neg (by simp [lastRow,fromEnd])]
  simp only [optMap,e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 le_rfl,eu,ev,ev1,ev2,short]

private theorem stepZ_map {u v a c : ℕ} (uv : u<v) (lo : v+1<a) (hi : a<c) :
    ap (firstRow u v a c).1 (Z a c (c+1)).1 1=some (firstRow u v c (c+1)).1 := by
  have e (z : ℕ) (hz : z<a) : apEntry (Z a c (c+1)).1 1 z=some z := by
    simp [apEntry,Z,fromEnd,show ¬c+1<z by omega,hz]
  have ea : apEntry (Z a c (c+1)).1 1 a=some c := by
    simp [apEntry,Z,fromEnd,show ¬c+1<a by omega,hi]
  have ec : apEntry (Z a c (c+1)).1 1 c=some (c+1) := by
    simp [apEntry,Z,fromEnd,show ¬c<a by omega,show c+1+c-c=c+1 by omega]
  have ec1 : apEntry (Z a c (c+1)).1 1 (c+1)=some (c+2) := by
    simp [apEntry,Z,fromEnd,show ¬c+1<a by omega,show c+1+(c+1)-c=c+2 by omega]
  have hu := e u (by omega)
  have hv := e v (by omega)
  rw [ap,if_neg (by simp [Z,fromEnd,show c≠0 by omega])]
  change optMap (apEntry (Z a c (c+1)).1 1) [u,v,v+1,a,c,c+1]=some [u,v,v+1,c,c+1,c+2]
  simp only [optMap,hu,hv,e (v+1) lo,ea,ec,ec1]

theorem firstRow_map {u v c j : ℕ} (lo : 3<u) (uv : u<v) (jc : 0<c) :
    ap ([0,1,2,u,v,v+1] : Row) (firstRow u v c j).1 3=some (nodeRow c j).1 := by
  have e (z : ℕ) (hz : z≤2) : apEntry (firstRow u v c j).1 3 z=some z := by
    simp [apEntry,firstRow,X_head,fromEnd,show ¬v+1<z by omega,show z<u by omega]
  have eU : apEntry (firstRow u v c j).1 3 u=some c := by
    simp [apEntry,firstRow,X_head,fromEnd,show ¬v+1<u by omega,uv]
  have eV : apEntry (firstRow u v c j).1 3 v=some j := by
    simp [apEntry,firstRow,X_head,fromEnd,show ¬v<u by omega]
  have eV1 : apEntry (firstRow u v c j).1 3 (v+1)=some (j+1) := by
    simp [apEntry,firstRow,X_head,fromEnd,show ¬v+1<u by omega,show ¬v+1<v by omega]
    omega
  rw [ap,if_neg (by simp [firstRow,X_head,fromEnd,show v≠0 by omega])]
  simp only [optMap,e 0 (by decide),e 1 (by decide),e 2 le_rfl,eU,eV,eV1,nodeRow,jc.ne',if_false]

theorem bottom_replay (P : Pat) (u v a c : ℕ)
    (pre : P.length+1=c) (lo : 3<u) (uv : u<v) (va : v+2<a) (ac : a<c)
    (basePre : base<+:P) (st : Stable P)
    (read0 : (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present P)
    (read1 : (⟨v+1,[([0,1,2,3,u,v,v+1,v+2],4)]⟩ : Slice).Present P) :
    Replay 4 (P++evens [u,v,v+1] [v+2] a c) (mixedLimit P u v a c) ∧
      case (mixedLimit P u v a c)=.limit := by
  let F := firstRow u v a c
  let Q := P++[F]
  let Z' := Z a c (c+1)
  let X' := firstRow u v c (c+1)
  have incl : P<+:Q := List.prefix_append ..
  have sz : Q.length≠1 := by
    have L : 2≤P.length := basePre.length_le
    simp only [Q,List.length_append,List.length_singleton]
    omega
  have stQ : Stable Q := stable_even_suffix st (by simp [F,firstRow,X_head,suitable])
  have e1 : copied (Q++[lastRow u v a c])=some (Q++[short a c]) :=
    one_copy (i:=v+1) rfl rfl (by simp [lastRow]) sz (read1.extend incl) (lastRow_map lo uv) rfl
  have baseSlice : (⟨2,[([0,1,2,3],1)]⟩ : Slice).Present Q := by
    obtain ⟨D,h⟩ := basePre.trans incl
    exact ⟨[([0,1,2],1)],D,rfl,by simpa only [base,List.append_assoc,List.cons_append,List.nil_append] using h.symm⟩
  have e2 : copied (Q++[short a c])=some (Q++[Z']) :=
    one_copy (i:=2) rfl rfl (by simp [short]) sz baseSlice rfl rfl
  have readF : (⟨c,[F]⟩ : Slice).Present Q := ⟨P,[],pre,by simp [Q]⟩
  have e3 : copied (Q++[Z'])=some (Q++[X']) :=
    one_copy (i:=c) rfl rfl (by change 3≤4; decide) sz readF (stepZ_map uv (by omega) ac) rfl
  have e4 : copied (Q++[X'])=some (Q++[nodeRow c (c+1)]) :=
    one_copy (i:=v) rfl rfl (by change 5≤6; decide) sz (read0.extend incl) (firstRow_map lo uv (by omega))
      (by simp [nodeRow,show c≠0 by omega])
  have s1 := unchanged_completion stQ (by simp [short,suitable]) e1
  have s2 := unchanged_completion stQ (by simp [Z',Z,suitable]) e2
  have s3 := unchanged_completion stQ (by simp [X',firstRow,X_head,suitable]) e3
  have s4 := unchanged_completion stQ (by simp [nodeRow,show c≠0 by omega,suitable]) e4
  have h1 := case_of_copy sz e1 (by simp [lastRow]) (by simp [lastRow])
  have h2 := case_of_copy sz e2 (by simp [short]) (by simp [short])
  have h3 := case_of_copy sz e3 (by simp [Z',Z]) (by simp [Z',Z])
  have h4 := case_of_copy sz e4 (by simp [X',firstRow,X_head,show u≠0 by omega])
    (by simp [X',firstRow,X_head])
  refine ⟨?_,?_⟩
  · rw [bottom_shape,show P++[firstRow u v a c,lastRow u v a c]=Q++[lastRow u v a c] by
      simp [Q,F,List.append_assoc]]
    exact .transient h1 s1 (.transient h2 s2 (.transient h3 s3 (.transient h4 s4 (.done _))))
  · obtain ⟨D,h⟩ := basePre.trans incl
    change case (Q++[nodeRow c (c+1)])=.limit
    rw [←h,case_node]
    simp [show c≠0 by omega]

theorem retains_two_rows (P D : Pat) (u v p q : ℕ) (addr : P.length+1=v) :
    let Q := P++evenRows [3,p,q] u v++D
    (⟨v,[([0,1,2,u,v,v+1],3)]⟩ : Slice).Present Q ∧
      (⟨v+1,[([0,1,2,3,u,v,v+1,v+2],4)]⟩ : Slice).Present Q := by
  have e : evenRows [3,p,q] u v=
      [([0,1,2,u,v,v+1],3),([0,1,2,3,u,v,v+1,v+2],4),
        evenRow [3,p,q] u v 2,evenRow [3,p,q] u v 3] := by
    simp [evenRows,List.range_succ,evenRow,head,List.range']
  dsimp only
  rw [e]
  constructor
  · refine ⟨P, ([([0,1,2,3,u,v,v+1,v+2],4),evenRow [3,p,q] u v 2,
                      evenRow [3,p,q] u v 3]++D),addr,?_⟩
    simp [List.append_assoc]
  · refine ⟨P++[([0,1,2,u,v,v+1],3)], [evenRow [3,p,q] u v 2,
                    evenRow [3,p,q] u v 3]++D,by simp; omega,?_⟩
    simp [List.append_assoc]

end LogicUnity.CrossRepo.WideWarmExit

#print axioms LogicUnity.CrossRepo.WideWarmExit.bottom_replay
#print axioms LogicUnity.CrossRepo.WideWarmExit.retains_two_rows
