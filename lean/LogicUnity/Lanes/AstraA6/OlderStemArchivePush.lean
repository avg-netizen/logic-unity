import LogicUnity.Lanes.AstraA6.OlderStemArchiveWord

/-! A positive pure-stem choice creates a finite number of archived
copies of the active instruction. The current stem count drops by
one. Every truncation to fewer copied blocks has its own bound. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

theorem stemArchiveBlock_even {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (va : v<a) (k : ℕ) :
    WidthAnchorEven h v (stemArchiveBlock d h v a k) := by
  apply WidthAnchorEven.append
  · intro z hz
    obtain rfl := List.mem_singleton.mp hz
    refine ⟨by simp [escapeAnchor,suitable],?_⟩
    intro x hx
    simp only [escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  · intro z hz
    obtain ⟨par,cap⟩ := TerminalTail.stems d a a (a+1) k le_rfl (by omega) z hz
    exact ⟨par,fun x hx=>(cap x hx).elim (fun lo=>Or.inl (by omega)) (fun hi=>Or.inr (by omega))⟩

theorem stemArchiveRows_even {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (va : v<a) (w : List ℕ) :
    WidthAnchorEven h v (stemArchiveRows d h v a w) := by
  induction w generalizing a with
  | nil=>simp [stemArchiveRows,WidthAnchorEven]
  | cons k w ih=>
    exact (stemArchiveBlock_even dh hv va k).append (ih (va.trans_le (by omega)))

theorem stemArchiveRows_bound {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (va : v<a)
    (w : List ℕ) : ∀ z∈stemArchiveRows d h v a w, ∀ x∈z.1,x≤a+stemArchiveWidth w := by
  induction w generalizing a with
  | nil=>simp [stemArchiveRows]
  | cons k w ih=>
    intro z hz x hx
    rw [stemArchiveRows] at hz
    rcases List.mem_append.mp hz with old|new
    · exact (stemArchiveBlock_bound dh hv va k z old x hx).trans (by simp [stemArchiveWidth])
    · simpa only [stemArchiveWidth,Nat.add_assoc] using ih (va.trans_le (by omega)) z new x hx

namespace WidthAnchorRun
variable {d n : ℕ}

private theorem cut_above (C : WidthAnchorRun d n) : C.site.v<C.cut := by dsimp [cut]; omega

def appendStemArchive (C : WidthAnchorRun d n) (w : List ℕ) : WidthAnchorRun d n where
  site := C.site
  tail := C.tail++stemArchiveRows d C.site.h C.site.v C.cut w
  even := C.even.append (stemArchiveRows_even C.site.dh C.site.hv C.cut_above w)
  legal := by
    let P := stemArchiveRows d C.site.h C.site.v C.cut w
    have sz : C.site.v+(C.tail++P).length+3=C.cut+stemArchiveWidth w := by
      simp only [List.length_append,P,stemArchiveRows_length,cut]
      omega
    change EscapeAdmissible C.site.h C.site.v (C.site.v+(C.tail++P).length+3)
      (C.site.widthAnchorBody (C.tail++P))
    rw [sz,show C.site.widthAnchorBody (C.tail++P)=C.site.widthAnchorBody C.tail++P by
      simp only [EscapeSite.widthAnchorBody,List.append_assoc]]
    intro z hz x hx
    rcases List.mem_append.mp hz with old|new
    · exact (C.legal z old x hx).elim Or.inl (fun R=>Or.inr ⟨R.1,R.2.trans le_self_add⟩)
    · have even := stemArchiveRows_even C.site.dh C.site.hv C.cut_above w
      rcases (even z new).2 x hx with lo|hi
      · exact Or.inl lo
      · exact Or.inr ⟨hi,stemArchiveRows_bound C.site.dh C.site.hv C.cut_above w z new x hx⟩

theorem appendStemArchive_cut (C : WidthAnchorRun d n) (w : List ℕ) :
    (C.appendStemArchive w).cut=C.cut+stemArchiveWidth w := by
  simp only [cut,appendStemArchive,List.length_append,stemArchiveRows_length]
  omega

theorem appendStemArchive_input_zero (C : WidthAnchorRun d n) (w : List ℕ) :
    (C.appendStemArchive w).input 0=C.input 0++
      stemArchiveRows d C.site.h C.site.v C.cut w := by
  simp only [appendStemArchive,input,body,anchors,templateBlocks,EscapeSite.widthAnchorBody,
    List.append_nil,List.append_assoc]

theorem same_site_tail {A B : WidthAnchorRun d n} (site : A.site=B.site)
    (tail : A.tail=B.tail) : A=B := by
  cases A
  cases B
  cases site
  cases tail
  rfl

theorem appendStemArchive_append (C : WidthAnchorRun d n) (w z : List ℕ) :
    (C.appendStemArchive w).appendStemArchive z=C.appendStemArchive (w++z) := by
  apply same_site_tail (A:=(C.appendStemArchive w).appendStemArchive z) (B:=C.appendStemArchive (w++z)) rfl
  change (C.tail++stemArchiveRows d C.site.h C.site.v C.cut w)++
      stemArchiveRows d C.site.h C.site.v (C.appendStemArchive w).cut z=
    C.tail++stemArchiveRows d C.site.h C.site.v C.cut (w++z)
  rw [C.appendStemArchive_cut w,stemArchiveRows_append,List.append_assoc]

def rebaseSameWindow (C : WidthAnchorRun d n) (site : EscapeSite d n)
    (h : site.h=C.site.h) (v : site.v=C.site.v) : WidthAnchorRun d n where
  site := site
  tail := C.tail
  even := by rw [h,v]; exact C.even
  legal := by
    change EscapeAdmissible site.h site.v (site.v+C.tail.length+3)
      ([escapeLink d site.h site.v]++templateBlock site.h site.v (site.v+1) [none]++C.tail)
    rw [h,v]
    exact C.legal

/-- The active mixed base may be relocated and have a larger carried
prefix; no stem instruction is introduced into its active tail. -/
def StemBaseShift (C D : WidthAnchorRun d n) : Prop :=
  D.site.h=C.site.v ∧ ∃ W, C.cut≤W ∧ D.site.v=W ∧
    D.tail=C.tail.map (escapeRollRow C.site.h C.site.v C.site.v W)

abbrev StemBaseOrbit (C D : WidthAnchorRun d n) : Prop :=
  Relation.ReflTransGen StemBaseShift C D

theorem advance_appendStemArchive (C : WidthAnchorRun d n) (w : List ℕ) (i : ℕ) :
    ∃ D : WidthAnchorRun d n, C.StemBaseShift D ∧
      (C.appendStemArchive w).advance i=D.appendStemArchive w := by
  let Y := C.appendStemArchive w
  let j := stemArchiveWidth w+i
  let W := Y.cut+i
  let R := C.advance j
  let Z := Y.advance i
  have Wj : C.cut+j=W := by
    dsimp only [W,j,Y]
    rw [C.appendStemArchive_cut w,Nat.add_assoc]
  have h : Z.site.h=R.site.h := rfl
  have v : Z.site.v=R.site.v := Wj.symm
  let D := R.rebaseSameWindow Z.site h v
  let f := escapeRollRow C.site.h C.site.v C.site.v W
  have RR : D.tail=C.tail.map f := by
    change C.tail.map (escapeRollRow C.site.h C.site.v C.site.v (C.cut+j))=_
    rw [Wj]
  have KK : D.cut=C.cut+(W-C.site.v) := by
    change W+D.tail.length+3=_
    rw [RR,List.length_map]
    have eq : C.cut=C.site.v+C.tail.length+3 := rfl
    have lo : C.site.v≤W := by dsimp only [W,Y]; rw [C.appendStemArchive_cut]; have := C.cut_above; omega
    omega
  have map := stemArchiveRows_roll C.site.dh C.site.hv C.cut_above.le
    (show C.site.v≤W from by dsimp only [W,Y]; rw [C.appendStemArchive_cut]; have := C.cut_above; omega) w
  have lower : C.cut≤W := by rw [←Wj]; exact le_self_add
  refine ⟨D,⟨rfl,W,lower,rfl,RR⟩,same_site_tail rfl ?_⟩
  change (C.tail++stemArchiveRows d C.site.h C.site.v C.cut w).map f=
    D.tail++stemArchiveRows d C.site.v W D.cut w
  rw [List.map_append,←RR,KK]
  rw [show (stemArchiveRows d C.site.h C.site.v C.cut w).map f=_
    from map]

theorem stemArchive_copy (C : WidthAnchorRun d n) (k m : ℕ) :
    let w := List.replicate (2^(m+1)-1) (k+1)
    let Y := C.appendStemArchive w
    E (C.anchorSite.olderStemCut (k+1)) (m+1)=some (Y.anchorSite.olderStems (k+1)) := by
  let U := C.input 0
  let a := C.cut
  let d0 := C.site.dh
  let hv := C.site.hv
  let va := C.cut_above
  let P := stemArchiveBlock d C.site.h C.site.v a (k+1)
  let L := suffixLayout a P (by simp [P]) (by
    intro z hz x hx
    simpa [P] using stemArchiveBlock_bound d0 hv va (k+1) z hz x hx)
  let r := (2:ℕ)^(m+1)-1
  let w := List.replicate r (k+1)
  let Y := C.appendStemArchive w
  have len : U.length+1=a := C.input_length 0
  have a3 : 3≤a := by dsimp [a]; omega
  have sig : (C.anchorSite.olderStems (k+1))=U++P := by
    simp only [EscapeSite.olderStems,anchorSite,C.input_succ (0),Nat.zero_add,Nat.add_zero,U,a,P,stemArchiveBlock,
      List.append_assoc]
  have F := E_suffix (B:=P) len a3 (by simp [P])
    (by intro z hz x hx; simpa [P,a] using stemArchiveBlock_bound d0 hv va (k+1) z hz x hx)
    ((U++P).length+1) (m+1)
  change E ((U++P)++[nodeRow a ((U++P).length+1)]) (m+1)=some (U++L.blocks a (2^(m+1))) at F
  have W := stemArchiveRows_replicate_blocks d0 hv va (k+1) (2^(m+1))
  change L.blocks a (2^(m+1))=stemArchiveRows d C.site.h C.site.v a (List.replicate (2^(m+1)) (k+1)) at W
  have pos : 0<(2:ℕ)^(m+1) := by positivity
  have R : r+1=2^(m+1) := by dsimp [r]; omega
  rw [W,←R,List.replicate_succ',stemArchiveRows_snoc,←List.append_assoc,←show Y.input 0=U++
    stemArchiveRows d C.site.h C.site.v a w from C.appendStemArchive_input_zero w] at F
  have ys : Y.anchorSite.olderStems (k+1)=Y.input 0++
      stemArchiveBlock d C.site.h C.site.v (a+stemArchiveWidth w) (k+1) := by
    rw [←show Y.cut=a+stemArchiveWidth w from C.appendStemArchive_cut w]
    simp only [EscapeSite.olderStems,anchorSite,Y.input_succ 0,Nat.zero_add,Nat.add_zero,List.append_assoc,
      stemArchiveBlock,show Y.site=C.site from rfl]
  rw [←ys] at F
  change E ((C.anchorSite.olderStems (k+1))++
    [nodeRow a ((C.anchorSite.olderStems (k+1)).length+1)]) (m+1)=_
  rw [sig]
  exact F

theorem stemArchive_push_normalizes (C : WidthAnchorRun d n) (k m : ℕ) :
    let w := List.replicate (2^(m+1)-1) (k+1)
    let Y := C.appendStemArchive w
    (E (C.anchorSite.olderStemCut (k+1)) (m+1)).bind (moves n)=some (Y.anchorSite.olderStemCut k) := by
  rw [C.stemArchive_copy k m,Option.bind_some]
  exact EscapeSite.older_stems_moves _ _

theorem after_appendStemArchive (C : WidthAnchorRun d n) (w : List ℕ) (j : ℕ) :
    ∃ D : WidthAnchorRun d n, C.StemBaseOrbit D ∧
      (C.appendStemArchive w).after j=D.appendStemArchive w := by
  induction j generalizing C with
  | zero=>exact ⟨C,.refl,rfl⟩
  | succ j ih=>
    obtain ⟨D,shift,e⟩ := C.advance_appendStemArchive w j
    obtain ⟨B,orbit,eq⟩ := ih D
    refine ⟨B,(Relation.ReflTransGen.single shift).trans orbit,?_⟩
    change ((C.appendStemArchive w).advance j).after j=B.appendStemArchive w
    rw [e]
    exact eq

theorem appendStemArchive_singleton_core (C : WidthAnchorRun d n) (k : ℕ) :
    (C.appendStemArchive [k+1]).tail=C.archivedCoreTail [] k := by
  simp [appendStemArchive,stemArchiveRows,stemArchiveBlock,archivedCoreTail,
    mixedPairRows,pairWordWidth,List.append_assoc]

/-- When the active chart is bare, the complete anchor roll returns
the last archived stem instruction with one fewer retained stem. -/
theorem stemArchive_pop_normalizes (C : WidthAnchorRun d n) (w : List ℕ) (k m : ℕ) :
    let X := C.appendStemArchive (w++[k+1])
    ∃ D : WidthAnchorRun d n, C.StemBaseOrbit D ∧
      (E (X.anchorSite.olderStemCut 0) (m+1)).bind (moves (2^(m+1)+n))=
        some ((D.appendStemArchive w).anchorSite.olderStemCut k) := by
  let X := C.appendStemArchive (w++[k+1])
  let len := (2:ℕ)^(m+1)
  obtain ⟨D,orbit,e⟩ := C.after_appendStemArchive (w++[k+1]) len
  let Y := D.appendStemArchive w
  have tail : (X.after len).tail=Y.archivedCoreTail [] k := by
    rw [show X.after len=D.appendStemArchive (w++[k+1]) from e,
      ←D.appendStemArchive_append, Y.appendStemArchive_singleton_core]
  have site : Y.site=(X.after len).site := by rw [show X.after len=D.appendStemArchive (w++[k+1]) from e]; rfl
  have N := (X.after len).archived_core_normalizes Y site [] k tail
  rw [EscapeSite.walkPairWord_nil] at N
  refine ⟨D,orbit,?_⟩
  change (E (X.anchorSite.olderStemCut 0) (m+1)).bind (moves (len+n))=
    some (Y.anchorSite.olderStemCut k)
  rw [X.copy_factor X.anchorSite rfl rfl,Option.bind_some]
  exact moves_append_checked (X.moves_after len) N

end WidthAnchorRun
end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.stemArchive_push_normalizes

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.advance_appendStemArchive

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.stemArchive_pop_normalizes
