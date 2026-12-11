import LogicUnity.Lanes.AstraA6.OlderWidthArchivedCore
import LogicUnity.Lanes.AstraA6.OlderArchiveMeasure

/-! The active stem-only archive is a literal finite word of anchors
followed by positive external-owner stems. Its absolute addresses
change under a raw width roll; the word does not. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def stemArchiveBlock (d h v a k : ℕ) : Pat :=
  [escapeAnchor h v a]++fixedStemRows [d,d+1,d+2,a] 3 (a+1) k

def stemArchiveWidth : List ℕ→ℕ
  | []=>0
  | k::w=>1+k+stemArchiveWidth w

def stemArchiveRows (d h v a : ℕ) : List ℕ→Pat
  | []=>[]
  | k::w=>stemArchiveBlock d h v a k++stemArchiveRows d h v (a+(1+k)) w

theorem stemArchiveRows_length (d h v a : ℕ) (w : List ℕ) :
    (stemArchiveRows d h v a w).length=stemArchiveWidth w := by
  induction w generalizing a with
  | nil=>rfl
  | cons k w ih=>simp [stemArchiveRows,stemArchiveBlock,fixedStemRows_length,stemArchiveWidth,ih] <;> omega

theorem stemArchiveRows_append (d h v a : ℕ) (w z : List ℕ) :
    stemArchiveRows d h v a (w++z)=stemArchiveRows d h v a w++
      stemArchiveRows d h v (a+stemArchiveWidth w) z := by
  induction w generalizing a with
  | nil=>simp [stemArchiveRows,stemArchiveWidth]
  | cons k w ih=>
    simp only [List.cons_append,stemArchiveRows,stemArchiveWidth,ih,List.append_assoc,Nat.add_assoc]

theorem stemArchiveRows_snoc (d h v a : ℕ) (w : List ℕ) (k : ℕ) :
    stemArchiveRows d h v a (w++[k])=stemArchiveRows d h v a w++
      stemArchiveBlock d h v (a+stemArchiveWidth w) k := by
  rw [stemArchiveRows_append]
  simp [stemArchiveRows]

theorem stemArchiveBlock_roll {d h v W a : ℕ} (dh : d+2<h)
    (hv : h<v) (a0 : v≤a) (W0 : v≤W) (k : ℕ) :
    (stemArchiveBlock d h v a k).map (escapeRollRow h v v W)=
      stemArchiveBlock d v W (a+(W-v)) k := by
  let off := W-v
  have E (x : ℕ) (hx : v≤x) :
      escapeRollAddress h v v W x=x+off := by
    simp [escapeRollAddress,show ¬x<h by omega,show x≠h by omega,off]
    omega
  have eh : escapeRollAddress h v v W h=v := by simp [escapeRollAddress]
  have ev : escapeRollAddress h v v W v=W := by rw [E _ le_rfl]; dsimp [off]; omega
  have main : escapeRollRow h v v W (escapeAnchor h v a)=escapeAnchor v W (a+off) := by
    simp only [escapeRollRow,escapeAnchor,List.map_cons,List.map_nil,eh,ev,E a a0,E (a+1) (by omega),
      show a+1+off=a+off+1 by omega]
  let T := fixedStemRows [d,d+1,d+2,a] 3 (a+1) k
  have good : TerminalTail d a T := TerminalTail.stems d a a (a+1) k le_rfl (by omega)
  have same : T.map (escapeRollRow h v v W)=T.map (mapRow (sh a off)) := by
    apply List.map_congr_left
    intro z hz
    change (z.1.map (escapeRollAddress h v v W),z.2)=(z.1.map (sh a off),z.2)
    congr 1
    apply List.map_congr_left
    intro x hx
    rcases (good z hz).2 x hx with lo|hi
    · simp [escapeRollAddress,sh,show x<h by omega,show x<a by omega]
    · rw [E x (by omega),sh,if_neg (by omega)]
  change ([escapeAnchor h v a]++T).map (escapeRollRow h v v W)=_
  rw [List.map_append,List.map_singleton,main,same]
  change [escapeAnchor v W (a+off)]++
     (fixedStemRows [d,d+1,d+2,a] 3 (a+1) k).map (mapRow (sh a off))=_
  rw [shifted_older_stems (by omega : d+2<a) (by omega : a<a+1)]
  simp only [stemArchiveBlock,show a+1+off=a+off+1 by omega,off]

theorem stemArchiveRows_roll {d h v W a : ℕ} (dh : d+2<h)
    (hv : h<v) (a0 : v≤a) (W0 : v≤W) (w : List ℕ) :
    (stemArchiveRows d h v a w).map (escapeRollRow h v v W)=
      stemArchiveRows d v W (a+(W-v)) w := by
  induction w generalizing a with
  | nil=>rfl
  | cons k w ih=>
    rw [stemArchiveRows,stemArchiveRows,List.map_append,stemArchiveBlock_roll dh hv a0 W0,
      ih (a:=a+(1+k)) (by omega)]
    rw [show a+(1+k)+(W-v)=a+(W-v)+(1+k) by omega]

@[simp] theorem stemArchiveBlock_length (d h v a k : ℕ) :
    (stemArchiveBlock d h v a k).length=1+k := by
  simp [stemArchiveBlock,fixedStemRows_length,Nat.add_comm]

theorem stemArchiveBlock_bound {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (va : v<a)
    (k : ℕ) : ∀ z∈stemArchiveBlock d h v a k, ∀ x∈z.1,x≤a+(1+k) := by
  have stems (k : ℕ) : ∀ z∈fixedStemRows [d,d+1,d+2,a] 3 (a+1) k,
      ∀ x∈z.1,x≤a+(1+k) := by
    induction k with
    | zero=>simp [fixedStemRows]
    | succ k ih=>
      intro z hz x hx
      rw [fixedStemRows] at hz
      rcases List.mem_append.mp hz with old|last
      · exact (ih z old x hx).trans (by omega)
      · obtain rfl := List.mem_singleton.mp last
        simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  intro z hz x hx
  rcases List.mem_append.mp hz with anc|stem
  · obtain rfl := List.mem_singleton.mp anc
    simp only [escapeAnchor,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  · exact stems k z stem x hx

theorem stemArchiveBlock_shift {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (va : v<a)
    (k off : ℕ) : (stemArchiveBlock d h v a k).map (mapRow (sh a off))=
      stemArchiveBlock d h v (a+off) k := by
  have eh : mapRow (sh a off) (escapeAnchor h v a)=escapeAnchor h v (a+off) := by
    simp only [mapRow,escapeAnchor,List.map_cons,List.map_nil,sh,if_pos (by omega : h<a),
      if_pos va,lt_irrefl,if_false,if_neg (by omega : ¬a+1<a),show a+1+off=a+off+1 by omega]
  simp only [stemArchiveBlock,List.map_append,List.map_singleton,eh,
    shifted_older_stems (by omega : d+2<a) (by omega : a<a+1),show a+1+off=a+off+1 by omega]

theorem stemArchiveWidth_replicate (k q : ℕ) :
    stemArchiveWidth (List.replicate q k)=(1+k)*q := by
  induction q with
  | zero=>rfl
  | succ q ih=>simp [List.replicate_succ,stemArchiveWidth,ih,Nat.mul_succ,Nat.add_comm]

theorem stemArchiveRows_replicate_blocks {d h v a : ℕ} (dh : d+2<h) (hv : h<v) (va : v<a)
    (k q : ℕ) :
    let P := stemArchiveBlock d h v a k
    let L := suffixLayout a P (by simp [P]) (by
      intro z hz x hx
      simpa [P] using stemArchiveBlock_bound dh hv va k z hz x hx)
    L.blocks a q=stemArchiveRows d h v a (List.replicate q k) := by
  dsimp only
  induction q with
  | zero=>rfl
  | succ q ih=>
    rw [Layout.blocks,ih,List.replicate_succ',stemArchiveRows_snoc,stemArchiveWidth_replicate]
    simp only [suffixLayout,stemArchiveBlock_length,Nat.add_sub_cancel_left]
    rw [stemArchiveBlock_shift dh hv va]

namespace WidthAnchorRun
variable {d n : ℕ}

/-- Keep every truncation's address bound at its own end, rather than
reusing the final chart's weaker uniform upper bound. -/
structure StemArchive (C D : WidthAnchorRun d n) (w : List ℕ) : Prop where
  site : D.site=C.site
  contents : C.tail=D.tail++stemArchiveRows d D.site.h D.site.v D.cut w
  tight : ∀ p, List.IsPrefix p w → ∃ K : WidthAnchorRun d n, K.site=D.site ∧
    K.tail=D.tail++stemArchiveRows d D.site.h D.site.v D.cut p
  positive : ∀ k∈w,0<k

theorem StemArchive.snoc_core {C D : WidthAnchorRun d n} {w : List ℕ} {k : ℕ}
    (S : C.StemArchive D (w++[k+1])) :
    ∃ K : WidthAnchorRun d n, K.StemArchive D w ∧ K.site=C.site ∧
      C.tail=K.archivedCoreTail [] k := by
  obtain ⟨K,site,tail⟩ := S.tight w (List.prefix_append ..)
  have Kcut : K.cut=D.cut+stemArchiveWidth w := by
    change K.site.v+K.tail.length+3=D.site.v+D.tail.length+3+stemArchiveWidth w
    rw [site,tail,List.length_append,stemArchiveRows_length]
    omega
  refine ⟨K,⟨site.symm,tail,?_,?_⟩,site.trans S.site,?_⟩
  · intro p h
    exact S.tight p (h.trans (List.prefix_append ..))
  · intro i hi
    exact S.positive i (List.mem_append_left _ hi)
  · rw [S.contents,stemArchiveRows_snoc,archivedCoreTail,site,tail,Kcut]
    simp [stemArchiveBlock,mixedPairRows,pairWordWidth,List.append_assoc]

end WidthAnchorRun

theorem WidthAnchorRun.empty_archive_normalizes {d n : ℕ} (C : WidthAnchorRun d n)
    (empty : C.tail=[]) : moves (n+1) (C.input 0)=some (C.site.pattern []) := by
  let u := C.site
  have F := moves_escape_normalized (d:=d) (n:=n) (pre:=u.pre) (h:=u.h) (v:=u.v)
    [] (show TemplateFits 1 ([]++[none]) from trivial) 0 u.dh u.hv u.size u.stable u.chain
  rw [←u.after_eq [] 0] at F
  simpa only [WidthAnchorRun.input,WidthAnchorRun.body,WidthAnchorRun.anchors,
    templateBlocks,EscapeSite.widthAnchorBody,EscapeSite.after,empty,List.append_nil,
    templateBlock,templateRows,List.nil_append,List.append_assoc,Nat.zero_add,Nat.mul_zero,Nat.add_zero,u] using F

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.stemArchiveRows_roll

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.empty_archive_normalizes

#print axioms LogicUnity.Lanes.AstraA6.WidthAnchorRun.StemArchive.snoc_core
