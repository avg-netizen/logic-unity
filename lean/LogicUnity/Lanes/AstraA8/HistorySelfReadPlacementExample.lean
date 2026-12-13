import LogicUnity.Lanes.AstraA8.HistorySelfReadPlacement
import LogicUnity.Lanes.AstraA8.HistoryCleanMatchedDebtExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.SelfReadPlacementExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 2000000

def T₃ := base++[nodeRow 0 3]
def T₄ := T₃++[nodeRow 0 4]
def T₅ := T₄++[nodeRow 0 5]
def T₆ := T₅++[nodeRow 4 6]
def T₇ := T₆++[nodeRow 0 7]
def T₈ := T₇++[nodeRow 0 8]
def T₉ := T₈++[nodeRow 0 9]
def W := T₉++[nodeRow 0 10]
def tag : R := ([3,4,6,8,11,12],2)
def place (x : ℕ) : ℕ := if x≤3 then x else if x≤5 then x+4 else x+5

local macro "syntax_tape" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide⟩)

local macro "add_node" u:term : tactic =>
  `(tactic| exact Real.cons Unbounded.policy $u (by decide)
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by decide) (by syntax_tape))

private theorem rootWorld : Unbounded.Real [] base :=
  ⟨by decide,(ranked_iff_acc (valid_iff_syntax.mpr (by decide))).mp
    ⟨_,.zero (by decide)⟩⟩

private theorem denseSeven : Unbounded.Real [7,6,5,4,3] T₇ := by
  have a : Unbounded.Real [3] T₃ := by add_node rootWorld
  have b : Unbounded.Real [4,3] T₄ := by add_node a
  have c : Unbounded.Real [5,4,3] T₅ := by add_node b
  have d : Unbounded.Real [6,5,4,3] T₆ := by add_node c
  add_node d

private theorem olderDonor : Unbounded.Real [6,5,4,3] W := by
  have a : Unbounded.Real [8,7,6,5,4,3] T₈ := by add_node denseSeven
  have b : Unbounded.Real [9,8,7,6,5,4,3] T₉ := by add_node a
  have c : Unbounded.Real [10,9,8,7,6,5,4,3] W := by add_node b
  exact c.tail.tail.tail.tail

private theorem receiver : Unbounded.Real [9,8,3] W := by
  let D : Pat := [nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 4 6,nodeRow 0 7]
  have w : Unbounded.Tape (base++D) := by syntax_tape
  have ra : A (base++D) := show A T₇ from denseSeven.base.2
  have fs : Ren base.length base.length (fun _=>True) id :=
    ⟨by decide,le_rfl,by simp,by simp,by simp,by simp,fun _ _ h=>h⟩
  have offer : Offered [] base.length (fun _=>True) id := by
    intro x _ h
    exact .inl h
  have moved := Unbounded.simple_action fs List.prefix_rfl w.1 w.2 ra
    (by simp [OnRows]) offer (by unfold Simple; decide)
  have same : mapRow id=id := by funext t;simp [mapRow]
  have pay : Unbounded.Block [] (base.length+1) D := by
    simpa only [same,List.map_id] using moved
  have a : Unbounded.Real [3] T₇ := show Unbounded.Real [base.length+1] (base++D) from
    Real.cons Unbounded.policy rootWorld (by decide) pay (by decide) w
  have b : Unbounded.Real [8,3] T₈ := by add_node a
  have c : Unbounded.Real [9,8,3] T₉ := by add_node b
  exact Real.extend Unbounded.policy c
    (Unbounded.simple_row (Or.inl (by decide)) (by unfold Clear;decide)) (by syntax_tape)

/-- The actual old read moves source 4 to 8. Save 5 does not
belong to the literal domain, but a placed dormant slot can
receive an existing real receipt at 9. The donor need not
be re-found in a separate native tape. -/
theorem dormant_receipt_placement :
    ¬Dom tag 5 ∧ ¬Unbounded.Real ([5,4,3].map (act tag)) W ∧
    Ranked (W++[tag]) ∧ M (W++[tag])=some (W++[nodeRow 8 11,nodeRow 0 12]) ∧
    Unbounded.Real [9,8,3] (W++[nodeRow 8 11,nodeRow 0 12]) := by
  have tape : Unbounded.Tape (W++[tag]) := by syntax_tape
  have recv : Unbounded.Real ([5,4,3].map place) W := receiver
  have birth : Ren (cutLo tag-1) W.length (SelfReadNames [5,4,3] W tag) place := by
    refine ⟨by decide,by decide,?_,?_,?_,?_,?_⟩
    · exact fun _ h=>.inl h
    · intro x h;unfold place;rw [if_pos (by omega)]
    · intro x h
      exact .inr (.inr (.inl (by change 6≤x; change 5<x at h;omega)))
    · intro x h
      change 5<x at h
      change place x=x+(10-5)
      unfold place
      rw [if_neg (by omega),if_neg (by omega)]
    intro x y _ _ h
    unfold place
    split_ifs <;> omega
  have agree : ∀ t∈spanRows W tag,∀ x∈t.1,place x=act tag x := by decide
  obtain ⟨r,m,z,_⟩ := Real.clean_self_read_placement (q:=tag) olderDonor recv tape (by decide)
    (fits_of_copy tape.1 (by decide) (by decide)) birth agree
  refine ⟨?_,?_,r,m,z⟩
  · intro within
    obtain ⟨y,hy⟩ := within (by decide)
    rw [show apEntry tag.1 tag.2 5=none by decide] at hy
    contradiction
  intro no
  have eq : [5,4,3].map (act tag)=[0,8,6] := by decide
  rw [eq] at no
  have impossible := (pushed.mp no).2.1
  omega

/-- The earlier width-six control cannot reuse this donor's
same-tape certificate by *any* placement of its two older
slots. Source 3 moves to 5 exactly at its native use, and no
older slot at or above 3 exists. The caller nevertheless has
an independently verified rank. -/
theorem lowest_source_no_placement :
    let Z := Unbounded.Example.P₉
    let q := CleanMatchedDebtExample.tag
    Real Unbounded.Tape (cutLo q::[4,3]) Z ∧ Ranked (Z++[q]) ∧
    ¬(∃ f, Ren (cutLo q-1) Z.length (SelfReadNames [4,3] Z q) f ∧
      (∀ t∈spanRows Z q,∀ x∈t.1,f x=act q x) ∧
      Real Unbounded.Tape ([4,3].map f) Z) := by
  dsimp only
  refine ⟨Unbounded.Example.paid.tail.tail.tail.tail,
    CleanMatchedDebtExample.literal_old_fresh.2.2.2.2.2,?_⟩
  rintro ⟨f,pin,agree,recv⟩
  let q := CleanMatchedDebtExample.tag
  let Z := Unbounded.Example.P₉
  let t := nodeRow 3 5
  have read : t∈spanRows Z q := by decide
  have v : Valid (Z++[q]) := CleanMatchedDebtExample.literal_old_fresh.2.1.1
  have e : f (src t)=5 := (agree t read _ (by decide)).trans (by decide)
  obtain ⟨x,_,low,earlier,_⟩ := recv.self_read_crossed_source_spare v (by decide)
    pin read (by decide) (by decide)
    (by rw [e];decide) (by rw [e];decide)
  change x<3 at earlier
  omega

#print axioms dormant_receipt_placement
#print axioms lowest_source_no_placement
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds.SelfReadPlacementExample
