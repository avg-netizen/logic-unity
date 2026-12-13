import LogicUnity.Lanes.AstraA8.HistoryParkDormantSaves
import LogicUnity.Lanes.AstraA8.HistoryWorldPayments
import LogicUnity.Lanes.AstraA8.HistoryReceiverStages

/-! A width-six step-three caller has exactly one live
moving old slot. Strip all later dormant saves and
express the remaining source replacement as one genuine
receiving block certificate. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {W : Pat} {q : R}

def lowerSaved (Γ : List ℕ) (q : R) : List ℕ :=
  Γ.filter (fun x=>decide (x<hd q))

def replacementSaves (Γ : List ℕ) (q : R) : List ℕ :=
  History.receiving q::lowerSaved Γ q

def replaceHead (q : R) (x : ℕ) : ℕ := if x=hd q then History.receiving q else x

private theorem Real.saved_descends (u : Real Unbounded.Tape Γ W) :
    Γ.Pairwise (·>·) := by
  induction Γ with
  | nil => exact List.Pairwise.nil
  | cons i Γ ih =>
    obtain ⟨old,_,_,past,_⟩ := pushed.mp u
    refine .cons ?_ (ih old)
    intro x mem
    have b := all_saved_bound past x mem
    rw [List.length_take] at b
    omega

private theorem Real.remove_prefix {Accept : Pat→Prop} {Front : List ℕ}
    (u : Real Accept (Front++Γ) W) : Real Accept Γ W := by
  induction Front with
  | nil => exact u
  | cons i Front ih => exact ih u.tail

private theorem step_three_exact {n : ℕ} (row : RowAt n q) (width : q.1.length=6) (step : q.2=3) :
    arity q=1 ∧ act q (hd q)=History.receiving q ∧
      hd q<cutLo q ∧ hd q<History.receiving q ∧ History.receiving q < n := by
  have one : arity q=1 := by unfold arity;omega
  have j : 0<arity q := by rw [one];decide
  have e := named row j
  have first : q.1.getD 0 0=hd q := (head_getD q.1).symm
  have out : q.1.getD (q.2+0) 0=History.receiving q := by rw [step];rfl
  have s := e.2.2.2.2.2.2
  have a := e.2.2.1
  have b := e.2.2.2.1
  rw [first,out] at s
  have before : hd q<cutLo q := by
    have t := e.2.1
    rwa [first] at t
  rw [out] at a b
  exact ⟨one,act_eq row s,before,before.trans_le a,b⟩

/-- The sole old movable input of a step-three six-row
is its head. No purported dormant address above that
head can actually occur as a proper input to a fitted
donor read below the lower cut. -/
theorem step_three_old_read {n : ℕ} (row : RowAt n q)
    (width : q.1.length=6) (step : q.2=3) {x : ℕ}
    (old : x<cutLo q) (dom : Dom q x) :
    x≤hd q ∧ act q x=replaceHead q x := by
  have data := step_three_exact row width step
  by_cases small : x<hd q
  · exact ⟨small.le,by rw [Loose.fix row small,replaceHead,if_neg small.ne]⟩
  obtain ⟨y,entry⟩ := dom old
  have inp := ((dispatch row).mp entry).1.2.resolve_left small |>.resolve_right old.not_ge
  have one : (inputs q).length=1 := (lengths row).1.trans data.1
  obtain ⟨j,jp,e⟩ := List.getElem_of_mem inp
  have z : j=0 := by rw [one] at jp;omega
  subst j
  unfold inputs at e
  rw [List.getElem_take] at e
  have h := head_getD q.1
  change hd q=q.1.getD 0 0 at h
  rw [List.getD_eq_getElem _ _ (by omega)] at h
  have eq : x=hd q := e.symm.trans h.symm
  exact ⟨eq.le,by rw [eq,replaceHead,if_pos rfl,data.2.1]⟩

private theorem saved_head_split
    (u : Real Unbounded.Tape (cutLo q::Γ) W) (head : hd q∈Γ) :
    ∃ Dorm Tail,Γ=Dorm++hd q::Tail ∧
      Dorm.Pairwise (·>·) ∧ (∀ x∈Dorm,hd q<x ∧ x<cutLo q) ∧
      (∀ x∈Tail,x<hd q) ∧ lowerSaved Γ q=Tail ∧ Real Unbounded.Tape Tail W := by
  obtain ⟨D,T,split⟩ := List.append_of_mem head
  have ordered := u.saved_descends
  have lower := (pushed.mp u).2.2.2.1
  have older : ∀ x∈Γ,x<cutLo q := by
    intro x m
    have bound := all_saved_bound lower x m
    rw [List.length_take] at bound
    have lo := (pushed.mp u).2.1
    omega
  have pair := (List.pairwise_cons.mp ordered).2
  rw [split] at pair
  obtain ⟨d,t,links⟩ := List.pairwise_append.mp pair
  have above := (List.pairwise_cons.mp t).1
  have top : ∀ x∈D,hd q<x ∧ x<cutLo q := by
    intro x m
    exact ⟨links _ m _ (by simp),older _ (split.symm ▸ List.mem_append_left _ m)⟩
  have low : ∀ x∈T,x<hd q := above
  have filt : lowerSaved Γ q=T := by
    unfold lowerSaved
    rw [split,List.filter_append,List.filter_cons,if_neg (by simp : ¬decide (hd q<hd q)=true)]
    have ed : D.filter (fun x=>decide (x<hd q))=[] := List.filter_eq_nil_iff.mpr
      (fun x m=>by simp [(top x m).1.not_gt])
    have et : T.filter (fun x=>decide (x<hd q))=T := List.filter_eq_self.mpr (by
      intro z m
      exact decide_eq_true (low z m))
    rw [ed,et,List.nil_append]
  have after : Real Unbounded.Tape (D++hd q::T) W := split ▸ u.tail
  exact ⟨D,T,split,d,top,low,filt,(Real.remove_prefix after).tail⟩

/-- Every higher old save is dormant for width-six
step three. A single exact replacement world therefore
suffices for rank; it drops the old head and retains all
strictly lower saves, then pays its actual image. -/
theorem Real.step_three_self_read
    (donor : Real Unbounded.Tape (cutLo q::Γ) W) (head : hd q∈Γ)
    (recv : Real Unbounded.Tape (replacementSaves Γ q) W)
    (w : Unbounded.Tape W) (tape : Unbounded.Tape (W++[q]))
    (high : 3≤hd q) (width : q.1.length=6) (step : q.2=3)
    (fit : Fits q (spanRows W q)) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y ∧ Real Unbounded.Tape (replacementSaves Γ q) Y := by
  intro Y
  have row := rowAt_last tape.1
  have facts := step_three_exact row width step
  have range : History.receiving q≤W.length := by have b := facts.2.2.2.2;omega
  obtain ⟨D,T,e,desc,top,low,filt,_⟩ := saved_head_split donor head
  let L := hd q::T
  have repl : L.map (replaceHead q)=replacementSaves Γ q := by
    unfold L replacementSaves
    rw [List.map_cons,show replaceHead q (hd q)=History.receiving q from if_pos rfl,filt]
    conv_rhs => enter [2]; rw [←List.map_id T]
    exact congrArg (fun t=>History.receiving q::t)
      (List.map_congr_left (fun x m=>if_neg (low x m).ne))
  have active {x : ℕ} (a : activeOldNames L W q x) (b : x<cutLo q) : x≤hd q := by
    rcases a with x0|xL|⟨t,mt,mx⟩
    · omega
    · rcases List.mem_cons.mp xL with rfl|m
      · exact le_rfl
      exact (low _ m).le
    exact (step_three_old_read row width step b (fit.dom _ mt _ mx)).1
  have base : ParkingBase L W q (replaceHead q) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x sm
      unfold replaceHead
      rw [if_neg (by omega)]
    · intro x ml
      rcases List.mem_cons.mp ml with rfl|m
      · exact facts.2.2.1
      exact (low _ m).trans facts.2.2.1
    · intro x m b
      have a := active m b
      unfold replaceHead
      split_ifs
      · exact range
      · have le := (rowAt_last tape.1).own
        have h := (cuts row).1
        have u := (cuts row).2
        have k : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
        omega
    · intro a b ha hb bCut ab
      have al := active ha (ab.trans bCut)
      have bl := active hb bCut
      unfold replaceHead
      split_ifs <;> have := facts.2.2.2.1 <;> omega
    · intro t mt x mx old
      exact (step_three_old_read row width step old (fit.dom _ mt _ mx)).2.symm
  have u : Real Unbounded.Tape (cutLo q::(D++L)) W := by unfold L;rw [←e];exact donor
  have o := Real.park_dormant_self_read u (repl.symm ▸ recv) w tape high fit base desc
    (fun _ m=>(top _ m).2) (fun _ m _ a b=>(active a b).trans_lt (top _ m).1)
  exact ⟨o.1,o.2.1,repl ▸ o.2.2.1⟩

/-- The replacement world is equivalent to one target
suffix block over all old saves strictly below the
head. This is the remaining real certificate, not a
need for extra slots above the actual archive. -/
theorem step_three_replacement_iff_suffix
    (donor : Real Unbounded.Tape (cutLo q::Γ) W) (head : hd q∈Γ)
    (w : Unbounded.Tape W) (tape : Unbounded.Tape (W++[q]))
    (high : 3≤hd q) (width : q.1.length=6) (step : q.2=3) :
    Real Unbounded.Tape (replacementSaves Γ q) W ↔
      Block Unbounded.Tape (lowerSaved Γ q) (History.receiving q) (W.drop (History.receiving q-1)) := by
  obtain ⟨D,T,_,_,_,old,e,u⟩ := saved_head_split donor head
  have facts := step_three_exact (rowAt_last tape.1) width step
  have hi : History.receiving q≤W.length := by have b := facts.2.2.2.2;omega
  unfold replacementSaves
  rw [e]
  exact u.saveAbove w.1 (clean_stable w.1 w.2) (high.trans facts.2.2.2.1.le) hi
    (fun x m=>(old x m).trans facts.2.2.2.1)

/-- A target suffix that still calls the old head
cannot pass Clear in this weaker replacement world.
Paying a later dormant slot does not repair that
entirely different dependency. -/
theorem replacement_suffix_old_head_blocker
    (v : Valid (W++[q])) (high : 3≤hd q) (width : q.1.length=6) (step : q.2=3)
    {t : R} (used : t∈W.drop (History.receiving q-1)) (source : src t=hd q) :
    ¬Clear (lowerSaved Γ q) (History.receiving q) (W.drop (History.receiving q-1)) := by
  intro clear
  obtain ⟨_,row⟩ := row_mem v (List.mem_append_left _ (List.mem_of_mem_drop used))
  have m := src_mem row
  rw [source] at m
  rcases clear _ used _ m with small|save|late|passive
  · omega
  · have e := (List.mem_filter.mp save).2
    simp at e
  · have t := (step_three_exact (rowAt_last v) width step).2.2.2.1
    omega
  exact passive.2 source.symm

#print axioms Real.step_three_self_read
#print axioms step_three_replacement_iff_suffix
#print axioms replacement_suffix_old_head_blocker
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
