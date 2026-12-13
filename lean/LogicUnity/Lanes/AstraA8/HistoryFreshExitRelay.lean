import LogicUnity.Lanes.AstraA8.HistoryInterstitialFreshSlots

/-! The active width-six return has only two genuine
shapes. Failing to move to an earlier old head is an
exact step-two relay from the two old inputs to the
lower cut and Fresh target. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ : List ℕ} {W : Pat} {q : R}

def secondInput (q : R) : ℕ := q.1.getD 1 0

private theorem step_two_exact {n : ℕ} (row : RowAt n q) (width : q.1.length=6) (step : q.2=2) :
    arity q=2 ∧ act q (hd q)=cutLo q ∧
      act q (secondInput q)=History.receiving q ∧
      hd q<secondInput q ∧ secondInput q<cutLo q := by
  have two : arity q=2 := by unfold arity;omega
  have ja : 0<arity q := by rw [two];decide
  have jb : 1<arity q := by rw [two];decide
  have fn : q.1.getD 0 0=hd q := (head_getD q.1).symm
  have lo : cutLo q=q.1.getD 2 0 := by unfold cutLo fromEnd;rw [step,width]
  have a := (named row ja).2.2.2.2.2.2
  have b := (named row jb).2.2.2.2.2.2
  rw [fn,step,Nat.add_zero,←lo] at a
  rw [step] at b
  have left : hd q<secondInput q := by
    unfold secondInput
    rw [←fn,List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ (by omega)]
    exact List.pairwise_iff_getElem.mp row.increasing _ _ _ _ (by decide)
  have aa : apEntry q.1 q.2 (hd q)=some (cutLo q) := by simpa only [step] using a
  have bb : apEntry q.1 q.2 (secondInput q)=some (History.receiving q) := by
    simpa only [step,secondInput,History.receiving,Nat.reduceAdd] using b
  exact ⟨two,act_eq row aa,act_eq row bb,left,(named row jb).2.1⟩

private theorem step_two_inputs_all {n x : ℕ} (row : RowAt n q)
    (width : q.1.length=6) (step : q.2=2) (lo : hd q≤x) (hi : x<cutLo q)
    (dom : Dom q x) : x=hd q ∨ x=secondInput q := by
  obtain ⟨y,e⟩ := dom hi
  have i := ((dispatch row).mp e).1.2.resolve_left (not_lt.mpr lo) |>.resolve_right hi.not_ge
  obtain ⟨j,jp,e⟩ := List.getElem_of_mem i
  have small : j<2 := by rwa [(lengths row).1,(step_two_exact row width step).1] at jp
  unfold inputs at e
  rw [List.getElem_take] at e
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · exact .inl (e.symm.trans (by unfold hd;rw [head_getD,List.getD_eq_getElem _ _ (by omega)]))
  exact .inr (e.symm.trans (by unfold secondInput;rw [List.getD_eq_getElem _ _ (by omega)]))

def EarlierOrRelay (q : R) (p b : ℕ) : Prop :=
  b<hd q ∧ act q b=b ∨
    q.2=2 ∧ b=hd q ∧ p=secondInput q ∧
      act q b=cutLo q ∧ act q p=History.receiving q

/-- Classification of all genuinely moving external
returns through a width-six high call, independent of
the number or shape of intervening donor copies. -/
theorem width_six_earlier_or_relay {n p b : ℕ} (row : RowAt n q)
    (width : q.1.length=6) (ord : b<p) (old : p<cutLo q)
    (db : Dom q b) (dp : Dom q p) : EarlierOrRelay q p b := by
  by_cases earlier : b<hd q
  · exact .inl ⟨earlier,Loose.fix row earlier⟩
  have steps : q.2=2 ∨ q.2=3 := by
    have a := row.step
    unfold StepAllowed at a
    omega
  rcases steps with two|three
  · have b0 := step_two_inputs_all row width two (by omega) (ord.trans old) db
    have p0 := step_two_inputs_all row width two (by omega) old dp
    obtain ⟨_,a,c,d,_⟩ := step_two_exact row width two
    rcases b0 with rfl|rfl <;> rcases p0 with rfl|rfl
    · omega
    · exact .inr ⟨two,rfl,rfl,a,c⟩
    · omega
    · omega
  have b0 := (step_three_old_read row width three old dp).1
  omega

/-- The relay cannot itself have two named inputs. Its
head and source are the two outer old named inputs; any
genuine row entry strictly between them would be an
undefined old reference of the outer action. -/
theorem step_two_relay_arity {n : ℕ} {t : R} (row : RowAt n q)
    (width : q.1.length=6) (step : q.2=2) (high : 3≤hd q)
    (inc : List.Pairwise (·<·) t.1) (fits : t.2+2≤t.1.length)
    (ht : hd t=hd q) (st : src t=secondInput q)
    (all : ∀ x∈t.1,Dom q x) : arity t≤1 := by
  by_contra! many
  have arityLt : arity t<t.1.length := by unfold arity;omega
  have idx : 1<t.1.length := by omega
  let x := t.1.getD 1 0
  have x0 : hd t<x := by
    unfold hd
    rw [head_getD]
    change t.1.getD 0 0<t.1.getD 1 0
    rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ idx]
    exact List.pairwise_iff_getElem.mp inc _ _ _ _ (by decide)
  have x1 : x<cutLo t := by
    change t.1.getD 1 0<t.1.getD (arity t) 0
    rw [List.getD_eq_getElem _ _ idx,List.getD_eq_getElem _ _ arityLt]
    exact List.pairwise_iff_getElem.mp inc _ _ _ _ many
  have stepFacts := step_two_exact row width step
  have cutT : src t=cutLo t := if_neg (by rw [ht];omega)
  have innerTop : x<secondInput q := by rw [←st,cutT];exact x1
  have innerLow : hd q<x := ht ▸ x0
  have mx : x∈t.1 := by unfold x;rw [List.getD_eq_getElem _ _ idx];exact List.getElem_mem idx
  rcases step_two_inputs_all row width step innerLow.le (innerTop.trans stepFacts.2.2.2.2) (all _ mx)
    with a|b
  · omega
  · omega

/-- In the width-six class an exact non-earlier relay
must pass control to step three, not to another
step-two Fresh caller. This uses the donor's supported
entries, so stretching the receiving gap cannot evade it. -/
theorem step_two_relay_width_six_step_three {n : ℕ} {t : R} (row : RowAt n q)
    (width : q.1.length=6) (step : q.2=2) (high : 3≤hd q)
    (trow : RowAt (fromEnd t.1 2) t) (tw : t.1.length=6)
    (ht : hd t=hd q) (st : src t=secondInput q) (all : ∀ x∈t.1,Dom q x) :
    t.2=3 := by
  have a := step_two_relay_arity row width step high trow.increasing trow.step_fits ht st all
  have shape := trow.step
  unfold arity at a
  unfold StepAllowed at shape
  omega

/-- Consecutive images rule out another step-two relay
on these two literal addresses: step two needs a
second input strictly between its head and its cut.
This particular exclusion is not invariant under a
later sparse move that stretches the interval. -/
theorem no_step_two_at_adjacent_head_cut {n : ℕ} (row : RowAt n q)
    (width : q.1.length=6) (step : q.2=2) :
    cutLo q≠hd q+1 := by
  obtain ⟨_,_,_,lo,hi⟩ := step_two_exact row width step
  omega

#print axioms width_six_earlier_or_relay
#print axioms no_step_two_at_adjacent_head_cut
#print axioms step_two_relay_width_six_step_three
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Worlds (EarlierOrRelay width_six_earlier_or_relay step_two_relay_arity)
variable {Γ : List ℕ} {W : Pat} {q : R}

/-- A marked exit carries the old-width, step, and old
reference stamp of a literal row of the original read.
No descendant invents a new old head/source signature. -/
def ActualDonorOrigin (W : Pat) (q : R) (p b : ℕ) (shape : Stamp) : Prop :=
  ∃ t∈spanRows W q, src t=p ∧ hd t=b ∧ stamp t=shape

/-- The only exits that still have to be tested are the
strictly earlier-head returns and the exact step-two
relay. The tests are over arbitrary receiving contexts,
not just the current tape or a fixed number of calls. -/
theorem fresh_earlier_or_relay_transfer
    (u : Real Γ W) (w : Tape W) (tape : Tape (W++[q]))
    (big : 3≤hd q) (width : q.1.length=6) (fit : Fits q (spanRows W q))
    (strict : hd q<cutLo q) (saved : Saved Γ q) (horizon : Horizon Γ q)
    (paid : ∀ t∈spanRows W q,src t<cutLo q →
      act q (src t)≤2 ∨ act q (src t)∈Γ)
    (stop : Exits
      (fun p b (shape : Stamp)=> (act q p≤2 ∨ act q p∈Γ) ∧ ActualDonorOrigin W q p b shape ∧
        EarlierOrRelay q p b ∧ (¬b<hd q → shape.1=6 → shape.2.1=3))
      Γ W.length (W.take (cutLo q-1)) (spanRows W q) (available W q) (act q)) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ Real Γ Y := by
  intro Y
  have row := rowAt_last tape.1
  have loc := cuts row
  have lead : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
  have c : 3≤cutLo q := big.trans lead
  have mainSrc : src q=cutLo q := if_neg (by omega)
  have hc : hd q∈Γ := saved _ (head_mem row) big (by rwa [mainSrc])
  have cc : cutLo q∈Γ := by
    have e := saved _ (src_mem row) (by rw [mainSrc];exact c) le_rfl
    rwa [mainSrc] at e
  have off := Unbounded.offer u cc row big hc strict horizon
  let H := W.take (cutLo q-1)
  let D := spanRows W q
  have hlen : H.length=cutLo q-1 := by
    unfold H
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have ro : Ren H.length W.length (Dom q) (act q) := by rw [hlen];exact act_ren row big
  have F : Ren H.length W.length (available W q) (act q) :=
    ⟨ro.baseLen,ro.le,fun x z=>⟨ro.small x z,.inl z⟩,ro.fix,
      fun x z=>⟨ro.high x z,.inr (.inr (by omega))⟩,ro.shift,fun a b e=>ro.lt a.1 b.1 e⟩
  let E := fun p b shape =>(act q p≤2 ∨ act q p∈Γ) ∧ ActualDonorOrigin W q p b shape
  have mark : Mark H.length (available W q) E D := by
    refine ⟨fun t mt x mx=>⟨fit.dom _ mt _ mx,.inr (.inl ⟨t,mt,mx⟩)⟩,?_⟩
    intro t mt small
    exact ⟨paid _ mt (by change src t≤H.length at small;omega),⟨t,mt,rfl,rfl,rfl⟩⟩
  have test : Exits E Γ W.length H D (available W q) (act q) := by
    intro g K C t move len ctx fail desc valid clean used sp sl marked xSrc xHead on
    let r := mapRow (g∘act q) t
    have p : src r∈Γ.map g := by
      rcases marked.1 with small|yes
      · have low := move.fix _ small
        rw [←xSrc] at low
        exact (no_base_exit ((show src r=act q (src t) from low).trans_le small) fail.bad).elim
      rw [xSrc]
      exact List.mem_map_of_mem yes
    have moving := Unbounded.moving ctx p fail
    have rr := rowAt_last fail.tape.1
    have ht : hd t∈t.1 := by
      have L := rr.nontrivial
      simp only [mapRow,List.length_map] at L
      unfold hd
      rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have st : src t∈t.1 := by
      -- The source is an actual entry whenever the row has at least three entries
      -- and the native step has the same allowed width as its image.
      have L := rr.nontrivial
      have S := rr.step_fits
      simp only [mapRow,List.length_map] at L
      simp only [mapRow,List.length_map] at S
      unfold src cutLo fromEnd
      split <;> rw [List.getD_eq_getElem _ _ (by omega)] <;> exact List.getElem_mem _
    have mt : t∈C++[t] := by simp
    have domH := (used _ mt _ ht).1
    have domS := sp.1
    have hN : Names Γ (W.length+1) ((C++[t]).map (mapRow (act q))) (act q (hd t)) :=
      .inr (.inr (.inr ⟨_,List.mem_map_of_mem mt,List.mem_map_of_mem ht⟩))
    have sN : Names Γ (W.length+1) ((C++[t]).map (mapRow (act q))) (act q (src t)) :=
      .inr (.inr (.inr ⟨_,List.mem_map_of_mem mt,List.mem_map_of_mem st⟩))
    have ls : g (act q (hd t))<g (act q (src t)) := by
      rw [←xHead,←xSrc]
      exact moving.2.1
    have hs := (act_ren row big).cmp domH domS |>.mp ((move.ren.cmp hN sN).mp ls)
    have relay := width_six_earlier_or_relay row width hs (by omega) domH domS
    have grade : ¬hd t<hd q → (stamp t).1=6 → (stamp t).2.1=3 := by
      intro no lengthT
      rcases relay with fast|actual
      · exact (no fast.1).elim
      obtain ⟨two,bEq,sEq,_,_⟩ := actual
      have all : ∀ x∈t.1,Dom q x := fun a ma=>(used _ mt _ ma).1
      have names : ∀ x∈t.1, Names Γ (W.length+1) ((C++[t]).map (mapRow (act q))) (act q x) :=
        fun a ma=>.inr (.inr (.inr ⟨_,List.mem_map_of_mem mt,List.mem_map_of_mem ma⟩))
      have inc := rr.increasing
      change List.Pairwise (·<·) (t.1.map (g∘act q)) at inc
      rw [List.pairwise_map] at inc
      have ord : List.Pairwise (·<·) t.1 := by
        apply inc.imp_of_mem
        intro a b am bm e
        have u := (move.ren.cmp (names a am) (names b bm)).mp e
        exact (act_ren row big).cmp (all a am) (all b bm) |>.mp u
      have cutFits := rr.step_fits
      simp only [mapRow,List.length_map] at cutFits
      have ar := step_two_relay_arity row width two big ord cutFits bEq sEq all
      have form := rr.step
      simp only [mapRow,List.length_map] at form
      change t.1.length=6 at lengthT
      change t.2=3
      unfold arity StepAllowed at *
      omega
    exact stop g K C t move len ctx fail desc valid clean used sp sl ⟨marked.1,marked.2,relay,grade⟩ xSrc xHead on
  have pre : H++D<+:W := by
    unfold H D spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have bh : base<+:H := List.prefix_of_prefix_length_le w.1.starts (List.take_prefix ..)
    (by change 2≤H.length;omega)
  have start := bh.trans (List.prefix_append H D)
  have cert := action F bh (w.1.prefix start pre) (clean_pre w.2 pre)
    (acc_pre w.1 w.2 u.base.2 start pre) mark (by change Admitted Γ H.length (available W q) (act q);exact off)
    (fun _ _ _ e _ _=>e.1) test
  have run := m_run tape.1 w.2 big fit
  have vY : Tape Y := ⟨M_valid tape.1 run,clean_copied tape.1 w.2 big fit⟩
  have rank := u.extend Unbounded.policy cert vY
  refine ⟨(ranked_iff_acc tape.1).mpr (.intro _ ?_),rank⟩
  rintro Z ⟨i,e⟩
  rw [step_M (high_case tape.1 big fit) run e]
  exact rank.base.2
#print axioms fresh_earlier_or_relay_transfer
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
