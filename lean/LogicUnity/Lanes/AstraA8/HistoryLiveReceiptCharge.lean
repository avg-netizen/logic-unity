import LogicUnity.Lanes.AstraA8.HistoryReceiptExposureCore
import LogicUnity.Lanes.AstraA8.HistoryWideReceiptQuota
import LogicUnity.Lanes.AstraA8.HistoryOneLowerExactDebtRelay

/-! A transported old receipt counts as live only
when it occurs in the actual donor read. In the
absence of a newly live older role the charged exit
strictly descends in live count or input arity. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ : List ℕ} {W Z : Pat} {q r : R} {x : ℕ} {g : ℕ→ℕ}

def liveLowerReceipts (Γ : List ℕ) (W : Pat) (q : R) : Finset ℕ :=
  (lowerReceipts Γ (hd q)).filter
    (fun x=>(spanRows W q).any (fun t=>t.1.contains x)=true)

theorem liveLowerReceipts_mem :
    x∈liveLowerReceipts Γ W q ↔ x∈Γ ∧ x < hd q ∧ ∃ t∈spanRows W q,x∈t.1 := by
  simp only [liveLowerReceipts,lowerReceipts,Finset.mem_filter,List.mem_toFinset,List.any_eq_true,
    List.contains_iff_mem,and_assoc]

theorem liveLowerReceipts_after_payment {limit : ℕ} (h : Horizon Γ q) (head : hd q∈Γ) :
    liveLowerReceipts (Paid Γ q limit) W q=liveLowerReceipts Γ W q := by
  unfold liveLowerReceipts
  rw [lowerReceipts_after_payment h head]

theorem liveLower_image_card (order : Carries Γ g) :
    ((liveLowerReceipts Γ W q).image g).card=(liveLowerReceipts Γ W q).card := by
  apply Finset.card_image_of_injOn
  intro x mx y my eq
  have hx := (liveLowerReceipts_mem.mp mx).1
  have hy := (liveLowerReceipts_mem.mp my).1
  rcases lt_trichotomy x y with le|same|ge
  · exact ((order _ hx _ hy le).ne eq).elim
  · exact same
  exact ((order _ hy _ hx ge).ne' eq).elim

def LiveInputGrade (Γ : List ℕ) (W : Pat) (q : R)
    (Δ : List ℕ) (Z : Pat) (r : R) : Prop :=
  (liveLowerReceipts Δ Z r).card < (liveLowerReceipts Γ W q).card ∨
    ((liveLowerReceipts Δ Z r).card≤(liveLowerReceipts Γ W q).card ∧ arity r < arity q)

/-- Compare the before/after active palettes of this
specific charged witness, without choosing another
receiving test. -/
theorem live_grade_or_innovation_for {K C : Pat} {t : R} {Accept : Pat→Prop}
    (u : Worlds.Real Accept Γ W) (row : RowAt (W.length+1) q) (high : 3≤hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1)) (used : OnRows (available W q) (C++[t]))
    (v : Valid (K++C.map (mapRow (g∘act q))++[mapRow (g∘act q) t]))
    (nextHigh : 3≤hd (mapRow (g∘act q) t))
    (charge : (lowerReceipts (Γ.map g) (hd (mapRow (g∘act q) t))).card <
      (lowerReceipts Γ (hd q)).card ∨ arity (mapRow (g∘act q) t) < arity q) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    LiveInputGrade Γ W q (Γ.map g) Z r ∨
      ∃ x∈liveLowerReceipts (Γ.map g) Z r,x∉(liveLowerReceipts Γ W q).image g := by
  let r := mapRow (g∘act q) t
  let Z := K++C.map (mapRow (g∘act q))
  have order : Carries Γ g := fun _ mx _ my=>move.lt (.inr (.inl mx)) (.inr (.inl my))
  by_cases new : ∃ x∈liveLowerReceipts (Γ.map g) Z r,x∉(liveLowerReceipts Γ W q).image g
  · exact .inr new
  left
  have sub : liveLowerReceipts (Γ.map g) Z r⊆(liveLowerReceipts Γ W q).image g :=
    fun x mx=>Classical.byContradiction (fun absent=>new ⟨x,mx,absent⟩)
  have lens := liveLower_image_card (W:=W) (q:=q) order
  rcases charge with drops|arityDrop
  · left
    have s : src q=cutLo q := if_neg (by omega)
    have top : cutLo q∈Γ := by
      have eq := saved _ (src_mem row) (s.symm ▸ high.trans moving.le) le_rfl
      rwa [s] at eq
    have head := saved _ (head_mem row) high (s.symm ▸ moving.le)
    have earlier : hd r < g (hd q) := by
      by_contra! le
      have c := lowerReceipts_card_mono (Γ:=Γ.map g) le
      rw [lowerReceipts_card_map order head] at c
      exact drops.not_ge c
    have rTag := rowAt_last v
    have hMem : hd t∈t.1 := by
      have len := rTag.nontrivial
      simp only [mapRow,List.length_map] at len
      unfold hd
      rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    let T := C++[t]
    have domain : OnRows (Dom q) T := fun r mr x mx=>(used r mr x mx).1
    have hv := mapped_keep (Γ:=Γ) (n:=W.length) (f:=act q) domain t (by simp [T]) (hd t) hMem
    have f := move.ren_comp pin (act_ren row high)
    have hr : hd r=g (act q (hd t)) := f.head _
    have prior : hd t < hd q := by
      by_contra! h
      have a := act_band row hv.1 h
      rw [hr] at earlier
      have low := (move.ren.cmp hv.2 (.inr (.inl head))).mp earlier
      omega
    have fix := Loose.fix row prior
    rw [fix] at hr
    have actualHigh := nextHigh
    have nativeHigh : 3≤hd t := by
      by_contra! small
      rw [hr,move.fix _ (by omega)] at actualHigh
      omega
    have tagged := used t (by simp) _ hMem
    have save := (Worlds.saved_of_supported_left_for u head top moving tagged prior).resolve_left (by omega)
    have occurs : ∃ t0∈spanRows W q,hd t∈t0.1 := by
      rcases tagged.2 with low|seen|high
      · omega
      · exact seen
      omega
    have live : hd t∈liveLowerReceipts Γ W q := liveLowerReceipts_mem.mpr ⟨save,prior,occurs⟩
    have present := Finset.mem_image_of_mem g live
    have absent : g (hd t)∉liveLowerReceipts (Γ.map g) Z r := by
      intro m
      have small := (liveLowerReceipts_mem.mp m).2.1
      omega
    have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,fun eq=>absent (eq.symm ▸ present)⟩)
    rwa [lens] at strict
  right
  exact ⟨(Finset.card_le_card sub).trans_eq lens,arityDrop⟩

theorem live_grade_or_innovation_of_charged {K C : Pat} {t : R}
    (u : Real Γ W) (row : RowAt (W.length+1) q) (high : 3≤hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (move : SparseMove Γ (W.length+1) ((C++[t]).map (mapRow (act q))) g)
    (pin : K.length+1=g (W.length+1)) (used : OnRows (available W q) (C++[t]))
    (bad : Obstruction (Γ.map g) (K++C.map (mapRow (g∘act q))) (mapRow (g∘act q) t))
    (charge : (lowerReceipts (Γ.map g) (hd (mapRow (g∘act q) t))).card <
      (lowerReceipts Γ (hd q)).card ∨ arity (mapRow (g∘act q) t) < arity q) :
    let r := mapRow (g∘act q) t
    let Z := K++C.map (mapRow (g∘act q))
    LiveInputGrade Γ W q (Γ.map g) Z r ∨
      ∃ x∈liveLowerReceipts (Γ.map g) Z r,x∉(liveLowerReceipts Γ W q).image g :=
  live_grade_or_innovation_for u row high moving saved move pin used bad.2.2.tape.1 bad.moving.1 charge

/-- Either existing live receipts suffice, in which
case the lexicographic grade strictly falls, or the
new actual read activates a specific receipt that
was outside the old live-lower palette. -/
theorem ChargedWideExit.live_grade_or_innovation
    (u : Real Γ W) (row : RowAt (W.length+1) q) (high : 3≤hd q)
    (moving : hd q < cutLo q) (saved : Saved Γ q)
    (out : ChargedWideExit Γ W q) :
    ∃ g Z r,Carries Γ g ∧ Obstruction (Γ.map g) Z r ∧ Horizon (Γ.map g) r ∧
      (LiveInputGrade Γ W q (Γ.map g) Z r ∨
        ∃ x∈liveLowerReceipts (Γ.map g) Z r,x∉(liveLowerReceipts Γ W q).image g) := by
  obtain ⟨g,K,C,t,move,pin,_,_,used,bad,hz,charge⟩ := out
  exact ⟨g,_,_,(fun _ mx _ my=>move.lt (.inr (.inl mx)) (.inr (.inl my))),bad,hz,
    live_grade_or_innovation_of_charged u row high moving saved move pin used bad charge⟩

/-- After a true full payment the predecessor palette
is the pre-payment one. A newly live role is either
newly paid or an old receipt newly admitted to the
older active palette. If the new head was rewound,
the role was already paid and was dormant in the
original read. -/
theorem Obstruction.full_paid_live_innovation
    (o : Obstruction Γ W q) (h : Horizon Γ q) (w : Tape W)
    (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ∃ g Z r,
      let Δ := Paid Γ q W.length
      Carries Δ g ∧ Obstruction (Δ.map g) Z r ∧ Horizon (Δ.map g) r ∧
      (LiveInputGrade Γ W q (Δ.map g) Z r ∨
        ∃ x∈Δ,g x∈liveLowerReceipts (Δ.map g) Z r ∧ x∉liveLowerReceipts Γ W q ∧
          (hd r < g (hd q) → x∈Γ ∧ ¬∃ t∈spanRows W q,x∈t.1)) := by
  let Δ := Paid Γ q W.length
  have row := rowAt_last o.2.2.tape.1
  obtain ⟨high,move,_⟩ := o.moving
  have head := o.2.1 _ (head_mem row) high move.le
  have pivot : src q=cutLo q := if_neg (by omega)
  have keep : Saved Δ q := fun x m hi le=>paid_contains (o.2.1 _ m hi le)
  have real : Real Δ W := (plan_iff_paid o.1 w row h le_rfl).mp plan
  have same := liveLowerReceipts_after_payment (W:=W) (limit:=W.length) h head
  obtain ⟨g,Z,r,ord,bad,hz,work⟩ := (o.full_paid_actual_exit h w plan).live_grade_or_innovation
    real row high (pivot ▸ move) keep
  refine ⟨g,Z,r,ord,bad,hz,?_⟩
  rcases work with grade|⟨y,m,absent⟩
  · left
    unfold LiveInputGrade at grade ⊢
    rwa [same] at grade
  right
  obtain ⟨my,ym,_⟩ := liveLowerReceipts_mem.mp m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  have no : x∉liveLowerReceipts Γ W q := by
    intro yes
    apply absent
    rw [same]
    exact Finset.mem_image_of_mem _ yes
  refine ⟨x,mx,m,no,?_⟩
  intro early
  have before : x < hd q := by
    by_contra! late
    rcases late.eq_or_lt with rfl|greater
    · omega
    exact ((ord _ (paid_contains head) _ mx greater).not_gt (ym.trans early)).elim
  have was : x∈Γ := by
    rcases List.mem_append.mp mx with fresh|paid
    · obtain ⟨mr,hi,_,unpaid⟩ := due_mem.mp (List.mem_reverse.mp fresh)
      exact ((h _ mr hi unpaid _ head).not_gt before).elim
    exact paid
  exact ⟨was,fun used=>no (liveLowerReceipts_mem.mpr ⟨was,before,used⟩)⟩

/-- On any infinite sequence of certified live-grade
transitions or innovations, innovations must recur
arbitrarily late. A single activation does not suffice. -/
theorem live_chain_needs_recurring_innovation (count arityAt : ℕ→ℕ) (I : ℕ→Prop)
    (step : ∀ n,(count (n+1) < count n ∨ (count (n+1)≤count n ∧ arityAt (n+1) < arityAt n)) ∨ I n) :
    ∀ N,∃ n≥N,I n := by
  intro N
  by_contra! none
  let m := fun n=>count (N+n)
  let a := fun n=>arityAt (N+n)
  have noUp (n : ℕ) : m (n+1)≤m n := by
    have e := (step (N+n)).resolve_right (none _ (by omega))
    rcases e with l|⟨le,_⟩
    · simpa only [m,Nat.add_assoc] using l.le
    simpa only [m,Nat.add_assoc] using le
  have signed (n : ℕ) : a (n+1) < a n ∨ m (n+1) < m n := by
    rcases (step (N+n)).resolve_right (none _ (by omega)) with l|⟨_,le⟩
    · exact .inr (by simpa only [m,Nat.add_assoc] using l)
    exact .inl (by simpa only [a,Nat.add_assoc] using le)
  obtain ⟨n,_,grow,_⟩ := charged_chain_needs_regrowth m a signed 0
  exact (noUp n).not_gt grow

#print axioms live_grade_or_innovation_of_charged
#print axioms ChargedWideExit.live_grade_or_innovation
#print axioms Obstruction.full_paid_live_innovation
#print axioms live_chain_needs_recurring_innovation
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
