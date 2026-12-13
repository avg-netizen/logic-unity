import LogicUnity.Lanes.AstraA8.HistoryWidePaidCharge

/-! The forward side of an actual paid relay must
cross all original named input receipts. This puts
a lower bound on the earlier receipts at the new head,
even after a completely different sparse placement. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ Δ : List ℕ} {W : Pat} {q t : R} {n : ℕ}

theorem lowerReceipts_card_mono {a b : ℕ} (le : a≤b) :
    (lowerReceipts Γ a).card≤(lowerReceipts Γ b).card := by
  apply Finset.card_le_card
  intro x m
  obtain ⟨mem,lt⟩ := Finset.mem_filter.mp m
  exact Finset.mem_filter.mpr ⟨mem,lt.trans_le le⟩

theorem source_receipts_include_arity (row : RowAt n q) (big : 3≤hd q) (saved : Saved Γ q) :
    (lowerReceipts Γ (hd q)).card+arity q≤(lowerReceipts Γ (cutLo q)).card := by
  have source : src q=cutLo q := if_neg (by omega)
  have dis : Disjoint (lowerReceipts Γ (hd q)) (inputs q).toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx mx
    exact ((Finset.mem_filter.mp hx).2.not_ge (inputs_between row (List.mem_toFinset.mp mx)).1)
  have all : lowerReceipts Γ (hd q)∪(inputs q).toFinset⊆lowerReceipts Γ (cutLo q) := by
    intro x m
    rcases Finset.mem_union.mp m with old|input
    · obtain ⟨mx,hx⟩ := Finset.mem_filter.mp old
      exact Finset.mem_filter.mpr ⟨mx,hx.trans_le (head_le_cut row.increasing row.step_fits)⟩
    have xIn := List.mem_toFinset.mp input
    obtain ⟨high,atCut⟩ := inputs_between row xIn
    have savedX := saved _ (List.mem_of_mem_take xIn) (big.trans high) (source.symm ▸ atCut.le)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr savedX,atCut⟩
  have nd : (inputs q).Nodup :=
    (row.increasing.sublist (List.take_sublist _ _)).imp (fun v=>v.ne)
  have bound := Finset.card_le_card all
  rwa [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup nd,(lengths row).1] at bound

def ReceiptQuota (Γ Δ : List ℕ) (q t : R) : Prop :=
  (lowerReceipts Δ (hd t)).card < (lowerReceipts Γ (hd q)).card ∨
    (arity t < arity q ∧
      (lowerReceipts Γ (hd q)).card+arity q≤(lowerReceipts Δ (hd t)).card)

/-- The earlier arm decreases receipt height. The
other arm loses arity and pays for an advance across
all input receipts, not just the original head. -/
theorem ChargedWideExit.receipt_quota
    (row : RowAt (W.length+1) q) (big : 3≤hd q) (saved : Saved Γ q)
    (d : ChargedWideExit Γ W q) :
    ∃ g Y r,Carries Γ g ∧ Obstruction (Γ.map g) Y r ∧ Horizon (Γ.map g) r ∧
      ReceiptQuota Γ (Γ.map g) q r := by
  obtain ⟨g,K,C,t,move,pin,_,_,on,bad,hz,charge⟩ := d
  let r := mapRow (g∘act q) t
  have order : Carries Γ g := fun _ x _ y=>move.lt (.inr (.inl x)) (.inr (.inl y))
  refine ⟨g,K++C.map (mapRow (g∘act q)),r,order,bad,hz,?_⟩
  have mem := bad.2.1 _ (head_mem (rowAt_last bad.2.2.tape.1)) bad.moving.1 bad.moving.2.1.le
  have source : src q=cutLo q := if_neg (by omega)
  have cut : cutLo q∈Γ := by
    have x := saved _ (src_mem row)
      (source.symm ▸ big.trans (head_le_cut row.increasing row.step_fits)) le_rfl
    rwa [source] at x
  have head := saved _ (head_mem row) big (source.symm ▸ head_le_cut row.increasing row.step_fits)
  by_cases earlier : hd r < g (hd q)
  · left
    have lt := lowerReceipts_strict mem earlier
    rwa [lowerReceipts_card_map order head] at lt
  have loss : arity r < arity q := by
    refine charge.resolve_left (fun small=>?_ )
    have ge := lowerReceipts_card_mono (Γ:=Γ.map g) (le_of_not_gt earlier)
    rw [lowerReceipts_card_map order head] at ge
    exact small.not_ge ge
  have rTag := rowAt_last bad.2.2.tape.1
  have hMem : hd t∈t.1 := by
    have len := rTag.nontrivial
    simp only [mapRow,List.length_map] at len
    unfold hd
    rw [head_getD,List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  let T := C++[t]
  have usable : OnRows (Dom q) T := fun r mr x mx=>(on r mr x mx).1
  have hv := mapped_keep (Γ:=Γ) (n:=W.length) (f:=act q) usable t (by simp [T]) (hd t) hMem
  have f := move.ren_comp pin (act_ren row big)
  have front : g (cutLo q)≤hd r := by
    have nonEarlier : hd q≤hd t := by
      by_contra! e
      have inside := Loose.fix row e
      have hR : hd r=g (act q (hd t)) := f.head _
      rw [hR,inside] at earlier
      have use : Names Γ (W.length+1) (T.map (mapRow (act q))) (hd t) := inside ▸ hv.2
      exact earlier (move.lt use (.inr (.inl head)) e)
    have reachable := act_band row hv.1 nonEarlier
    have hR : hd r=g (act q (hd t)) := f.head _
    rw [hR]
    by_contra! wrong
    exact reachable.not_gt ((move.ren.cmp hv.2 (.inr (.inl cut))).mp wrong)
  have sizeBefore := source_receipts_include_arity row big saved
  have right := lowerReceipts_card_mono (Γ:=Γ.map g) front
  rw [lowerReceipts_card_map order cut] at right
  exact .inr ⟨loss,sizeBefore.trans right⟩

theorem Obstruction.full_paid_receipt_quota (o : Obstruction Γ W q) (h : Horizon Γ q)
    (w : Tape W) (plan : Worlds.Plan Tape W Γ (Due Γ q W.length)) :
    ∃ g Y r,
      let Δ := Paid Γ q W.length
      Carries Δ g ∧ Obstruction (Δ.map g) Y r ∧ Horizon (Δ.map g) r ∧
        ReceiptQuota Γ (Δ.map g) q r := by
  have row := rowAt_last o.2.2.tape.1
  have hd := o.2.1 _ (head_mem row) o.moving.1 o.moving.2.1.le
  have saved : Saved (Paid Γ q W.length) q := fun x mx hi lo=>paid_contains (o.2.1 _ mx hi lo)
  obtain ⟨g,Y,r,c,b,h2,quota⟩ := (o.full_paid_actual_exit h w plan).receipt_quota row o.moving.1 saved
  unfold ReceiptQuota at quota
  rw [lowerReceipts_after_payment h hd] at quota
  exact ⟨g,Y,r,c,b,h2,quota⟩

/-- Full retention rules out an infinite charged run
staying in the one-lower regime. Any such obstruction
chain must leave that regime; this is neither a
claim that the next payment exists nor that it
remains one-lower under arbitrary replacement. -/
theorem receipt_quota_escapes_one_lower
    (Γ : ℕ→List ℕ) (row : ℕ→R) (positive : ∀ i,0<arity (row i))
    (step : ∀ i,ReceiptQuota (Γ i) (Γ (i+1)) (row i) (row (i+1))) :
    ∀ N, ∃ i≥N,1<(lowerReceipts (Γ i) (hd (row i))).card := by
  intro N
  by_contra! below
  have left (i : ℕ) (hi : N ≤ i) : (lowerReceipts (Γ (i+1)) (hd (row (i+1)))).card <
      (lowerReceipts (Γ i) (hd (row i))).card := by
    rcases step i with small|⟨lost,gain⟩
    · exact small
    have later := below (i+1) (by omega)
    have ar := positive (i+1)
    omega
  have one := left N le_rfl
  have two := left (N+1) (by omega)
  have zero := below N le_rfl
  omega

#print axioms source_receipts_include_arity
#print axioms Obstruction.full_paid_receipt_quota
#print axioms receipt_quota_escapes_one_lower
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Unbounded
