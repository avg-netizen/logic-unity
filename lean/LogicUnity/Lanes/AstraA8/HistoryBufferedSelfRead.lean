import LogicUnity.Lanes.AstraA8.HistoryEraseUnreferencedRoot
import LogicUnity.Lanes.AstraA8.HistorySelfReadPlacement

/-! A donor can borrow new root-only saved slots for a
hypothetical placement. No such slot need appear in
the original caller or the real output of its M step. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ Δ Extra : List ℕ} {W I X : Pat} {q : R} {f : ℕ→ℕ}

private theorem padded_append_roots
    (v : Valid W) (root : ∀ t∈I, ∃ a b,t=([0,1,2,a,b],2)) :
    RootPadding (insertShift W (W++I)) (W++X) ((W++I)++X.map (mapRow (insertShift W (W++I)))) := by
  intro j hj no
  let k := W.length
  let d := I.length
  have length : ((W++I)++X.map (mapRow (insertShift W (W++I)))).length=k+d+X.length := by
    simp [k,d,Nat.add_assoc]
  have shift : (W++I).length-W.length=d := by simp [d]
  have before : k≤j := by
    by_contra! old
    apply no (j+1) (by omega) (by rw [List.length_append];unfold k at old;omega)
    unfold insertShift Raw.sh
    rw [if_pos (by unfold k at old;omega)]
  have top : j<k+d := by
    by_contra! tail
    let a := j+1-d
    have bound : a≤(W++X).length := by
      rw [List.length_append]
      rw [length] at hj
      unfold a k at *
      omega
    apply no a (by unfold a;omega) bound
    unfold insertShift Raw.sh
    rw [shift,if_neg (by unfold a k at *;omega)]
    unfold a
    omega
  have inside : j<(W++I).length := by rw [List.length_append];exact top
  have idx : j-W.length<I.length := by unfold k d at *;omega
  rw [List.getElem_append_left inside,List.getElem_append_right (by exact before)]
  exact root _ (List.getElem_mem idx)

private theorem Real.remove_newest {Accept : Pat→Prop} {R : Pat}
    (u : Real Accept (Extra++Δ) R) : Real Accept Δ R := by
  induction Extra with
  | nil => exact u
  | cons _ _ ih => exact ih u.tail

/-- Certify the literal old call with its own donor,
using a receiving placement over a root-buffered
archive. Unused high slots are removed again before
returning a real world for the original output. -/
theorem Real.clean_buffered_self_read
    (donor : Real Unbounded.Tape (cutLo q::Γ) W)
    (recv : Real Unbounded.Tape (Γ.map f) (W++I))
    (tape : Unbounded.Tape (W++[q])) (buffer : Unbounded.Tape (W++I))
    (high : 3≤hd q) (fit : Fits q (spanRows W q))
    (root : ∀ t∈I, ∃ a b,t=([0,1,2,a,b],2))
    (place : Ren (cutLo q-1) (W++I).length (SelfReadNames Γ W q) f)
    (reads : ∀ t∈spanRows W q,∀ x∈t.1,f x=insertShift W (W++I) (act q x))
    (saves : Γ.map f=Extra++Δ) (retained : ∀ x∈Δ,x≤W.length) :
    let Y := W++(spanRows W q).map (mapRow (act q))
    Ranked (W++[q]) ∧ M (W++[q])=some Y ∧
      Real Unbounded.Tape Δ Y ∧ Receipts Y Δ=Receipts W Δ := by
  intro Y
  let D := (spanRows W q).map (mapRow (act q))
  let g := insertShift W (W++I)
  have wlen := (Worlds.Real.base donor).1
  have wValid : Valid W := tape.1.prefix
    (List.prefix_of_prefix_length_le tape.1.starts (List.prefix_append ..) wlen) (List.prefix_append ..)
  have wClean := clean_pre tape.2 (List.prefix_append ..)
  obtain ⟨_,lo,_,_,whole⟩ := pushed.mp donor
  have on : OnRows (SelfReadNames Γ W q) (spanRows W q) := fun t m x mx=>.inr (.inr (.inr ⟨t,m,mx⟩))
  have block := (whole.pre (List.take_prefix ..)).map_ren place lo (fun x m=>.inr (.inl m)) on
  have pin : f (cutLo q)=(W++I).length+1 := by
    rw [place.shift _ (by omega)]
    have := place.le
    omega
  have lay : (spanRows W q).map (mapRow f)=D.map (mapRow g) := by
    unfold D
    rw [List.map_map]
    apply List.map_congr_left
    intro t m
    unfold mapRow
    simp only [Function.comp_apply,List.map_map]
    rw [List.map_congr_left (reads t m)]
    rfl
  change Block Unbounded.Tape (Γ.map f) (f (cutLo q)) ((spanRows W q).map (mapRow f)) at block
  rw [pin,lay] at block
  have run := m_run tape.1 wClean high fit
  have tY : Unbounded.Tape Y := ⟨M_valid tape.1 run,clean_copied tape.1 wClean high fit⟩
  have moveR : Ren W.length (W++I).length (fun _=>True) g := by
    have len : W.length≤(W++I).length := by simp
    refine ⟨wlen,len,fun _ _=>trivial,?_,fun _ _=>trivial,?_,?_⟩
    · intro x small;unfold g insertShift Raw.sh;rw [if_pos (by omega)]
    · intro x large;unfold g insertShift Raw.sh;rw [if_neg (by omega)]
    · intro a b _ _ ab
      exact (by
        unfold g insertShift Raw.sh
        split_ifs <;> omega)
  have tZ := ren_tape moveR tY buffer (fun _ _ _ _=>trivial)
  have realZ := recv.extend Unbounded.policy block tZ
  have rkeep : Real Unbounded.Tape Δ ((W++I)++D.map (mapRow g)) :=
    Real.remove_newest (saves ▸ realZ)
  have e : Δ.map g=Δ := by
    conv_rhs => rw [←List.map_id Δ]
    apply List.map_congr_left
    intro x mx
    unfold g insertShift Raw.sh
    rw [if_pos (by have := retained _ mx;omega)]
    rfl
  have shadow : RoleShadow g Y ((W++I)++D.map (mapRow g)) :=
    roleShadow_insert wlen tY.1
  have pads : RootPadding g Y ((W++I)++D.map (mapRow g)) :=
    padded_append_roots wValid root
  have inside : ∀ x∈Δ,x≤Y.length := by
    intro x mx
    unfold Y
    rw [List.length_append]
    exact (retained _ mx).trans (by omega)
  have rankY := (root_padded_worlds_iff shadow pads tY tZ inside).mp (e.symm ▸ rkeep)
  refine ⟨(ranked_iff_acc tape.1).mpr (.intro _ ?_),run,rankY,receipts_persist wValid (List.prefix_append ..) retained⟩
  rintro Z ⟨i,go⟩
  rw [step_M (high_case tape.1 high fit) run go]
  exact rankY.base.2

#print axioms Real.clean_buffered_self_read
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
