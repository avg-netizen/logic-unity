import LogicUnity.Lanes.AstraA8.HistoryInterstitialBufferedRead

/-! Paying new roots immediately before an already
certified suffix creates an exact old-name fence. All
proper old suffix names must already be paid. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {Γ Extra : List ℕ} {H D : Pat} {b k : ℕ}

private theorem Real.tail_prefix {Accept : Pat→Prop} {P : Pat} :
    Real Accept (Extra++Γ) P → Real Accept Γ P := by
  induction Extra with
  | nil => exact id
  | cons h D ih => intro u;exact ih u.tail

private theorem SparseMove.remove_prefix {i : ℕ} {f : ℕ→ℕ} :
    SparseMove (Extra++Γ) i D f → SparseMove Γ i D f := by
  intro m
  have incl : ∀ x, Names Γ i D x → Names (Extra++Γ) i D x := by
    rintro x (l|paid|r|t)
    · exact .inl l
    · exact .inr (.inl (List.mem_append_right _ paid))
    · exact .inr (.inr (.inl r))
    exact .inr (.inr (.inr t))
  exact ⟨m.positive,m.nonshrinking,m.fix,m.tail,fun a b lt=>m.lt (incl _ a) (incl _ b) lt⟩

theorem Block.add_root_fence {i : ℕ} {Accept : Pat→Prop}
    (u : Block Accept Γ i D) (clear : Clear (Extra++Γ) i D) :
    Block Accept (Extra++Γ) i D := by
  refine ⟨clear,?_⟩
  intro B e f move K len real tape
  rw [List.map_append] at real
  exact u.2 _ e _ (SparseMove.remove_prefix move) K len (Real.tail_prefix real) tape

theorem rootSlots_range {n k x : ℕ} (m : x∈rootSlots n k) :
    n+1≤x ∧ x≤n+k := by
  induction k with
  | zero => simp [rootSlots] at m
  | succ k ih =>
    rw [rootSlots] at m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    obtain ⟨a,b⟩ := ih m
    omega

/-- A new paid root immediately before the moved block
fences every old name below the original cut. Thus
newest-root strengthening is exactly Tight, with no
extra assumption on the passive names. -/
theorem shifted_root_fence_iff
    (old : ∀ x∈Γ,x<b) (k0 : 0<k) :
    Clear (rootSlots (b-1) k++Γ) (b+k) (D.map (mapRow (Raw.sh b k))) ↔
      Tight Γ b D := by
  classical
  constructor
  · intro clear t mt x mx
    by_cases high : b≤x
    · exact .inr (.inr high)
    have small : x<b := by omega
    have c := clear _ (List.mem_map_of_mem mt) _ (List.mem_map_of_mem mx)
    rw [Raw.sh,if_pos small] at c
    rcases c with base|p|top|⟨after,_⟩
    · exact .inl base
    · rcases List.mem_append.mp p with root|oldName
      · have bounds := rootSlots_range root
        omega
      exact .inr (.inl oldName)
    · omega
    have positive : ∃ n,k=n+1 := ⟨k-1,by omega⟩
    obtain ⟨n,rfl⟩ := positive
    have m : (b-1+n+1)∈rootSlots (b-1) (n+1)++Γ :=
      List.mem_append_left _ (by simp [rootSlots])
    have lt := after _ m
    omega
  intro tight r mr x mx
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mr
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
  rcases tight _ mt _ my with low|saved|tail
  · by_cases baseBelow : y<b
    · rw [Raw.sh,if_pos baseBelow]
      exact .inl low
    rw [Raw.sh,if_neg baseBelow]
    exact .inr (.inr (.inl (by omega)))
  · rw [Raw.sh,if_pos (old _ saved)]
    exact .inr (.inl (List.mem_append_right _ saved))
  rw [Raw.sh,if_neg (not_lt.mpr tail)]
  exact .inr (.inr (.inl (by omega)))

/-- With the exact Tight guard, a certified suffix can
be moved past arbitrarily many newly paid root slots
and its first retained owner can itself be saved again. -/
theorem Real.certify_after_interior_root_slots
    (u : Real Unbounded.Tape Γ H) (h : Unbounded.Tape H) (v : Unbounded.Tape (H++D))
    (nonempty : D≠[]) (bEq : b=H.length+1)
    (cert : Block Unbounded.Tape Γ b D) (tight : Tight Γ b D) (k0 : 0<k) :
    let K := H++rootBuffer H.length k
    let X := K++D.map (mapRow (Raw.sh b k))
    Unbounded.Tape X ∧ Real Unbounded.Tape ((b+k)::(rootSlots H.length k++Γ)) X := by
  intro K X
  have l := h.1.base_len
  have old : ∀ x∈Γ,x<b := by intro x mx;have := all_saved_bound u x mx;omega
  obtain ⟨w,r⟩ := append_rootSlots h u k
  change Unbounded.Tape K at w
  change Real Unbounded.Tape (rootSlots H.length k++Γ) K at r
  have len : K.length=H.length+k := by unfold K;simp
  have b3 : 3≤b := by omega
  have F := shift_ren b3 k
  have V : Ren H.length K.length (fun _=>True) (Raw.sh b k) := by
    have hEq : b-1=H.length := by omega
    rwa [hEq,←len] at F
  have vx : Unbounded.Tape X := ren_tape V v w (fun _ _ _ _=>trivial)
  have m := cert.map (SparseMove.total (Move.shift b3 k) b3)
  have e : Γ.map (Raw.sh b k)=Γ := by
    conv_rhs => rw [←List.map_id Γ]
    exact List.map_congr_left (fun x mx=>if_pos (old x mx))
  have p : Raw.sh b k b=b+k := if_neg (by omega)
  rw [e,p] at m
  have clear := (shifted_root_fence_iff (D:=D) old k0).mpr tight
  have e' : b-1=H.length := by omega
  rw [e'] at clear
  have stronger := Block.add_root_fence m clear
  have br : b+k=K.length+1 := by omega
  rw [br] at stronger ⊢
  exact ⟨vx,Real.cons Unbounded.policy r w.1.base_len stronger
    (by rw [List.length_map];exact List.length_pos_of_ne_nil nonempty) vx⟩

#print axioms shifted_root_fence_iff
#print axioms Real.certify_after_interior_root_slots
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
