import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReservoir
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def relayBrick (i : ℕ) : R := ([3,5,7,8,i,i+1],3)
def reservoirSaves : List ℕ := [9,8,7,6,5,4,3]
def relayReservoir : ℕ→Pat
  | 0 => P₉
  | n+1 => relayReservoir n++[relayBrick (10+n)]
def reservoirBricks (n : ℕ) : Pat := (List.range n).map (fun j=>relayBrick (10+j))
def reservoirArchive (n : ℕ) : Pat := relayReservoir n++[nodeRow 0 (10+n)]
def reservoirCaller (n : ℕ) : R := ([3,5,7,10+n,11+n,12+n],2)

theorem relayReservoir_length (n : ℕ) : (relayReservoir n).length=9+n := by
  induction n with
  | zero => decide
  | succ n ih => simp [relayReservoir,ih,Nat.add_assoc]

theorem relayReservoir_form (n : ℕ) : relayReservoir n=P₉++reservoirBricks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [relayReservoir,ih,reservoirBricks,List.range_succ,List.map_append,List.append_assoc]

private theorem brick_row {i : ℕ} (h : 9 < i) : RowAt i (relayBrick i) := by
  refine ⟨?_,by change 3≤6;decide,rfl,rfl,by change StepAllowed 6 3;unfold StepAllowed;decide⟩
  change List.Pairwise (·<·) ([3,5,7,8,i,i+1] : List ℕ)
  simp
  omega

theorem relay_brick_uniform_block {i : ℕ} (h : 9 < i) :
    Worlds.Block Unbounded.Tape reservoirSaves i [relayBrick i] := by
  apply Worlds.min_head_step_three_paid_block (brick_row h) (by change 3≤3;decide) rfl rfl
    (by change 3∈reservoirSaves;decide) (by change 5∈reservoirSaves;decide)
    (by change 8∈reservoirSaves;decide) (by change ∀ y∈reservoirSaves,3≤y;decide)
  intro r m x mx
  obtain rfl := List.mem_singleton.mp m
  change x∈[3,5,7,8,i,i+1] at mx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
  rcases mx with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact .inr (.inl (by decide)) | exact .inr (.inr (.inl (by omega)))

theorem relayReservoir_real (n : ℕ) :
    Unbounded.Tape (relayReservoir n) ∧ Unbounded.Real reservoirSaves (relayReservoir n) := by
  induction n with
  | zero => exact ⟨⟨valid_iff_syntax.mpr (by decide),by decide⟩,Unbounded.Example.paid⟩
  | succ n ih =>
    obtain ⟨v,u⟩ := ih
    have l := relayReservoir_length n
    have one : (relayReservoir n).length+1=10+n := by omega
    have row : RowAt ((relayReservoir n).length+1) (relayBrick (10+n)) := by
      rw [one]
      exact brick_row (by omega)
    have out : Unbounded.Tape (relayReservoir (n+1)) := by
      refine ⟨valid_snoc v.1 row,clean_app v.2 ?_⟩
      intro t m
      obtain rfl := List.mem_singleton.mp m
      exact .inr (.inr ⟨by change 3≤3;decide,by simp [relayBrick,suitable]⟩)
    have b : Worlds.Block Unbounded.Tape reservoirSaves ((relayReservoir n).length+1)
        [relayBrick (10+n)] := by
      rw [one]
      exact relay_brick_uniform_block (by omega)
    exact ⟨out,u.extend Unbounded.policy b out⟩

theorem reservoirArchive_real (n : ℕ) :
    Unbounded.Tape (reservoirArchive n) ∧
      Unbounded.Real ((10+n)::reservoirSaves) (reservoirArchive n) := by
  obtain ⟨v,u⟩ := relayReservoir_real n
  have tape := Worlds.append_rootSlots v u 1
  have eq : (relayReservoir n).length+1=10+n := by rw [relayReservoir_length];omega
  simpa only [Worlds.rootSlots,Worlds.rootBuffer,List.append_nil,List.nil_append,List.singleton_append,eq,reservoirArchive] using tape

theorem reservoir_span (n : ℕ) :
    spanRows (reservoirArchive n) (reservoirCaller n)=
      [nodeRow 0 7,nodeRow 0 8,nodeRow 0 9]++reservoirBricks n := by
  have old : P₉.drop 6=[nodeRow 0 7,nodeRow 0 8,nodeRow 0 9] := by decide
  have length : (reservoirBricks n).length=n := by simp [reservoirBricks]
  unfold reservoirArchive
  rw [relayReservoir_form,spanRows]
  change ((P₉++reservoirBricks n++[nodeRow 0 (10+n)]).drop 6).take (10+n-7)=_
  rw [List.append_assoc,List.drop_append_of_le_length (by decide),old,
    List.take_append,List.take_of_length_le (by simp;omega)]
  simp only [List.length_cons,List.length_nil]
  rw [show 10+n-7-(0+1+1+1)=n by omega,List.take_append,List.take_of_length_le (by omega),
    show n-(reservoirBricks n).length=0 by omega,List.take_zero,List.append_nil]

private theorem reservoir_caller_row (n : ℕ) :
    RowAt ((reservoirArchive n).length+1) (reservoirCaller n) := by
  have len := relayReservoir_length n
  refine ⟨?_,by change 3≤6;decide,?_,?_,by change StepAllowed 6 2;unfold StepAllowed;decide⟩
  · change List.Pairwise (·<·) ([3,5,7,10+n,11+n,12+n] : List ℕ)
    simp
    omega
  · change 11+n=(relayReservoir n++[_]).length+1
    simp only [List.length_append,List.length_singleton,len]
    omega
  change 12+n=(relayReservoir n++[_]).length+1+1
  simp only [List.length_append,List.length_singleton,len]
  omega

theorem reservoir_fits (n : ℕ) : Fits (reservoirCaller n)
    (spanRows (reservoirArchive n) (reservoirCaller n)) := by
  intro t mt x mx
  rw [reservoir_span] at mt
  have m : x≤2 ∨ x=3 ∨ x=5 ∨ (7≤x ∧ x≤10+n) := by
    rcases List.mem_append.mp mt with root|brick
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at root
      rcases root with rfl|rfl|rfl
      all_goals
        simp [nodeRow] at mx
        omega
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp brick
    have jn := List.mem_range.mp mj
    change x∈[3,5,7,8,10+j,10+j+1] at mx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mx
    omega
  rcases m with small|rfl|rfl|⟨lo,hi⟩
  · refine ⟨x,?_⟩
    unfold reservoirCaller apEntry
    change (if 10+n<x then _ else _)=_
    rw [if_neg (by omega)]
    exact if_pos (show x<3 by omega)
  · refine ⟨7,?_⟩
    unfold reservoirCaller apEntry
    change (if 10+n<3 then _ else _)=_
    rw [if_neg (by omega)]
    rfl
  · refine ⟨10+n,?_⟩
    unfold reservoirCaller apEntry
    change (if 10+n<5 then _ else _)=_
    rw [if_neg (by omega)]
    rfl
  refine ⟨_,entry_affine (reservoir_caller_row n).increasing
    (reservoir_caller_row n).step_fits lo hi⟩

/-- Arbitrarily many simultaneous six-wide moving
relay donors, with one fixed old save family and one
old source stamp. This is an inhabited Real world
for every n, not a collection of finite guesses. -/
theorem fixed_receipts_unbounded_fresh_relay_donors (n : ℕ) (positive : 0<n) :
    Unbounded.Real reservoirSaves (reservoirArchive n) ∧
    Unbounded.Real ((10+n)::reservoirSaves) (reservoirArchive n) ∧
    History.needsTarget reservoirSaves (reservoirArchive n) (reservoirCaller n) ∧
    Fits (reservoirCaller n) (spanRows (reservoirArchive n) (reservoirCaller n)) ∧
    ((spanRows (reservoirArchive n) (reservoirCaller n)).filter
      (fun t=>decide (hd t=3 ∧ src t=5))).length=n ∧
    (∀ t∈reservoirBricks n, stamp t=(6,3,[3,5]) ∧
      Worlds.EarlierOrRelay (reservoirCaller n) (src t) (hd t)) := by
  have u := (reservoirArchive_real n).2
  have exact₂ := Worlds.step_two_exact (reservoir_caller_row n) rfl rfl
  have img : act (reservoirCaller n) 5=10+n := exact₂.2.2.1
  have m : relayBrick 10∈spanRows (reservoirArchive n) (reservoirCaller n) := by
    rw [reservoir_span]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr positive))
  have fresh : History.needsTarget reservoirSaves (reservoirArchive n) (reservoirCaller n) := by
    refine ⟨relayBrick 10,m,by change 5<7;decide,?_,?_⟩
    · rw [show src (relayBrick 10)=5 from rfl,img]
      change 7<10+n
      omega
    intro y ym
    rw [show src (relayBrick 10)=5 from rfl,img]
    simp only [reservoirSaves,List.mem_cons,List.not_mem_nil,or_false] at ym
    omega
  refine ⟨u.tail,u,fresh,reservoir_fits n,?_,?_⟩
  · rw [reservoir_span,List.filter_append,show
      ([nodeRow 0 7,nodeRow 0 8,nodeRow 0 9] : Pat).filter (fun t=>decide (hd t=3 ∧ src t=5))=[]
      from rfl,List.nil_append]
    rw [List.filter_eq_self.mpr ?_]
    · simp [reservoirBricks]
    intro t mt
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mt
    rfl
  intro t mt
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mt
  refine ⟨?_,.inr ⟨rfl,rfl,rfl,exact₂.2.1,exact₂.2.2.1⟩⟩
  change (6,3,[3,5,7,8,10+j,10+j+1].filter (fun x=>decide (x≤5)))=(6,3,[3,5])
  simp [show ¬10+j≤5 by omega,show ¬10+j+1≤5 by omega]

#print axioms fixed_receipts_unbounded_fresh_relay_donors
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
