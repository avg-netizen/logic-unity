import LogicUnity.CrossRepo.WidePackedWord
import LogicUnity.CrossRepo.WideOffsetBottom
import LogicUnity.CrossRepo.WideRenewalCarry

/-! Packed words carry enough literal local data to serve
as the old source of a later warm pop, without relying on
which original sibling choices produced them. -/
namespace LogicUnity.CrossRepo.WidePackedLocal

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WidePackedWord WidePacketWord WideRenewedWarm WideCoreDeletion
open LogicUnity.CrossRepo.WideWarmRibbon WideHeadEven WideHeadOdd WideHeadCompletion
open LogicUnity.CrossRepo.WideOffsetBottom WideWarmBottomSource WideLimitPair
open LogicUnity.CrossRepo.WideRenewalCarry WideArchive WideCleanupPair

structure Guard (u v p b : ℕ) (W : Pat) : Prop where
  names : ∀ r∈W,∀ x∈r.1,NamedAt u v p x ∧ x≤b
  anchors : ∀ r∈W,suitable r.1=true →
    r.2<r.1.length ∧ r.1.getD r.2 0=p ∧ r.1.getD (r.2-1) 0=v+2

theorem Guard.increase {u v p a b : ℕ} {W : Pat} (h : Guard u v p a W) (ab : a≤b) :
    Guard u v p b W :=
  ⟨fun r hr z hz=>⟨(h.names r hr z hz).1,(h.names r hr z hz).2.trans ab⟩,h.anchors⟩

theorem Guard.append {u v p b : ℕ} {W V : Pat} (h : Guard u v p b W) (g : Guard u v p b V) :
    Guard u v p b (W++V) := by
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim (h.names r) (g.names r)
  · intro r hr
    exact (List.mem_append.mp hr).elim (h.anchors r) (g.anchors r)

theorem guard_warm (u v p b k : ℕ) (uv : u<v) (vp : v+2<p) (pb : p<b) :
    Guard u v p (b+3*k+6) (warmAt u v p b k) := by
  constructor
  · intro r hr z hz
    simp only [warmAt,List.mem_append,List.mem_singleton] at hr
    rcases hr with ((rfl|h)|h)|h
    · simp only [hook,WideCleanupMiddle.transferRequest,List.mem_cons,List.not_mem_nil,or_false] at hz
      unfold NamedAt
      omega
    · have t := ribbon_head_entries [u,v,v+1] [v+2] p (b+1) _ h _ hz
      simp only [List.mem_cons,List.not_mem_nil,or_false,List.length_singleton] at t
      unfold NamedAt
      omega
    · have t := tape_head_entries _ _ _ _ _ _ _ _ h _ hz
      unfold NamedAt
      omega
    · have t := pair_entries _ _ _ _ _ _ _ h _ hz
      unfold NamedAt
      omega
  · intro r hr fit
    simp only [warmAt,List.mem_append,List.mem_singleton] at hr
    rcases hr with ((rfl|h)|h)|h
    · simp [hook,WideCleanupMiddle.transferRequest,suitable] at fit
    · rcases List.mem_append.mp h with even|odd
      · exact False.elim (Bool.false_ne_true ((evens_unsuitable [u,v,v+1] [v+2] p (b+1) rfl _ even).symm.trans fit))
      · obtain rfl := List.mem_singleton.mp odd
        exact ⟨by simp [oddHead],oddHead_hi _ _ _ _ rfl,oddHead_low _ _ _ _ rfl (by simp)⟩
    · exact False.elim (Bool.false_ne_true ((tape_head_unsuitable _ _ _ _ _ _ _ _ h).symm.trans fit))
    · exact False.elim (Bool.false_ne_true ((pair_unsuitable _ _ _ _ _ _ _ h).symm.trans fit))

theorem guard_children (u v p b c d : ℕ) (lo : 3<u) (vp : v+2<p) (pb : p≤b) (bc : b<c) :
    Guard u v p (c+d) (children b c d) := by
  induction d with
  | zero => constructor <;> simp [children]
  | succ d ih =>
    rw [children]
    apply (ih.increase (by omega)).append
    have b0 : b≠0 := by omega
    constructor
    · intro r hr z hz
      obtain rfl := List.mem_singleton.mp hr
      simp only [nodeRow,b0,if_false,List.mem_cons,List.not_mem_nil,or_false] at hz
      unfold NamedAt
      omega
    · simp [nodeRow,b0,suitable]

theorem guard_rows (u v p b k : ℕ) (lo : 3<u) (uv : u<v) (vp : v+2<p) (pb : p<b)
    (w : List ℕ) : Guard u v p (b+span k w) (rows u v p k b w) := by
  induction w generalizing b with
  | nil => constructor <;> simp [rows]
  | cons d w ih =>
    have a := guard_warm u v p b k uv vp pb
    have c := guard_children u v p b (b+3*k+6) d lo vp pb.le (by omega)
    have z := ih (b+width k d) (by omega)
    have endpoint : b+span k (d::w)=b+width k d+span k w := by simp [span,Nat.add_assoc]
    rw [rows,endpoint]
    apply Guard.append _ z
    unfold packet
    apply Guard.append
    · apply a.increase
      dsimp [width]
      omega
    · apply c.increase
      dsimp [width]
      omega

theorem Packed.guard {P W : Pat} {u v p k depth : ℕ}
    (K : Packed P W u v p k depth) :
    Guard u v p (p+1+span k K.word) W := by
  obtain ⟨lo,uv⟩ := K.history.addresses
  have pbefore := K.before
  have older := K.head.older
  have pq := K.head.ordered
  have tail := guard_rows u v p (p+1) k lo uv pbefore (by omega) K.word
  apply (Eq.mp (congrArg (fun L=>Guard u v p (p+1+span k K.word) L) K.shape.symm))
  refine Guard.append ?_ tail
  constructor
  · intro r hr z hz
    obtain rfl := List.mem_singleton.mp hr
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hz
    unfold NamedAt
    omega
  · simp [core,suitable]

theorem Packed.predecessor {P W : Pat} {u v p k depth : ℕ}
    (K : Packed P W u v p k depth) (atP : P.length+1=p) :
    completionPredecessor (P++W) p=v+2 := by
  rw [pred_at_first P W p atP,K.shape]
  rfl

theorem Packed.stable_append {P W : Pat} {u v p k depth : ℕ}
    (K : Packed P W u v p k depth) (atP : P.length+1=p) (st : Stable P) : Stable (P++W) := by
  apply stable_append_local st
  intro r hr fit
  obtain ⟨_,eq,el⟩ := Packed.guard K |>.anchors r hr fit
  unfold Local
  change _ ∨ (r.1.getD r.2 0-1<(P++W).length ∧
    completionPredecessor (P++W) (r.1.getD r.2 0)≤r.1.getD (r.2-1) 0)
  rw [eq,el,Packed.predecessor K atP]
  have pos : 0<W.length := List.length_pos_of_ne_nil K.nonempty
  exact Or.inr ⟨by simp only [List.length_append]; omega,le_rfl⟩

def Packed.sourceRows {P W : Pat} {u v p k depth : ℕ}
    (K : Packed P W u v p k depth) :
    SourceRows u v p (p+1+span k K.word) where
  headRow := core K.head.p K.head.q u v p
  rest := rows u v p k (p+1) K.word
  size := by rw [rows_length]; omega
  firstPred := rfl
  names := by
    have h := (Packed.guard K).names
    simpa only [K.shape,List.cons_append,List.nil_append] using h
  anchors := by
    have h := (Packed.guard K).anchors
    simpa only [K.shape,List.cons_append,List.nil_append] using h

theorem Packed.source_present {P W : Pat} {u v p k depth : ℕ}
    (K : Packed P W u v p k depth) (atP : P.length+1=p) :
    (Packed.sourceRows K).slice.Present ((P++W)++[hook u v p (p+1+span k K.word)]) := by
  refine ⟨P,[],atP,?_⟩
  have h := congrArg (fun W : Pat=>(P++W)++[hook u v p (p+1+span k K.word)]) K.shape
  simpa only [Packed.sourceRows,SourceRows.slice,List.cons_append,List.nil_append,List.append_nil,List.append_assoc]
    using h

end LogicUnity.CrossRepo.WidePackedLocal

#print axioms LogicUnity.CrossRepo.WidePackedLocal.guard_rows
#print axioms LogicUnity.CrossRepo.WidePackedLocal.Packed.stable_append
#print axioms LogicUnity.CrossRepo.WidePackedLocal.Packed.source_present
