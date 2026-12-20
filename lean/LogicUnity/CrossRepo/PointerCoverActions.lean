import LogicUnity.CrossRepo.PointerCoverRank

/-!
# Two operations on actual pointer words

Juxtaposition rebases all positive pointers of the second operand.
Attachment rebases those pointers too, and turns every literal root
of the second operand into a reference to the first slot of the first
operand. Supply that slot if the first operand is empty.
-/

namespace LogicUnity.CrossRepo.PointerCover

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawPointerAccessible

variable {s t u v w z : Word} {f g F G : ℕ → ℕ} {a b i j k x y : ℕ}

open Ordinal RawRankCutCertificates RawNodeProjection RawBLPWellFormed
open BOPath BOPath.Above.Words
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {α β γ : O}

open BOPath.Above RawFrozenSuffixCopy

structure Val (w : Word) (α : O) : Prop where
  ok : Allowed w
  rank : HasRankRaw (encode w) α

theorem Val.unique (r : Val w α) (d : Val w β) : α = β := hasRankRaw_unique r.rank d.rank

theorem Val.zero : Val [] 0 := ⟨by simp [Allowed],.zero rfl⟩

theorem Val.one : Val [0] 1 :=
  ⟨encode_valid_iff.mp leaf_solid.ok,leaf_solid.rank⟩

theorem Val.of_ok (p : Allowed w) : ∃ α, Val w α := by
  obtain ⟨α,r⟩ := ranked p
  exact ⟨α,p,r⟩

theorem isolated_nodes (l : 3 ≤ i) (h : Good w) : Isolated (nodes i w) := by
  induction w generalizing i with
  | nil => simp [nodes,Isolated]
  | cons p w ih =>
    intro r hr
    rw [nodes,List.mem_cons] at hr
    rcases hr with rfl|hr
    · rcases h p (by simp) with rfl|m
      · exact .root (z:=[i,i+1]) rfl (by simp [High];omega)
      rw [nodeRow,if_neg (by omega : p ≠ 0)]
      exact .node (z:=[p,i,i+1]) rfl (by simp [High];omega)
    exact ih (by omega) (fun x hx => h x (List.mem_cons_of_mem p hx)) _ hr

theorem Val.solid (r : Val w α) (l : 0 < w.length) : Solid (nodes 3 w) α := by
  have h := encode_valid_iff.mpr r.ok
  have p := encode_pure r.ok
  exact ⟨⟨by rwa [nodes_len],h,pure_stable h p,
    isolated_nodes le_rfl (allowed_good r.ok),r.rank⟩,Projection.pure_free h p⟩

def join (w z : Word) := w ++ z.map (sh 3 w.length)

@[simp] theorem join_len (w z : Word) : (join w z).length = w.length + z.length := by
  simp [join]

theorem Val.join (r : Val w α) (d : Val z β) : Val (PointerCover.join w z) (α+β) := by
  by_cases x : w = []
  · subst w
    have e : z.map (sh 3 0) = z :=
      (List.map_congr_left (fun i _ => sh_zero 3 i)).trans (List.map_id z)
    simpa [PointerCover.join,e,r.unique Val.zero] using d
  by_cases y : z = []
  · subst z
    simpa [PointerCover.join,d.unique Val.zero] using r
  have a := r.solid (List.length_pos_iff.mpr x)
  have b := d.solid (List.length_pos_iff.mpr y)
  have t := a.sum b
  have e : stack (nodes 3 w) (nodes 3 z) = nodes 3 (PointerCover.join w z) := by
    rw [stack,PointerCover.join,nodes_append,Lift,nodes_len,
      nodes_map (a:=3) le_rfl le_rfl _ (allowed_good d.ok)]
  rw [e] at t
  exact ⟨encode_valid_iff.mp t.ok,t.rank⟩

def seed (w : Word) := if w = [] then [0] else w

def attach (w z : Word) := seed w ++ rise (3 + (seed w).length) z

@[simp] theorem seed_len (w : Word) : (seed w).length = max 1 w.length := by
  cases w <;> simp [seed]

@[simp] theorem attach_len (w z : Word) :
    (attach w z).length = max 1 w.length + z.length := by simp [attach]

theorem Val.seed (r : Val w α) : Val (PointerCover.seed w) (max 1 α) := by
  by_cases x : w = []
  · subst w
    simpa [PointerCover.seed,r.unique Val.zero] using Val.one
  have p := rank_pos (r.solid (List.length_pos_iff.mpr x))
  rw [PointerCover.seed,if_neg x,max_eq_right (show 1 ≤ α by simpa using Order.succ_le_iff.mpr p)]
  exact r

theorem Val.attach (r : Val w α) (d : Val z β) :
    Val (PointerCover.attach w z) (max 1 α * ω^β) := by
  have t := action (r.seed.solid (by rw [seed_len];omega)) d.ok d.rank
  have e : point (nodes 3 (PointerCover.seed w)) = 3 + (PointerCover.seed w).length := by
    rw [point,List.length_append,nodes_len,show base.length = 2 by rfl]
    omega
  rw [place,e,←nodes_append] at t
  exact ⟨encode_valid_iff.mp t.ok,t.rank⟩

theorem attach_empty (w : Word) : attach [] w = 0 :: rise 4 w := rfl

theorem Val.raise (r : Val w α) : Val (0 :: rise 4 w) (ω^α) := by
  simpa only [attach_empty,max_eq_left (show (0 : O) ≤ 1 from zero_le),one_mul] using
    Val.zero.attach r

end LogicUnity.CrossRepo.PointerCover

#print axioms LogicUnity.CrossRepo.PointerCover.Val.solid
#print axioms LogicUnity.CrossRepo.PointerCover.Val.join
#print axioms LogicUnity.CrossRepo.PointerCover.Val.attach
#print axioms LogicUnity.CrossRepo.PointerCover.Val.raise
