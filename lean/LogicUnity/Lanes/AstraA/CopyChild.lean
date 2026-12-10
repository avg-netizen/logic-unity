import LogicUnity.Lanes.AstraA.Boundary
import LogicUnity.Lanes.AstraA.Outer

namespace LogicUnity.Lanes.AstraA.CopyChild
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw

/-- Consecutive instances of a head with fixed earlier entries and advancing row index. -/
def heads (t : Row) (l i : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => heads t l i n ++ [(t ++ [i+n,i+n+1],l)]

private theorem length_heads (t : Row) (l i k : ℕ) : (heads t l i k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [heads,ih]

private theorem append_heads (t : Row) (l i a b : ℕ) :
    heads t l i a ++ heads t l (i+a) b = heads t l i (a+b) := by
  induction b with
  | zero => simp [heads]
  | succ b ih =>
    change _ ++ (_ ++ [(t ++ [i+a+b,i+a+b+1],l)]) =
      heads t l i (a+b) ++ [(t ++ [i+(a+b),i+(a+b)+1],l)]
    rw [← List.append_assoc,ih,Nat.add_assoc i a b]

private theorem mem_heads {t : Row} {l i k : ℕ} {r : Row × ℕ} (hr : r ∈ heads t l i k) :
    ∃ h < k, r = (t ++ [i+h,i+h+1],l) := by
  induction k with
  | zero => simp [heads] at hr
  | succ k ih =>
    simp only [heads,List.mem_append,List.mem_singleton] at hr
    rcases hr with hr | rfl
    · obtain ⟨h,hh,he⟩ := ih hr
      exact ⟨h,by omega,he⟩
    · exact ⟨k,by omega,rfl⟩

private theorem move_heads {t : Row} {a l i d k : ℕ}
    (ht : ∀ v ∈ t, v < a) (hi : a ≤ i) :
    (heads t l i k).map (fun r => (r.1.map (sh a d),r.2)) = heads t l (i+d) k := by
  have fix : t.map (sh a d) = t := List.map_congr_left (fun _ h => if_pos (ht _ h)) |>.trans (List.map_id t)
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [heads,ih,fix,sh,show ¬ i+k < a by omega,show ¬ i+k+1 < a by omega]
    omega

private theorem step {pre : Pat} {t : Row} {l a : ℕ} (hp : pre.length+1 = a)
    (ha : 3 ≤ a) (ht : ∀ v ∈ t, v < a) (k : ℕ) :
    Estep a (pre ++ heads t l a k) = some (pre ++ heads t l a (k+k)) := by
  let n := (pre ++ heads t l a k).length
  have len : n = pre.length+k := by simp [n,length_heads]
  unfold Estep
  rw [← append_heads t l a k k,← List.append_assoc]
  apply copied_snoc hp (by simp) (by change 2 ≤ n; omega)
  rw [← move_heads (a := a) ht le_rfl]
  apply optMap_eq_map
  intro r hr
  change (ap r.1 [a,n+1,n+2] 1).map _ = _
  rw [show n+1 = a+k by omega,show n+2 = a+k+1 by omega,ap_shift (by omega) (fun v hv => ?_)]
  · rfl
  obtain ⟨h,hh,rfl⟩ := mem_heads hr
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with h | rfl | rfl
  · have := ht _ h; omega
  · omega
  · omega

theorem iter_heads {pre : Pat} {t : Row} {l a : ℕ} (hp : pre.length+1 = a)
    (ha : 3 ≤ a) (ht : ∀ v ∈ t, v < a) (m k : ℕ) :
    Eiter a m (pre ++ heads t l a k) = some (pre ++ heads t l a (k*2^m)) := by
  induction m generalizing k with
  | zero => simp [Eiter]
  | succ m ih =>
    rw [Eiter,step hp ha ht,Option.bind_some,ih]
    congr 3
    ring

def before : Pat := beforeMarker ++ [([3,4,5,6,7],2)]
def flat (d : ℕ) : Pat := before ++ heads [3,4,5,6] 3 7 d

theorem E_child (m : ℕ) : E copyWithChild m = some (flat (2^m)) := by
  change E ((before ++ heads [3,4,5,6] 3 7 1) ++ [nodeRow 7 8]) m = _
  rw [E_concat]
  change Eiter 7 m (before ++ heads [3,4,5,6] 3 7 1) = _
  rw [iter_heads (by rfl) (by decide) (by decide : ∀ v ∈ [3,4,5,6], v < 7),one_mul]
  rfl

/-- The terminal member of a flat string of K's copies the original empty source. -/
theorem M_flat (d : ℕ) : M (flat (d+1)) = some (flat d ++ [nodeRow 6 (7+d)]) := by
  let tail := heads [3,4,5,6] 3 7 d
  let q := flat d ++ [nodeRow 6 (7+d)]
  have cp : copied (flat (d+1)) = some q := by
    have h := Outer.copied_outer (pre := base ++ [nodeRow 0 3]) (block := [nodeRow 3 4])
      (mid := [([3,4,5,6],1),([3,4,5,6,7],2)] ++ tail)
      (x := 3) (y := 4) (c := 5) (a := 6) (j := 7+d)
      (by decide) (by decide) (by decide) (by omega) rfl rfl (by simp [base]; omega) (by decide)
    have rename : mapRow (Raw.sub 3 6 (7+d-4)) (nodeRow 3 4) = nodeRow 6 (7+d) := by
      simp [mapRow,Raw.sub,nodeRow]; omega
    simpa [q,flat,before,beforeMarker,heads,tail,Outer.request,List.append_assoc,rename] using h
  apply M_of_triv cp
  intro r hr hs
  have hm : r ∈ before ∨ r ∈ tail ∨ r = nodeRow 6 (7+d) := by
    simpa only [q,flat,List.mem_append,List.mem_singleton,or_assoc,tail] using hr
  rcases hm with hm | hm | rfl
  · simp [before,beforeMarker,base] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · contradiction
    · contradiction
    · exact triv_root q rfl 3
    · contradiction
    · contradiction
    · exact triv_T q (by decide : 4 < 5) rfl
  · obtain ⟨h,_,rfl⟩ := mem_heads hm
    simp [suitable] at hs
  · simp [suitable,nodeRow] at hs

theorem flat_case (d : ℕ) : Raw.case (flat (d+1)) = .M := by
  have hc : copied (flat (d+1)) ≠ none := by
    intro h
    have e := M_flat d
    simp [M,h] at e
  rw [Raw.case,if_neg (by simp [flat,before,beforeMarker,base,length_heads]),if_neg hc]
  change kind ((before ++ heads [3,4,5,6] 3 7 d) ++ [([3,4,5,6,7+d,7+d+1],3)]) = _
  rw [kind_concat (by simp [before,beforeMarker,base,length_heads])]
  rfl

theorem rank_flat_iff (d : ℕ) (α : Ordinal.{0}) :
    HasRankRaw (flat (d+1)) α ↔ HasRankRaw (flat d ++ [nodeRow 6 (7+d)]) α := by
  constructor
  · intro h
    cases h with
    | zero b | del b _ | succ b _ | lim _ _ b _ _ => rw [flat_case] at b; cases b
    | trans _ eq h =>
      rw [M_flat] at eq
      exact Option.some.inj eq ▸ h
  · exact HasRankRaw.trans (flat_case d) (M_flat d)

end LogicUnity.Lanes.AstraA.CopyChild

#print axioms LogicUnity.Lanes.AstraA.CopyChild.iter_heads
#print axioms LogicUnity.Lanes.AstraA.CopyChild.E_child
#print axioms LogicUnity.Lanes.AstraA.CopyChild.M_flat
#print axioms LogicUnity.Lanes.AstraA.CopyChild.rank_flat_iff
