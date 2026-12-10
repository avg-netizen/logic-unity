import LogicUnity.Lanes.AstraA2.Witness

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

/-- A fixed-width row block covariant under shifts above its external references. -/
structure Layout where
  floor : ℕ
  width : ℕ
  pos : 0 < width
  atRow : ℕ → Pat
  len : ∀ j, floor ≤ j → (atRow j).length = width
  bound : ∀ j, floor ≤ j → ∀ r ∈ atRow j, ∀ v ∈ r.1, v ≤ j+width
  move : ∀ a j d, floor ≤ a → a ≤ j → (atRow j).map (mapRow (sh a d)) = atRow (j+d)

namespace Layout
variable (b : Layout)

def blocks (a : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => blocks a n ++ b.atRow (a+b.width*n)

theorem blocks_len {a : ℕ} (ha : b.floor ≤ a) : ∀ n, (b.blocks a n).length = b.width*n
  | 0 => by simp [blocks]
  | n+1 => by simp only [blocks,List.length_append,blocks_len ha,b.len (a+b.width*n) (by omega),Nat.mul_succ]

private theorem blocks_add (a i : ℕ) : ∀ j, b.blocks a i ++ b.blocks (a+b.width*i) j = b.blocks a (i+j)
  | 0 => by simp [blocks]
  | j+1 => by
    change b.blocks a i ++ (b.blocks (a+b.width*i) j ++ b.atRow _) = b.blocks a (i+j) ++ b.atRow _
    rw [← List.append_assoc,blocks_add a i j,show a+b.width*i+b.width*j = a+b.width*(i+j) by ring]
    rfl

private theorem blocks_bound {a : ℕ} (ha : b.floor ≤ a) {n : ℕ} :
    ∀ r ∈ b.blocks a n, ∀ v ∈ r.1, v ≤ a+b.width*n := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    intro r hr v hv
    rcases List.mem_append.1 hr with hm | hm
    · have := ih r hm v hv; rw [Nat.mul_succ]; omega
    · have := b.bound _ (by omega) r hm v hv
      rw [Nat.mul_succ]; omega

private theorem blocks_move {j a : ℕ} (ha : b.floor ≤ a) (hj : a ≤ j) (d n : ℕ) :
    (b.blocks j n).map (mapRow (sh a d)) = b.blocks (j+d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocks,blocks,List.map_append,ih,b.move _ _ _ ha (by omega)]
    rw [show j+b.width*n+d = j+d+b.width*n by omega]

theorem iter {P : Pat} {a : ℕ} (hp : P.length+1 = a) (ha : b.floor ≤ a) (h3 : 3 ≤ a) (m n : ℕ) :
    Eiter a m (P ++ b.blocks a n) = some (P ++ b.blocks a (n*2^m)) := by
  induction m generalizing n with
  | zero => simp [Eiter]
  | succ m ih =>
    have step : Estep a (P ++ b.blocks a n) = some (P ++ b.blocks a (n+n)) := by
      unfold Estep
      rw [← blocks_add,← List.append_assoc]
      apply copied_snoc hp (by simp) (by simp [blocks_len b ha]; omega)
      rw [← blocks_move b ha le_rfl (b.width*n) n]
      apply optMap_eq_map
      intro r hr
      rw [show (P ++ b.blocks a n).length+1 = a+b.width*n by simp [blocks_len b ha]; omega,
        show (P ++ b.blocks a n).length+2 = a+b.width*n+1 by simp [blocks_len b ha]; omega,
        ap_shift (by omega) (blocks_bound b ha r hr)]
      rfl
    rw [Eiter,step,Option.bind_some,ih]
    congr 3
    ring

theorem E_leaf {P : Pat} {a : ℕ} (hp : P.length+1 = a) (ha : b.floor ≤ a) (h3 : 3 ≤ a) (j m : ℕ) :
    E ((P ++ b.atRow a) ++ [nodeRow a j]) m = some (P ++ b.blocks a (2^m)) := by
  have one : b.blocks a 1 = b.atRow a := by simp [blocks]
  rw [E_concat,fromEnd_nodeRow (by omega),← one,b.iter hp ha h3,one_mul]

/-- Appending the block at a fresh root is ordinal addition over every stable ranked prefix. -/
def Adds (v : O) := ∀ {R : Pat} {α : O} {a : ℕ}, (base ++ R).length+1 = a →
    Stable (base ++ R) → HasRankRaw (base ++ R) α →
    Stable ((base ++ R) ++ b.atRow a) ∧ HasRankRaw ((base ++ R) ++ b.atRow a) (α+v)

theorem adds_blocks {v : O} (hv : b.Adds v) {R : Pat} {α : O} {a : ℕ} (ha : (base ++ R).length+1 = a)
    (hf : b.floor ≤ a) (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) α) (n : ℕ) :
    Stable ((base ++ R) ++ b.blocks a n) ∧ HasRankRaw ((base ++ R) ++ b.blocks a n) (α+v*n) := by
  induction n with
  | zero => simpa [blocks] using And.intro hs hr
  | succ n ih =>
    rw [List.append_assoc base R] at ih
    have len : (base ++ (R ++ b.blocks a n)).length+1 = a+b.width*n := by
      simp [b.blocks_len hf] at *; omega
    rw [blocks,← List.append_assoc,List.append_assoc base R,Nat.cast_succ,mul_add_one,← add_assoc]
    exact hv len ih.1 ih.2

end Layout
end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.Layout.E_leaf
#print axioms LogicUnity.Lanes.AstraA2.Layout.adds_blocks
