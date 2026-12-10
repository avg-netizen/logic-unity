import LogicUnity.TrackA.RawBLP

namespace LogicUnity.Lanes.AstraA.Named
open LogicUnity.TrackA LogicUnity.TrackA.Raw

def fourth : Row × ℕ := ([0,1,2,3,4,5],2)
def prefix4 : Pat := base ++ [nodeRow 0 3, fourth]

def pair (i : ℕ) : Pat := [nodeRow 0 i, ([2,i,i+1,i+2],1)]
def pairs (i : ℕ) : ℕ → Pat
  | 0 => []
  | k+1 => pairs i k ++ pair (i+2*k)

def bo : Pat := (prefix4 ++ pairs 5 1) ++ [nodeRow 5 7]
def init : Pat := prefix4 ++ [([0,1,2,3,5,6],3),([0,1,2,3,5,6,7],3),([0,1,2,3,5,6,7,8],3)]

/-- A necessary length/step constraint shared by all four variable row constructors. -/
def SizesOK (p : Pat) := ∀ r ∈ p.drop 2, r.1.length = r.2+3

theorem bad_prefix (q : Pat) : ¬ SizesOK (prefix4 ++ q) := by
  intro h
  exact (by decide : fourth.1.length ≠ fourth.2+3) (h fourth (by simp [prefix4,base]))

theorem named_cases : Raw.case bo = .limit ∧ Raw.case init = .M := by decide

theorem excluded : ¬ SizesOK bo ∧ ¬ SizesOK init := by
  exact ⟨by unfold bo; rw [List.append_assoc]; exact bad_prefix _,bad_prefix _⟩

private theorem length_pairs (i k : ℕ) : (pairs i k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pairs,pair,ih]; omega

private theorem append_pairs (i a b : ℕ) :
    pairs i a ++ pairs (i+2*a) b = pairs i (a+b) := by
  induction b with
  | zero => simp [pairs]
  | succ b ih =>
    change (pairs i a ++ (pairs (i+2*a) b ++ pair (i+2*a+2*b))) =
      pairs i (a+b) ++ pair (i+2*(a+b))
    rw [← List.append_assoc,ih,show i+2*a+2*b = i+2*(a+b) by omega]

private def moved (d : ℕ) (r : Row × ℕ) : Row × ℕ := (r.1.map (sh 5 d),r.2)

private theorem map_pairs (d i k : ℕ) (hi : 5 ≤ i) :
    (pairs i k).map (moved d) = pairs (i+d) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pairs,List.map_append,ih]
    congr 1
    simp [pair,moved,nodeRow,sh,show ¬ i+2*k < 5 by omega,
      show ¬ i+2*k+1 < 5 by omega,show ¬ i+2*k+2 < 5 by omega]
    omega

private theorem pair_bound {i k : ℕ} (hi : 5 ≤ i) {r : Row × ℕ} (hr : r ∈ pairs i k) :
    ∀ x ∈ r.1, x ≤ i+2*k := by
  induction k with
  | zero => simp [pairs] at hr
  | succ k ih =>
    rw [pairs,List.mem_append] at hr
    rcases hr with hr | hr
    · intro x hx; have := ih hr x hx; omega
    · simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;> simp [nodeRow] <;> omega

private theorem step (k : ℕ) : Estep 5 (prefix4 ++ pairs 5 k) = some (prefix4 ++ pairs 5 (k+k)) := by
  have len : (prefix4 ++ pairs 5 k).length = 4+2*k := by simp [prefix4,base,length_pairs]; omega
  unfold Estep
  rw [← append_pairs 5 k k, ← List.append_assoc]
  apply copied_snoc (by rfl) (by simp) (by omega)
  rw [← map_pairs (2*k) 5 k le_rfl]
  apply optMap_eq_map
  intro r hr
  rw [show (prefix4 ++ pairs 5 k).length+1 = 5+2*k by omega,
      show (prefix4 ++ pairs 5 k).length+2 = 5+2*k+1 by omega,
      ap_shift (by decide) (pair_bound le_rfl hr)]
  rfl

private theorem iter (m k : ℕ) :
    Eiter 5 m (prefix4 ++ pairs 5 k) = some (prefix4 ++ pairs 5 (k*2^m)) := by
  induction m generalizing k with
  | zero => simp [Eiter]
  | succ m ih =>
    rw [Eiter,step,Option.bind_some,ih]
    congr 3
    ring

/-- All fundamental children are explicit, including the diagnostic m=0. -/
theorem E_bo (m : ℕ) : E bo m = some (prefix4 ++ pairs 5 (2^m)) := by
  unfold bo
  rw [E_concat]
  change Eiter 5 m _ = _
  rw [iter,one_mul]

theorem excluded_E_bo {m : ℕ} {q : Pat} (h : E bo m = some q) : ¬ SizesOK q := by
  rw [E_bo] at h
  exact Option.some.inj h ▸ bad_prefix _

end LogicUnity.Lanes.AstraA.Named

#print axioms LogicUnity.Lanes.AstraA.Named.named_cases
#print axioms LogicUnity.Lanes.AstraA.Named.excluded
#print axioms LogicUnity.Lanes.AstraA.Named.E_bo
#print axioms LogicUnity.Lanes.AstraA.Named.excluded_E_bo
