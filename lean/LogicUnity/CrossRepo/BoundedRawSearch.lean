import LogicUnity.CrossRepo.RawMacroRank

/-! Finite branching turns accessible bounded raw call trees
into computable layer exhaustion. Exhaustion at every fixed
choice budget is nevertheless weaker than full accessibility. -/
namespace LogicUnity.CrossRepo.BoundedRawSearch

open LogicUnity.TrackA LogicUnity.TrackA.Raw

def layer {α : Type*} (children : α → List α) : ℕ → α → List α
  | 0,x => [x]
  | n+1,x => (children x).flatMap (layer children n)

theorem layer_add {α : Type*} (C : α → List α) (n k : ℕ) (x : α) :
    layer C (n+k) x=(layer C n x).flatMap (layer C k) := by
  induction n generalizing x with
  | zero => simp [layer]
  | succ n ih =>
    rw [Nat.succ_add,layer,layer,List.flatMap_assoc]
    apply congrArg (fun f=>List.flatMap f (C x))
    funext y
    exact ih y

theorem empty_mono {α : Type*} {C : α → List α} {x : α} {m n : ℕ}
    (e : layer C m x=[]) (le : m≤n) : layer C n x=[] := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [layer_add,e]
  rfl

theorem finite_uniform {α : Type*} (C : α → List α) (S : List α)
    (h : ∀ x∈S,∃ n,layer C n x=[]) : ∃ n,S.flatMap (layer C n)=[] := by
  induction S with
  | nil => exact ⟨0,rfl⟩
  | cons x S ih =>
    obtain ⟨i,ex⟩ := h x (List.mem_cons_self ..)
    obtain ⟨j,es⟩ := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    let k := max i j
    refine ⟨k,?_⟩
    have ek : layer C k x=[] := empty_mono ex (le_max_left i j)
    rw [List.flatMap_cons,ek,List.nil_append]
    have ey : ∀ y∈S, layer C j y=[] := by
      simpa only [List.flatMap_eq_nil_iff] using es
    exact List.flatMap_eq_nil_iff.mpr (fun y hy=>empty_mono (ey y hy) (le_max_right i j))

theorem accessible_exhausts {α : Type*} (C : α → List α) {x : α}
    (a : Acc (fun y w=>y∈C w) x) : ∃ n,layer C n x=[] := by
  induction a with
  | intro x _ ih =>
    obtain ⟨n,h⟩ := finite_uniform C (C x) ih
    exact ⟨n+1,h⟩

def children (bound : ℕ) (p : Pat) : List Pat :=
  match case p with
  | .zero => []
  | .del => [p.dropLast]
  | .successor => [p.dropLast]
  | .M => (M p).toList
  | .limit => (List.range bound).filterMap (fun j=>E p (j+1))

def completedThrough (bound depth : ℕ) (p : Pat) : Bool :=
  (layer (children bound) depth p).isEmpty

theorem bounded_accessible_total {p : Pat} (bound : ℕ)
    (a : Acc (fun q r=>q∈children bound r) p) :
    ∃ depth,completedThrough bound depth p=true := by
  obtain ⟨depth,h⟩ := accessible_exhausts (children bound) a
  exact ⟨depth,by simp [completedThrough,h]⟩

/-- This abstract system always makes the next, larger choice.
Every fixed cutoff gives an accessible finite branch, while
allowing all choices gives an actual infinite branch. -/
def increasingChoice (bound x : ℕ) : List ℕ :=
  if x<bound then [x+1] else []

theorem increasing_bounded (bound x : ℕ) : Acc (fun y z=>y∈increasingChoice bound z) x := by
  have all : ∀ m y, bound-y=m → Acc (fun q z=>q∈increasingChoice bound z) y := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro y hy
      refine Acc.intro y ?_
      intro q step
      by_cases le : y<bound
      · have eq : q=y+1 := by simpa [increasingChoice,le] using step
        exact ih (bound-q) (by omega) q rfl
      · simp [increasingChoice,le] at step
  exact all (bound-x) x rfl

theorem increasing_unbounded_no_acc (x : ℕ) : ¬Acc (fun y z : ℕ=>y=z+1) x := by
  intro a
  induction a with
  | intro x _ ih => exact ih (x+1) rfl

/-- An omega-order enumeration cannot contain an infinite
strictly increasing sequence below a named enumerated point. -/
theorem no_omega_line_below (b : ℕ) (s : ℕ → ℕ)
    (strict : StrictMono s) (bound : ∀ n,s n<b) : False := by
  have lower : ∀ n,n≤s n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have e := strict (show n<n+1 by omega)
      omega
  exact (Nat.not_lt_of_ge (lower b)) (bound b)

end LogicUnity.CrossRepo.BoundedRawSearch

#print axioms LogicUnity.CrossRepo.BoundedRawSearch.bounded_accessible_total
#print axioms LogicUnity.CrossRepo.BoundedRawSearch.increasing_bounded
#print axioms LogicUnity.CrossRepo.BoundedRawSearch.increasing_unbounded_no_acc
