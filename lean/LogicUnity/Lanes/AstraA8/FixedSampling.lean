import LogicUnity.Lanes.AstraA8.FixedProfiles

/-! Thin a fixed-cut sequence. Each of finitely many name images can
be frozen or sampled beyond the preceding output. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient


def Sampled (v cap : ℕ → ℕ) :=
  (∀ i j, v i=v j) ∨ (∀ i j, i<j → cap i<v j)

theorem sample_one (v cap : ℕ → ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ Sampled (v ∘ g) (cap ∘ g) := by
  classical
  by_cases b : ∃ k, ∀ n, ∃ j, n<j ∧ v j=k
  · obtain ⟨k,h⟩ := b
    choose next l e using h
    let g : ℕ → ℕ := Nat.rec (next 0) (fun _ j=>next j)
    have c (i) : v (g i)=k := by cases i <;> exact e _
    exact ⟨g,strictMono_nat_of_lt_succ (fun _=>l _),.inl fun i j=>(c i).trans (c j).symm⟩
  push Not at b
  have grow (k : ℕ) : ∃ n, ∀ j, n<j → k<v j := by
    induction k with
    | zero =>
      obtain ⟨n,p⟩ := b 0
      exact ⟨n,fun j l=>Nat.pos_of_ne_zero (p j l)⟩
    | succ k ih =>
      obtain ⟨n,p⟩ := b (k+1)
      obtain ⟨m,q⟩ := ih
      exact ⟨max n m,fun j l=>by have := p j (by omega);have := q j (by omega);omega⟩
  choose bound late using grow
  let g : ℕ → ℕ := Nat.rec 0 (fun _ i=>max i (bound (cap i))+1)
  have inc : StrictMono g := strictMono_nat_of_lt_succ fun i=>
    Nat.lt_succ_of_le (le_max_left ..)
  refine ⟨g,inc,.inr ?_⟩
  intro i j l
  exact late _ _ (lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right ..))
    (inc.monotone (Nat.succ_le_of_lt l)))

theorem sample_many (v : ℕ → ℕ → ℕ) (cap : ℕ → ℕ) (n : ℕ) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i<n, Sampled (v i ∘ g) (cap ∘ g) := by
  induction n with
  | zero => exact ⟨id,strictMono_id,by simp⟩
  | succ n ih =>
    obtain ⟨f,m,h⟩ := ih
    obtain ⟨g,l,p⟩ := sample_one (v n ∘ f) (cap ∘ f)
    refine ⟨f ∘ g,m.comp l,?_⟩
    intro i lt
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|k
    · exact p
    rcases h i k with c|d
    · exact .inl fun _ _=>c _ _
    exact .inr fun _ _ a=>d _ _ (l a)

variable {w : ℕ → Checked}

theorem fixed_chain (h : ∀ n, FixedCut (w (n+1)) (w n)) {i j : ℕ} (l : i<j) :
    FixedCut (w j) (w i) := by
  induction j,l using Nat.le_induction with
  | base => exact h _
  | succ n _ ih => exact (h n).trans ih

theorem fixed_head (h : ∀ n, FixedCut (w (n+1)) (w n)) (i : ℕ) :
    (w i).op.H=(w 0).op.H := by
  cases i with
  | zero => rfl
  | succ i => exact (fixed_chain h (Nat.zero_lt_succ i)).2.2.2.1.symm

theorem fixed_stable (h : ∀ n, FixedCut (w (n+1)) (w n)) :
    ∃ m, ∀ j, m≤j → (w j).profile=(w m).profile := by
  classical
  let P := fun n=>∃ m, (w m).profile.card=n
  let bound := (signatures (w 0).op.H.length).card
  have card (i) : (w i).profile.card≤bound := by
    have p := (w i).profile_bound
    rw [fixed_head h i] at p
    exact Finset.card_le_card p
  obtain ⟨m,e⟩ := Nat.findGreatest_spec (P:=P) (card 0) ⟨0,rfl⟩
  refine ⟨m,?_⟩
  intro j le
  rcases le.eq_or_lt with rfl|l
  · rfl
  exact (Finset.eq_of_subset_of_card_le (fixed_chain h l).sub
    (e.symm ▸ Nat.le_findGreatest (P:=P) (card j) ⟨j,rfl⟩)).symm

theorem fixed_unbounded (h : ∀ n, FixedCut (w (n+1)) (w n)) (k : ℕ) :
    ∃ n, k<(w n).op.K.length := by
  by_contra! cap
  let R := fun y x : Checked=>FixedCut y x ∧ y.op.K.length≤k
  have wf : WellFounded R := bounded_cuts (fun e=>e.1.1) k (fun e=>e.2)
  exact (wellFounded_iff_isEmpty_descending_chain.mp wf).false
    ⟨w,fun n=>⟨h n,cap _⟩⟩

/-- Freeze all external images or allow a single exceptional place. -/
def SameNames (x y : Checked) := ∀ i, i≤x.op.H.length → x.op.f i=y.op.f i

def NewImage (i : ℕ) (x y : Checked) :=
  i≤x.op.H.length ∧ x.op.H.length+1<x.op.f i ∧ x.output.length<y.op.f i ∧
  ∀ j, j≤x.op.H.length → j≠i → x.op.f j=y.op.f j

def Spaced (y x : Checked) :=
  FixedCut y x ∧ x.profile=y.profile ∧ x.output.length<y.op.K.length ∧
  ¬RawRelativeClosure.Under y.op.K x.output

def Stationary (y x : Checked) := Spaced y x ∧ SameNames x y
def MovingName (i : ℕ) (y x : Checked) := Spaced y x ∧ NewImage i x y

#print axioms sample_one
#print axioms sample_many
#print axioms fixed_chain
#print axioms fixed_head
#print axioms fixed_stable
#print axioms fixed_unbounded
end LogicUnity.Lanes.AstraA8.Transform
