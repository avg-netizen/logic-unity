import LogicUnity.CrossRepo.ReflectionDiagramFirstCore

/-! Executable least-chart search for the finite-wave formula on
canonical row coordinates. The identification with the actual
initial full diagram is the paper induction in the finite-waves note. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCharts

open Ordinal Order

abbrev Coord := ℕ × ℕ

structure Row where
  pins : List ℕ
  step : ℕ
  present : Bool
  deriving DecidableEq, Repr

/-- Forced anchors are exactly the endpoints of positive rows. -/
def marked (rows : List Row) (i : ℕ) : Bool :=
  rows.any (fun r => r.present && (r.pins.head? == some i || r.pins.getLast? == some i))

def chart (pin : ℕ → Bool) : ℕ → Coord
  | 0 => (if pin 0 then 1 else 0, 0)
  | i+1 =>
    let old := chart pin i
    if pin (i+1) then (old.1+1,0) else (old.1,old.2+1)

def waveFact (p : ℕ → Coord) (r : Row) : Bool :=
  decide (2 ≤ r.step ∧ r.pins.length = r.step+1 ∧ r.pins.Pairwise (· < ·)) &&
    match r.pins.head?,r.pins.getLast? with
    | some i,some j =>
      let a := p i
      let b := p j
      decide (a.1 % 2 = 1 ∧ a.2 = 0 ∧ b.1 = a.1+1 ∧ b.2 = 0)
    | _,_ => false

def fits (n : ℕ) (rows : List Row) (p : ℕ → Coord) : Bool :=
  rows.all (fun r => r.pins.all (fun i => decide (i<n)) && waveFact p r == r.present)

def solve (n : ℕ) (rows : List Row) : Option (List Coord) :=
  let p := chart (marked rows)
  if fits n rows p then some ((List.range n).map p) else none

/-- A returned chart satisfies every signed constraint in the
finite-wave test, including all negative row information. -/
theorem solve_sound {n : ℕ} {rows : List Row} {cs : List Coord}
    (h : solve n rows = some cs) :
    cs = (List.range n).map (chart (marked rows)) ∧ fits n rows (chart (marked rows)) = true := by
  change (if fits n rows (chart (marked rows)) then some ((List.range n).map (chart (marked rows))) else none) = some cs at h
  split at h
  · exact ⟨(Option.some.inj h).symm,by assumption⟩
  · contradiction

noncomputable def ordinal (p : Coord) : Ordinal.{0} :=
  (ω ^ (ω : Ordinal)) * (p.1 : Ordinal) + (p.2 : Ordinal)

private theorem unmarked_succ (pin : ℕ → Bool) {i : ℕ} (off : pin (i+1)=false) :
    ordinal (chart pin (i+1)) = ordinal (chart pin i)+1 := by
  rw [chart,if_neg (by simp [off])]
  simp [ordinal,Nat.cast_succ,add_assoc]

theorem chart_increasing (pin : ℕ → Bool) : StrictMono (ordinal ∘ chart pin) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change ordinal (chart pin i) < ordinal (chart pin (i+1))
  cases h : pin (i+1) with
  | false => rw [unmarked_succ pin h]; exact lt_add_one _
  | true =>
    have tiny : ((chart pin i).2 : Ordinal) < ω^(ω:Ordinal) :=
      (natCast_lt_omega0 _).trans_le (Ordinal.right_le_opow ω one_lt_omega0)
    rw [chart,if_pos h]
    simp only [ordinal,Nat.cast_zero,add_zero,Nat.cast_add_one,mul_add,mul_one]
    exact (isNormal_add_right _).strictMono tiny

/-- The greedy chart is coordinatewise least as soon as required
anchor locations have their forced lower bounds. Between anchors,
passive coordinates cost exactly one successor each. -/
theorem least_of_forced_anchors (pin : ℕ → Bool) (other : ℕ → Ordinal.{0}) {n : ℕ}
    (step : ∀ i, i+1<n → other i < other (i+1))
    (bound : ∀ i, i<n → pin i = true → ordinal (chart pin i) ≤ other i) :
    ∀ i, i<n → ordinal (chart pin i) ≤ other i := by
  intro i
  induction i with
  | zero =>
    intro lt
    cases h : pin 0 with
    | true => exact bound 0 lt h
    | false => simp [ordinal,chart,h]
  | succ i ih =>
    intro lt
    have lt' : i+1<n := lt
    cases h : pin (i+1) with
    | true => exact bound (i+1) lt h
    | false =>
      rw [unmarked_succ pin h]
      exact (add_le_add_left (ih (by omega)) 1).trans (add_one_le_iff.mpr (step i lt'))

-- The first two waves are forced, with every omitted coordinate passive.
example : solve 7 [⟨[1,2,3],2,true⟩,⟨[4,5,6],2,true⟩] =
    some [(0,0),(1,0),(1,1),(2,0),(3,0),(3,1),(4,0)] := by decide

-- Crossing active windows cannot be realized in this fragment.
example : solve 6 [⟨[0,1,3],2,true⟩,⟨[2,4,5],2,true⟩] = none := by decide

-- Once the endpoints are positive, no passive middle can be selectively denied.
example : solve 4 [⟨[0,1,3],2,true⟩,⟨[0,2,3],2,false⟩] = none := by decide

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCharts

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCharts.solve_sound
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCharts.least_of_forced_anchors
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstWaveCharts.chart_increasing
