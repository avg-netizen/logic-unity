import LogicUnity.CrossRepo.JointPinsFiveDomain

/-!
# A block indexed by pairs of earlier slots

Start each block with its original seed. Index the rest by pairs a<b
below that seed, in lexicographic order. If a is itself a seed, require
at least one more seed in (a,b]. This last provision is needed for
the translated maps to be increasing.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace PairSlots
variable {i j a b c d m n : ℕ}


def cells (B : Finset ℕ) : Finset (ℕ ×ₗ ℕ) :=
  let S := Finset.range (B.sup id)
  ((S ×ˢ S).filter (fun z => z.1 < z.2 ∧
    (z.1 ∈ B → ∃ w ∈ B, z.1 < w ∧ w ≤ z.2))).map toLex.toEmbedding

def bases : ℕ → Finset ℕ
  | 0 => {0}
  | n+1 => insert ((bases n).sup id + 1 + (cells (bases n)).card) (bases n)

def P (n : ℕ) := (bases n).sup id

theorem step (n : ℕ) : P (n+1) = P n + 1 + (cells (bases n)).card := by
  unfold P
  rw [bases,Finset.sup_insert,id_eq,sup_eq_left]
  omega

theorem inc : StrictMono P :=
  strictMono_nat_of_lt_succ fun n => by rw [step]; omega

theorem blocks : Blocks P := ⟨inc,by decide⟩

theorem points (n a : ℕ) : a ∈ bases n ↔ ∃ i ≤ n, a = P i := by
  induction n with
  | zero => simp [show P 0 = 0 by decide,bases]
  | succ n ih =>
    rw [show bases (n+1) = insert (P (n+1)) (bases n) by rw [step];rfl,Finset.mem_insert,ih]
    constructor
    · rintro (e|⟨i,l,e⟩)
      · exact ⟨_,le_rfl,e⟩
      · exact ⟨i,by omega,e⟩
    rintro ⟨i,l,e⟩
    rcases l.eq_or_lt with rfl|b
    · exact Or.inl e
    exact Or.inr ⟨i,by omega,e⟩

structure Pair (a b : ℕ) : Prop where
  lt : a < b
  clear : ∀ i, a = P i → P (i+1) ≤ b

theorem pair_bases (l : i < j) : Pair (P i) (P j) :=
  ⟨inc l,fun z h => by rw [←inc.injective h];exact inc.monotone l⟩

theorem member (a b n : ℕ) :
    toLex (a,b) ∈ cells (bases n) ↔ Pair a b ∧ b < P n := by
  simp only [cells,Finset.mem_map,Equiv.toEmbedding_apply,Equiv.apply_eq_iff_eq,
    exists_eq_right,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  change (a < P n ∧ b < P n) ∧ a < b ∧
    (a ∈ bases n → ∃ w ∈ bases n, a < w ∧ w ≤ b) ↔ _
  constructor
  · rintro ⟨⟨g,h⟩,l,t⟩
    refine ⟨⟨l,?_⟩,h⟩
    rintro i rfl
    obtain ⟨w,m,u,v⟩ := t ((points _ _).mpr ⟨i,(inc.lt_iff_lt.mp g).le,rfl⟩)
    obtain ⟨z,_,rfl⟩ := (points _ _).mp m
    exact (inc.monotone (Nat.succ_le_of_lt (inc.lt_iff_lt.mp u))).trans v
  rintro ⟨p,h⟩
  refine ⟨⟨p.lt.trans h,h⟩,p.lt,fun m => ?_⟩
  obtain ⟨i,_,rfl⟩ := (points _ _).mp m
  have l := inc.lt_iff_lt.mp (p.lt.trans h)
  exact ⟨P (i+1),(points _ _).mpr ⟨_,l,rfl⟩,inc (Nat.lt_succ_self _),p.clear i rfl⟩

theorem initial : P 0 = 0 ∧ P 1 = 1 ∧ P 2 = 2 ∧ P 3 = 4 ∧ P 4 = 10 := by decide


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.inc
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.points
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.pair_bases
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.member
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.initial
