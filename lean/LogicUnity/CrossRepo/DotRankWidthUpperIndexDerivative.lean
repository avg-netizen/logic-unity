import LogicUnity.CrossRepo.DotRankWidthUpperSelfIndex

namespace LogicUnity.CrossRepo.DotRankWidthUpperIndexDerivative
open Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RankLinked RoadRankA Order
open DotRankWidthUpperSelfIndex
open OpusRankWidthMove (itr)
noncomputable section

/-- Initial values on the transfinite hierarchy, considered as an
ordinal-valued normal function of the hierarchy index itself. -/
def idx (Φ : TailOp) (G : O→O) (a : O) : O := nextOf (itr Φ a G) 0

theorem idx_strict {Φ : TailOp} {T : ℕ→Pat} {G : O→O}
    (S : Works Φ) (K : Kernel T G) : StrictMono (idx Φ G) :=
  fun _ _ H=>next_strict S K H 0

theorem idx_normal {Φ : TailOp} {T : ℕ→Pat} {G : O→O}
    (S : Works Φ) (K : Kernel T G) : IsNormal (idx Φ G) := by
  refine isNormal_iff.2 ⟨idx_strict S K,?_⟩
  intro a A z H
  let b := fun i : Set.Iio a=>idx Φ G i
  have N : Nonempty (Set.Iio a) := ⟨⟨0,A.bot_lt⟩⟩
  have BD : BddAbove (Set.range b) := ⟨z,by rintro _ ⟨i,rfl⟩; exact H i i.2⟩
  have P : 0<⨆ i,b i := (next_spec (itr_normal S K 0) 0).1.1.trans_le
    (Ordinal.le_iSup b ⟨0,A.bot_lt⟩)
  have X : (⨆ i,b i)∈Set.range (itr Φ a G) := by
    apply (mem_itr S K A.bot_lt.ne').mpr
    intro β B n
    have F := itr_pow_normal S K β n
    refine le_antisymm ?_ F.strictMono.le_apply
    rw [F.map_iSup BD]
    apply Ordinal.iSup_le
    intro i
    let j : Set.Iio a := ⟨max i.val (β+1),max_lt i.2 (by simpa [Order.succ_eq_add_one] using A.succ_lt B)⟩
    have L : β< j.val := (lt_add_one β).trans_le (le_max_right _ _)
    have R : b j∈Set.range (itr Φ j.val G) := (next_spec (itr_normal S K j.val) 0).1.2
    have Q := (mem_itr S K (ne_of_gt ((zero_le : 0≤β).trans_lt L))).mp R β L n
    exact ((F.monotone ((idx_strict S K).monotone (show i.val≤j.val from le_max_left _ _))).trans
      (Q.le.trans (Ordinal.le_iSup b j)))
  exact ((next_spec (itr_normal S K a) 0).2 ⟨P,X⟩).trans
    (Ordinal.iSup_le fun i=>H i i.2)

theorem idx_initial {Φ : TailOp} {T : ℕ→Pat} {G : O→O}
    (S : Works Φ) (K : Kernel T G) (a : O) : idx Φ G a=itr Φ a G 0 := by
  apply next_first (itr_normal S K a)
  have E := itr_eps S K a 0
  by_contra! H
  have Z := le_antisymm H zero_le
  rw [Z,opow_zero] at E
  exact one_ne_zero E

/-- No separate range predicate is needed: a self-indexed point is
exactly a fixed point of the NORMAL initial-value index function. -/
theorem self_iff_idx_fixed {Φ : TailOp} {T : ℕ→Pat} {G : O→O}
    (S : Works Φ) (K : Kernel T G) (e : O) :
    SelfPoint Φ G e ↔ idx Φ G e=e := by
  constructor
  · intro P
    exact le_antisymm ((next_spec (itr_normal S K e) 0).2 P)
      (idx_strict S K).le_apply
  · intro H
    have P := (next_spec (itr_normal S K e) 0).1
    change 0 < idx Φ G e ∧ idx Φ G e∈Set.range (itr Φ e G) at P
    rwa [H] at P

/-- The feedback transformation has a canonical ordinal
identification: it is the ordinary derivative of the normal
function taking an index to the first value of its hierarchy. -/
theorem self_enum_derivative {Φ : TailOp} {T : ℕ→Pat} {G : O→O}
    (S : Works Φ) (K : Kernel T G) :
    selfEnum Φ G=deriv (idx Φ G) := by
  apply (StrictMono.range_inj (self_normal S K).strictMono
    (isNormal_deriv (idx Φ G)).strictMono).mp
  ext e
  rw [self_range S K,mem_range_deriv (idx_normal S K)]
  exact self_iff_idx_fixed S K e

#print axioms idx_normal
#print axioms idx_initial
#print axioms self_enum_derivative

end
end LogicUnity.CrossRepo.DotRankWidthUpperIndexDerivative
