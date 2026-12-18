import LogicUnity.CrossRepo.DotDoubleTreeHistoryRank

/-! The live-parent block calculus is a rank-safe augmentation of the
copy-history diagram on ordinary raw forest tapes. It allows stretching
parent paths and also allows incomparable source roots to become comparable. -/
namespace LogicUnity.CrossRepo.DotDoubleTreeLiveParent
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw Proofs.N61
open DoubleTreeQiDerivedWQO RankLowerBounds
open scoped Ordinal

/-- Decoded live parent address of an ordinary or request-form row.
The earlier archive fields are deliberately not included. -/
def liveParent (r : Row × ℕ) : ℕ :=
  if r.2=2 then 0 else fromEnd r.1 3

@[simp] theorem parent_node (p j : ℕ) : liveParent (nodeRow p j)=p := by
  by_cases h : p=0
  · simp [liveParent,nodeRow,h]
  · simp [liveParent,nodeRow,h,fromEnd,List.getD]

def tags : F → ℕ → ℕ → List ℕ
  | .nil, _, _ => []
  | .snoc i k, p, j =>
    tags i p j ++ p :: tags k (j+size i) (j+size i+1)

theorem tags_actual : ∀ (x : F) (p j), (enc x p j).map liveParent = tags x p j
  | .nil, _, _ => rfl
  | .snoc i k, p, j => by
    simp [enc,tags,tags_actual i,tags_actual k]

theorem pat_tags_actual (x : F) : ((pat x).drop 2).map liveParent = tags x 0 3 := by
  simp [pat,base,tags_actual]

abbrev unit (k : F) : F := .snoc .nil k
abbrev append (x y : F) : F := fapp x y

/-- Recursive certificate between two extracted live-parent forests. At a kept
target root, a mapped tail can enter its child forest after the actual children
of the kept source root; at a skipped target root, all the source goes below it. -/
inductive Blocks : F → F → Prop
  | nil (y) : Blocks .nil y
  | join {x y x' y'} : Blocks x y → Blocks x' y' → Blocks (append x x') (append y y')
  | hide {x k} : Blocks x k → Blocks x (unit k)
  | keep {c r k} : Blocks (append c r) k → Blocks (append (unit c) r) (unit k)

theorem o_lt_eps (x : F) : x.o < ε_ (0:Ordinal.{0}) := by
  induction x with
  | nil => exact Ordinal.epsilon_pos _
  | snoc i c hi hc =>
    have clos : IsPrincipal (·+·) (ε_ (0:Ordinal.{0})) := by
      rw [←omega0_opow_epsilon 0]; exact isPrincipal_add_omega0_opow _
    exact clos hi (((isNormal_opow one_lt_omega0).strictMono hc).trans_eq (omega0_opow_epsilon 0))

theorem o_lt_power (x : F) : x.o < (ω:Ordinal.{0})^x.o := by
  by_contra! r
  have E := le_antisymm r (right_le_opow _ one_lt_omega0)
  obtain ⟨b,eq⟩ := epsilon_in_range E
  exact (o_lt_eps x).not_ge (((isNormal_veblen 1).monotone zero_le).trans_eq eq)

theorem o_pos_of_nonempty {x : F} (h : x ≠ .nil) : 0<x.o := by
  cases x with
  | nil => exact (h rfl).elim
  | snoc i k =>
    exact (opow_pos k.o omega0_pos).trans_le le_add_self

@[simp] theorem o_unit (c : F) : (unit c).o=(ω:Ordinal.{0})^c.o := by simp [F.o]

/-- Positive membership of a tail in a retained root need not preserve
sibling non-ancestry. The ordinal estimate remains sound: if the tail is
nonempty it has used strictly more of the destination child block. -/
theorem Blocks.rank {x y : F} (H : Blocks x y) : x.o≤y.o := by
  induction H with
  | nil => exact zero_le
  | join _ _ hx hy => simpa only [o_fapp] using add_le_add hx hy
  | hide _ ih => rw [o_unit]; exact ih.trans (right_le_opow _ one_lt_omega0)
  | @keep c r k _ ih =>
    simp only [o_fapp,o_unit]
    have hlo : c.o+r.o≤k.o := by simpa only [o_fapp] using ih
    by_cases n : r=.nil
    · subst r
      simpa [F.o] using opow_le_opow_right omega0_pos (show c.o≤k.o by simpa [F.o] using hlo)
    · have l : c.o<k.o := (lt_add_of_pos_right _ (o_pos_of_nonempty n)).trans_le hlo
      have l' : r.o< (ω:Ordinal.{0})^k.o := (le_add_self.trans hlo).trans_lt (o_lt_power k)
      exact (isPrincipal_add_omega0_opow _ ((isNormal_opow one_lt_omega0).strictMono l) l').le

/-- Keep both guards. The ordinary raw row decoder supplies the live-parent
structure, and the old affine history still supplies the copy cover. -/
structure Marked (k : ℕ) where
  diagram : DerivedQiDiagram k
  tape : Pat
  live : F
  actual : pat live=tape

def RankCover {k} (P Q : Marked k) : Prop :=
  DoubleCover P.diagram Q.diagram ∧ Blocks P.live Q.live

theorem RankCover.sound {k} {P Q : Marked k} (e : RankCover P Q)
    {α β : Ordinal.{0}} (hp : HasRankRaw P.tape α) (hq : HasRankRaw Q.tape β) : α≤β := by
  rw [←P.actual] at hp
  rw [←Q.actual] at hq
  have lp := hasRankRaw_unique hp (repr_ofF P.live ▸ forest_rank_is_notation P.live)
  have lq := hasRankRaw_unique hq (repr_ofF Q.live ▸ forest_rank_is_notation Q.live)
  simpa only [lp,lq] using e.2.rank

theorem incompatible_1510 (k m : ℕ) (hk : 2≤k) :
    ¬ Blocks (F.rep (2^m) (DotDoubleTreeHistoryRank.tall k) .nil)
      (F.rep (2^m) (DotDoubleTreeHistoryRank.star k) .nil) := by
  intro e
  have lt := DotDoubleTreeHistoryRank.rank_separates hk m
  -- compare the two exact native ranks, not the sizes of the coded forests
  have s := DotDoubleTreeHistoryRank.rank_child (DotDoubleTreeHistoryRank.star k) m
  have t := DotDoubleTreeHistoryRank.rank_child (DotDoubleTreeHistoryRank.tall k) m
  have hs := hasRankRaw_unique s (repr_ofF _ ▸ forest_rank_is_notation _)
  have ht := hasRankRaw_unique t (repr_ofF _ ▸ forest_rank_is_notation _)
  exact lt.not_ge (hs.symm ▸ ht.symm ▸ e.rank)

#print axioms tags_actual
#print axioms Blocks.rank
#print axioms RankCover.sound
#print axioms incompatible_1510
end LogicUnity.CrossRepo.DotDoubleTreeLiveParent

