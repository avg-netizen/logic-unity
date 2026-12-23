import LogicUnity.CrossRepo.RoadCrossRootGenDesc

/-!
# CROSS-ROOT: blocks of rank `ω^f` without a search

* `cutOf f`: the block of rank `ω^f`, `f < ε₀`, that stands in place below the seed,
  computed by recursion on `f`. `cutOf_spec`.
* `pickQ_cut`: it is the block that the scan returns.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}


open LogicUnity.CrossRepo.RoadCrossRoot.Walk

/-- The rank of `smallTower k` is `ω^(ω^(towerExp k))`. -/
def towerExp : ℕ → ONote
  | 0 => 0
  | k+1 => towerExp k + .oadd (towerExp k) 1 0

/-- The block for `z` in `layer 1 U U`, from the blocks `S` in `U`. -/
def cutP (S : ONote → Pat) (U : Pat) (d : ONote) : ONote → Pat
  | .zero => []
  | .oadd g m r => if ONote.cmp g d = .lt then S (.oadd g m r) else
      product (RawTransientClosure.copies 4 (layer 1 U (S (g-d))) m) (cutP S U d r)

def cutT : ℕ → ONote → Pat
  | 0 => fun _ => []
  | k+1 => cutP (cutT k) (smallTower k) (towerExp k)

def lev : ONote → ℕ
  | .zero => 0
  | .oadd g _ _ => lev g + 1

/-- The block of rank `ω^f`. -/
def cutOf (f : ONote) : Pat := cutT (lev f) f

instance towerExp_nf : ∀ k, (towerExp k).NF
  | 0 => ONote.NF.zero
  | k+1 => by
    haveI := towerExp_nf k
    haveI : (ONote.oadd (towerExp k) 1 0).NF := ONote.NF.oadd_zero _ _
    exact ONote.add_nf _ _

theorem towerExp_succ (k : ℕ) :
    (towerExp (k+1)).repr = (towerExp k).repr + (ω:O)^(towerExp k).repr := by
  haveI := towerExp_nf k
  haveI : (ONote.oadd (towerExp k) 1 0).NF := ONote.NF.oadd_zero _ _
  rw [towerExp,ONote.repr_add]
  simp [ONote.repr]

theorem tower_len (k : ℕ) : 0 < (smallTower k).length := by
  simp [smallTower,Product.sequence,atomRows]

theorem tower_full : ∀ k, FullCode (smallTower k) ((ω:O)^(towerExp k).repr)
  | 0 => by
    rw [smallTower,sequence_zero]
    simpa [towerExp,ONote.repr] using full_atom
  | k+1 => by
    rw [smallTower_step,towerExp_succ,opow_add]
    exact (tower_full k).diag (tower_len k)

theorem tower_front (k : ℕ) : initial [] <+: smallTower k :=
  ⟨_,rfl⟩

theorem copies_step (B : Pat) (k : ℕ) :
    RawTransientClosure.copies 4 B (k+1) = product (RawTransientClosure.copies 4 B k) B := by
  simp only [product,BOPath.Above.liftAt,copies_len,RawTransientClosure.copies]

theorem copies_block {B : Pat} {x : O} (h : Block B ((ω:O)^x)) :
    ∀ k : ℕ, Block (RawTransientClosure.copies 4 B k) ((ω:O)^(x*(k:O)))
  | 0 => by
    rw [Nat.cast_zero,mul_zero,opow_zero]
    exact Product.unit
  | k+1 => by
    rw [copies_step,Nat.cast_succ,mul_add_one,opow_add]
    exact Block.mul (copies_block h k) h

/-- What a block for `z` below `U` has to satisfy. -/
def CutIn (U : Pat) (z : ONote) (X : Pat) : Prop :=
  Block X ((ω:O)^z.repr) ∧ InPlace U (initial X)

theorem cutP_spec {S : ONote → Pat} {d : ONote} [d.NF] (p : FullCode U ((ω:O)^d.repr))
    (fr : initial [] <+: U)
    (hS : ∀ y : ONote, y.NF → y.repr < (ω:O)^d.repr → CutIn U y (S y)) :
    ∀ z : ONote, z.NF → z.repr < (ω:O)^(d.repr+(ω:O)^d.repr) →
      CutIn (layer 1 U U) z (cutP S U d z) := by
  have l : 0 < U.length := lt_of_lt_of_le (by simp [initial]) fr.length_le
  have amb := (p.opow p l).block
  intro z
  induction z with
  | zero =>
    intro _ _
    refine ⟨?_,.pre (fr.trans (List.prefix_append ..)) (.refl _)⟩
    change Block [] ((ω:O)^(0:O))
    rw [opow_zero]
    exact Product.unit
  | oadd g m r _ ihr =>
    intro nz lz
    haveI := nz
    haveI ng := nz.fst
    haveI nr := nz.snd
    have cs := ONote.cmp_compares g d
    unfold cutP
    split_ifs with c
    · rw [c] at cs
      have gd : g.repr < d.repr := cs
      obtain ⟨b,i⟩ := hS (.oadd g m r) nz
        ((nz.below_of_lt gd).repr_lt)
      exact ⟨b,.pre (List.prefix_append ..) i⟩
    have dg : d.repr ≤ g.repr := by
      by_contra q
      exact c (by
        have := ONote.cmp_compares g d
        cases e : ONote.cmp g d with
        | lt => rfl
        | eq => rw [e] at this; exact absurd (congrArg ONote.repr this) (not_le.mp q).ne
        | gt => rw [e] at this; exact absurd (show d.repr < g.repr from this) (not_lt.mpr (not_le.mp q).le))
    have eg : d.repr + (g-d).repr = g.repr := by
      rw [ONote.repr_sub]; exact Ordinal.add_sub_cancel_of_le dg
    have lg : (ω:O)^g.repr ≤ (ONote.oadd g m r).repr := ONote.omega0_le_oadd _ _ _
    have ly : (g-d).repr < (ω:O)^d.repr := by
      have a := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp (lg.trans_lt lz)
      rw [← eg] at a
      exact (isNormal_add_right _).strictMono.lt_iff_lt.mp a
    obtain ⟨bW,dW⟩ := hS (g-d) inferInstance ly
    set W := S (g-d)
    have bB : Block (layer 1 U W) ((ω:O)^((ω:O)^g.repr)) := by
      have a := Block.opow p.block bW l
      rwa [← opow_mul,← opow_add,eg] at a
    have lr : r.repr < (ω:O)^g.repr := nz.snd'.repr_lt
    obtain ⟨bR,dR⟩ := ihr nr (lr.trans_le (lg.trans lz.le))
    have dB : InPlace (layer 1 U U) (layer 1 U W) := InPlace.layered p.block dW.forget p.block
    have inB := initial_below amb bB bR dB dR ((isNormal_opow one_lt_omega0).strictMono lr)
    have cm := copies_block bB m
    refine ⟨?_,?_⟩
    · have a := Block.mul cm bR
      rwa [← opow_add] at a
    · have g1 := InPlace.layered (pivot:=1) p.block dW p.block
      rw [pow_initial l] at g1
      have g2 := g1.trans (fourth_copy bB (by simp [layer]; omega) (m+1))
      rw [copies_step] at g2
      have g3 := InPlace.layered (pivot:=0) cm inB bB
      rw [layer_mul,initial_product] at g3
      exact g2.trans g3

theorem cutT_spec : ∀ k, ∀ z : ONote, z.NF → z.repr < (ω:O)^(towerExp k).repr →
    CutIn (smallTower k) z (cutT k z)
  | 0, z, _, h => by
    have e : z.repr = 0 := by
      have h : z.repr < (ω:O)^(0:O) := h
      rw [opow_zero] at h
      exact Order.lt_one_iff.mp h
    refine ⟨?_,.pre (tower_front 0) (.refl _)⟩
    rw [e,opow_zero]
    exact Product.unit
  | k+1, z, nz, h => by
    rw [towerExp_succ] at h
    obtain ⟨b,i⟩ := cutP_spec (tower_full k) (tower_front k) (cutT_spec k) z nz h
    refine ⟨b,?_⟩
    rw [smallTower_step]
    exact inplace_stub (tower_full k).block (tower_len k) i

theorem lev_spec : ∀ f : ONote, f.NF → f.repr < (ω:O)^(towerExp (lev f)).repr
  | .zero, _ => by
    change (0:O) < _
    exact opow_pos _ omega0_pos
  | .oadd g m r, h => by
    haveI := h.fst
    have a := lev_spec g h.fst
    refine (h.below_of_lt ?_).repr_lt
    rw [lev,towerExp_succ]
    exact a.trans_le le_add_self

/-- **The computed block** has rank `ω^f` and stands in place below the seed. -/
theorem cutOf_spec (f : NONote) :
    Block (cutOf f.1) ((ω:O)^f.repr) ∧ InPlace factorRows (initial (cutOf f.1)) := by
  obtain ⟨b,i⟩ := cutT_spec (lev f.1) f.1 f.2 (lev_spec f.1 f.2)
  exact ⟨b,(tower_in_factor _).trans i⟩

/-- **It is the result of the scan.** -/
theorem pickQ_cut {f : NONote} {n : ℕ} (h : pickQ f n = some X) : X = cutOf f.1 := by
  obtain ⟨b,i⟩ := pickQ_sound h
  obtain ⟨c,j⟩ := cutOf_spec f
  exact initial_unique factor_block b c i j

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
