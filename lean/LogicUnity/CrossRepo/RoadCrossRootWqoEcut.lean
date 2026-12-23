import LogicUnity.CrossRepo.RoadCrossRootWqoEcall

/-!
# CROSS-ROOT: the calls of the literal letters of the canonical tapes

The canonical tapes write a digit `ω^e`, `e < ε₀`, as the block `cutW e`. **`cutW_does`**: if `e = c+1`, its last row points at the stem over a block of rank `ω^c`; if `e` is a limit, call `n` has the rank `ω^(e[2^(n+1)-1])`, with mathlib's `ONote.fundamentalSequence`.
Here there is no shift, other than in the chain cones (`fs_note`): the blocks are other ones.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.Lanes.AstraA6.BlockAmplification RawTransientClosure RawReplicaSweep
variable {U V W X : Pat} {a b c x : O} {n m k : ℕ}

/-- The number of the entry in mathlib's sequence. -/
def ix (n : ℕ) : ℕ := 2^(n+1)-1
theorem ix_succ (n : ℕ) : ix n+1 = 2^(n+1) := by have := Nat.one_le_two_pow (n:=n+1); unfold ix; omega

/-- What the block `cutW e` does, by the kind of `e` in mathlib. -/
def CutDoes (e : ONote) : Prop := match e.fundamentalSequence with
  | .inl none => cutW e = []
  | .inl (some c) => FirstRow (cutW e) c.repr
  | .inr f => LaterRow (cutW e) (fun n => (f (ix n)).repr)

theorem LaterRow.congr {f g : ℕ → O} (l : LaterRow V f) (e : ∀ n, f n = g n) : LaterRow V g := (funext e : f = g) ▸ l

theorem atom_one : Block atomRows ((ω:O)^(1:O)) := by rw [opow_one]; exact atom_block

/-- One factor `ω^ω^g`. -/
theorem one_block (g : ONote) (h : g.NF) : Block (layer 1 atomRows (cutW g)) ((ω:O)^((ω:O)^g.repr)) := by
  have b := Block.opow atom_one (cutW_block g h) (by decide)
  rwa [← opow_mul,one_mul] at b

/-- The calls of one factor. -/
theorem one_does (g : ONote) (h : g.NF) (ih : CutDoes g) : match g.fundamentalSequence with
    | .inl none => FirstRow (layer 1 atomRows (cutW g)) 0
    | .inl (some c) => LaterRow (layer 1 atomRows (cutW g)) (fun n => ω^c.repr*((2^(n+1) : ℕ) : O))
    | .inr f => LaterRow (layer 1 atomRows (cutW g)) (fun n => ω^(f (ix n)).repr) := by
  unfold CutDoes at ih
  have k := cutW_block g h
  rcases q : g.fundamentalSequence with (_|c)|f <;> rw [q] at ih <;> dsimp only at ih ⊢
  · rw [ih,show layer 1 atomRows [] = atomRows by simp [Product.layer,relabel]]; exact atom_first
  · exact (ih.power atom_one k (by decide)).congr fun n => by rw [one_mul]
  · exact ih.layer atom_one k (law_pow atom_one (by decide)) fun n => by rw [← opow_mul,one_mul]

theorem oadd_repr (e : ONote) (m : ℕ+) (r : ONote) : (ONote.oadd e m r).repr = ω^e.repr*((m:ℕ):O)+r.repr := rfl

theorem copies_blk (g : ONote) (h : g.NF) (m : ℕ) : Block (copies 4 (layer 1 atomRows (cutW g)) m) ((ω:O)^((ω:O)^g.repr*(m:O))) := copies_block (one_block g h) m

theorem cut_split (g : ONote) (m : ℕ) : copies 4 (layer 1 atomRows (cutW g)) (m+1) = product (copies 4 (layer 1 atomRows (cutW g)) m) (layer 1 atomRows (cutW g)) := Compose.Tm.copies_step ..
theorem copies_none (V : Pat) : copies 4 V 0 = [] := rfl
theorem copies_uno (g : ONote) : copies 4 (layer 1 atomRows (cutW g)) 1 = layer 1 atomRows (cutW g) := by rw [cut_split g 0,copies_none,product_nil]

/-- **The calls of the literal letters.** -/
theorem cutW_does : ∀ e : ONote, e.NF → CutDoes e
  | .zero, _ => rfl
  | .oadd g m r, h => by
    have dg := cutW_does g h.fst
    have dr := cutW_does r h.snd
    have bg := copies_blk g h.fst m
    have br := cutW_block r h.snd
    have b1 := one_block g h.fst
    have w := one_does g h.fst dg
    unfold CutDoes at dr ⊢
    rw [cutW]
    rcases q : r.fundamentalSequence with (_|c)|f
    · rw [q] at dr
      dsimp only at dr
      have r0 : r = 0 := by have := r.fundamentalSequence_has_prop; rwa [q] at this
      rw [dr,product_empty]
      rcases p : g.fundamentalSequence with (_|c)|f <;> rw [p] at w <;> dsimp only at w <;> rcases s : m.natPred with _|k
      all_goals simp only [ONote.fundamentalSequence,q,p,s]
      · have : (m:ℕ) = 1 := by have := PNat.natPred_add_one m; omega
        rw [this,copies_uno]; exact w
      · have e : (m:ℕ) = (k+1)+1 := by have := PNat.natPred_add_one m; omega
        have g0 : g = 0 := by have := g.fundamentalSequence_has_prop; rwa [p] at this
        rw [e,cut_split]
        have := w.product (copies_blk g h.fst (k+1)) b1
        rw [add_zero,g0] at this
        rw [oadd_repr,Nat.succPNat_coe,g0]
        simpa using this
      · have : (m:ℕ) = 1 := by have := PNat.natPred_add_one m; omega
        rw [this,copies_uno]
        exact w.congr fun n => by rw [oadd_repr,Nat.succPNat_coe,Nat.succ_eq_add_one,ix_succ]; simp
      · have e : (m:ℕ) = (k+1)+1 := by have := PNat.natPred_add_one m; omega
        rw [e,cut_split]
        exact (w.product (copies_blk g h.fst (k+1)) b1).congr fun n => by
          rw [oadd_repr,oadd_repr,Nat.succPNat_coe,Nat.succPNat_coe,Nat.succ_eq_add_one (ix n),ix_succ]; simp
      · have : (m:ℕ) = 1 := by have := PNat.natPred_add_one m; omega
        rw [this,copies_uno]
        exact w.congr fun n => by rw [oadd_repr]; simp
      · have e : (m:ℕ) = (k+1)+1 := by have := PNat.natPred_add_one m; omega
        rw [e,cut_split]
        exact (w.product (copies_blk g h.fst (k+1)) b1).congr fun n => by rw [oadd_repr,oadd_repr,Nat.succPNat_coe]; simp
    · rw [q] at dr
      simp only [ONote.fundamentalSequence,q]
      exact dr.product bg br
    · rw [q] at dr
      simp only [ONote.fundamentalSequence,q]
      exact dr.product bg br

theorem cutW_first {e c : ONote} (h : e.NF) (q : e.fundamentalSequence = .inl (some c)) : First (cutW e) ((ω:O)^c.repr) := by
  have := cutW_does e h; unfold CutDoes at this; rw [q] at this; exact this.first
theorem cutW_later {e : ONote} {f : ℕ → ONote} (h : e.NF) (q : e.fundamentalSequence = .inr f) : Later (cutW e) (fun n => (ω:O)^(f (ix n)).repr) := by
  have := cutW_does e h; unfold CutDoes at this; rw [q] at this; exact this.later

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cutW_does
