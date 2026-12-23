import LogicUnity.CrossRepo.RoadCrossRootDeepEx

/-!
# CROSS-ROOT: a tape for every description

`blkE w` is a tape body whose rank is the value of the expression `w`, and `tapeD D` one whose rank
is the rank of the description `D`. Both are computed by recursion, with no search.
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
variable {T : ℕ → Pat} {G : O → O} {U V X P : Pat} {a x y : O} {c : Cnf} {w : Expr} {D E : Desc} {n : ℕ}

mutual
/-- A body with the value of the expression as its rank. -/
def blkE : Expr → Pat
  | .seed => factorRows
  | .move i u v s => blkS (stp i (blkE u) (blkE v))
      (blkE u ++ stp i (blkE u) (blkE v) (slot (blkE u))) s
/-- Append one letter for each digit. -/
def blkS (T : ℕ → Pat) (U : Pat) : Cnf → Pat
  | [] => U
  | (none,e)::t => blkS T (U ++ Product.placed T (cutOf e.1) (slot U)) t
  | (some w,e)::t => blkS T (U ++ Product.placed T (product (blkE w) (cutOf e.1)) (slot U)) t
end

theorem next_offset (n : IsNormal G) (z : O) : nextOf G z = G (offset G z) := by
  have h := next_spec n z
  refine le_antisymm (h.2 ⟨(offset_spec n z).1,_,rfl⟩) ?_
  obtain ⟨b,e⟩ := h.1.2
  rw [← e]
  exact n.strictMono.monotone ((offset_spec n z).2 (show z < G b from e ▸ h.1.1))

mutual
theorem blkE_block : ∀ w : Expr, Block (blkE w) (w.val εF) ∧ 0 < (blkE w).length
  | .seed => by
    rw [blkE,Expr.val]
    exact ⟨factor_block,by simp [factorRows]⟩
  | .move i u v s => by
    obtain ⟨bu,lu⟩ := blkE_block u
    obtain ⟨bv,_⟩ := blkE_block v
    have j := linked_level bu bv (support epsilon_jump i)
    have b := j.step bu (u.val_eps epsilon_jump) lu
    rw [next_offset j.normal] at b
    rw [blkE,Expr.val]
    exact blkS_block s j b (by rw [List.length_append]; omega)
theorem blkS_block : ∀ (c : Cnf) {T : ℕ → Pat} {G : O → O} {U : Pat} {a : O}, Jumps T G →
    Block U (G a) → 0 < U.length →
    Block (blkS T U c) (G (a + cnfVal εF c)) ∧ 0 < (blkS T U c).length
  | [], T, G, U, a, j, h, l => by
    rw [blkS,cnfVal,add_zero]
    exact ⟨h,l⟩
  | (none,e)::t, T, G, U, a, j, h, l => by
    have b := j.advances.index (cutOf_spec e).1 h l
    rw [blkS,cnfVal,← add_assoc]
    exact blkS_block t j b (by rw [List.length_append]; omega)
  | (some w,e)::t, T, G, U, a, j, h, l => by
    have p := (blkE_block w).1.mul (cutOf_spec e).1
    have q : w.val εF*(ω:O)^e.repr = (ω:O)^(w.val εF+e.repr) := by
      rw [opow_add,w.val_eps epsilon_jump]
    rw [q] at p
    have b := j.advances.index p h l
    rw [blkS,cnfVal,← add_assoc]
    exact blkS_block t j b (by rw [List.length_append]; omega)
end

/-- Letters for the terms of a notation below `ε₀`. -/
def lowS : Pat → ONote → Pat
  | U, .zero => U
  | U, .oadd e n a =>
      lowS ((fun U => U ++ Product.placed epsStep (cutOf e) (slot U))^[(n:ℕ)] U) a

theorem lowS_block : ∀ (o : ONote) {U : Pat} {a : O}, o.NF → Block U (ε_ a) → 0 < U.length →
    Block (lowS U o) (ε_ (a + o.repr)) ∧ 0 < (lowS U o).length
  | .zero, U, a, _, h, l => by
    rw [lowS]
    change Block U (ε_ (a+0)) ∧ _
    rw [add_zero]
    exact ⟨h,l⟩
  | .oadd e n t, U, a, nf, h, l => by
    haveI := nf.fst
    have k : ∀ m : ℕ, Block ((fun U => U ++ Product.placed epsStep (cutOf e) (slot U))^[m] U)
        (ε_ (a + (ω:O)^e.repr*(m:O))) ∧
        0 < ((fun U => U ++ Product.placed epsStep (cutOf e) (slot U))^[m] U).length := by
      intro m
      induction m with
      | zero => exact ⟨by simpa using h,l⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,← add_assoc]
        exact ⟨epsilon_jump.advances.index (cutOf_spec ⟨e,nf.fst⟩).1 ih.1 ih.2,by
          rw [List.length_append]; exact Nat.add_pos_left ih.2 _⟩
    rw [lowS,ONote.repr,← add_assoc]
    exact lowS_block t nf.snd (k n).1 (k n).2

/-- A body with the rank of the description. -/
def tapeD : Desc → Pat
  | .low f => lowS (Product.advance atomRows) f.1
  | .idx c => blkS epsStep (Product.advance atomRows) c

/-- **Every description is the rank of an explicit tape.** -/
theorem tapeD_reads (ok : D.Ok) : Reads (tapeD D) D := by
  have b0 : Block (Product.advance atomRows) (ε_ (0:O)) := firstEpsilon_block
  have l0 : 0 < (Product.advance atomRows).length := by decide
  cases D with
  | low f =>
    obtain ⟨b,l⟩ := lowS_block f.1 f.2 b0 l0
    rw [zero_add] at b
    exact ⟨b,ok,l⟩
  | idx c =>
    obtain ⟨b,l⟩ := blkS_block c epsilon_jump b0 l0
    rw [zero_add] at b
    exact ⟨b,ok,l⟩

/-! ## Canonical tapes -/

/-- **Equal ranks, equal canonical tapes.** -/
theorem tapeD_inj (a : D.Ok) (b : E.Ok) : tapeD D = tapeD E ↔ D.rank = E.rank := by
  constructor
  · intro h
    exact hasRankRaw_unique (tapeD_reads a).block.rank (h ▸ (tapeD_reads b).block.rank)
  · intro h
    rw [Desc.unique a b h]

/-- The canonical tape of a tape in the class. -/
def canonG (n : ℕ) (P : Pat) : Option Pat :=
  if P = stem ++ P.drop 3 then (treeG n (P.drop 3)).map fun D => stem ++ tapeD D else none

theorem canonG_sound {Q : Pat} (h : canonG n P = some Q) :
    ∃ x, HasRankRaw P x ∧ HasRankRaw Q x ∧ Valid Q := by
  unfold canonG at h
  split at h
  next c =>
    obtain ⟨D,hD,rfl⟩ := Option.map_eq_some_iff.mp h
    have r := treeG_sound hD
    have t := tapeD_reads r.ok
    exact ⟨D.rank,by rw [c]; exact r.block.rank,t.block.rank,t.block.root.valid⟩
  next => cases h

theorem canonG_settles (h : TreeIn P) : ∃ Q N, ∀ n, N ≤ n → canonG n P = some Q := by
  obtain ⟨U,rfl,h⟩ := h
  obtain ⟨D,_,N,f⟩ := h.found
  refine ⟨stem ++ tapeD D,N,fun n hn => ?_⟩
  have d : (stem ++ U).drop 3 = U := rfl
  rw [canonG,d,if_pos rfl,f n hn]
  rfl

/-- **Two tapes of the class have the same rank exactly when their canonical tapes agree.** -/
theorem canonG_iff {Q P' Q' : Pat} {m : ℕ} (h : canonG n P = some Q) (h' : canonG m P' = some Q')
    (hx : HasRankRaw P x) (hy : HasRankRaw P' y) : x = y ↔ Q = Q' := by
  unfold canonG at h h'
  split at h
  swap
  · cases h
  next c =>
  split at h'
  swap
  · cases h'
  next c' =>
  obtain ⟨D,hD,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp h'
  have r := treeG_sound hD
  have r' := treeG_sound hE
  rw [c] at hx
  rw [c'] at hy
  rw [hasRankRaw_unique hx r.block.rank,hasRankRaw_unique hy r'.block.rank,← tapeD_inj r.ok r'.ok]
  exact (List.append_right_inj _).symm

/-- **The ranks of descriptions are exactly the ranks of canonical tapes.** -/
theorem described_iff : (∃ D : Desc, D.Ok ∧ D.rank = x) ↔
    ∃ D : Desc, D.Ok ∧ HasRankRaw (stem ++ tapeD D) x :=
  ⟨fun ⟨D,ok,e⟩ => ⟨D,ok,e ▸ (tapeD_reads ok).block.rank⟩,fun ⟨D,ok,h⟩ =>
    ⟨D,ok,hasRankRaw_unique (tapeD_reads ok).block.rank h⟩⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
