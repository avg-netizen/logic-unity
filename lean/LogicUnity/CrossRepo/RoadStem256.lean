import LogicUnity.CrossRepo.RoadStem256Levels
import LogicUnity.CrossRepo.RoadMixedMinimaLeftover

/-!
# The triple 2 ↦ 4 ↦ 256

At height 257 the fourteenth left power 14 sends 16 to 256. Hence
the twelfth left power has critical index 2 and sends 2 to 4 and 4
to 256, and the stem has the least chart [0,1,2,4,256] with no
hypothesis.

The proof starts from the jump 1 ↦ 16 ↦ 256 of the numeral 2^16 − 2
(`Width.pair_square`) and goes down through thirteen rows. Write
h(r) for the numeral whose hexadecimal digits are the binary digits
of r times 15. Each stage takes the critical orbit of h(r+1) and
returns h(r) ⋆ 15 = h(r+1) with the orbit of h(r). Going back up,
14 ⋆ c = h(c) for c ≤ 14. So 14 ⋆ 14 = 2^16 − 16, and this numeral
sends 16 to 256.

Source of the route: Dougherty, *Critical points in an algebra of
elementary embeddings, II*, Section 8,
https://arxiv.org/pdf/math/9503204#page=22, where the value is
obtained with ordinary restrictions of embeddings. Here every step
is a statement about one table.
-/

namespace LogicUnity.CrossRepo.RoadStem256

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppFiniteSourceSupply RealizeTapePointwise RealizeTapePointwise.Width
open Proofs.III25 (value value_source)

private theorem l17 : 17 ≤ 257 := by decide

set_option exponentiation.threshold 300 in
private theorem big {n : ℕ} (h : n < 2^17) : n < 2^257 :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (n:=2) Nat.one_lt_two.le (show 17 ≤ 257 by decide))

private theorem top_of {n x : ℕ} (h : actN 257 (W n) x = 256) (l : x < 256) :
    actN 257 (W n) 256 = 257 := by
  have s := actN_strict_active (a:=W n) (N:=257) l (by rw [h]; decide)
  rw [h] at s
  exact le_antisymm (sigN_le _ _) s

/-- The row of 2^16 − 16 runs to 2^16 − 2, and 2^16 − 16 sends 4, 16, 256 to 16, 256
and the cap. -/
theorem top_row : Width.cell 257 65520 14 = 65534 ∧ actN 257 (W 65520) 4 = 16 ∧
    actN 257 (W 65520) 16 = 256 ∧ actN 257 (W 65520) 256 = 257 := by
  obtain ⟨_,a₁,a₁₆⟩ : sigN 257 (W 65534) = 1 ∧ actN 257 (W 65534) 1 = 16 ∧
      actN 257 (W 65534) 16 = 256 :=
    Width.pair_square (q:=16) ⟨4,rfl⟩ (returns_sixteen Four.jump)
  have hk : 2^(0+4) ∣ 65520 := by norm_num
  have R := chase (N:=257) (b:=0) (k:=65520) (ctx0 l17) hk (big (by norm_num))
    (O1:=16) (O2:=256) a₁ (by decide) a₁₆ (top_of a₁₆ (by decide))
  have run : Width.cell 257 65520 14 = 65534 :=
    row (N:=257) (b:=0) (k:=65520) (ctx0 l17) hk (by norm_num) (m:=13) (big (by norm_num)) R 14
      (by decide) (by decide)
  obtain ⟨_,f⟩ := prod_act (N:=257) (a:=65520) (g:=14) (c:=65534)
    ⟨by decide,(big (by norm_num)).le⟩ ⟨by decide,(big (by norm_num)).le⟩
    ⟨by decide,(big (by norm_num)).le⟩ run
  have c₄ : actN 257 (W 65520) 4 = 16 :=
    (pair_actions (N:=257) (show 4 < 16 by decide) (by decide)).2
  have f₄ := f 4
  rw [c₄,(w14 l17).2.2.2,a₁₆] at f₄
  exact ⟨run,c₄,f₄.symm,top_of f₄.symm (by decide)⟩

private theorem cap257 (n : ℕ) : actN 257 (W n) 257 = 257 := actN_cap _ _

set_option maxHeartbeats 1600000 in
/-- The thirteen rows h(r) ⋆ 15 = h(r+1). -/
theorem rows :
    Width.cell 257 15 15 = 240 ∧ Width.cell 257 240 15 = 255 ∧
    Width.cell 257 255 15 = 3840 ∧ Width.cell 257 3840 15 = 3855 ∧
    Width.cell 257 3855 15 = 4080 ∧ Width.cell 257 4080 15 = 4095 ∧
    Width.cell 257 4095 15 = 61440 ∧ Width.cell 257 61440 15 = 61455 ∧
    Width.cell 257 61455 15 = 61680 ∧ Width.cell 257 61680 15 = 61695 ∧
    Width.cell 257 61695 15 = 65280 ∧ Width.cell 257 65280 15 = 65295 ∧
    Width.cell 257 65295 15 = 65520 := by
  have C0 := ctx0 l17
  have C4 := ctx4 l17
  have C8 := ctx8 l17
  have C12 := ctx12 l17
  have S := sig15 l17
  obtain ⟨_,t₄,t₁₆,t₂₅₆⟩ := top_row
  -- h(13) ⋆ 15 = h(14)
  obtain ⟨r13,a13₀,a13₄,_,a13₁₆⟩ : Width.cell 257 65295 15 = 65520 ∧
      actN 257 (W 65295) 0 = 4 ∧ actN 257 (W 65295) 4 = 16 ∧ actN 257 (W 65295) 8 = 256 ∧
      actN 257 (W 65295) 16 = 257 :=
    stage (N:=257) (b:=4) (k:=65280) C4 S (by norm_num) (big (by norm_num)) (by norm_num)
      t₄ (by decide) t₁₆ t₂₅₆
  -- h(12) ⋆ 15 = h(13)
  obtain ⟨r12,_,_,a12₈,a12₁₆⟩ : Width.cell 257 65280 15 = 65295 ∧
      actN 257 (W 65280) 0 = 0 ∧ actN 257 (W 65280) 4 = 4 ∧ actN 257 (W 65280) 8 = 16 ∧
      actN 257 (W 65280) 16 = 257 :=
    stage (N:=257) (b:=0) (k:=65280) C0 S (by norm_num) (big (by norm_num)) (by norm_num)
      a13₀ (by decide) a13₄ a13₁₆
  -- h(11) ⋆ 15 = h(12)
  obtain ⟨r11,a11₀,_,a11₈,_⟩ : Width.cell 257 61695 15 = 65280 ∧
      actN 257 (W 61695) 0 = 8 ∧ actN 257 (W 61695) 4 = 16 ∧ actN 257 (W 61695) 8 = 257 ∧
      actN 257 (W 61695) 16 = 257 :=
    stage (N:=257) (b:=8) (k:=61440) C8 S (by norm_num) (big (by norm_num)) (by norm_num)
      a12₈ (by decide) a12₁₆ (cap257 _)
  -- h(10) ⋆ 15 = h(11)
  obtain ⟨r10,_,a10₄,a10₈,_⟩ : Width.cell 257 61680 15 = 61695 ∧
      actN 257 (W 61680) 0 = 0 ∧ actN 257 (W 61680) 4 = 8 ∧ actN 257 (W 61680) 8 = 257 ∧
      actN 257 (W 61680) 16 = 257 :=
    stage (N:=257) (b:=0) (k:=61680) C0 S (by norm_num) (big (by norm_num)) (by norm_num)
      a11₀ (by decide) a11₈ (cap257 _)
  -- h(9) ⋆ 15 = h(10)
  obtain ⟨r9,a9₀,a9₄,a9₈,_⟩ : Width.cell 257 61455 15 = 61680 ∧
      actN 257 (W 61455) 0 = 4 ∧ actN 257 (W 61455) 4 = 8 ∧ actN 257 (W 61455) 8 = 257 ∧
      actN 257 (W 61455) 16 = 257 :=
    stage (N:=257) (b:=4) (k:=61440) C4 S (by norm_num) (big (by norm_num)) (by norm_num)
      a10₄ (by decide) a10₈ (cap257 _)
  -- h(8) ⋆ 15 = h(9)
  obtain ⟨r8,_,_,_,a8₁₆⟩ : Width.cell 257 61440 15 = 61455 ∧
      actN 257 (W 61440) 0 = 0 ∧ actN 257 (W 61440) 4 = 4 ∧ actN 257 (W 61440) 8 = 8 ∧
      actN 257 (W 61440) 16 = 257 :=
    stage (N:=257) (b:=0) (k:=61440) C0 S (by norm_num) (big (by norm_num)) (by norm_num)
      a9₀ (by decide) a9₄ a9₈
  -- h(7) ⋆ 15 = h(8)
  have p8 : actN 257 (W 61440) 12 = 16 :=
    (pair_actions (N:=257) (show 12 < 16 by decide) (by decide)).2
  obtain ⟨r7,a7₀,_,a7₈,_⟩ : Width.cell 257 4095 15 = 61440 ∧
      actN 257 (W 4095) 0 = 12 ∧ actN 257 (W 4095) 4 = 16 ∧ actN 257 (W 4095) 8 = 257 ∧
      actN 257 (W 4095) 16 = 257 :=
    stage (N:=257) (b:=12) (k:=0) C12 S (by norm_num) (big (by norm_num)) (by norm_num)
      p8 (by decide) a8₁₆ (cap257 _)
  -- h(6) ⋆ 15 = h(7)
  obtain ⟨r6,_,a6₄,a6₈,_⟩ : Width.cell 257 4080 15 = 4095 ∧
      actN 257 (W 4080) 0 = 0 ∧ actN 257 (W 4080) 4 = 12 ∧ actN 257 (W 4080) 8 = 257 ∧
      actN 257 (W 4080) 16 = 257 :=
    stage (N:=257) (b:=0) (k:=4080) C0 S (by norm_num) (big (by norm_num)) (by norm_num)
      a7₀ (by decide) (sat a7₈ (by decide)) (cap257 _)
  -- h(5) ⋆ 15 = h(6)
  obtain ⟨r5,a5₀,a5₄,a5₈,_⟩ : Width.cell 257 3855 15 = 4080 ∧
      actN 257 (W 3855) 0 = 4 ∧ actN 257 (W 3855) 4 = 12 ∧ actN 257 (W 3855) 8 = 257 ∧
      actN 257 (W 3855) 16 = 257 :=
    stage (N:=257) (b:=4) (k:=3840) C4 S (by norm_num) (big (by norm_num)) (by norm_num)
      a6₄ (by decide) (sat a6₈ (by decide)) (cap257 _)
  -- h(4) ⋆ 15 = h(5)
  obtain ⟨r4,_,_,a4₈,a4₁₆⟩ : Width.cell 257 3840 15 = 3855 ∧
      actN 257 (W 3840) 0 = 0 ∧ actN 257 (W 3840) 4 = 4 ∧ actN 257 (W 3840) 8 = 12 ∧
      actN 257 (W 3840) 16 = 257 :=
    stage (N:=257) (b:=0) (k:=3840) C0 S (by norm_num) (big (by norm_num)) (by norm_num)
      a5₀ (by decide) a5₄ (sat a5₈ (by decide))
  -- h(3) ⋆ 15 = h(4)
  obtain ⟨r3,a3₀,_,a3₈,a3₁₆⟩ : Width.cell 257 255 15 = 3840 ∧
      actN 257 (W 255) 0 = 8 ∧ actN 257 (W 255) 4 = 12 ∧ actN 257 (W 255) 8 = 16 ∧
      actN 257 (W 255) 16 = 257 :=
    stage (N:=257) (b:=8) (k:=0) C8 S (by norm_num) (big (by norm_num)) (by norm_num)
      a4₈ (by decide) (w3840 l17) a4₁₆
  -- h(2) ⋆ 15 = h(3)
  obtain ⟨r2,_,a2₄,a2₈,a2₁₆⟩ : Width.cell 257 240 15 = 255 ∧
      actN 257 (W 240) 0 = 0 ∧ actN 257 (W 240) 4 = 8 ∧ actN 257 (W 240) 8 = 16 ∧
      actN 257 (W 240) 16 = 257 :=
    stage (N:=257) (b:=0) (k:=240) C0 S (by norm_num) (big (by norm_num)) (by norm_num)
      a3₀ (by decide) a3₈ a3₁₆
  -- h(1) ⋆ 15 = h(2)
  obtain ⟨r1,_⟩ : Width.cell 257 15 15 = 240 ∧
      actN 257 (W 15) 0 = 4 ∧ actN 257 (W 15) 4 = 8 ∧ actN 257 (W 15) 8 = 16 ∧
      actN 257 (W 15) 16 = 257 :=
    stage (N:=257) (b:=4) (k:=0) C4 S (by norm_num) (big (by norm_num)) (by norm_num)
      a2₄ (by decide) a2₈ a2₁₆
  exact ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13⟩

private theorem step14 {i v v' : ℕ} (hi : 0 < i) (li : i < 2^257)
    (hv : Width.cell 257 14 i = v) (hs : Width.cell 257 v 15 = v') :
    Width.cell 257 14 (i+1) = v' := by
  change value (2^257) 14 (i+1) = v'
  rw [(value_source (2^257)).next (by decide) (big (by norm_num)) hi li]
  change Width.cell 257 (Width.cell 257 14 i) 15 = v'
  rw [hv,hs]

/-- The fourteenth entry of the row of 14 at height 257. -/
theorem fourteen : Width.cell 257 14 14 = 65520 := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13⟩ := rows
  have d1 : Width.cell 257 14 1 = 15 := (value_source (2^257)).first (by decide) (big (by norm_num))
  have d2 := step14 (by decide) (big (by norm_num)) d1 r1
  have d3 := step14 (by decide) (big (by norm_num)) d2 r2
  have d4 := step14 (by decide) (big (by norm_num)) d3 r3
  have d5 := step14 (by decide) (big (by norm_num)) d4 r4
  have d6 := step14 (by decide) (big (by norm_num)) d5 r5
  have d7 := step14 (by decide) (big (by norm_num)) d6 r6
  have d8 := step14 (by decide) (big (by norm_num)) d7 r7
  have d9 := step14 (by decide) (big (by norm_num)) d8 r8
  have d10 := step14 (by decide) (big (by norm_num)) d9 r9
  have d11 := step14 (by decide) (big (by norm_num)) d10 r10
  have d12 := step14 (by decide) (big (by norm_num)) d11 r11
  have d13 := step14 (by decide) (big (by norm_num)) d12 r12
  exact step14 (by decide) (big (by norm_num)) d13 r13

/-- The fourteenth left power has critical orbit 1 ↦ 4 ↦ 16 ↦ 256 at height 257. -/
theorem orbit14 : sigN 257 (W 14) = 1 ∧ actN 257 (W 14) 1 = 4 ∧ actN 257 (W 14) 4 = 16 ∧
    actN 257 (W 14) 16 = 256 := by
  obtain ⟨s,b₁,_,b₄⟩ := w14 l17
  obtain ⟨_,f⟩ := prod_act (N:=257) (a:=14) (g:=14) (c:=65520)
    ⟨by decide,(big (by norm_num)).le⟩ ⟨by decide,(big (by norm_num)).le⟩
    ⟨by decide,(big (by norm_num)).le⟩ fourteen
  have f₄ := f 4
  rw [b₄,top_row.2.2.1] at f₄
  exact ⟨s,b₁,b₄,f₄.symm⟩

/-- Dougherty's identity j(13)(j(3)) = j(2^16 − 2) at height 257, as (14 ⋆ 14) ⋆ 14. -/
theorem identity : evalL 257 (.dot (.dot (W 14) (W 14)) (W 14)) = 2^16 - 2 := by
  change value (2^257) (value (2^257) (evalL 257 (W 14)) (evalL 257 (W 14))) (evalL 257 (W 14)) = _
  rw [numeral_at (x:=14) (by decide) (big (by norm_num)).le]
  exact (congrArg (fun t => value (2^257) t 14) fourteen).trans top_row.1

/-- The twelfth left power at height 257. -/
theorem orbit12 : sigN 257 (W 12) = 2 ∧ actN 257 (W 12) 2 = 4 ∧ actN 257 (W 12) 4 = 256 := by
  obtain ⟨_,g₀,g₁,g₂,_⟩ := generator_small (N:=257) (by decide)
  obtain ⟨_,b₁,b₄,b₁₆⟩ := orbit14
  have s : sigN 257 (W 12) = 2 :=
    (pair_actions (N:=257) (show 2 < 4 by decide) (by decide)).1
  have p : actN 257 (W 12) 2 = 4 :=
    (pair_actions (N:=257) (show 2 < 4 by decide) (by decide)).2
  have x₀ : actN 257 (W 12) 0 = 0 := actN_fix (by rw [s]; decide)
  have x₁ : actN 257 (W 12) 1 = 1 := actN_fix (by rw [s]; decide)
  have y₀ := succ_act (N:=257) (n:=12) (by decide) 0
  rw [x₀,g₀,x₁] at y₀
  have y₁ := succ_act (N:=257) (n:=13) (by decide) 0
  rw [y₀,g₀,b₁] at y₁
  have y₂ := succ_act (N:=257) (n:=13) (by decide) 1
  rw [← y₁,g₁,b₄] at y₂
  have y₄ := succ_act (N:=257) (n:=13) (by decide) 2
  rw [← y₂,g₂,b₁₆] at y₄
  have z := succ_act (N:=257) (n:=12) (by decide) 2
  rw [p,g₂,← y₄] at z
  exact ⟨s,p,z.symm⟩

/-- The three values of Dougherty's Section 8 at height 257: the seventh left power sends 2
to 256, the twelfth and the thirteenth send 4 to 256. -/
theorem left_powers : actN 257 (shiftWord 6) 2 = 256 ∧ actN 257 (shiftWord 11) 4 = 256 ∧
    actN 257 (shiftWord 12) 4 = 256 := by
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small (N:=257) (by decide)
  obtain ⟨_,o₂,o₄⟩ := orbit12
  have s8 : sigN 257 (W 8) = 3 := (pair_actions (N:=257) (show 3 < 4 by decide) (by decide)).1
  have p8 : actN 257 (W 8) 3 = 4 := (pair_actions (N:=257) (show 3 < 4 by decide) (by decide)).2
  have p7 : actN 257 (W 7) 0 = 3 := (pair_actions (N:=257) (show 0 < 3 by decide) (by decide)).2
  have x₀ : actN 257 (W 8) 0 = 0 := actN_fix (by rw [s8]; decide)
  have x₁ : actN 257 (W 8) 1 = 1 := actN_fix (by rw [s8]; decide)
  have x₂ : actN 257 (W 8) 2 = 2 := actN_fix (by rw [s8]; decide)
  have a₁ := succ_act (N:=257) (n:=7) (by decide) 0
  rw [p7,p8,g₀] at a₁
  have a₂ := succ_act (N:=257) (n:=7) (by decide) 1
  rw [← a₁,g₁] at a₂
  have b₀ := succ_act (N:=257) (n:=8) (by decide) 0
  rw [x₀,g₀,x₁] at b₀
  have b₁ := succ_act (N:=257) (n:=8) (by decide) 1
  rw [x₁,g₁,x₂] at b₁
  have b₂ := succ_act (N:=257) (n:=8) (by decide) 2
  rw [x₂,g₂] at b₂
  have s10 := succ_sig (N:=257) (n:=9) (by decide)
  rw [c,b₀] at s10
  have d₀ : actN 257 (W 10) 0 = 0 := actN_fix (by rw [s10]; decide)
  have d₁ := succ_act (N:=257) (n:=9) (by decide) 0
  rw [b₀,g₀,b₁] at d₁
  have d₂ := succ_act (N:=257) (n:=9) (by decide) 1
  rw [b₁,g₁] at d₂
  have e₀ := succ_act (N:=257) (n:=10) (by decide) 0
  rw [d₀,g₀,d₁] at e₀
  have e₂ := succ_act (N:=257) (n:=10) (by decide) 1
  rw [d₁,g₁] at e₂
  have f₁ := succ_act (N:=257) (n:=11) (by decide) 0
  rw [e₀,o₂,g₀] at f₁
  have f₂ := succ_act (N:=257) (n:=11) (by decide) 1
  rw [← f₁,o₄,g₁] at f₂
  have h := succ_act (N:=257) (n:=12) (by decide) 2
  rw [o₂,g₂,o₄] at h
  refine ⟨?_,o₄,h⟩
  change actN 257 (W 7) 2 = 256
  rw [← a₂,← b₂,← d₂,← e₂,← f₂]

/-- The value. -/
theorem triple_two_four : Triple 2 4 256 :=
  (triple_iff (N:=257) (by decide) (by decide) (by decide)).mpr ⟨W 12,orbit12⟩

/-- 256 is the least end of a triple from 2 through 4. -/
theorem tau : Triple 2 4 256 ∧ ∀ t, Triple 2 4 t → 256 ≤ t :=
  ⟨triple_two_four,fun _ h => RoadMixedMinima.triple_256 h⟩

/-- The least chart of the stem, with no hypothesis. -/
theorem stem_least : RealizeTapePointwise.Least BOPath.Above.Product.stem [0,1,2,4,256] :=
  RoadMixedMinima.stem_least triple_two_four

section Mixed

open BOPath.Above.Product PointerCover.Stack
open AppDyadicCritical (Leveled)

variable {T : ℕ → TrackA.Raw.Pat} {F : K → K} {p : Mixed} {ys : List ℕ}

/-- A least chart of a legal Mixed tape begins [0,1,2,4,256]. -/
theorem mixed_fifth (H : Leveled) (g : Jumps T F) (v : p.legal)
    (l : RealizeTapePointwise.Least (p.tape T) ys) : ys.take 5 = [0,1,2,4,256] := by
  obtain ⟨t,e,_,lo,_,_,m⟩ := RoadMixedMinima.mixed_least H g v l
  have := m 4 256 le_rfl triple_two_four
  rw [e,show t = 256 by omega]

/-- The same for the eight-row gain limit. -/
theorem gain_limit_fifth (H : Leveled)
    (l : RealizeTapePointwise.Least BOGainLimit.gainLimit ys) :
    ys.take 5 = [0,1,2,4,256] := by
  obtain ⟨t,e,_,lo,_,_,m⟩ := RoadMixedMinima.gain_limit_least H l
  have := m 4 256 le_rfl triple_two_four
  rw [e,show t = 256 by omega]

end Mixed

end LogicUnity.CrossRepo.RoadStem256

#print axioms LogicUnity.CrossRepo.RoadStem256.mixed_fifth
#print axioms LogicUnity.CrossRepo.RoadStem256.gain_limit_fifth
#print axioms LogicUnity.CrossRepo.RoadStem256.top_row
#print axioms LogicUnity.CrossRepo.RoadStem256.rows
#print axioms LogicUnity.CrossRepo.RoadStem256.fourteen
#print axioms LogicUnity.CrossRepo.RoadStem256.orbit14
#print axioms LogicUnity.CrossRepo.RoadStem256.identity
#print axioms LogicUnity.CrossRepo.RoadStem256.orbit12
#print axioms LogicUnity.CrossRepo.RoadStem256.left_powers
#print axioms LogicUnity.CrossRepo.RoadStem256.triple_two_four
#print axioms LogicUnity.CrossRepo.RoadStem256.tau
#print axioms LogicUnity.CrossRepo.RoadStem256.stem_least
