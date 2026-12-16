import LogicUnity.CrossRepo.RnNodeFaithfulFragment
import LogicUnity.CrossRepo.RnFirstPairMinima
import LogicUnity.CrossRepo.RnFirstPairWitness

/-!
# Rank order = normalized-node-value order on serial ∪ A_n ∪ shared

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-NODE-FAITHFUL-draft.md`.

The fragment `Frag`: serial sources `source ms n` (`ms ≠ []`, rank `ε₀·k+n`), the `A_n`
sources `aSource n` (`n ≥ 1`, rank `ε₀·ωⁿ`) and shared-root sources `rootedSource ms n`
(`|ms| ≥ 2`, rank `ε₀^k+n`). **`faithful`**: for `x y ∈ Frag`,
`U.t x < U.t y ↔ value (E x) < value (E y)`; also `faithful_le`, `faithful_eq`.

So on this fragment the normalized node encoder is a covering-functorial (`E_wqo`)
and order-faithful encoder; A-R1061's `nodeCode` is neither rank-faithful nor
rank-monotone there (A-R1084: `pEp ↦ B(1)`).
-/

namespace LogicUnity.CrossRepo.RnNodeFaithfulOrder

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnNodeEncoder
open LogicUnity.CrossRepo.RnNodeFaithful
open LogicUnity.CrossRepo.RnNodeFaithfulFragment
open LogicUnity.CrossRepo.RnCompositionalSource (source source_value keyValue keyValue_lt_iff)
open LogicUnity.CrossRepo.RnCrossBlockSource (rootedSource rootedSource_value rootedKeyValue
  rootedKeyValue_lt_iff rootedKeyValue_power)

/-! ### Keys -/

/-- The three source families, by their finite keys. -/
inductive Key
  | ser (k n : ℕ)
  | an (n : ℕ)
  | sh (k n : ℕ)

def Key.ok : Key → Prop
  | .ser k _ => 1 ≤ k
  | .an n => 1 ≤ n
  | .sh k _ => 2 ≤ k

def Key.lvl : Key → ℕ
  | .ser _ _ => 0
  | .an _ => 1
  | .sh _ _ => 2

noncomputable def Key.rank : Key → Ordinal.{0}
  | .ser k n => keyValue k n
  | .an n => ε₀ * ω ^ (n : Ordinal)
  | .sh k n => rootedKeyValue k n

noncomputable def Key.val : Key → Ordinal.{0}
  | .ser k n => RnCompositionalCode.value k n
  | .an n => RnAnFamily.val n
  | .sh k n => RnSharedRootCode.value k n

theorem eps_mul_omega_pow_strictMono :
    StrictMono (fun n : ℕ => (ε₀ : Ordinal.{0}) * ω ^ (n : Ordinal)) := by
  intro a b h
  exact mul_lt_mul_of_pos_left ((opow_lt_opow_iff_right one_lt_omega0).2 (by exact_mod_cast h))
    (epsilon_pos 0)

theorem ser_rank_lt_an {k n m : ℕ} (hm : 1 ≤ m) :
    keyValue k n < ε₀ * ω ^ (m : Ordinal) := by
  have h1 : keyValue k n < ε₀ * ((k + 1 : ℕ) : Ordinal) := by
    rw [keyValue, Nat.cast_succ, mul_add_one]
    exact (add_lt_add_iff_left _).2 (natCast_lt_epsilon n 0)
  refine h1.trans_le (mul_le_mul_right ?_ _)
  calc ((k + 1 : ℕ) : Ordinal) ≤ ω := (natCast_lt_omega0 _).le
    _ = ω ^ (1 : Ordinal) := (opow_one ω).symm
    _ ≤ ω ^ (m : Ordinal) := opow_le_opow_right omega0_pos (by exact_mod_cast hm)

theorem an_rank_lt_sh {m k n : ℕ} (hk : 2 ≤ k) :
    ε₀ * ω ^ (m : Ordinal) < rootedKeyValue k n := by
  rw [rootedKeyValue_power]
  have h1 : (ε₀ : Ordinal.{0}) * ω ^ (m : Ordinal) < ε₀ * ε₀ := by
    have := (opow_lt_opow_iff_right one_lt_omega0).2 (natCast_lt_epsilon m 0)
    rw [omega0_opow_epsilon] at this
    exact mul_lt_mul_of_pos_left this (epsilon_pos 0)
  refine h1.trans_le (le_trans ?_ le_self_add)
  calc (ε₀ : Ordinal.{0}) * ε₀ = ε₀ ^ ((2 : ℕ) : Ordinal) := by
        rw [opow_natCast, pow_two]
    _ ≤ ε₀ ^ (k : Ordinal) :=
        opow_le_opow_right (epsilon_pos 0) (by exact_mod_cast hk)

/-- Across families both orders go up with the family level. -/
theorem cross {a b : Key} (ha : a.ok) (hb : b.ok) (h : a.lvl < b.lvl) :
    a.rank < b.rank ∧ a.val < b.val := by
  have hR := RnWilken313.presents_rows
  have val1 : ∀ m, 1 ≤ m → RnAnFamily.val 1 ≤ RnAnFamily.val m := fun m hm =>
    RnAnFamily.val_strictMono.monotone hm
  have anSh : ∀ m k n, 2 ≤ k → RnAnFamily.val m < RnSharedRootCode.value k n :=
    fun m k n hk => (RnAnFamily.val_lt_sup m).trans (RnAnFamily.sup_lt_shared hR hk n)
  cases a <;> cases b <;> simp only [Key.lvl] at h <;> (try omega) <;>
    simp only [Key.ok] at ha hb <;> simp only [Key.rank, Key.val]
  · exact ⟨ser_rank_lt_an hb, (RnAnFamily.serial_lt_val_one hR (by omega) _).trans_le (val1 _ hb)⟩
  · exact ⟨(ser_rank_lt_an le_rfl).trans (an_rank_lt_sh hb),
      (RnAnFamily.serial_lt_val_one hR (by omega) _).trans (anSh 1 _ _ hb)⟩
  · exact ⟨an_rank_lt_sh hb, anSh _ _ _ hb⟩

/-- Within a family both orders are the same lexicographic order. -/
theorem same {a b : Key} (ha : a.ok) (hb : b.ok) (h : a.lvl = b.lvl) :
    a.rank < b.rank ↔ a.val < b.val := by
  have hR := RnWilken313.presents_rows
  cases a <;> cases b <;> simp only [Key.lvl] at h <;> (try omega) <;>
    simp only [Key.ok] at ha hb <;> simp only [Key.rank, Key.val]
  · rw [keyValue_lt_iff, RnCompositionalComparison.value_lt_iff hR (by omega) (by omega)]
  · rw [eps_mul_omega_pow_strictMono.lt_iff_lt, RnAnFamily.val_strictMono.lt_iff_lt]
  · rw [rootedKeyValue_lt_iff, RnSharedRootComparison.value_lt_iff hR (by omega) (by omega)]

/-- **Rank order and value order agree on the keys.** -/
theorem key_faithful {a b : Key} (ha : a.ok) (hb : b.ok) :
    a.rank < b.rank ↔ a.val < b.val := by
  rcases lt_trichotomy a.lvl b.lvl with h | h | h
  · exact iff_of_true (cross ha hb h).1 (cross ha hb h).2
  · exact same ha hb h
  · exact iff_of_false (not_lt_of_gt (cross hb ha h).1) (not_lt_of_gt (cross hb ha h).2)

/-! ### Back on unit forests -/

theorem t_aSource (n : ℕ) : U.t (aSource n) = ε₀ * ω ^ (n : Ordinal) := by
  simp only [aSource, U.t, U.t_rep, zero_add, opow_zero, one_mul, J_one_zero]
  rw [opow_add, omega0_opow_epsilon]

/-- The fragment: serial, `A_n` (`n ≥ 1`) and shared-root (`k ≥ 2`) sources. -/
def Frag (x : U) : Prop :=
  (∃ ms n, ms ≠ [] ∧ x = source ms n) ∨ (∃ n, 1 ≤ n ∧ x = aSource n) ∨
    (∃ ms n, 2 ≤ ms.length ∧ x = rootedSource ms n)

theorem frag_key {x : U} (hx : Frag x) :
    ∃ a : Key, a.ok ∧ U.t x = a.rank ∧ Proofs.N61.canonicalValue 2 (E x) = a.val := by
  rcases hx with ⟨ms, n, hms, rfl⟩ | ⟨n, hn, rfl⟩ | ⟨ms, n, hms, rfl⟩
  · exact ⟨.ser ms.length n, List.length_pos_iff.mpr hms, source_value ms n,
      E_source_value hms n⟩
  · exact ⟨.an n, hn, t_aSource n, E_aSource_value n⟩
  · exact ⟨.sh ms.length n, hms, rootedSource_value ms n, E_rooted_value hms n⟩

/-- **Faithfulness on the fragment.** On serial ∪ A_n ∪ shared sources, rank order and
the order of normalized node values agree. -/
theorem faithful {x y : U} (hx : Frag x) (hy : Frag y) :
    U.t x < U.t y ↔
      Proofs.N61.canonicalValue 2 (E x) < Proofs.N61.canonicalValue 2 (E y) := by
  obtain ⟨a, ha, hta, hva⟩ := frag_key hx
  obtain ⟨b, hb, htb, hvb⟩ := frag_key hy
  rw [hta, htb, hva, hvb]
  exact key_faithful ha hb

theorem faithful_le {x y : U} (hx : Frag x) (hy : Frag y) :
    U.t x ≤ U.t y ↔
      Proofs.N61.canonicalValue 2 (E x) ≤ Proofs.N61.canonicalValue 2 (E y) := by
  rw [← not_lt, ← not_lt, faithful hy hx]

theorem faithful_eq {x y : U} (hx : Frag x) (hy : Frag y) :
    U.t x = U.t y ↔
      Proofs.N61.canonicalValue 2 (E x) = Proofs.N61.canonicalValue 2 (E y) := by
  rw [le_antisymm_iff, le_antisymm_iff, faithful_le hx hy, faithful_le hy hx]

/-- `pEp` and all its wrappers: rank `ε₀`, normalized node value `ε₀·(ω+1)` (the old
serial value `T₁`), while A-R1061's node code sends them to `B(1)`. -/
theorem E_wrap_pEp_value (m : ℕ) :
    Proofs.N61.canonicalValue 2 (E (RnUnitWrapping.wrap m pEp)) = ε₀ * (ω + 1) := by
  have h : RnUnitWrapping.wrap m pEp = source [m] 0 := by
    rw [RnCompositionalSource.source_singleton]; rfl
  rw [h, E_source_value (by simp) 0,
    RnSerialCalibration.T_eq RnWilken313.presents_rows (by simp)]
  simp

/-! ### Where the construction stops -/

/-- `J 1 1 = ε₀`: a finite init below a one-leaf unit is rank-invisible. -/
theorem J_one_one : J 1 1 = ε₀ := by
  rw [UnitForestNF.J_one_eq_eps_nextEps]
  congr 1
  exact nonpos_iff_eq_zero.1 ((UnitForestNF.lt_eps_iff_nextEps_le 1 0).1
    (by simpa using natCast_lt_epsilon 1 0))

/-- The unit with one init leaf and one limit leaf. -/
def initLeafUnit : U := .unit (.child .nil .nil) (.child .nil .nil)

theorem t_initLeafUnit : U.t initLeafUnit = ε₀ := by
  show J (0 + ω ^ (0 : Ordinal)) (0 + ω ^ (0 : Ordinal)) = ε₀
  simp only [zero_add, opow_zero]
  exact J_one_one

/-- **Finite inits are not code-invisible.** `initLeafUnit` and `pEp` both have rank `ε₀`,
but the normalized node value of `initLeafUnit` is strictly above `ε₀·(ω+1)`, the value of
`pEp`: its code is a pair `s <₂ t` whose source reaches one more point, and every proper
row-two target is at least `ε₀·(ω+1)`. -/
theorem E_initLeafUnit_gt :
    ε₀ * (ω + 1) < Proofs.N61.canonicalValue 2 (E initLeafUnit) := by
  have hR := RnWilken313.presents_rows
  have hN : N initLeafUnit = .unit (.child .nil .nil) .nil := rfl
  have hc : pattern 2 (E initLeafUnit) := E_pattern (by simp [initLeafUnit])
  have hV := RnCodedMinima.codeValue_valueIs hR hc
  rw [RnCodedMinima.codeValue_eq_canonical hR hc] at hV
  obtain ⟨f, ⟨hmono, hrows⟩, ⟨-, hmax⟩⟩ := hV.1
  have hL : lay (N initLeafUnit) = [((2 : ℕ), RnNodeEncoder.K.src), ((0 : ℕ), RnNodeEncoder.K.tgt),
      ((0 : ℕ), RnNodeEncoder.K.node)] := by rw [hN]; rfl
  have hsz : size (E initLeafUnit) = 3 := by rw [E, nodeCode, layCode_size, hL]; rfl
  have hl3 : (lay (N initLeafUnit)).length = 3 := by rw [hL]; rfl
  let i0 : Fin (size (E initLeafUnit)) := ⟨0, by omega⟩
  let i1 : Fin (size (E initLeafUnit)) := ⟨1, by omega⟩
  let i2 : Fin (size (E initLeafUnit)) := ⟨2, by omega⟩
  have h2 : rel (E initLeafUnit) 2 0 1 := by
    rw [E, nodeCode, layCode_two (by omega) (by omega), hL]
    exact Or.inr ⟨rfl, rfl⟩
  have hpair := hrows 2 le_rfl i0 i1 h2
  have h01 : f i0 < f i1 := hmono (show i0 < i1 from by simp [i0, i1, Fin.lt_def])
  have h12 : f i1 < f i2 := hmono (show i1 < i2 from by simp [i1, i2, Fin.lt_def])
  have hP : ε₀ * (ω + 1) ≤ f i1 := by
    rw [← (RnFirstPairWitness.firstPair_eq_of_presents hR).2]
    exact RnFirstPairMinima.firstTarget_le h01 hpair
  exact (hP.trans_lt h12).trans_le (hmax ⟨i2, rfl⟩)

/-- So `E` is not rank-faithful outside the fragment: equal ranks, different values. -/
theorem E_not_faithful_outside :
    U.t initLeafUnit = U.t pEp ∧
      Proofs.N61.canonicalValue 2 (E pEp) < Proofs.N61.canonicalValue 2 (E initLeafUnit) := by
  refine ⟨?_, ?_⟩
  · rw [t_initLeafUnit]
    show ε₀ = 0 + ω ^ U.t RnCompositionalSource.unitKids
    rw [zero_add, RnCompositionalSource.unitKids_value, omega0_opow_epsilon]
  · have h := E_wrap_pEp_value 0
    simp only [RnUnitWrapping.wrap] at h
    rw [h]; exact E_initLeafUnit_gt

theorem embL_nil_inv {x : U} (h : RnNodeEncoderWQO.EmbL x .nil) : x = .nil := by
  generalize hy : U.nil = y at h
  cases h with
  | nil => exact hy
  | split => cases hy
  | child => cases hy
  | unit => cases hy
  | dive => cases hy
  | skipUnit => cases hy
  | diveLimit => cases hy

/-- **`N` does not carry `diveLimit`.** A leaf embeds below the limit forest of `pEp`'s
unit, but the normal form of that unit is a bare pair, which no leaf embeds into. (The codes
still cover: one point covers into any code.) So `E`'s WQO is the pullback of `EmbL`
along `N`, not `EmbL` itself. -/
theorem N_not_embL_functorial :
    RnNodeEncoderWQO.EmbL (.child .nil .nil) (.unit .nil (.child .nil .nil)) ∧
      ¬ RnNodeEncoderWQO.EmbL (N (.child .nil .nil)) (N (.unit .nil (.child .nil .nil))) := by
  refine ⟨.diveLimit (RnNodeEncoderWQO.EmbL.of_emb (RnKruskalCover.Emb.refl _)), ?_⟩
  show ¬ RnNodeEncoderWQO.EmbL (.child .nil .nil) (.unit .nil .nil)
  intro h
  generalize hx : U.child .nil .nil = x at h
  generalize hy : U.unit .nil .nil = y at h
  cases h with
  | nil => cases hx
  | split => cases hy
  | child => cases hy
  | unit => cases hx
  | dive => cases hy
  | skipUnit h1 => cases hy; subst hx; exact absurd (embL_nil_inv h1) (by simp)
  | diveLimit h1 => cases hy; subst hx; exact absurd (embL_nil_inv h1) (by simp)

end LogicUnity.CrossRepo.RnNodeFaithfulOrder

#print axioms LogicUnity.CrossRepo.RnNodeFaithfulOrder.faithful
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulOrder.faithful_le
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulOrder.E_wrap_pEp_value
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulOrder.E_not_faithful_outside
#print axioms LogicUnity.CrossRepo.RnNodeFaithfulOrder.N_not_embL_functorial
