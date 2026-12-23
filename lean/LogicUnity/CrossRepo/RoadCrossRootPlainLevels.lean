import LogicUnity.CrossRepo.RoadCrossRootPlainNames

/-! # The functions `G[p,q]` and `F_n` of appendix B.1 of the exposition, as worded, and the ranks of the chain -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Sec Diag FixAll sec_zero_coef sec_normal sec_pos mem_range_sec)

private abbrev O := Ordinal.{0}

/-- **The functions `G[p,q]`**, for a normal function G with G(0) > 0: `L G p 0 = G`, and for q > 0 `L G p q` is the normal function that enumerates the common
fixed points of all functions `G[p,b]` and `z ↦ (G[p,b])[r,z](0)`, with b < q and r < p. -/
structure IsLevels (L : (O → O) → O → O → O → O) : Prop where
  zero : ∀ G p, IsNormal G → 0 < G 0 → L G p 0 = G
  normal : ∀ G p q, IsNormal G → 0 < G 0 → IsNormal (L G p q)
  range : ∀ G p q, IsNormal G → 0 < G 0 → 0 < q →
    Set.range (L G p q) = {x | ∀ b < q, L G p b x = x ∧ ∀ r < p, L (L G p b) r x 0 = x}

/-- **The functions `F_0, F_1, …`**: `F_0(a) = ε_a`, and `F_(n+1)` enumerates the fixed points z of `F_n` such that `F_n[r,z](0) = z` for every r < z. -/
structure IsStages (L : (O → O) → O → O → O → O) (F : ℕ → O → O) : Prop where
  zero : ∀ a, F 0 a = Ordinal.epsilon a
  normal : ∀ n, IsNormal (F n)
  range : ∀ n, Set.range (F (n+1)) = {z | F n z = z ∧ ∀ r < z, L (F n) r z 0 = z}

/-- These clauses are met by the functions of the library … -/
theorem sec_levels : IsLevels fun G p q => Sec p G q where
  zero G p _ _ := sec_zero_coef p G
  normal G p q h h0 := sec_normal p h h0 q
  range G p q h h0 hq := by ext x; exact mem_range_sec p h h0 hq.ne'

/-- … and by no others. -/
theorem levels_unique {L : (O → O) → O → O → O → O} (l : IsLevels L) (p : O) :
    ∀ q, ∀ G, IsNormal G → 0 < G 0 → L G p q = Sec p G q := by
  induction p using WellFoundedLT.induction with
  | ind p ihp =>
    intro q
    induction q using WellFoundedLT.induction with
    | ind q ihq =>
      intro G h h0
      rcases eq_or_ne q 0 with rfl | hq
      · rw [l.zero G p h h0,sec_zero_coef]
      have hq' : 0 < q := pos_iff_ne_zero.mpr hq
      apply BOPath.Above.Product.by_range (l.normal G p q h h0) (sec_normal p h h0 q)
      rw [l.range G p q h h0 hq']
      ext x
      rw [mem_range_sec p h h0 hq]
      refine forall₂_congr fun b hb => ?_
      rw [ihq b hb G h h0]
      refine and_congr_right fun _ => forall₂_congr fun r hr => ?_
      rw [ihp r hr x _ (sec_normal p h h0 b) (sec_pos p h h0 b)]
      rfl

open BOPath.Above.Product (epsilon_jump large_mem)
open PointerCover.Stack (stage stage_succ support ceilingAt)
local notation "εF" => (fun a : Ordinal.{0} => Ordinal.epsilon a)

theorem stages_eq {L : (O → O) → O → O → O → O} (l : IsLevels L) {F : ℕ → O → O} (s : IsStages L F) (n : ℕ) :
    F n = stage εF n := by
  induction n with
  | zero => funext a; exact s.zero a
  | succ n ih =>
    have g := support epsilon_jump n
    have p : 0 < stage εF n 0 := g.eps.pos 0
    rw [stage_succ]
    apply BOPath.Above.Product.by_range (s.normal _) g.large.normal
    ext z
    rw [s.range,large_mem g.normal g.eps,ih]
    refine and_congr_right fun _ => forall₂_congr fun r _ => ?_
    rw [levels_unique l r z _ g.normal p]; rfl

/-- The clauses determine the functions `F_n`, and such functions exist. -/
theorem stages_exist : IsStages (fun G p q => Sec p G q) (stage εF) where
  zero _ := rfl
  normal n := (support epsilon_jump n).normal
  range n := by
    have g := support epsilon_jump n
    ext z; rw [stage_succ,large_mem g.normal g.eps]; rfl

/-- **The rank of `T_n` is the first value of `F_(n+1)` above C.** -/
theorem T_first {L : (O → O) → O → O → O → O} (l : IsLevels L) {F : ℕ → O → O} (s : IsStages L F) (n : ℕ) {x : O} :
    PlainRank (T n) x ↔ IsLeast {z | Alexander313.Carlson.coreBound < z ∧ z ∈ Set.range (F (n+1))} x := by
  have h := PointerCover.Stack.ceiling_spec (support epsilon_jump n)
  rw [← stage_succ,← stages_eq l s] at h
  rw [T_rank]
  exact ⟨fun e => e ▸ h,fun e => e.unique h⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.levels_unique
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.stages_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.stages_exist
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.T_first
