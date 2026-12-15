import LogicUnity.CrossRepo.Gain2CollapseMove
import LogicUnity.CrossRepo.DeepRequestsBoundRank

/-! **The limit half of `SupLawful` for the collapse reading**, and the assembly
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-COLLAPSE-draft.md`, §4).

* `lim_le`: for every `Term.Lim t f`, in every zone and environment, every child is below
  the parent. Ten of the eleven rules are ordinal arithmetic (`x·2^m ≤ x·ω`,
  `y^(2^m) ≤ y^ω`). The eleventh, `unitLeaf`, iterates the collapse itself:
  `unit (unit … (unit i l) … l) l ≤ unit i (node l nil)` is
  `(ψ_μ(L, ·))^n(I) ≤ ψ_μ(L + ω^Ω, I)`, which is **absorption** and needs the forest value
  `L` to be generated in the hull of the parent (`GenForests`, Buchholz's bookkeeping).
* `supLawful`: with `GenForests`, the root value `V` is sup-lawful on all scoped roots,
  so **gain 2 ≤ V blockRoot** (`gain_two_le`). -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace LogicUnity.CrossRepo.Gain2Collapse
open Ordinal
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots Cap Form)
open LogicUnity.Lanes.AstraA3 (Zone)

variable (S : CollapseSys)

/-- **The bookkeeping hypothesis.** At every `unitLeaf` redex, the forest value is generated
in the hull of the parent collapse. -/
def GenForests : Prop :=
  ∀ (E : List ℕ) (own : Form) (i : Items) (l : Forest),
    let I := val S i E own
    let μ := lvl S E own I
    let L := val S l (E ++ [μ+1]) own
    L ∈ S.Hull μ (L + ω ^ (S.Om (μ+1) + 0)) (S.psi μ (L + ω ^ (S.Om (μ+1) + 0)) I)

/-! ### Iterates -/

theorem rep_add {z : Zone} (h : Term z → Term z) (E : List ℕ) (own : Form) (x : O)
    (hh : ∀ j, val S (h j) E own = val S j E own + x) (i : Term z) :
    ∀ n : ℕ, val S (Term.rep h n i) E own = val S i E own + x * n
  | 0 => by simp [Term.rep_zero]
  | n+1 => by
    rw [Term.rep_succ, hh, rep_add h E own x hh i n, add_assoc, Nat.cast_add_one, mul_add_one]

theorem rep_mul {z : Zone} (h : Term z → Term z) (E : List ℕ) (own : Form) (y : O)
    (hh : ∀ j, val S (h j) E own = val S j E own * y) (i : Term z) :
    ∀ n : ℕ, val S (Term.rep h n i) E own = val S i E own * y ^ n
  | 0 => by simp [Term.rep_zero]
  | n+1 => by
    rw [Term.rep_succ, hh, rep_mul h E own y hh i n, mul_assoc, pow_succ]

theorem add_mul_nat_le (a x : O) (n : ℕ) : a + x * n ≤ a + x * ω := by
  gcongr; exact (natCast_lt_omega0 n).le

theorem mul_pow_nat_le (a y : O) (hy : 0 < y) (n : ℕ) : a * y ^ n ≤ a * y ^ ω := by
  rw [← opow_natCast]
  gcongr
  exact (natCast_lt_omega0 n).le

theorem opow_add_one' (a : O) : ω ^ (a + 1) = ω ^ a * ω := by rw [opow_add, opow_one]

theorem val_node_nil {z : Zone} (k : Term z) (E : List ℕ) (own : Form)
    (hz : z = .items ∨ z = .kids) : val S (Term.node k .nil) E own = val S k E own + 1 := by
  rcases hz with rfl | rfl <;>
    · change val S k E own + ω ^ (0 : O) = _; rw [opow_zero]

theorem under_cases (z : Zone) : z.under = .items ∨ z.under = .kids := by
  cases z <;> simp [Zone.under]

/-! ### The limit law -/

/-- **Every limit child is below its parent**, given the bookkeeping hypothesis at
`unitLeaf`. -/
theorem lim_le (hG : GenForests S) : ∀ {z : Zone} {t : Term z} {f : ℕ → Term z},
    Term.Lim t f → ∀ (E : List ℕ) (own : Form) (m : ℕ), val S (f m) E own ≤ val S t E own := by
  intro z t f h
  induction h with
  | @node z i k f _ ih =>
    intro E own m; exact node_mono S i E own (ih E none m)
  | @req z c i k f _ ih =>
    intro E own m; exact req_mono S c i E own (ih E (some c) m)
  | @unit i l f _ ih =>
    intro E own m
    exact S.psi_mono (ih _ own m) le_rfl
  | @mark l b f _ ih =>
    intro E own m
    change val S l E own + val S (f m) E own ≤ val S l E own + val S b E own
    gcongr; exact ih E own m
  | @deep b k f _ ih =>
    intro E own m
    change val S b E own * ω ^ (ω ^ (top S E + val S (f m) E (some (E.length - 1)))) ≤
      val S b E own * ω ^ (ω ^ (top S E + val S k E (some (E.length - 1))))
    gcongr <;> first | exact omega0_pos | exact one_lt_omega0.le | exact ih E _ m
  | @nodeLeaf z i k =>
    intro E own m
    have hk := val_node_nil S k E none (under_cases z)
    cases z with
    | forest =>
      rw [rep_add S _ E own (ω ^ (top S E + val S k E none)) (fun j => rfl)]
      change _ ≤ val S i E own + ω ^ (top S E + val S (Term.node k .nil) E none)
      rw [hk, ← add_assoc, opow_add_one']; exact add_mul_nat_le _ _ _
    | body =>
      rw [rep_mul S _ E own (ω ^ (ω ^ (val S k E none))) (fun j => rfl)]
      change _ ≤ val S i E own * ω ^ (ω ^ (val S (Term.node k .nil) E none))
      rw [hk, opow_add_one', opow_mul]
      exact mul_pow_nat_le _ _ (opow_pos _ omega0_pos) _
    | _ =>
      rw [rep_add S _ E own (ω ^ (val S k E none)) (fun j => rfl)]
      change _ ≤ val S i E own + ω ^ (val S (Term.node k .nil) E none)
      rw [hk, opow_add_one']; exact add_mul_nat_le _ _ _
  | @reqLeaf z c i k =>
    intro E own m
    have hk := val_node_nil S k E (some c) (Or.inl rfl)
    cases z with
    | forest =>
      rw [rep_add S _ E own (ω ^ (top S E + sym S E c + val S k E (some c))) (fun j => rfl)]
      change _ ≤ val S i E own + ω ^ (top S E + sym S E c + val S (Term.node k .nil) E (some c))
      rw [hk, ← add_assoc, opow_add_one']; exact add_mul_nat_le _ _ _
    | body =>
      rw [rep_mul S _ E own (ω ^ (ω ^ (sym S E c + val S k E (some c)))) (fun j => rfl)]
      change _ ≤ val S i E own * ω ^ (ω ^ (sym S E c + val S (Term.node k .nil) E (some c)))
      rw [hk, ← add_assoc, opow_add_one', opow_mul]
      exact mul_pow_nat_le _ _ (opow_pos _ omega0_pos) _
    | _ =>
      rw [rep_add S _ E own (ω ^ (sym S E c + val S k E (some c))) (fun j => rfl)]
      change _ ≤ val S i E own + ω ^ (sym S E c + val S (Term.node k .nil) E (some c))
      rw [hk, ← add_assoc, opow_add_one']; exact add_mul_nat_le _ _ _
  | markLeaf l b =>
    intro E own m
    rw [rep_add S _ E own (val S b E own) (fun j => rfl)]
    change _ ≤ val S l E own + val S b E own * ω ^ (ω ^ (val S (Term.nil : Items) E none))
    change _ ≤ val S l E own + val S b E own * ω ^ (ω ^ (0 : O))
    rw [opow_zero, opow_one]; exact add_mul_nat_le _ _ _
  | copyLeaf b k =>
    intro E own m
    have hk := val_node_nil S k E (some (E.length - 1)) (Or.inl rfl)
    rw [rep_mul S _ E own (ω ^ (ω ^ (top S E + val S k E (some (E.length - 1))))) (fun j => rfl)]
    change _ ≤ val S b E own * ω ^ (ω ^ (top S E + val S (Term.node k .nil) E (some (E.length - 1))))
    rw [hk, ← add_assoc, opow_add_one', opow_mul]
    exact mul_pow_nat_le _ _ (opow_pos _ omega0_pos) _
  | unitLeaf i l =>
    intro E own m
    set I := val S i E own
    set μ := lvl S E own I
    set L := val S l (E ++ [μ+1]) own
    set α := L + ω ^ (S.Om (μ+1) + 0)
    have hI : I < S.Om (μ+1) := prefix_lt S i E own
    -- the parent
    have hpar : val S (Term.unit i (.node l .nil)) E own = S.psi μ α I := by
      change S.psi μ (L + ω ^ (top S (E ++ [μ+1]) + val S (Term.nil : Items) (E ++ [μ+1]) none)) I = _
      have htop : top S (E ++ [μ+1]) = S.Om (μ+1) := by simp [top, sym]
      rw [htop]; rfl
    -- the iterates stay at level `μ` and are the iterates of `ψ_μ(L, ·)`
    have key : ∀ n : ℕ, val S (Term.rep (fun j => Term.unit j l) n i) E own =
        (S.psi μ L)^[n] I ∧ (S.psi μ L)^[n] I < S.Om (μ+1) ∧ I ≤ (S.psi μ L)^[n] I := by
      intro n
      induction n with
      | zero => exact ⟨rfl, hI, le_rfl⟩
      | succ n ihn =>
        obtain ⟨h1, h2, h3⟩ := ihn
        set J := (S.psi μ L)^[n] I
        have hlv : lvl S E own J = μ :=
          le_antisymm (max_le (le_max_left _ _) (S.lev_le h2))
            (max_le_max le_rfl (S.lev_mono h3 ⟨μ, h2⟩))
        have hstep : val S (Term.rep (fun j => Term.unit j l) (n+1) i) E own = S.psi μ L J := by
          rw [Term.rep_succ]
          change S.psi (lvl S E own (val S (Term.rep (fun j => Term.unit j l) n i) E own))
            (val S l (E ++ [lvl S E own (val S (Term.rep (fun j => Term.unit j l) n i) E own) + 1]) own)
            (val S (Term.rep (fun j => Term.unit j l) n i) E own) = _
          rw [h1, hlv]
        rw [hstep, Function.iterate_succ_apply']
        exact ⟨rfl, S.psi_lt h2, h3.trans (S.psi_gt μ L J).le⟩
    have hξ : L < α := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    change val S (Term.rep (fun j => Term.unit j l) (2^m) i) E own ≤ _
    rw [hpar, (key (2^m)).1]
    exact (S.iterate_absorb hI hξ (hG E own i l) (2^m)).le

/-! ### Assembly -/

/-- **The collapse reading is sup-lawful on all scoped roots**, given the bookkeeping
hypothesis. -/
theorem supLawful (hG : GenForests S) :
    DeepRequests.SupLawful (fun t => t.Ok DeepRequests.Top 0) (V S) where
  move_mem _ _ _ h ht := h.ok DeepRequests.Ctx.root ht
  lim_mem _ _ _ h ht m := h.ok ht m
  leaf_mem _ h := h.1
  nil := V_nil S
  leaf i _ _ := (V_leaf S i).ge
  move t u _ h ht := root_move_le S h ht
  lim t f _ h _ := Ordinal.iSup_le fun m => lim_le S hG h [] none (m+1)

/-- **Gain 2 is at most the collapse value of `block`**, for every collapsing system
satisfying the bookkeeping hypothesis. -/
theorem gain_two_le (hG : GenForests S) :
    BOCutSeries.gain 2 ≤ V S DeepRequests.Block.blockRoot :=
  DeepRequests.Block.le_of_supLawful (supLawful S hG) DeepRequests.Block.blockRoot_ok

end LogicUnity.CrossRepo.Gain2Collapse

#print axioms LogicUnity.CrossRepo.Gain2Collapse.lim_le
#print axioms LogicUnity.CrossRepo.Gain2Collapse.supLawful
#print axioms LogicUnity.CrossRepo.Gain2Collapse.gain_two_le
