import LogicUnity.CrossRepo.RoadCrossRootEpsTab
/-!
# CROSS-ROOT: a table of blocks for the epsilon numbers from C on (every number is reached)

From the same draft by Gemini as `RoadCrossRootEpsTab`; see there. The proof follows `GeminiCrossRootEpsBlocks.eps_advance_in_cone` and keeps the list of steps.

* `CompCoversBase T₀ b F`: over a block of epsilon rank z, every epsilon number from z on and below the next value of F is given by a checked list of steps.
* **`aboveCoreTab_complete`**: with this for the base itself, every epsilon number from C on and below H is the rank of a table entry. `epsTab_all`: the case of the plain ε-jump, without hypotheses.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure RawAffineTransient
open BOPath.Successor Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open GeminiCrossRootEpsBlocks (attach_pairAt_eq_upgrade)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
private theorem nil_or_last {α : Type*} (l : List α) : l = [] ∨ ∃ xs x, l = xs ++ [x] := by
  induction l with
  | nil => exact .inl rfl
  | cons a t ih =>
    rcases ih with rfl | ⟨xs, x, rfl⟩
    · exact .inr ⟨[], a, rfl⟩
    · exact .inr ⟨a :: xs, x, rfl⟩

private theorem close_find {U V : Pat} {a b e : O} (hclose : Block (closeAt U V) b)
    (hUV : Block (U ++ V) a) (lV : 0 < V.length) (hlt : e < b) :
    ∃ m y, e < y ∧ Block (Product.sequence U V (2 ^ (m + 1))) y ∧
      InPlace (closeAt U V) (Product.sequence U V (2 ^ (m + 1))) := by
  have big : 4 ≤ slot (U ++ V) := by rw [slot_eq]; omega
  have lo : 3 ≤ slot U := by rw [slot_eq]; omega
  have fit : slot U < slot (U ++ V) := by rw [slot_eq, slot_eq, List.length_append]; omega
  obtain ⟨c, _⟩ := node_tags (pivot := 0) (U := []) (D := U ++ V) lo big
  obtain ⟨f, q, rfl, eE, rf⟩ := rank_lim c hclose.rank
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hlt
  have eEm : E (stem ++ closeAt U V) (m + 1) =
      some (stem ++ Product.sequence U V (2 ^ (m + 1))) :=
    close_step hUV lV (m + 1)
  have eqW : q m = stem ++ Product.sequence U V (2 ^ (m + 1)) :=
    Option.some.inj ((eE m).symm.trans eEm)
  have rfm : HasRankRaw (stem ++ Product.sequence U V (2 ^ (m + 1))) (f m) := eqW ▸ rf m
  have st : rawStep (stem ++ closeAt U V) m =
      some (stem ++ Product.sequence U V (2 ^ (m + 1))) :=
    close_child hUV lV m
  have hfit : slot U < (stem ++ (U ++ V)).length + 1 := fit
  have sm := later_calls (pivot := 0) Product.unit hUV.root.valid hUV.linked
    (by rw [slot_eq]; omega : 4 ≤ slot U) hfit big (m + 1)
  obtain ⟨W, eqW', _, lkW⟩ := sm _ eEm
  obtain rfl := List.append_cancel_left eqW'
  exact ⟨m, f m, hm, ⟨lkW, hclose.root.child st, rfm⟩,
    InPlace.node (by rw [slot_eq]; omega) fit eEm (.refl _)⟩

private theorem seq_bracket {f : ℕ → O} {e : O} :
    ∀ n, f 0 ≤ e → e < f n → ∃ k < n, f k ≤ e ∧ e < f (k + 1)
  | 0, hle, hlt => absurd (hle.trans_lt hlt) (lt_irrefl _)
  | n + 1, hle, hlt => by
    by_cases h : e < f n
    · obtain ⟨k, hk, h1, h2⟩ := seq_bracket n hle h
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨n, Nat.lt_succ_self n, not_lt.mp h, hlt⟩

private theorem reaches_step_of_ne {A B : Pat} (h : Reaches A B) (hne : A ≠ B) :
    ∃ R, StepR rawStep R A ∧ Reaches R B := by
  cases h with
  | refl => exact absurd rfl hne
  | tail w step => exact ⟨_, step, w⟩

/-- A tape `V` lies in the cone of `T₀` if `stem ++ V` is reached from some `family T₀ n`. -/
def InCone (T₀ : ℕ → Pat) (V : Pat) : Prop :=
  ∃ n, Reaches (family T₀ n) (stem ++ V)

theorem inCone_of_inPlace {T₀ : ℕ → Pat} {V W : Pat} {a : O}
    (hV : Block V a) (rV : InCone T₀ V) (d : InPlace V W) : InCone T₀ W := by
  obtain ⟨n, rn⟩ := rV
  exact ⟨n, rn.trans (d.reaches hV)⟩

theorem inCone_of_reaches {T₀ : ℕ → Pat} {V W : Pat}
    (rV : InCone T₀ V) (r : Reaches (stem ++ V) (stem ++ W)) : InCone T₀ W := by
  obtain ⟨n, rn⟩ := rV
  exact ⟨n, rn.trans r⟩

theorem inCone_prefix {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {V W : Pat}
    (p : V <+: W) (rW : InCone T₀ W) : InCone T₀ V := by
  obtain ⟨n, rn⟩ := rW
  exact ⟨n, prefix_reach g₀ p rn⟩

theorem inCone_nil {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) : InCone T₀ [] :=
  inCone_prefix g₀ (List.nil_prefix) ⟨0, stem_root T₀ 0⟩

theorem blockOk_of_inCone {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) {V : Pat} {a : O}
    (hV : Block V a) (rV : InCone T₀ V) : ∃ f, blockOk T₀ f V = true := by
  obtain ⟨n, rn⟩ := rV
  obtain ⟨f, hf⟩ := endpointE_halts g₀ rn
  refine ⟨f, ?_⟩
  rw [blockOk, Bool.and_eq_true_iff]
  exact ⟨links_iff.mpr hV.linked, hf f le_rfl⟩

theorem digitsOk_of_inCone {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) :
    ∀ {ds : Digits}, (∀ d ∈ ds, (∃ a, Block d.1 a) ∧ InCone T₀ d.1) →
      ∃ f, digitsOk T₀ f ds = true
  | [], _ => ⟨0, rfl⟩
  | d :: ds, h => by
    obtain ⟨⟨a, hd⟩, rhd⟩ := h d List.mem_cons_self
    obtain ⟨f₁, hf₁⟩ := blockOk_of_inCone g₀ hd rhd
    obtain ⟨f₂, hf₂⟩ := digitsOk_of_inCone g₀ (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨max f₁ f₂, ?_⟩
    rw [digitsOk, List.all_cons, Bool.and_eq_true_iff]
    exact ⟨blockOk_mono (le_max_left _ _) hf₁, digitsOk_mono (le_max_right _ _) hf₂⟩

theorem fits_inCone {T₀ : ℕ → Pat} {R : Pat} {r x : O} {ds : Digits} (d : Fits R ds x) :
    Block R r → InCone T₀ R → ∀ p ∈ ds, (∃ a, Block p.1 a) ∧ InCone T₀ p.1 := by
  induction d generalizing r with
  | nil _ => intro _ _ p hp; cases hp
  | @cons R X c y k ds hX pX rest ih =>
    intro hR rR p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨⟨c, hX⟩, inCone_of_inPlace hR rR pX.forget⟩
    · exact ih hX (inCone_of_inPlace hR rR pX.forget) p hp

/-- Analogue with lists of steps of `CoversBase`: every epsilon number `e ∈ [z, nextOf F z)` is
produced by a finite `prog : List EpsStep` certified by `progOk T₀ f prog = true`, whose
`Product.advance` descends in place from `U ++ evalBase T₀ b (slot U)`. -/
def CompCoversBase (T₀ : ℕ → Pat) (b : BaseSpec) (F : O → O) : Prop :=
  ∀ ⦃U : Pat⦄ ⦃z : O⦄, Block U z → (ω : O) ^ z = z → 0 < U.length →
    InCone T₀ (U ++ evalBase T₀ b (slot U)) →
    ∀ ⦃e : O⦄, z ≤ e → e < nextOf F z → (ω : O) ^ e = e →
      ∃ prog f, progOk T₀ f prog = true ∧
        Block (runProgFrom T₀ U prog) e ∧
        InPlace (U ++ evalBase T₀ b (slot U)) (Product.advance (runProgFrom T₀ U prog))

/-- Base case: `BaseSpec.eps` (`epsStep`) satisfies `CompCoversBase T₀ .eps εF` at every `T₀`. -/
theorem compCoversBase_eps_any (T₀ : ℕ → Pat) : CompCoversBase T₀ .eps εF := by
  intro U z hU ez _ _ e zle ehi he
  obtain ⟨a, rfl⟩ := eps_index ez
  obtain ⟨b, rfl⟩ := eps_index he
  have hba : b = a := by
    have h1 : a ≤ b := base_step.normal.strictMono.le_iff_le.mp zle
    have h2 : ε_ b < ε_ (a + 1) := by
      have hnxt : nextOf εF (ε_ a) = ε_ (a + 1) := by
        have hstep := epsilon_jump.step hU ez (by
          by_contra! h0
          obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
          exact (one_lt_omega0.trans_le (epsilon_ge ez)).ne' (hasRankRaw_unique hU.rank Product.unit.rank))
        rw [← advance_step] at hstep
        exact hasRankRaw_unique hstep.rank hU.next.rank
      rwa [← hnxt]
    have h3 : b < a + 1 := base_step.normal.strictMono.lt_iff_lt.mp h2
    exact le_antisymm (Order.lt_add_one_iff.mp h3) h1
  subst hba
  refine ⟨[], 0, rfl, hU, ?_⟩
  change InPlace (U ++ epsStep (slot U)) (Product.advance U)
  rw [advance_step]
  exact .refl _

/-- Base case: `epsStep` satisfies `CompCoversBase epsStep .base εF` with the empty program. -/
theorem compCoversBase_eps : CompCoversBase epsStep .base εF :=
  compCoversBase_eps_any epsStep

/-- `Product.upgrade` (`BaseSpec.attach .zero b`) preserves `CompCoversBase`. -/
theorem compCoversBase_upgrade {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {b : BaseSpec} {F : O → O}
    (hb_ok : ∃ f, baseOk T₀ f b = true)
    (g : Jumps (evalBase T₀ b) F) (cT : CompCoversBase T₀ b F) :
    CompCoversBase T₀ (.attach .zero b) (deriv F) := by
  intro U z hU ez lU hcone e zle ehi he
  set S := evalBase T₀ b
  have hattach : evalBase T₀ (.attach .zero b) = Product.upgrade S :=
    attach_pairAt_eq_upgrade S
  rw [hattach] at hcone ⊢
  have adv := fromBase_adv g ez
  have h0 : Block U (fromBase F z 0) := by rwa [fromBase, pre_zero]
  have hclose : Block (closeAt U (feed S (slot U))) (nextOf (deriv F) z) := by
    rw [← cap_eq]; exact g.derivative.step hU ez lU
  have hUV : Block (U ++ feed S (slot U)) (fromBase F z (0 + fromBase F z 0)) :=
    adv.feed_rank h0 lU
  obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV (g.toSegment.feed.pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => fromBase F z (walkIndex (fromBase F z) 0 k)
  have hfseq : ∀ k, Block (Product.sequence U (feed S (slot U)) k) (f k) :=
    fun k => adv.feeds h0 lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := by simp [f, walkIndex, fromBase, pre_zero]
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (feed S (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := pre_eps ez (fun _ => g.eps _) _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ Product.upgrade S (slot U)) (Uk ++ feed S (slot Uk)) := by
    rw [Product.upgrade, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← g.toSegment.feed.repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have hU_up : Block (U ++ Product.upgrade S (slot U)) (nextOf (deriv F) z) :=
    g.derivative.step hU ez lU
  have hcone_feed : InCone T₀ (Uk ++ feed S (slot Uk)) :=
    inCone_of_inPlace hU_up hcone dstep
  have hcone_Uk : InCone T₀ Uk :=
    inCone_prefix g₀ (List.prefix_append Uk (feed S (slot Uk))) hcone_feed
  have advk := fromBase_adv g eUk
  have hk0 : Block Uk (fromBase F (f k) 0) := by rwa [fromBase, pre_zero]
  have hstep1 : Block (Uk ++ feed S (slot Uk)) (f (k + 1)) := by
    rw [← g.toSegment.feed.repeat_step lU k]; exact hfseq (k + 1)
  have hstep2 : Block (Uk ++ feed S (slot Uk)) (fromBase F (f k) (f k)) := by
    have := advk.feed_rank hk0 lUk
    rwa [zero_add, fromBase, pre_zero] at this
  have hfk1_eq : f (k + 1) = fromBase F (f k) (f k) := hasRankRaw_unique hstep1.rank hstep2.rank
  obtain ⟨β, hβ1, hβ2⟩ := floor_exists (x := e) advk.normal (by rw [fromBase, pre_zero]; exact hfk)
  have hβlt : β < f k := advk.normal.strictMono.lt_iff_lt.mp (hβ1.trans_lt (hfk1_eq ▸ hfk1))
  obtain ⟨ds, hds⟩ := digits_exist hUk hβlt
  obtain ⟨f_ds, hf_ds⟩ := digitsOk_of_inCone g₀ (fits_inCone hds hUk hcone_Uk)
  obtain ⟨hW, dW⟩ := hds.spare advk hk0 lUk hUk
  rw [zero_add] at hW
  set W := emitDigits S Uk ds
  have eW : (ω : O) ^ fromBase F (f k) β = fromBase F (f k) β := pre_eps eUk (fun _ => g.eps _) β
  have lW : 0 < W.length := lUk.trans_le (digit_prefix S Uk ds).length_le
  have hnext : fromBase F (f k) (β + 1) = nextOf F (fromBase F (f k) β) :=
    hasRankRaw_unique (advk.step hW lW).rank (g.step hW eW lW).rank
  have dUkW : InPlace (Uk ++ feed S (slot Uk)) (W ++ S (slot W)) :=
    (fed_inplace g hUk eUk lUk (.refl _)).trans dW
  have hcone_W : InCone T₀ (W ++ S (slot W)) :=
    inCone_of_inPlace hstep1 hcone_feed dUkW
  obtain ⟨prog, f_rest, hprog_ok, hX, dX⟩ := cT hW eW lW hcone_W hβ1 (hnext ▸ hβ2) he
  obtain ⟨f_b, hf_b⟩ := hb_ok
  let f_tot := max f_b (max f_ds f_rest)
  refine ⟨.feed b k :: .emit b ds :: prog, f_tot, ?_, hX, dstep.trans (dUkW.trans dX)⟩
  rw [progOk, List.all_cons, List.all_cons, Bool.and_eq_true_iff, Bool.and_eq_true_iff]
  refine ⟨baseOk_mono (le_max_left _ _) hf_b,
    Bool.and_eq_true_iff.mpr ⟨baseOk_mono (le_max_left _ _) hf_b,
      digitsOk_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hf_ds⟩,
    progOk_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hprog_ok⟩

/-- Analogue with lists of steps of `CovPos`. -/
def CompCovPos (T₀ : ℕ → Pat) (p : PosSpec) (π : O) : Prop :=
  ∀ ⦃b : BaseSpec⦄ ⦃F : O → O⦄,
    (∃ f, baseOk T₀ f b = true) → Jumps (evalBase T₀ b) F →
    CompCoversBase T₀ b F → CompCoversBase T₀ (.attach p b) (firstLevel F π)

theorem compCovPos_zero {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) :
    CompCovPos T₀ .zero 0 := by
  intro b F hb_ok g cT U z hU ez lU hcone e zle ehi he
  have hnxt : nextOf (firstLevel F 0) z = nextOf (deriv F) z := by
    have h1 := (position_zero.atOne g).step hU ez lU
    have h2 := g.derivative.step hU ez lU
    rw [attach_pairAt_eq_upgrade] at h1
    exact hasRankRaw_unique h1.rank h2.rank
  exact compCoversBase_upgrade g₀ hb_ok g cT hU ez lU hcone zle (hnxt ▸ ehi) he

/-- Analogue with lists of steps of `CovCoeff`. -/
def CompCovCoeff (T₀ : ℕ → Pat) (p : PosSpec) (π : O) (V : Pat) (b : O) : Prop :=
  ∀ ⦃bs : BaseSpec⦄ ⦃F : O → O⦄,
    (∃ f, baseOk T₀ f bs = true) → Jumps (evalBase T₀ bs) F →
    CompCoversBase T₀ bs F → CompCoversBase T₀ (.inscribe p V bs) (level π F b)

/-- Syntactic iteration of `BaseSpec.inscribe p V`. -/
def inscribeIter (p : PosSpec) (V : Pat) : ℕ → BaseSpec → BaseSpec
  | 0, bs => bs
  | n + 1, bs => .inscribe p V (inscribeIter p V n bs)

theorem inscribeIter_eval (T₀ : ℕ → Pat) (p : PosSpec) (V : Pat) (n : ℕ) (bs : BaseSpec) :
    evalBase T₀ (inscribeIter p V n bs) = (inscribe (evalPos p) V)^[n] (evalBase T₀ bs) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', inscribeIter, evalBase, ih]

theorem inscribeIter_ok {T₀ : ℕ → Pat} {p : PosSpec} {V : Pat} {bs : BaseSpec}
    (hp : ∃ f, posOk T₀ f p = true) (hV : ∃ f, blockOk T₀ f V = true)
    (hbs : ∃ f, baseOk T₀ f bs = true) :
    ∀ n, ∃ f, baseOk T₀ f (inscribeIter p V n bs) = true
  | 0 => hbs
  | n + 1 => by
    obtain ⟨f₃, hf₃⟩ := inscribeIter_ok hp hV hbs n
    obtain ⟨f₁, hf₁⟩ := hp
    obtain ⟨f₂, hf₂⟩ := hV
    refine ⟨max f₁ (max f₂ f₃), ?_⟩
    rw [inscribeIter, baseOk, Bool.and_eq_true_iff, Bool.and_eq_true_iff]
    exact ⟨⟨posOk_mono (le_max_left _ _) hf₁,
      blockOk_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hf₂⟩,
      baseOk_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hf₃⟩

private theorem compCovCoeff_iter {T₀ : ℕ → Pat} {p : PosSpec} {π b : O} {V : Pat}
    (hp : ∃ f, posOk T₀ f p = true) (hV : ∃ f, blockOk T₀ f V = true)
    (u : Coefficient (evalPos p) π V b) (cu : CompCovCoeff T₀ p π V b) :
    ∀ (n : ℕ) ⦃bs : BaseSpec⦄ ⦃F : O → O⦄,
      (∃ f, baseOk T₀ f bs = true) → Jumps (evalBase T₀ bs) F → CompCoversBase T₀ bs F →
      CompCoversBase T₀ (inscribeIter p V n bs) (level π F (b * (n : O)))
  | 0, bs, F, _, _, cT => by
    simpa only [Nat.cast_zero, mul_zero, level, TransfiniteVeblenCodeSem.sec_zero_coef,
      inscribeIter] using cT
  | n + 1, bs, F, hbs, g, cT => by
    have ih := compCovCoeff_iter hp hV u cu n hbs g cT
    have gn : Jumps (evalBase T₀ (inscribeIter p V n bs)) (level π F (b * (n : O))) := by
      rw [inscribeIter_eval]; exact u.iter g n
    have step := cu (inscribeIter_ok hp hV hbs n) gn ih
    rw [level_rebase g.normal g.eps] at step
    rw [inscribeIter, Nat.cast_succ, mul_add_one]
    exact step

private theorem compCovPos_coeff_acc {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {p : PosSpec} {π : O} (hp_ok : ∃ f, posOk T₀ f p = true)
    (t : Position (evalPos p) π) (cA : CompCovPos T₀ p π) :
    ∀ {P : Pat}, Acc (StepR rawStep) P →
      ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → InCone T₀ V → Reaches P (stem ++ V) →
        CompCovCoeff T₀ p π V b := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro V b hV rV rPV
    cases rPV with
    | tail r step => exact ih _ step hV rV r
    | refl =>
      intro bs F hbs g cT
      set A := evalPos p
      set S := evalBase T₀ bs
      rcases nil_or_last V with rfl | ⟨D, r, rfl⟩
      · have hb : b = 1 := hasRankRaw_unique hV.rank Product.unit.rank
        subst hb
        intro U z hU ez lU hcone e zle ehi he
        have heq : evalBase T₀ (.inscribe p [] bs) = evalBase T₀ (.attach p bs) := by
          funext j; simp [evalBase, inscribe, writeAt, Product.attach, Product.placed, relabel]
        rw [heq] at hcone ⊢
        exact cA hbs g cT hU ez lU hcone zle ehi he
      · have v := hV.root.valid
        rw [← List.append_assoc] at v
        rcases Form.view (rowAt_last v) (hV.linked r (by simp)) with hi | ⟨q, lo, fit, rfl⟩
        · obtain ⟨g0, _, sm⟩ := upper_calls (pivot := 0) Product.unit hV hi
          obtain ⟨Q, eM, rQ⟩ := rank_m g0 hV.rank
          obtain ⟨W, rfl, _, lkW⟩ := sm Q eM
          have st : rawStep (stem ++ (D ++ [r])) 0 = some (stem ++ W) := by
            simp [rawStep, g0, eM]
          have hW : Block W b := ⟨lkW, hV.root.child st, rQ⟩
          have rW : InCone T₀ W := inCone_of_reaches rV (.tail .refl ⟨0, st⟩)
          have ihW := ih _ ⟨0, st⟩ hW rW (.refl _) hbs g cT
          intro U z hU ez lU hcone e zle ehi he
          have hB := (t.atOne g).step hU ez lU
          have hUV : Block (U ++ inscribe A (D ++ [r]) S (slot U)) (nextOf (level π F b) z) :=
            (t.coefficient hV g).step hU ez lU
          have dlay : InPlace (U ++ inscribe A (D ++ [r]) S (slot U))
              (U ++ inscribe A W S (slot U)) := by
            rw [inscribe_layer, inscribe_layer]
            exact InPlace.layered hB (.upper hi eM (.refl _)) hV
          have hcone_W : InCone T₀ (U ++ inscribe A W S (slot U)) :=
            inCone_of_inPlace hUV hcone dlay
          obtain ⟨prog, f, hok, hX, dX⟩ := ihW hU ez lU hcone_W zle ehi he
          exact ⟨prog, f, hok, hX, dlay.trans dX⟩
        · rcases lo.eq_or_lt with rfl | h4
          · obtain ⟨c, hD, rD⟩ := hV.prefix
            have hb : b = c * ω := hasRankRaw_unique hV.rank hD.first.rank
            have hne : stem ++ (D ++ [nodeRow 3 ((stem ++ D).length + 1)]) ≠ stem ++ D := by
              intro eq; have hlen := congrArg List.length eq; simp at hlen
            obtain ⟨R, step, w⟩ := reaches_step_of_ne rD hne
            have rD_cone : InCone T₀ D := inCone_of_reaches rV rD
            have ihD : CompCovCoeff T₀ p π D c := ih R step hD rD_cone w
            have uD : Coefficient A π D c := t.coefficient hD
            intro U z hU ez lU hcone e zle ehi he
            have hclose : Block (U ++ inscribe A (D ++ [nodeRow 3 (slot D)]) S (slot U))
                (nextOf (level π F (c * ω)) z) :=
              hb ▸ (t.coefficient hV g).step hU ez lU
            have hclose_raw := hclose
            rw [inscribe_open, placed_first _ _ _ (t.toFrames.pos _ _)] at hclose
            have hUV : Block (U ++ inscribe A D S (slot U)) (nextOf (level π F c) z) :=
              (uD g).step hU ez lU
            rw [inscribe_open] at hUV
            have lseg : 0 < (Product.placed (A (slot U)) D (slot (U ++ S (slot U)))).length := by
              rw [Product.placed, List.length_append]
              exact Nat.add_pos_left (t.toFrames.pos _ _) _
            obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV lseg (hb ▸ ehi)
            have heqseq : Product.sequence (U ++ S (slot U))
                (Product.placed (A (slot U)) D (slot (U ++ S (slot U)))) (2 ^ (m + 1)) =
                U ++ ((inscribe A D)^[2 ^ (m + 1)] S) (slot U) :=
              inscribe_iter t.toFrames g.toSegment lU D (2 ^ (m + 1))
            have hseq' : Block (U ++ ((inscribe A D)^[2 ^ (m + 1)] S) (slot U))
                (nextOf (level π F (c * (2 ^ (m + 1) : ℕ))) z) :=
              (uD.iter g (2 ^ (m + 1))).step hU ez lU
            have hy : y = nextOf (level π F (c * (2 ^ (m + 1) : ℕ))) z :=
              hasRankRaw_unique (heqseq ▸ hseq).rank hseq'.rank
            have dstep : InPlace (U ++ inscribe A (D ++ [nodeRow 3 (slot D)]) S (slot U))
                (U ++ ((inscribe A D)^[2 ^ (m + 1)] S) (slot U)) := by
              rw [inscribe_open, placed_first _ _ _ (t.toFrames.pos _ _), ← heqseq]
              exact dclose
            have hcone_it : InCone T₀ (U ++ evalBase T₀ (inscribeIter p D (2 ^ (m + 1)) bs) (slot U)) := by
              rw [inscribeIter_eval]
              exact inCone_of_inPlace hclose_raw hcone dstep
            have hD_ok := blockOk_of_inCone g₀ hD rD_cone
            obtain ⟨prog, f, hok, hX, dX⟩ :=
              compCovCoeff_iter hp_ok hD_ok uD ihD (2 ^ (m + 1)) hbs g cT hU ez lU hcone_it zle (hy ▸ ey) he
            rw [inscribeIter_eval] at dX
            exact ⟨prog, f, hok, hX, dstep.trans dX⟩
          · have big : 4 ≤ (stem ++ D).length + 1 := by simp
            obtain ⟨c, _⟩ := node_tags (pivot := 0) (U := []) (D := D) (by omega : 3 ≤ q) big
            obtain ⟨f, hq, rfl, eE, rf⟩ := rank_lim c hV.rank
            obtain ⟨_, hD, _⟩ := hV.prefix
            have hfit : q < (stem ++ D).length + 1 := fit
            have sm := fun m => later_calls (pivot := 0) Product.unit hD.root.valid hD.linked
              (by omega : 4 ≤ q) hfit big (m + 1)
            intro U z hU ez lU hcone e zle ehi he
            have hm_ex : ∃ m, e < nextOf (level π F (f m)) z := by
              by_cases htop : ∃ m, f m = ⨆ k, f k
              · obtain ⟨m, hm⟩ := htop; exact ⟨m, hm.symm ▸ ehi⟩
              · have flt : ∀ m, f m < ⨆ k, f k := fun m => (Ordinal.le_iSup f m).lt_of_ne (fun h => htop ⟨m, h⟩)
                have hsup : nextOf (level π F (⨆ m, f m)) z = ⨆ m, nextOf (level π F (f m)) z :=
                  (by_coefficient g.normal g.eps π).sup flt rfl z
                exact Ordinal.lt_iSup_iff.mp (hsup ▸ ehi)
            obtain ⟨m, hm⟩ := hm_ex
            obtain ⟨W, eqW, _, lkW⟩ := sm m (hq m) (eE m)
            have eEm : E (stem ++ (D ++ [nodeRow q ((stem ++ D).length + 1)])) (m + 1) = some (stem ++ W) := by
              rw [eE m, eqW]
            have st : rawStep (stem ++ (D ++ [nodeRow q ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
              simp only [rawStep, c, eEm]
            have hW : Block W (f m) := ⟨lkW, hV.root.child st, eqW ▸ rf m⟩
            have rW : InCone T₀ W := inCone_of_reaches rV (.tail .refl ⟨m, st⟩)
            have hB := (t.atOne g).step hU ez lU
            have hUV : Block (U ++ inscribe A (D ++ [nodeRow q ((stem ++ D).length + 1)]) S (slot U))
                (nextOf (level π F (⨆ k, f k)) z) :=
              (t.coefficient hV g).step hU ez lU
            have hslot : (stem ++ D).length + 1 = slot D := rfl
            have dnode : InPlace (D ++ [nodeRow q ((stem ++ D).length + 1)]) W := by
              rw [hslot] at eEm fit ⊢
              exact .node (by omega) fit eEm (.refl _)
            have dlay : InPlace (U ++ inscribe A (D ++ [nodeRow q ((stem ++ D).length + 1)]) S (slot U))
                (U ++ inscribe A W S (slot U)) := by
              rw [inscribe_layer, inscribe_layer]
              exact InPlace.layered hB dnode hV
            have hcone_W : InCone T₀ (U ++ inscribe A W S (slot U)) :=
              inCone_of_inPlace hUV hcone dlay
            obtain ⟨prog, f_p, hok, hX, dX⟩ := ih _ ⟨m, st⟩ hW rW (.refl _) hbs g cT hU ez lU hcone_W zle hm he
            exact ⟨prog, f_p, hok, hX, dlay.trans dX⟩

theorem compCovPos_coeff {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {p : PosSpec} {π b : O} {V : Pat} (hp_ok : ∃ f, posOk T₀ f p = true)
    (t : Position (evalPos p) π) (cA : CompCovPos T₀ p π)
    (hV : Block V b) (rV : InCone T₀ V) : CompCovCoeff T₀ p π V b :=
  compCovPos_coeff_acc g₀ hp_ok t cA (raw_calls_accessible hV.rank) hV rV (.refl _)

theorem compCovPos_succ {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {p : PosSpec} {π : O} (hp_ok : ∃ f, posOk T₀ f p = true)
    (t : Position (evalPos p) π) (cA : CompCovPos T₀ p π) :
    CompCovPos T₀ (.extend [] p) (π + 1) := by
  intro bs F hbs g cT U z hU ez lU hcone e zle ehi he
  set A := evalPos p
  set S := evalBase T₀ bs
  have hclose : Block (closeAt U (Product.withReader A S (slot U))) (nextOf (firstLevel F (π + 1)) z) := by
    rw [← cap_eq, ← extend_eq]
    exact (t.succ.atOne g).step hU ez lU
  have hU_ext : Block (U ++ Product.attach (extendBy [] A) S (slot U)) (nextOf (firstLevel F (π + 1)) z) :=
    (t.succ.atOne g).step hU ez lU
  have hUV : Block (U ++ Product.withReader A S (slot U)) (sliding π F z) := t.read g hU ez lU
  obtain ⟨m, y, ey, hseq, dclose⟩ :=
    close_find hclose hUV ((t.toFrames.reader g.toSegment).pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => (sliding π F)^[k] z
  have hfseq : ∀ k, Block (Product.sequence U (Product.withReader A S (slot U)) k) (f k) :=
    fun k => t.copies g hU ez lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := rfl
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (Product.withReader A S (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := by
    cases k with
    | zero => exact ez
    | succ i => rw [show f (i + 1) = sliding π F (f i) from Function.iterate_succ_apply' ..]; exact sliding_eps g.normal g.eps _ _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ Product.attach (extendBy [] A) S (slot U))
      (Uk ++ Product.withReader A S (slot Uk)) := by
    rw [extend_eq, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← (t.toFrames.reader g.toSegment).repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have g4 := slot_gt lUk
  have hp : slot Uk < slot (Uk ++ S (slot Uk)) := by
    rw [slot_add]; exact Nat.lt_add_of_pos_right (g.pos g4)
  have hq : slot (Uk ++ S (slot Uk)) < slot (Uk ++ Product.attach A S (slot Uk)) := by
    rw [slot_add, slot_add, Product.attach, List.length_append, ← Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (t.toFrames.pos _ _)
  have hb := (t.atOne g).step hUk eUk lUk
  have hw := (t.coefficient hUk g).step hUk eUk lUk
  have hu : Root (lay (slot (Uk ++ S (slot Uk)) - 3) (Uk ++ Product.attach A S (slot Uk)) Uk) := by
    rw [← coef_lay]; exact hw.root
  have hM := (read_M hUk.root.valid hb.root.valid lUk hp hq hu).2
  have dread : InPlace (Uk ++ Product.withReader A S (slot Uk))
      (Uk ++ inscribe A Uk S (slot Uk)) := by
    rw [reader_eq]
    refine .upper (readAt_upper g4 hp hq) ?_ (.refl _)
    simpa only [List.append_assoc, coef_lay] using hM
  have hcone_ins : InCone T₀ (Uk ++ inscribe A Uk S (slot Uk)) :=
    inCone_of_inPlace hU_ext hcone (dstep.trans dread)
  have hcone_Uk : InCone T₀ Uk :=
    inCone_prefix g₀ (List.prefix_append Uk (inscribe A Uk S (slot Uk))) hcone_ins
  have hfk1_eq : f (k + 1) = nextOf (level π F (f k)) (f k) := by
    rw [show f (k + 1) = sliding π F (f k) from Function.iterate_succ_apply' ..]
    rfl
  obtain ⟨prog, f_rest, hprog_ok, hX, dX⟩ :=
    compCovPos_coeff g₀ hp_ok t cA hUk hcone_Uk hbs g cT hUk eUk lUk hcone_ins hfk (hfk1_eq ▸ hfk1) he
  obtain ⟨f_p, hf_p⟩ := hp_ok
  obtain ⟨f_b, hf_b⟩ := hbs
  refine ⟨.reader p bs k :: prog, max f_p (max f_b f_rest), ?_, hX, dstep.trans (dread.trans dX)⟩
  rw [progOk, List.all_cons, Bool.and_eq_true_iff]
  exact ⟨Bool.and_eq_true_iff.mpr ⟨posOk_mono (le_max_left _ _) hf_p,
      baseOk_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hf_b⟩,
    progOk_mono (le_trans (le_max_right _ _) (le_max_right _ _)) hprog_ok⟩

/-- Analogue with lists of steps of `CovExtend`. -/
def CompCovExtend (T₀ : ℕ → Pat) (V : Pat) (b : O) : Prop :=
  ∀ ⦃p : PosSpec⦄ ⦃π : O⦄,
    (∃ f, posOk T₀ f p = true) → Position (evalPos p) π → CompCovPos T₀ p π →
    CompCovPos T₀ (.extend V p) (π + b)

/-- Syntactic iteration of `PosSpec.extend V`. -/
def extendIter (V : Pat) : ℕ → PosSpec → PosSpec
  | 0, p => p
  | n + 1, p => .extend V (extendIter V n p)

theorem extendIter_eval (V : Pat) (n : ℕ) (p : PosSpec) :
    evalPos (extendIter V n p) = (extendBy V)^[n] (evalPos p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', extendIter, evalPos, ih]

theorem extendIter_ok {T₀ : ℕ → Pat} {V : Pat} {p : PosSpec}
    (hV : ∃ f, blockOk T₀ f V = true) (hp : ∃ f, posOk T₀ f p = true) (n : ℕ) :
    ∃ f, posOk T₀ f (extendIter V n p) = true := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    obtain ⟨f₁, hf₁⟩ := hV
    obtain ⟨f₂, hf₂⟩ := ih
    refine ⟨max f₁ f₂, ?_⟩
    rw [extendIter, posOk, Bool.and_eq_true_iff]
    exact ⟨blockOk_mono (le_max_left _ _) hf₁, posOk_mono (le_max_right _ _) hf₂⟩

private theorem compCovExtend_iter {T₀ : ℕ → Pat} {V : Pat} {b : O}
    (hV : ∃ f, blockOk T₀ f V = true) (u : Increment V b) (cu : CompCovExtend T₀ V b) :
    ∀ (n : ℕ) ⦃p : PosSpec⦄ ⦃π : O⦄,
      (∃ f, posOk T₀ f p = true) → Position (evalPos p) π → CompCovPos T₀ p π →
      CompCovPos T₀ (extendIter V n p) (π + b * (n : O))
  | 0, p, π, _, _, cA => by simpa only [Nat.cast_zero, mul_zero, add_zero, extendIter] using cA
  | n + 1, p, π, hp, t, cA => by
    have ih := compCovExtend_iter hV u cu n hp t cA
    have tn : Position (evalPos (extendIter V n p)) (π + b * (n : O)) := by
      rw [extendIter_eval]; exact u.iter t n
    rw [extendIter, Nat.cast_succ, mul_add_one, ← add_assoc]
    exact cu (extendIter_ok hV hp n) tn ih

private theorem compCovPos_extend_acc {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀) :
    ∀ {P : Pat}, Acc (StepR rawStep) P →
      ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → InCone T₀ V → Reaches P (stem ++ V) →
        CompCovExtend T₀ V b := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro V b hV rV rPV
    cases rPV with
    | tail r step => exact ih _ step hV rV r
    | refl =>
      intro p π hp_ok t cA
      set A := evalPos p
      rcases nil_or_last V with rfl | ⟨D, r, rfl⟩
      · have hb : b = 1 := hasRankRaw_unique hV.rank Product.unit.rank
        subst hb
        exact compCovPos_succ g₀ hp_ok t cA
      · have v := hV.root.valid
        rw [← List.append_assoc] at v
        rcases Form.view (rowAt_last v) (hV.linked r (by simp)) with hi | ⟨q, lo, fit, rfl⟩
        · obtain ⟨g0, _, sm⟩ := upper_calls (pivot := 0) Product.unit hV hi
          obtain ⟨Q, eM, rQ⟩ := rank_m g0 hV.rank
          obtain ⟨W, rfl, _, lkW⟩ := sm Q eM
          have st : rawStep (stem ++ (D ++ [r])) 0 = some (stem ++ W) := by
            simp [rawStep, g0, eM]
          have hW : Block W b := ⟨lkW, hV.root.child st, rQ⟩
          have rW : InCone T₀ W := inCone_of_reaches rV (.tail .refl ⟨0, st⟩)
          have ihW := ih _ ⟨0, st⟩ hW rW (.refl _) hp_ok t cA
          intro bs F hbs g cT U z hU ez lU hcone e zle ehi he
          set S := evalBase T₀ bs
          have hB := (t.succ.atOne g).step hU ez lU
          have hUV : Block (U ++ Product.attach (extendBy (D ++ [r]) A) S (slot U))
              (nextOf (firstLevel F (π + b)) z) :=
            ((hV.increment t).atOne g).step hU ez lU
          have dlay : InPlace (U ++ Product.attach (extendBy (D ++ [r]) A) S (slot U))
              (U ++ Product.attach (extendBy W A) S (slot U)) := by
            rw [extend_layer (V := D ++ [r]), extend_layer (V := W)]
            exact InPlace.layered hB (.upper hi eM (.refl _)) hV
          have hcone_W : InCone T₀ (U ++ Product.attach (extendBy W A) S (slot U)) :=
            inCone_of_inPlace hUV hcone dlay
          obtain ⟨prog, f_p, hok, hX, dX⟩ := ihW hbs g cT hU ez lU hcone_W zle ehi he
          exact ⟨prog, f_p, hok, hX, dlay.trans dX⟩
        · rcases lo.eq_or_lt with rfl | h4
          · obtain ⟨c, hD, rD⟩ := hV.prefix
            have hb : b = c * ω := hasRankRaw_unique hV.rank hD.first.rank
            have hne : stem ++ (D ++ [nodeRow 3 ((stem ++ D).length + 1)]) ≠ stem ++ D := by
              intro eq; have hlen := congrArg List.length eq; simp at hlen
            obtain ⟨R, step, w⟩ := reaches_step_of_ne rD hne
            have rD_cone : InCone T₀ D := inCone_of_reaches rV rD
            have ihD : CompCovExtend T₀ D c := ih R step hD rD_cone w
            have uD : Increment D c := hD.increment
            intro bs F hbs g cT U z hU ez lU hcone e zle ehi he
            set S := evalBase T₀ bs
            have hclose : Block (U ++ Product.attach (extendBy (D ++ [nodeRow 3 (slot D)]) A) S (slot U))
                (nextOf (firstLevel F (π + c * ω)) z) :=
              hb ▸ ((hV.increment t).atOne g).step hU ez lU
            have hclose_raw := hclose
            rw [extend_open, placed_first (arityPair (slot U) (slot (U ++ S (slot U)))) _ _ (show 0 < 2 by decide)] at hclose
            have hUV : Block (U ++ Product.attach (extendBy D A) S (slot U))
                (nextOf (firstLevel F (π + c)) z) :=
              ((uD t).atOne g).step hU ez lU
            rw [extend_open] at hUV
            have lseg : 0 < (Product.placed (arityPair (slot U) (slot (U ++ S (slot U)))) D
                (slot (U ++ Product.attach A S (slot U)))).length := by
              rw [Product.placed, List.length_append]
              exact Nat.add_pos_left (show 0 < 2 by decide) _
            obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV lseg (hb ▸ ehi)
            have heqseq : Product.sequence (U ++ Product.attach A S (slot U))
                (Product.placed (arityPair (slot U) (slot (U ++ S (slot U)))) D
                  (slot (U ++ Product.attach A S (slot U)))) (2 ^ (m + 1)) =
                U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) S (slot U) := by
              simpa only [extend_open] using extend_iter t.toFrames g.toSegment lU D (2 ^ (m + 1))
            have hseq' : Block (U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) S (slot U))
                (nextOf (firstLevel F (π + c * (2 ^ (m + 1) : ℕ))) z) :=
              ((uD.iter t (2 ^ (m + 1))).atOne g).step hU ez lU
            have hy : y = nextOf (firstLevel F (π + c * (2 ^ (m + 1) : ℕ))) z :=
              hasRankRaw_unique (heqseq ▸ hseq).rank hseq'.rank
            have dstep : InPlace (U ++ Product.attach (extendBy (D ++ [nodeRow 3 (slot D)]) A) S (slot U))
                (U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) S (slot U)) := by
              rw [extend_open, placed_first (arityPair (slot U) (slot (U ++ S (slot U)))) _ _ (show 0 < 2 by decide), ← heqseq]
              exact dclose
            have hcone_it : InCone T₀ (U ++ evalBase T₀ (.attach (extendIter D (2 ^ (m + 1)) p) bs) (slot U)) := by
              simp only [evalBase, extendIter_eval]
              exact inCone_of_inPlace hclose_raw hcone dstep
            have hD_ok := blockOk_of_inCone g₀ hD rD_cone
            obtain ⟨prog, f_p, hok, hX, dX⟩ :=
              compCovExtend_iter hD_ok uD ihD (2 ^ (m + 1)) hp_ok t cA hbs g cT hU ez lU hcone_it zle (hy ▸ ey) he
            simp only [evalBase, extendIter_eval] at dX
            exact ⟨prog, f_p, hok, hX, dstep.trans dX⟩
          · have big : 4 ≤ (stem ++ D).length + 1 := by simp
            obtain ⟨c, _⟩ := node_tags (pivot := 0) (U := []) (D := D) (by omega : 3 ≤ q) big
            obtain ⟨f, hq, rfl, eE, rf⟩ := rank_lim c hV.rank
            obtain ⟨_, hD, _⟩ := hV.prefix
            have hfit : q < (stem ++ D).length + 1 := fit
            have sm := fun m => later_calls (pivot := 0) Product.unit hD.root.valid hD.linked
              (by omega : 4 ≤ q) hfit big (m + 1)
            intro bs F hbs g cT U z hU ez lU hcone e zle ehi he
            set S := evalBase T₀ bs
            have hm_ex : ∃ m, e < nextOf (firstLevel F (π + f m)) z := by
              by_cases htop : ∃ m, f m = ⨆ k, f k
              · obtain ⟨m, hm⟩ := htop; exact ⟨m, hm.symm ▸ ehi⟩
              · have flt : ∀ m, f m < ⨆ k, f k := fun m => (Ordinal.le_iSup f m).lt_of_ne (fun h => htop ⟨m, h⟩)
                have hsup : nextOf (firstLevel F (π + ⨆ m, f m)) z = ⨆ m, nextOf (firstLevel F (π + f m)) z :=
                  shifted_sup g.normal g.eps π flt rfl z
                exact Ordinal.lt_iSup_iff.mp (hsup ▸ ehi)
            obtain ⟨m, hm⟩ := hm_ex
            obtain ⟨W, eqW, _, lkW⟩ := sm m (hq m) (eE m)
            have eEm : E (stem ++ (D ++ [nodeRow q ((stem ++ D).length + 1)])) (m + 1) = some (stem ++ W) := by
              rw [eE m, eqW]
            have st : rawStep (stem ++ (D ++ [nodeRow q ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
              simp only [rawStep, c, eEm]
            have hW : Block W (f m) := ⟨lkW, hV.root.child st, eqW ▸ rf m⟩
            have rW : InCone T₀ W := inCone_of_reaches rV (.tail .refl ⟨m, st⟩)
            have hB := (t.succ.atOne g).step hU ez lU
            have hUV : Block (U ++ Product.attach (extendBy (D ++ [nodeRow q ((stem ++ D).length + 1)]) A) S (slot U))
                (nextOf (firstLevel F (π + ⨆ k, f k)) z) :=
              ((hV.increment t).atOne g).step hU ez lU
            have hslot : (stem ++ D).length + 1 = slot D := rfl
            have dnode : InPlace (D ++ [nodeRow q ((stem ++ D).length + 1)]) W := by
              rw [hslot] at eEm fit ⊢
              exact .node (by omega) fit eEm (.refl _)
            have dlay : InPlace (U ++ Product.attach (extendBy (D ++ [nodeRow q ((stem ++ D).length + 1)]) A) S (slot U))
                (U ++ Product.attach (extendBy W A) S (slot U)) := by
              rw [extend_layer (V := D ++ [nodeRow q ((stem ++ D).length + 1)]), extend_layer (V := W)]
              exact InPlace.layered hB dnode hV
            have hcone_W : InCone T₀ (U ++ Product.attach (extendBy W A) S (slot U)) :=
              inCone_of_inPlace hUV hcone dlay
            obtain ⟨prog, f_p, hok, hX, dX⟩ := ih _ ⟨m, st⟩ hW rW (.refl _) hp_ok t cA hbs g cT hU ez lU hcone_W zle hm he
            exact ⟨prog, f_p, hok, hX, dlay.trans dX⟩

theorem compCovPos_atBlock {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {V : Pat} {b : O} (hV : Block V b) (rV : InCone T₀ V) :
    CompCovPos T₀ (.extend V .zero) b := by
  have h := compCovPos_extend_acc g₀ (raw_calls_accessible hV.rank) hV rV (.refl _)
    (p := .zero) ⟨0, rfl⟩ position_zero (compCovPos_zero g₀)
  rwa [zero_add] at h

/-- `largeRows` (`BaseSpec.large`) preserves `CompCoversBase`. -/
theorem compCoversBase_large {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    {b : BaseSpec} {F : O → O}
    (hb_ok : ∃ f, baseOk T₀ f b = true)
    (g : Jumps (evalBase T₀ b) F) (cT : CompCoversBase T₀ b F) :
    CompCoversBase T₀ (.large b) (largeOn F) := by
  intro U z hU ez lU hcone e zle ehi he
  set S := evalBase T₀ b
  have hclose : Block (closeAt U (movePosition S (slot U))) (nextOf (largeOn F) z) := by
    rw [← cap_eq]; exact g.large.step hU ez lU
  have hU_lg : Block (U ++ largeRows S (slot U)) (nextOf (largeOn F) z) :=
    g.large.step hU ez lU
  have hUV : Block (U ++ movePosition S (slot U)) (Decreasing.ascend (firstLevel F) z) :=
    g.self_position hU ez lU
  obtain ⟨m, y, ey, hseq, dclose⟩ :=
    close_find hclose hUV (g.toSegment.movePosition.pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => (Decreasing.ascend (firstLevel F))^[k] z
  have hfseq : ∀ k, Block (Product.sequence U (movePosition S (slot U)) k) (f k) :=
    fun k => g.axis_copies hU ez lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := rfl
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (movePosition S (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := by
    cases k with
    | zero => exact ez
    | succ i =>
      rw [show f (i + 1) = Decreasing.ascend (firstLevel F) (f i) from Function.iterate_succ_apply' ..]
      exact (by_position g.normal g.eps).ascend_eps (fun _ => g.eps.atLevel g.normal _ _) _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ largeRows S (slot U)) (Uk ++ movePosition S (slot Uk)) := by
    rw [largeRows, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← g.toSegment.movePosition.repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have g4 := slot_gt lUk
  have hp : slot Uk < slot (Uk ++ Product.attach pairAt S (slot Uk)) := by
    rw [slot_add]; exact Nat.lt_add_of_pos_right ((pair_frame.attach g.toSegment).pos g4)
  have hq : slot (Uk ++ Product.attach pairAt S (slot Uk)) <
      slot (Uk ++ Product.attach (atBlock []) S (slot Uk)) := by
    rw [atBlock, extend_open, slot_add (_ ++ _)]
    exact Nat.lt_add_of_pos_right (by simp [Product.placed, arityPair])
  have hb := (Product.unit.position.atOne g).step hUk eUk lUk
  have hw := (hUk.position.atOne g).step hUk eUk lUk
  have hu : Root (lay (slot (Uk ++ Product.attach pairAt S (slot Uk)) - 3)
      (Uk ++ Product.attach (atBlock []) S (slot Uk)) Uk) := by
    rw [← pos_lay]; exact hw.root
  have hM := (read_M hUk.root.valid hb.root.valid lUk hp hq hu).2
  have eqMove : Uk ++ movePosition S (slot Uk) =
      (Uk ++ Product.attach (atBlock []) S (slot Uk)) ++
        [readAt (slot Uk) (slot (Uk ++ Product.attach pairAt S (slot Uk)))
          (slot (Uk ++ Product.attach (atBlock []) S (slot Uk)))] := by
    rw [movePosition, slot_add, slot_add]; simp only [List.append_assoc]
  have dself : InPlace (Uk ++ movePosition S (slot Uk))
      (Uk ++ Product.attach (atBlock Uk) S (slot Uk)) := by
    rw [eqMove]
    refine .upper (readAt_upper g4 hp hq) ?_ (.refl _)
    rw [← List.append_assoc, hM, pos_lay]
  have hcone_att : InCone T₀ (Uk ++ Product.attach (atBlock Uk) S (slot Uk)) :=
    inCone_of_inPlace hU_lg hcone (dstep.trans dself)
  have hcone_Uk : InCone T₀ Uk :=
    inCone_prefix g₀ (List.prefix_append Uk (Product.attach (atBlock Uk) S (slot Uk))) hcone_att
  have hfk1_eq : f (k + 1) = nextOf (firstLevel F (f k)) (f k) := by
    rw [show f (k + 1) = Decreasing.ascend (firstLevel F) (f k) from Function.iterate_succ_apply' ..]
    rfl
  obtain ⟨prog, f_rest, hprog_ok, hX, dX⟩ :=
    compCovPos_atBlock g₀ hUk hcone_Uk hb_ok g cT hUk eUk lUk hcone_att hfk (hfk1_eq ▸ hfk1) he
  obtain ⟨f_b, hf_b⟩ := hb_ok
  refine ⟨.move b k :: prog, max f_b f_rest, ?_, hX, dstep.trans (dself.trans dX)⟩
  rw [progOk, List.all_cons, Bool.and_eq_true_iff]
  exact ⟨baseOk_mono (le_max_left _ _) hf_b, progOk_mono (le_max_right _ _) hprog_ok⟩

/-- Syntactic representation of `lifted T₀ n`. -/
def liftedSpec : ℕ → BaseSpec
  | 0 => .base
  | n + 1 => .large (liftedSpec n)

theorem liftedSpec_eval (T₀ : ℕ → Pat) : ∀ n, evalBase T₀ (liftedSpec n) = lifted T₀ n
  | 0 => rfl
  | n + 1 => by
    rw [liftedSpec, evalBase, liftedSpec_eval T₀ n,
      show lifted T₀ (n + 1) = largeRows (lifted T₀ n) from Function.iterate_succ_apply' ..]

theorem liftedSpec_ok (T₀ : ℕ → Pat) : ∀ n, baseOk T₀ 0 (liftedSpec n) = true
  | 0 => rfl
  | n + 1 => liftedSpec_ok T₀ n

theorem compCoversBase_lifted {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    (cT : CompCoversBase T₀ .base F₀) :
    ∀ n, CompCoversBase T₀ (liftedSpec n) (stage F₀ n)
  | 0 => cT
  | n + 1 => by
    rw [stage_succ, liftedSpec]
    have gn : Jumps (evalBase T₀ (liftedSpec n)) (stage F₀ n) := by
      rw [liftedSpec_eval]; exact support g₀ n
    exact compCoversBase_large g₀ ⟨0, liftedSpec_ok T₀ n⟩ gn (compCoversBase_lifted g₀ cT n)

/-- **Every number is reached**: for any supported base
`Jumps T₀ F₀` satisfying `CompCoversBase T₀ .base F₀`, every epsilon number
`e ∈ [coreBound, height F₀)` is realized by `aboveCoreTab T₀`. -/
theorem aboveCoreTab_complete {T₀ : ℕ → Pat} {F₀ : O → O} (g₀ : Jumps T₀ F₀)
    (cT : CompCoversBase T₀ .base F₀) {e : O} (lo : coreBound ≤ e) (hi : e < height F₀)
    (he : (ω : O) ^ e = e) : ∃ k, Block (aboveCoreTab T₀ k) e := by
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hi
  have gn : Jumps (evalBase T₀ (liftedSpec n)) (stage F₀ n) := by
    rw [liftedSpec_eval]; exact support g₀ n
  have hcov := compCoversBase_large g₀ ⟨0, liftedSpec_ok T₀ n⟩ gn (compCoversBase_lifted g₀ cT n)
  have hceil : factorRows ++ evalBase T₀ (.large (liftedSpec n)) (slot factorRows) =
      ceilingRows T₀ n := by
    rw [evalBase, liftedSpec_eval]; rfl
  have hcone : InCone T₀ (factorRows ++ evalBase T₀ (.large (liftedSpec n)) (slot factorRows)) := by
    rw [hceil]; exact ⟨n, stem_root T₀ n⟩
  obtain ⟨prog, f_prog, hprog_ok, hX, dX⟩ := hcov factor_block core_power (by decide) hcone lo hn he
  rw [hceil] at dX
  have hreach : Reaches (family T₀ n) (stem ++ Product.advance (runProg T₀ prog)) :=
    (stem_root T₀ n).trans (InPlace.reaches dX (ceiling_block (support g₀ n)))
  obtain ⟨f_end, hf_end⟩ := endpointE_halts g₀ hreach
  obtain ⟨f_dec, c, hdec⟩ := decodeProg_onto prog
  let f := max f_dec (max f_prog f_end)
  refine ⟨Nat.pair f c, ?_⟩
  unfold aboveCoreTab
  rw [Nat.unpair_pair]
  dsimp only
  rw [hdec f (le_max_left _ _)]
  have hcond : (progOk T₀ f prog &&
      (endpointE T₀ f (stem ++ Product.advance (runProg T₀ prog))).isSome) = true := by
    rw [Bool.and_eq_true_iff]
    exact ⟨progOk_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hprog_ok,
      hf_end f (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  rw [if_pos hcond]
  exact hX


/-- **The table of the chain.** Every entry is a block of epsilon rank whose ε-jump lies in the cone, and every epsilon number from C on and below H is the rank of an entry. -/
theorem epsTab_all : AtomsOk epsStep (aboveCoreTab epsStep) ∧
    ∀ a, coreBound ≤ ε_ a → ε_ a < height εF → ∃ k, Block (aboveCoreTab epsStep k) (ε_ a) :=
  ⟨aboveCoreTab_ok epsilon_jump, fun a lo hi =>
    aboveCoreTab_complete epsilon_jump compCoversBase_eps lo hi (omega0_opow_epsilon a)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.aboveCoreTab_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.epsTab_all
