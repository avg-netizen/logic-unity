import LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks
/-!
# CROSS-ROOT: starting tapes for index runs, from C on

A *starting tape* W has rank ε_d, and the tape `W ++ feed epsStep (slot W)` is in the cone. From it every ε_a with d ≤ a < d+ε_d is reached by one index run.
* **`spine_above`**: for every epsilon number ε_a with C ≤ ε_a < H there is a starting tape W of rank ε_d with d ≤ a < d+ε_d.

The induction is the one of `GeminiCrossRootEpsBlocks` (`coversBase_large` and what it uses, by Gemini), copied with another conclusion: there the last epsilon block is kept, here the tape before the last index run. Existence only; nothing is said about epsilon numbers below C.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.JumpChain
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure RawAffineTransient
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Alexander313.Carlson (coreBound)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)


theorem offset_eps (d : O) : offset εF (ε_ d) = d+1 := by
  have h := offset_spec epsilon_jump.normal (ε_ d)
  refine le_antisymm (h.2 (epsilon_jump.normal.strictMono (Order.lt_add_one_iff.mpr le_rfl))) ?_
  exact Order.add_one_le_iff.mpr (epsilon_jump.normal.strictMono.lt_iff_lt.mp h.1)
/-- The values from ε_d on. -/
theorem fromBase_eps (d x : O) : fromBase εF (ε_ d) x = ε_ (d+x) := by
  rcases eq_or_ne x 0 with rfl|h
  · rw [fromBase,pre_zero,add_zero]
  · obtain ⟨y,rfl⟩ := one_add_form h
    rw [fromBase,pre_add,offset_eps,add_assoc]

/-- Below `V` there is, in place, a starting tape for the epsilon number `e`. -/
def Good (V : Pat) (e : O) : Prop := ∀ a, e = ε_ a → ∃ W d, Block W (ε_ d) ∧ d ≤ a ∧ a < d+ε_ d ∧ InPlace V (W ++ feed epsStep (slot W))
theorem hG {V V' : Pat} {e : O} (d : InPlace V V') (h : Good V' e) : Good V e := fun a q => by
  obtain ⟨W,c,b,l,r,p⟩ := h a q
  exact ⟨W,c,b,l,r,d.trans p⟩

def CoversBase (T : ℕ → Pat) (F : O → O) : Prop :=
  ∀ ⦃U : Pat⦄ ⦃z : O⦄, Block U z → (ω : O) ^ z = z → 0 < U.length →
    ∀ ⦃e : O⦄, z ≤ e → e < nextOf F z → (ω : O) ^ e = e → Good (U ++ T (slot U)) e
/-- The base step itself, or a step that has the property. -/
def Adm (T : ℕ → Pat) (F : O → O) : Prop := CoversBase T F ∨ (T = epsStep ∧ F = εF)

private theorem reaches_step_of_ne {A B : Pat} (h : Reaches A B) (hne : A ≠ B) :
    ∃ R, StepR rawStep R A ∧ Reaches R B := by
  cases h with
  | refl => exact absurd rfl hne
  | tail w step => exact ⟨_, step, w⟩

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

theorem coversBase_upgrade {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (cT : Adm T F) :
    CoversBase (Product.upgrade T) (deriv F) := by
  intro U z hU ez lU e zle ehi he
  have adv := fromBase_adv g ez
  have h0 : Block U (fromBase F z 0) := by rwa [fromBase, pre_zero]
  have hclose : Block (closeAt U (feed T (slot U))) (nextOf (deriv F) z) := by
    rw [← cap_eq]; exact g.derivative.step hU ez lU
  have hUV : Block (U ++ feed T (slot U)) (fromBase F z (0 + fromBase F z 0)) :=
    adv.feed_rank h0 lU
  obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV (g.toSegment.feed.pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => fromBase F z (walkIndex (fromBase F z) 0 k)
  have hfseq : ∀ k, Block (Product.sequence U (feed T (slot U)) k) (f k) :=
    fun k => adv.feeds h0 lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := by simp [f, walkIndex, fromBase, pre_zero]
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (feed T (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := pre_eps ez (fun _ => g.eps _) _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ Product.upgrade T (slot U)) (Uk ++ feed T (slot Uk)) := by
    rw [Product.upgrade, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← g.toSegment.feed.repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have advk := fromBase_adv g eUk
  have hk0 : Block Uk (fromBase F (f k) 0) := by rwa [fromBase, pre_zero]
  have hstep1 : Block (Uk ++ feed T (slot Uk)) (f (k + 1)) := by
    rw [← g.toSegment.feed.repeat_step lU k]; exact hfseq (k + 1)
  have hstep2 : Block (Uk ++ feed T (slot Uk)) (fromBase F (f k) (f k)) := by
    have := advk.feed_rank hk0 lUk
    rwa [zero_add, fromBase, pre_zero] at this
  have hfk1_eq : f (k + 1) = fromBase F (f k) (f k) := hasRankRaw_unique hstep1.rank hstep2.rank
  rcases cT with cT|⟨rfl,rfl⟩
  swap
  · obtain ⟨d,hd⟩ := eps_index eUk
    refine hG dstep fun a ha => ⟨Uk,d,hd ▸ hUk,?_,?_,.refl _⟩
    · rw [hd,ha] at hfk; exact epsilon_jump.normal.strictMono.le_iff_le.mp hfk
    · rw [hfk1_eq,hd,fromBase_eps,ha] at hfk1; exact epsilon_jump.normal.strictMono.lt_iff_lt.mp hfk1
  obtain ⟨β, hβ1, hβ2⟩ := floor_exists (x := e) advk.normal (by rw [fromBase, pre_zero]; exact hfk)
  have hβlt : β < f k := advk.normal.strictMono.lt_iff_lt.mp (hβ1.trans_lt (hfk1_eq ▸ hfk1))
  obtain ⟨ds, hds⟩ := digits_exist hUk hβlt
  obtain ⟨hW, dW⟩ := hds.spare advk hk0 lUk hUk
  rw [zero_add] at hW
  set W := emitDigits T Uk ds
  have eW : (ω : O) ^ fromBase F (f k) β = fromBase F (f k) β := pre_eps eUk (fun _ => g.eps _) β
  have lW : 0 < W.length := lUk.trans_le (digit_prefix T Uk ds).length_le
  have hnext : fromBase F (f k) (β + 1) = nextOf F (fromBase F (f k) β) :=
    hasRankRaw_unique (advk.step hW lW).rank (g.step hW eW lW).rank
  exact hG (dstep.trans ((fed_inplace g hUk eUk lUk (.refl _)).trans dW)) (cT hW eW lW hβ1 (hnext ▸ hβ2) he)

/-- A position frame `A` at ordinal `π` preserves `CoversBase`. -/
def CovPos (A : ℕ → ℕ → Pat) (π : O) : Prop :=
  ∀ ⦃T : ℕ → Pat⦄ ⦃F : O → O⦄, Jumps T F → Adm T F →
    CoversBase (Product.attach A T) (firstLevel F π)

theorem attach_pairAt_eq_upgrade (T : ℕ → Pat) : Product.attach pairAt T = Product.upgrade T := by
  funext j
  rw [Product.attach, pairAt, upgrade_eq]

theorem covPos_zero : CovPos pairAt 0 := by
  intro T F g cT U z hU ez lU e zle ehi he
  have hnxt : nextOf (firstLevel F 0) z = nextOf (deriv F) z := by
    have h1 := (position_zero.atOne g).step hU ez lU
    have h2 := g.derivative.step hU ez lU
    rw [attach_pairAt_eq_upgrade] at h1
    exact hasRankRaw_unique h1.rank h2.rank
  rw [attach_pairAt_eq_upgrade]
  exact coversBase_upgrade g cT hU ez lU zle (hnxt ▸ ehi) he

/-- Helper: `CovCoeff A π V b` states that inscribing `V` preserves `CoversBase`. -/
def CovCoeff (A : ℕ → ℕ → Pat) (π : O) (V : Pat) (b : O) : Prop :=
  ∀ ⦃T : ℕ → Pat⦄ ⦃F : O → O⦄, Jumps T F → Adm T F →
    CoversBase (inscribe A V T) (level π F b)

private theorem covCoeff_iter {A : ℕ → ℕ → Pat} {π b : O} {V : Pat}
    (u : Coefficient A π V b) (cu : CovCoeff A π V b) :
    ∀ (n : ℕ) ⦃T : ℕ → Pat⦄ ⦃F : O → O⦄, Jumps T F → Adm T F →
      CoversBase ((inscribe A V)^[n+1] T) (level π F (b * ((n+1:ℕ) : O)))
  | 0, T, F, g, cT => by
    simpa only [Nat.zero_add, Nat.cast_one, mul_one, Function.iterate_one] using cu g cT
  | n + 1, T, F, g, cT => by
    have ih := covCoeff_iter u cu n g cT
    have gn := u.iter g (n+1)
    have step := cu gn (.inl ih)
    rw [level_rebase g.normal g.eps] at step
    rw [Function.iterate_succ_apply', Nat.cast_succ (n+1), mul_add_one]
    exact step

private theorem covPos_coeff_acc {A : ℕ → ℕ → Pat} {π : O}
    (t : Position A π) (cA : CovPos A π) :
    ∀ {P : Pat}, Acc (StepR rawStep) P →
      ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem ++ V) → CovCoeff A π V b := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro V b hV rPV
    cases rPV with
    | tail r step => exact ih _ step hV r
    | refl =>
      intro T F g cT
      rcases nil_or_last V with rfl | ⟨D, r, rfl⟩
      · have hb : b = 1 := hasRankRaw_unique hV.rank Product.unit.rank
        subst hb
        have heq : inscribe A [] T = Product.attach A T := by
          funext j; simp [inscribe, writeAt, Product.attach, Product.placed, relabel]
        rw [heq]
        exact cA g cT
      · have v := hV.root.valid
        rw [← List.append_assoc] at v
        rcases Form.view (rowAt_last v) (hV.linked r (by simp)) with hi | ⟨p, lo, fit, rfl⟩
        · obtain ⟨g0, _, sm⟩ := upper_calls (pivot := 0) Product.unit hV hi
          obtain ⟨Q, eM, rQ⟩ := rank_m g0 hV.rank
          obtain ⟨W, rfl, _, lkW⟩ := sm Q eM
          have st : rawStep (stem ++ (D ++ [r])) 0 = some (stem ++ W) := by
            simp [rawStep, g0, eM]
          have hW : Block W b := ⟨lkW, hV.root.child st, rQ⟩
          have ihW := ih _ ⟨0, st⟩ hW (.refl _) g cT
          intro U z hU ez lU e zle ehi he
          have dX := ihW hU ez lU zle ehi he
          have hB := (t.atOne g).step hU ez lU
          have dlay : InPlace (U ++ inscribe A (D ++ [r]) T (slot U))
              (U ++ inscribe A W T (slot U)) := by
            rw [inscribe_layer, inscribe_layer]
            exact InPlace.layered hB (.upper hi eM (.refl _)) hV
          exact hG dlay dX
        · rcases lo.eq_or_lt with rfl | h4
          · obtain ⟨c, hD, rD⟩ := hV.prefix
            have hb : b = c * ω := hasRankRaw_unique hV.rank hD.first.rank
            have hne : stem ++ (D ++ [nodeRow 3 ((stem ++ D).length + 1)]) ≠ stem ++ D := by
              intro eq; have hlen := congrArg List.length eq; simp at hlen
            obtain ⟨R, step, w⟩ := reaches_step_of_ne rD hne
            have ihD : CovCoeff A π D c := ih R step hD w
            have uD : Coefficient A π D c := t.coefficient hD
            intro U z hU ez lU e zle ehi he
            have hclose : Block (U ++ inscribe A (D ++ [nodeRow 3 (slot D)]) T (slot U))
                (nextOf (level π F (c * ω)) z) :=
              hb ▸ (t.coefficient hV g).step hU ez lU
            rw [inscribe_open, placed_first _ _ _ (t.toFrames.pos _ _)] at hclose
            have hUV : Block (U ++ inscribe A D T (slot U)) (nextOf (level π F c) z) :=
              (uD g).step hU ez lU
            rw [inscribe_open] at hUV
            have lseg : 0 < (Product.placed (A (slot U)) D (slot (U ++ T (slot U)))).length := by
              rw [Product.placed, List.length_append]
              exact Nat.add_pos_left (t.toFrames.pos _ _) _
            obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV lseg (hb ▸ ehi)
            have heqseq : Product.sequence (U ++ T (slot U))
                (Product.placed (A (slot U)) D (slot (U ++ T (slot U)))) (2 ^ (m + 1)) =
                U ++ ((inscribe A D)^[2 ^ (m + 1)] T) (slot U) :=
              inscribe_iter t.toFrames g.toSegment lU D (2 ^ (m + 1))
            have hseq' : Block (U ++ ((inscribe A D)^[2 ^ (m + 1)] T) (slot U))
                (nextOf (level π F (c * (2 ^ (m + 1) : ℕ))) z) :=
              (uD.iter g (2 ^ (m + 1))).step hU ez lU
            have hy : y = nextOf (level π F (c * (2 ^ (m + 1) : ℕ))) z :=
              hasRankRaw_unique (heqseq ▸ hseq).rank hseq'.rank
            obtain ⟨q,hq⟩ : ∃ q, 2 ^ (m + 1) = q + 1 := ⟨2 ^ (m + 1) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
            have it := covCoeff_iter uD ihD q g cT
            rw [← hq] at it
            have dX := it hU ez lU zle (hy ▸ ey) he
            have dstep : InPlace (U ++ inscribe A (D ++ [nodeRow 3 (slot D)]) T (slot U))
                (U ++ ((inscribe A D)^[2 ^ (m + 1)] T) (slot U)) := by
              rw [inscribe_open, placed_first _ _ _ (t.toFrames.pos _ _), ← heqseq]
              exact dclose
            exact hG dstep dX
          · have big : 4 ≤ (stem ++ D).length + 1 := by simp
            obtain ⟨c, _⟩ := node_tags (pivot := 0) (U := []) (D := D) (by omega : 3 ≤ p) big
            obtain ⟨f, q, rfl, eE, rf⟩ := rank_lim c hV.rank
            obtain ⟨_, hD, _⟩ := hV.prefix
            have hfit : p < (stem ++ D).length + 1 := fit
            have sm := fun m => later_calls (pivot := 0) Product.unit hD.root.valid hD.linked
              (by omega : 4 ≤ p) hfit big (m + 1)
            intro U z hU ez lU e zle ehi he
            have hm_ex : ∃ m, e < nextOf (level π F (f m)) z := by
              by_cases htop : ∃ m, f m = ⨆ k, f k
              · obtain ⟨m, hm⟩ := htop; exact ⟨m, hm.symm ▸ ehi⟩
              · have flt : ∀ m, f m < ⨆ k, f k := fun m => (Ordinal.le_iSup f m).lt_of_ne (fun h => htop ⟨m, h⟩)
                have hsup : nextOf (level π F (⨆ m, f m)) z = ⨆ m, nextOf (level π F (f m)) z :=
                  (by_coefficient g.normal g.eps π).sup flt rfl z
                exact Ordinal.lt_iSup_iff.mp (hsup ▸ ehi)
            obtain ⟨m, hm⟩ := hm_ex
            obtain ⟨W, eqW, _, lkW⟩ := sm m (q m) (eE m)
            have eEm : E (stem ++ (D ++ [nodeRow p ((stem ++ D).length + 1)])) (m + 1) = some (stem ++ W) := by
              rw [eE m, eqW]
            have st : rawStep (stem ++ (D ++ [nodeRow p ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
              simp only [rawStep, c, eEm]
            have hW : Block W (f m) := ⟨lkW, hV.root.child st, eqW ▸ rf m⟩
            have dX := ih _ ⟨m, st⟩ hW (.refl _) g cT hU ez lU zle hm he
            have hB := (t.atOne g).step hU ez lU
            have hslot : (stem ++ D).length + 1 = slot D := rfl
            have dnode : InPlace (D ++ [nodeRow p ((stem ++ D).length + 1)]) W := by
              rw [hslot] at eEm fit ⊢
              exact .node (by omega) fit eEm (.refl _)
            have dlay : InPlace (U ++ inscribe A (D ++ [nodeRow p ((stem ++ D).length + 1)]) T (slot U))
                (U ++ inscribe A W T (slot U)) := by
              rw [inscribe_layer, inscribe_layer]
              exact InPlace.layered hB dnode hV
            exact hG dlay dX

theorem covPos_coeff {A : ℕ → ℕ → Pat} {π b : O} {V : Pat}
    (t : Position A π) (cA : CovPos A π) (hV : Block V b) : CovCoeff A π V b :=
  covPos_coeff_acc t cA (raw_calls_accessible hV.rank) hV (.refl _)

theorem covPos_succ {A : ℕ → ℕ → Pat} {π : O} (t : Position A π) (cA : CovPos A π) :
    CovPos (extendBy [] A) (π + 1) := by
  intro T F g cT U z hU ez lU e zle ehi he
  have hclose : Block (closeAt U (Product.withReader A T (slot U))) (nextOf (firstLevel F (π + 1)) z) := by
    rw [← cap_eq, ← extend_eq]
    exact (t.succ.atOne g).step hU ez lU
  have hUV : Block (U ++ Product.withReader A T (slot U)) (sliding π F z) := t.read g hU ez lU
  obtain ⟨m, y, ey, hseq, dclose⟩ :=
    close_find hclose hUV ((t.toFrames.reader g.toSegment).pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => (sliding π F)^[k] z
  have hfseq : ∀ k, Block (Product.sequence U (Product.withReader A T (slot U)) k) (f k) :=
    fun k => t.copies g hU ez lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := rfl
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (Product.withReader A T (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := by
    cases k with
    | zero => exact ez
    | succ i => rw [show f (i + 1) = sliding π F (f i) from Function.iterate_succ_apply' ..]; exact sliding_eps g.normal g.eps _ _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ Product.attach (extendBy [] A) T (slot U))
      (Uk ++ Product.withReader A T (slot Uk)) := by
    rw [extend_eq, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← (t.toFrames.reader g.toSegment).repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have g4 := slot_gt lUk
  have hp : slot Uk < slot (Uk ++ T (slot Uk)) := by
    rw [slot_add]; exact Nat.lt_add_of_pos_right (g.pos g4)
  have hq : slot (Uk ++ T (slot Uk)) < slot (Uk ++ Product.attach A T (slot Uk)) := by
    rw [slot_add, slot_add, Product.attach, List.length_append, ← Nat.add_assoc]
    exact Nat.lt_add_of_pos_right (t.toFrames.pos _ _)
  have hb := (t.atOne g).step hUk eUk lUk
  have hw := (t.coefficient hUk g).step hUk eUk lUk
  have hu : Root (lay (slot (Uk ++ T (slot Uk)) - 3) (Uk ++ Product.attach A T (slot Uk)) Uk) := by
    rw [← coef_lay]; exact hw.root
  have hM := (read_M hUk.root.valid hb.root.valid lUk hp hq hu).2
  have dread : InPlace (Uk ++ Product.withReader A T (slot Uk))
      (Uk ++ inscribe A Uk T (slot Uk)) := by
    rw [reader_eq]
    refine .upper (readAt_upper g4 hp hq) ?_ (.refl _)
    simpa only [List.append_assoc, coef_lay] using hM
  have hfk1_eq : f (k + 1) = nextOf (level π F (f k)) (f k) := by
    rw [show f (k + 1) = sliding π F (f k) from Function.iterate_succ_apply' ..]
    rfl
  have dX := covPos_coeff t cA hUk g cT hUk eUk lUk hfk (hfk1_eq ▸ hfk1) he
  exact hG (dstep.trans dread) dX

/-- Helper: `CovExtend V b` states that `extendBy V` preserves `CovPos`. -/
def CovExtend (V : Pat) (b : O) : Prop :=
  ∀ ⦃A : ℕ → ℕ → Pat⦄ ⦃π : O⦄, Position A π → CovPos A π → CovPos (extendBy V A) (π + b)

private theorem covExtend_iter {V : Pat} {b : O} (u : Increment V b) (cu : CovExtend V b) :
    ∀ (n : ℕ) ⦃A : ℕ → ℕ → Pat⦄ ⦃π : O⦄, Position A π → CovPos A π →
      CovPos ((extendBy V)^[n] A) (π + b * (n : O))
  | 0, A, π, _, cA => by simpa using cA
  | n + 1, A, π, t, cA => by
    rw [Function.iterate_succ_apply', Nat.cast_succ, mul_add_one, ← add_assoc]
    exact cu (u.iter t n) (covExtend_iter u cu n t cA)

private theorem covPos_extend_acc :
    ∀ {P : Pat}, Acc (StepR rawStep) P →
      ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem ++ V) → CovExtend V b := by
  intro P acc
  induction acc with
  | intro P _ ih =>
    intro V b hV rPV
    cases rPV with
    | tail r step => exact ih _ step hV r
    | refl =>
      intro A π t cA
      rcases nil_or_last V with rfl | ⟨D, r, rfl⟩
      · have hb : b = 1 := hasRankRaw_unique hV.rank Product.unit.rank
        subst hb
        exact covPos_succ t cA
      · have v := hV.root.valid
        rw [← List.append_assoc] at v
        rcases Form.view (rowAt_last v) (hV.linked r (by simp)) with hi | ⟨p, lo, fit, rfl⟩
        · obtain ⟨g0, _, sm⟩ := upper_calls (pivot := 0) Product.unit hV hi
          obtain ⟨Q, eM, rQ⟩ := rank_m g0 hV.rank
          obtain ⟨W, rfl, _, lkW⟩ := sm Q eM
          have st : rawStep (stem ++ (D ++ [r])) 0 = some (stem ++ W) := by
            simp [rawStep, g0, eM]
          have hW : Block W b := ⟨lkW, hV.root.child st, rQ⟩
          have ihW := ih _ ⟨0, st⟩ hW (.refl _) t cA
          intro T F g cT U z hU ez lU e zle ehi he
          have dX := ihW g cT hU ez lU zle ehi he
          have hB := (t.succ.atOne g).step hU ez lU
          have dlay : InPlace (U ++ Product.attach (extendBy (D ++ [r]) A) T (slot U))
              (U ++ Product.attach (extendBy W A) T (slot U)) := by
            rw [extend_layer (V := D ++ [r]), extend_layer (V := W)]
            exact InPlace.layered hB (.upper hi eM (.refl _)) hV
          exact hG dlay dX
        · rcases lo.eq_or_lt with rfl | h4
          · obtain ⟨c, hD, rD⟩ := hV.prefix
            have hb : b = c * ω := hasRankRaw_unique hV.rank hD.first.rank
            have hne : stem ++ (D ++ [nodeRow 3 ((stem ++ D).length + 1)]) ≠ stem ++ D := by
              intro eq; have hlen := congrArg List.length eq; simp at hlen
            obtain ⟨R, step, w⟩ := reaches_step_of_ne rD hne
            have ihD : CovExtend D c := ih R step hD w
            have uD : Increment D c := hD.increment
            intro T F g cT U z hU ez lU e zle ehi he
            have hclose : Block (U ++ Product.attach (extendBy (D ++ [nodeRow 3 (slot D)]) A) T (slot U))
                (nextOf (firstLevel F (π + c * ω)) z) :=
              hb ▸ ((hV.increment t).atOne g).step hU ez lU
            rw [extend_open, placed_first (arityPair (slot U) (slot (U ++ T (slot U)))) _ _ (show 0 < 2 by decide)] at hclose
            have hUV : Block (U ++ Product.attach (extendBy D A) T (slot U))
                (nextOf (firstLevel F (π + c)) z) :=
              ((uD t).atOne g).step hU ez lU
            rw [extend_open] at hUV
            have lseg : 0 < (Product.placed (arityPair (slot U) (slot (U ++ T (slot U)))) D
                (slot (U ++ Product.attach A T (slot U)))).length := by
              rw [Product.placed, List.length_append]
              exact Nat.add_pos_left (show 0 < 2 by decide) _
            obtain ⟨m, y, ey, hseq, dclose⟩ := close_find hclose hUV lseg (hb ▸ ehi)
            have heqseq : Product.sequence (U ++ Product.attach A T (slot U))
                (Product.placed (arityPair (slot U) (slot (U ++ T (slot U)))) D
                  (slot (U ++ Product.attach A T (slot U)))) (2 ^ (m + 1)) =
                U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) T (slot U) := by
              simpa only [extend_open] using extend_iter t.toFrames g.toSegment lU D (2 ^ (m + 1))
            have hseq' : Block (U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) T (slot U))
                (nextOf (firstLevel F (π + c * (2 ^ (m + 1) : ℕ))) z) :=
              ((uD.iter t (2 ^ (m + 1))).atOne g).step hU ez lU
            have hy : y = nextOf (firstLevel F (π + c * (2 ^ (m + 1) : ℕ))) z :=
              hasRankRaw_unique (heqseq ▸ hseq).rank hseq'.rank
            have dX := covExtend_iter uD ihD (2 ^ (m + 1)) t cA g cT hU ez lU zle (hy ▸ ey) he
            have dstep : InPlace (U ++ Product.attach (extendBy (D ++ [nodeRow 3 (slot D)]) A) T (slot U))
                (U ++ Product.attach ((extendBy D)^[2 ^ (m + 1)] A) T (slot U)) := by
              rw [extend_open, placed_first (arityPair (slot U) (slot (U ++ T (slot U)))) _ _ (show 0 < 2 by decide), ← heqseq]
              exact dclose
            exact hG dstep dX
          · have big : 4 ≤ (stem ++ D).length + 1 := by simp
            obtain ⟨c, _⟩ := node_tags (pivot := 0) (U := []) (D := D) (by omega : 3 ≤ p) big
            obtain ⟨f, q, rfl, eE, rf⟩ := rank_lim c hV.rank
            obtain ⟨_, hD, _⟩ := hV.prefix
            have hfit : p < (stem ++ D).length + 1 := fit
            have sm := fun m => later_calls (pivot := 0) Product.unit hD.root.valid hD.linked
              (by omega : 4 ≤ p) hfit big (m + 1)
            intro T F g cT U z hU ez lU e zle ehi he
            have hm_ex : ∃ m, e < nextOf (firstLevel F (π + f m)) z := by
              by_cases htop : ∃ m, f m = ⨆ k, f k
              · obtain ⟨m, hm⟩ := htop; exact ⟨m, hm.symm ▸ ehi⟩
              · have flt : ∀ m, f m < ⨆ k, f k := fun m => (Ordinal.le_iSup f m).lt_of_ne (fun h => htop ⟨m, h⟩)
                have hsup : nextOf (firstLevel F (π + ⨆ m, f m)) z = ⨆ m, nextOf (firstLevel F (π + f m)) z :=
                  shifted_sup g.normal g.eps π flt rfl z
                exact Ordinal.lt_iSup_iff.mp (hsup ▸ ehi)
            obtain ⟨m, hm⟩ := hm_ex
            obtain ⟨W, eqW, _, lkW⟩ := sm m (q m) (eE m)
            have eEm : E (stem ++ (D ++ [nodeRow p ((stem ++ D).length + 1)])) (m + 1) = some (stem ++ W) := by
              rw [eE m, eqW]
            have st : rawStep (stem ++ (D ++ [nodeRow p ((stem ++ D).length + 1)])) m = some (stem ++ W) := by
              simp only [rawStep, c, eEm]
            have hW : Block W (f m) := ⟨lkW, hV.root.child st, eqW ▸ rf m⟩
            have dX := ih _ ⟨m, st⟩ hW (.refl _) t cA g cT hU ez lU zle hm he
            have hB := (t.succ.atOne g).step hU ez lU
            have hslot : (stem ++ D).length + 1 = slot D := rfl
            have dnode : InPlace (D ++ [nodeRow p ((stem ++ D).length + 1)]) W := by
              rw [hslot] at eEm fit ⊢
              exact .node (by omega) fit eEm (.refl _)
            have dlay : InPlace (U ++ Product.attach (extendBy (D ++ [nodeRow p ((stem ++ D).length + 1)]) A) T (slot U))
                (U ++ Product.attach (extendBy W A) T (slot U)) := by
              rw [extend_layer (V := D ++ [nodeRow p ((stem ++ D).length + 1)]), extend_layer (V := W)]
              exact InPlace.layered hB dnode hV
            exact hG dlay dX

theorem covPos_atBlock {V : Pat} {b : O} (hV : Block V b) : CovPos (atBlock V) b := by
  have h := covPos_extend_acc (raw_calls_accessible hV.rank) hV (.refl _) position_zero covPos_zero
  rwa [zero_add] at h

/-- `largeRows T` preserves `CoversBase`. -/
theorem coversBase_large {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (cT : Adm T F) :
    CoversBase (largeRows T) (largeOn F) := by
  intro U z hU ez lU e zle ehi he
  have hclose : Block (closeAt U (movePosition T (slot U))) (nextOf (largeOn F) z) := by
    rw [← cap_eq]; exact g.large.step hU ez lU
  have hUV : Block (U ++ movePosition T (slot U)) (Decreasing.ascend (firstLevel F) z) :=
    g.self_position hU ez lU
  obtain ⟨m, y, ey, hseq, dclose⟩ :=
    close_find hclose hUV (g.toSegment.movePosition.pos (slot_gt lU)) ehi
  let f : ℕ → O := fun k => (Decreasing.ascend (firstLevel F))^[k] z
  have hfseq : ∀ k, Block (Product.sequence U (movePosition T (slot U)) k) (f k) :=
    fun k => g.axis_copies hU ez lU k
  have hy : y = f (2 ^ (m + 1)) := hasRankRaw_unique hseq.rank (hfseq _).rank
  have hf0 : f 0 = z := rfl
  obtain ⟨k, hk, hfk, hfk1⟩ := seq_bracket (2 ^ (m + 1)) (hf0 ▸ zle) (hy ▸ ey)
  set Uk := Product.sequence U (movePosition T (slot U)) k
  have hUk : Block Uk (f k) := hfseq k
  have eUk : (ω : O) ^ f k = f k := by
    cases k with
    | zero => exact ez
    | succ i =>
      rw [show f (i + 1) = Decreasing.ascend (firstLevel F) (f i) from Function.iterate_succ_apply' ..]
      exact (by_position g.normal g.eps).ascend_eps (fun _ => g.eps.atLevel g.normal _ _) _
  have lUk : 0 < Uk.length := by simp only [Uk, Product.sequence, List.length_append]; omega
  have dstep : InPlace (U ++ largeRows T (slot U)) (Uk ++ movePosition T (slot Uk)) := by
    rw [largeRows, cap_eq]
    refine dclose.trans (.pre ?_ (.refl _))
    rw [← g.toSegment.movePosition.repeat_step lU k]
    exact sequence_mono (Nat.succ_le_of_lt hk)
  have g4 := slot_gt lUk
  have hp : slot Uk < slot (Uk ++ Product.attach pairAt T (slot Uk)) := by
    rw [slot_add]; exact Nat.lt_add_of_pos_right ((pair_frame.attach g.toSegment).pos g4)
  have hq : slot (Uk ++ Product.attach pairAt T (slot Uk)) <
      slot (Uk ++ Product.attach (atBlock []) T (slot Uk)) := by
    rw [atBlock, extend_open, slot_add (_ ++ _)]
    exact Nat.lt_add_of_pos_right (by simp [Product.placed, arityPair])
  have hb := (Product.unit.position.atOne g).step hUk eUk lUk
  have hw := (hUk.position.atOne g).step hUk eUk lUk
  have hu : Root (lay (slot (Uk ++ Product.attach pairAt T (slot Uk)) - 3)
      (Uk ++ Product.attach (atBlock []) T (slot Uk)) Uk) := by
    rw [← pos_lay]; exact hw.root
  have hM := (read_M hUk.root.valid hb.root.valid lUk hp hq hu).2
  have eqMove : Uk ++ movePosition T (slot Uk) =
      (Uk ++ Product.attach (atBlock []) T (slot Uk)) ++
        [readAt (slot Uk) (slot (Uk ++ Product.attach pairAt T (slot Uk)))
          (slot (Uk ++ Product.attach (atBlock []) T (slot Uk)))] := by
    rw [movePosition, slot_add, slot_add]; simp only [List.append_assoc]
  have dself : InPlace (Uk ++ movePosition T (slot Uk))
      (Uk ++ Product.attach (atBlock Uk) T (slot Uk)) := by
    rw [eqMove]
    refine .upper (readAt_upper g4 hp hq) ?_ (.refl _)
    rw [← List.append_assoc, hM, pos_lay]
  have hfk1_eq : f (k + 1) = nextOf (firstLevel F (f k)) (f k) := by
    rw [show f (k + 1) = Decreasing.ascend (firstLevel F) (f k) from Function.iterate_succ_apply' ..]
    rfl
  have dX := covPos_atBlock hUk g cT hUk eUk lUk hfk (hfk1_eq ▸ hfk1) he
  exact hG (dstep.trans dself) dX

/-- Every stage. -/
theorem coversBase_lifted {T : ℕ → Pat} {F : O → O} (g : Jumps T F) (cT : Adm T F) :
    ∀ n, Adm (lifted T n) (stage F n)
  | 0 => cT
  | n + 1 => by
    rw [stage_succ, show lifted T (n + 1) = largeRows (lifted T n) from Function.iterate_succ_apply' ..]
    exact .inl (coversBase_large (support g n) (coversBase_lifted g cT n))


/-- **Starting tapes from C on.** -/
theorem spine_above {a : O} (lo : coreBound ≤ ε_ a) (hi : ε_ a < height εF) :
    ∃ n W d, Block W (ε_ d) ∧ d ≤ a ∧ a < d+ε_ d ∧ Reaches (family epsStep n) (stem ++ (W ++ feed epsStep (slot W))) := by
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp hi
  obtain ⟨W,d,b,l,r,p⟩ := coversBase_large (support epsilon_jump n) (coversBase_lifted epsilon_jump (.inr ⟨rfl,rfl⟩) n)
    factor_block core_power (by decide) lo hn (omega0_opow_epsilon a) a rfl
  exact ⟨n,W,d,b,l,r,(stem_root epsStep n).trans (InPlace.reaches p (ceiling_block (support epsilon_jump n)))⟩
end LogicUnity.CrossRepo.RoadCrossRoot.JumpChain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.JumpChain.spine_above
