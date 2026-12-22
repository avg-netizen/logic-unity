import LogicUnity.CrossRepo.RoadRankCIterate

/-!
# RANK: every linked tape is an iteration count

Claude (Opus 5.6), 2026-12-21.  `Φ` is any sound tail change (`RoadRankA.TailOp.Sound`).

* `itr Φ α`: the `α`-th iterate of the diagonal of `Φ`, for every ordinal `α`; for `Φ = large`
  it is `RoadRankC.iter` (`itr_large`).
* `move_law`: every linked, stable, deletion-free tape `W` over the stem has rank `ω ^ ρ`, and
  its rows moved under the first row of `Φ` are a sound tail change with function `itr Φ ρ`.
* `closed`, `closed_iter`: at every row length `n ≥ 6` the supremum of the ranks of such tapes
  is closed under `α, z ↦` the first value above `z` of `itr Φ α G`.
* `ladder`: feeding the rank back in as the index; its supremum is at most `narrowSup 6`.
No display, measure or rank-existence hypothesis is used.
-/

namespace LogicUnity.CrossRepo.OpusRankWidthMove
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open RawCallOrder RawLiteralReach RawAncestrySignatures RawStableFrontier RawRankCutCertificates
open LogicUnity.Lanes.AstraA7 RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RawOrderedCopy RawAffineTransient
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open BOPath.Projection (stableSup)
open Order (IsNormal)
open RoadRankA RoadRankB RoadRankC
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {G : O → O} {Φ : TailOp} {z α β γ a b c : O} {U V W D P : Pat}

/-! ### Transfinite iteration of the diagonal of an arbitrary tail change -/

noncomputable def itr (Φ : TailOp) (α : O) : (O → O) → O → O :=
  if α = 0 then Φ.on
  else fun G => derivFamily fun p : Set.Iio α × ℕ => (itr Φ p.1.1)^[p.2] G
termination_by α
decreasing_by exact p.1.2

theorem itr_zero : itr Φ 0 = Φ.on := by rw [itr, if_pos rfl]

theorem itr_pos (h : α ≠ 0) (G : O → O) :
    itr Φ α G = derivFamily fun p : Set.Iio α × ℕ => (itr Φ p.1.1)^[p.2] G := by
  rw [itr, if_neg h]

theorem itr_large (α : O) : itr large α = RoadRankC.iter α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h : α = 0
    · subst h
      rw [itr_zero, iter_zero]
      rfl
    · funext G
      rw [itr_pos h, iter_pos h]
      congr 1
      funext p
      rw [ih p.1.1 p.1.2]

theorem itr_pow_normal (S : Φ.Sound) (J : Jumps T G) (α : O) (n : ℕ) :
    IsNormal ((itr Φ α)^[n] G) := by
  by_cases h : α = 0
  · subst h
    rw [itr_zero]
    exact (S.support J n).normal
  · cases n with
    | zero => exact J.normal
    | succ n =>
      rw [Function.iterate_succ_apply', itr_pos h]
      exact isNormal_derivFamily _

theorem itr_normal (S : Φ.Sound) (J : Jumps T G) (α : O) : IsNormal (itr Φ α G) :=
  itr_pow_normal S J α 1

theorem mem_itr (S : Φ.Sound) (J : Jumps T G) (A : α ≠ 0) :
    z ∈ Set.range (itr Φ α G) ↔ ∀ β < α, ∀ n : ℕ, (itr Φ β)^[n] G z = z := by
  rw [itr_pos A]
  let f := fun p : Set.Iio α × ℕ => (itr Φ p.1.1)^[p.2] G
  change z ∈ Set.range (derivFamily f) ↔ _
  rw [mem_range_derivFamily (f:=f) (fun p => itr_pow_normal S J p.1.1 p.2)]
  constructor
  · intro H β B n
    exact H (⟨⟨β,B⟩,n⟩ : Set.Iio α × ℕ)
  · intro H p
    exact H p.1.1 p.1.2 p.2

theorem itr_fixed (S : Φ.Sound) (J : Jumps T G) (L : β < α) (y : O) :
    itr Φ β G (itr Φ α G y) = itr Φ α G y :=
  (mem_itr S J (ne_of_gt (zero_le.trans_lt L))).mp ⟨y,rfl⟩ β L 1

theorem itr_base (S : Φ.Sound) (J : Jumps T G) (α y : O) :
    G (itr Φ α G y) = itr Φ α G y := by
  by_cases h : α = 0
  · subst h
    rw [itr_zero]
    exact S.fixes J y
  · exact (mem_itr S J h).mp ⟨y,rfl⟩ 0 (pos_iff_ne_zero.mpr h) 0

theorem itr_eps (S : Φ.Sound) (J : Jumps T G) (α : O) : EpsilonRange (itr Φ α G) := by
  intro y
  rw [← itr_base S J α y]
  exact J.eps _

theorem itr_succ (S : Φ.Sound) (J : Jumps T G) (β : O) :
    itr Φ (β+1) G = derivFamily (fun n : ℕ => (itr Φ β)^[n] G) := by
  have ne : β+1 ≠ 0 := ne_of_gt (zero_le.trans_lt (lt_add_one β))
  apply (StrictMono.range_inj (itr_normal S J _).strictMono
    (isNormal_derivFamily _).strictMono).mp
  ext z
  rw [mem_itr S J ne, mem_range_derivFamily (fun n => itr_pow_normal S J β n)]
  constructor
  · intro H n
    exact H β (lt_add_one _) n
  · intro H γ L n
    rcases (Order.lt_add_one_iff.mp L).lt_or_eq with E | E
    · exact (mem_itr S J (ne_of_gt (zero_le.trans_lt E))).mp ⟨z,H 1⟩ γ E n
    · subst γ
      exact H n

theorem itr_lim (S : Φ.Sound) (J : Jumps T G) {b : ℕ → O}
    (L : ∀ n, b n < α) (C : ∀ β < α, ∃ n, β < b n) :
    itr Φ α G = derivFamily (fun n => itr Φ (b n) G) := by
  have ne : α ≠ 0 := ne_of_gt (zero_le.trans_lt (L 0))
  apply (StrictMono.range_inj (itr_normal S J _).strictMono
    (isNormal_derivFamily _).strictMono).mp
  ext z
  rw [mem_itr S J ne, mem_range_derivFamily (fun n => itr_normal S J (b n))]
  constructor
  · intro H n
    exact H _ (L n) 1
  · intro H β B n
    obtain ⟨k,K⟩ := C β B
    exact (mem_itr S J (ne_of_gt (zero_le.trans_lt K))).mp ⟨z,H k⟩ β K n

theorem next_strict (S : Φ.Sound) (J : Jumps T G) (L : β < α) (z : O) :
    nextOf (itr Φ β G) z < nextOf (itr Φ α G) z :=
  next_lt (itr_normal S J β) (itr_eps S J β) (itr_normal S J α) (itr_fixed S J L) z

theorem next_mono (S : Φ.Sound) (J : Jumps T G) (L : β ≤ α) (z : O) :
    nextOf (itr Φ β G) z ≤ nextOf (itr Φ α G) z := by
  rcases L.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (next_strict S J h z).le

/-- First values are continuous in the index, along every sequence. -/
theorem next_sup (S : Φ.Sound) (J : Jumps T G) (b : ℕ → O) (z : O) :
    nextOf (itr Φ (⨆ n, b n) G) z = ⨆ n, nextOf (itr Φ (b n) G) z := by
  have up : (⨆ n, nextOf (itr Φ (b n) G) z) ≤ nextOf (itr Φ (⨆ n, b n) G) z :=
    Ordinal.iSup_le fun n => next_mono S J (Ordinal.le_iSup b n) z
  by_cases h : ∃ n, b n = ⨆ n, b n
  · obtain ⟨n,e⟩ := h
    refine le_antisymm ?_ up
    rw [← e]
    exact Ordinal.le_iSup (fun n => nextOf (itr Φ (b n) G) z) n
  push Not at h
  have L : ∀ n, b n < ⨆ n, b n := fun n => lt_of_le_of_ne (Ordinal.le_iSup b n) (h n)
  have C : ∀ β < ⨆ n, b n, ∃ n, β < b n := fun β l => Ordinal.lt_iSup_iff.mp l
  classical
  have A (i n : ℕ) : ∃ k, max (b i) (b n) < b k := C _ (max_lt (L i) (L n))
  choose next H using A
  let j : ℕ → ℕ := Nat.rec 0 (fun n i => next i n)
  have Inc : ∀ n, b (j n) < b (j (n+1)) := fun n => (le_max_left _ _).trans_lt (H (j n) n)
  have Bound : ∀ n, b n < b (j (n+1)) := fun n => (le_max_right _ _).trans_lt (H (j n) n)
  refine le_antisymm ?_ up
  rw [itr_lim S J (b := fun n => b (j n)) (fun n => L (j n))
      (fun β B => by
        obtain ⟨n,H⟩ := C β B
        exact ⟨n+1,H.trans (Bound n)⟩),
    family_next (fun n => itr_normal S J (b (j n))) (fun n y => itr_fixed S J (Inc n) y) z]
  exact Ordinal.iSup_le fun n => Ordinal.le_iSup (fun n => nextOf (itr Φ (b n) G) z) (j n)

/-! ### Moving a linked tape under the first row of a tail change -/

/-- The rows of `W`, a tape over the stem, moved behind the rows of `Φ`: names 0, 1, 2 stay,
the first owner 3 becomes the first row `q` of the tail, and later names are shifted. -/
def mvRows (Φ : TailOp) (W : Pat) (q : ℕ) : Pat := relabel (q-3) (q+Φ.len-4) W

noncomputable def mvOp (Φ : TailOp) (W : Pat) (f : (O → O) → O → O) : TailOp :=
  ⟨fun j q => Φ.rows j q ++ mvRows Φ W q, Φ.len+W.length, f⟩

theorem mvRows_len (q : ℕ) : (mvRows Φ W q).length = W.length := by simp [mvRows, relabel]

theorem mv_lift (p : 0 < Φ.len) {c q d : ℕ} (hc : 4 < c) (cq : c ≤ q) :
    liftAt c d (mvRows Φ W q) = mvRows Φ W (q+d) := by
  unfold mvRows relabel liftAt
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, mapRow, List.map_map, Prod.mk.injEq, and_true]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, jump, sh]
  split_ifs <;> omega

theorem op_eq (f : (O → O) → O → O) (T : ℕ → Pat) (j : ℕ) :
    (mvOp Φ W f).op T j = Φ.op T j ++ mvRows Φ W (j+(T j).length) := by
  simp [TailOp.op, mvOp, List.append_assoc]

/-- Over a block the moved rows are the literal placement of `W` at the first tail row. -/
theorem op_layer (S : Φ.Sound) (f : (O → O) → O → O) (T : ℕ → Pat) (U : Pat) :
    U ++ (mvOp Φ W f).op T (slot U) =
      layer (slot U+(T (slot U)).length-3) (U++Φ.op T (slot U)) W := by
  have e : (U++Φ.op T (slot U)).length = slot U+(T (slot U)).length+Φ.len-4 := by
    rw [List.length_append, TailOp.op, List.length_append, S.size, slot_eq]
    omega
  rw [op_eq, layer, e, mvRows, List.append_assoc]

theorem mv_segment (S : Φ.Sound) (J : Jumps T G) (f : (O → O) → O → O) :
    Segment ((mvOp Φ W f).op T) := by
  have L := (S.jumps J).toSegment
  refine ⟨?_,?_⟩
  · intro j h
    obtain ⟨R,e⟩ := L.head j h
    exact ⟨R++mvRows Φ W (j+(T j).length), by rw [op_eq, e]; rfl⟩
  · intro j h c hc cj d
    have len : (T (j+d)).length = (T j).length := by
      rw [← J.shift j h c hc cj d, lift_len]
    rw [op_eq, op_eq, lift_append, L.shift j h c hc cj d, mv_lift S.pos hc (by omega), len]
    congr 2; omega

theorem sound_of_takes (S : Φ.Sound) (W : Pat) (ρ : O)
    (K : ∀ {T : ℕ → Pat} {G : O → O}, Jumps T G →
      Takes ((mvOp Φ W (itr Φ ρ)).op T) (itr Φ ρ G)) :
    (mvOp Φ W (itr Φ ρ)).Sound where
  pos := by have := S.pos; simp only [mvOp]; omega
  size j q := by simp only [mvOp, List.length_append, S.size, mvRows_len]
  again j q d h l := by
    change liftAt q d (Φ.rows j q ++ mvRows Φ W q) = Φ.rows j (q+d) ++ mvRows Φ W (q+d)
    rw [lift_append, S.again j q d h l, mv_lift S.pos (by omega) le_rfl]
  jumps J := ⟨mv_segment S J _, itr_normal S J ρ, itr_eps S J ρ, K J⟩
  fixes J y := itr_base S J ρ y


/-! ### The induction along the literal calls of the moved tape -/

theorem reach_split {P Q : Pat} (r : Reaches P Q) (ne : P ≠ Q) :
    ∃ X, StepR rawStep X P ∧ Reaches X Q := by
  cases r with
  | refl => exact absurd rfl ne
  | tail w s => exact ⟨_,s,w⟩

/-- The law at every tape strictly below `P`. -/
def Ready (Φ : TailOp) (P : Pat) : Prop :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P → Reaches X (stem++W) →
    ∃ ρ : O, c = (ω:O)^ρ ∧ (mvOp Φ W (itr Φ ρ)).Sound

/-- The rank of the moved tape as a function of the rank of the tape. -/
noncomputable def gainOf (Φ : TailOp) (G : O → O) (z c : O) : O :=
  nextOf (itr Φ (Ordinal.log ω c) G) z

theorem gain_pow (ρ : O) : gainOf Φ G z ((ω:O)^ρ) = nextOf (itr Φ ρ G) z := by
  rw [gainOf, Ordinal.log_opow one_lt_omega0]

theorem prev (S : Φ.Sound) (J : Jumps T G) (R : Ready Φ P) (B : Block U z)
    (E : (ω:O)^z = z) (l : 0 < U.length) :
    Prev (slot U+(T (slot U)).length-3) (U++Φ.op T (slot U)) (gainOf Φ G z) P := by
  intro W c k X s r
  obtain ⟨ρ,rfl,snd⟩ := R k s r
  rw [gain_pow, ← op_layer S (itr Φ ρ)]
  exact (snd.jumps J).step B E l

theorem mv_node (p : 0 < Φ.len) {q : ℕ} (h : 4 ≤ q) :
    mvRows Φ (D++[nodeRow 3 (4+D.length)]) q =
      mvRows Φ D q ++ [nodeRow q (q+(Φ.len+D.length))] := by
  have a : jump (q-3) (q+Φ.len-4) 3 = q := by simp only [jump, if_true]; omega
  have b (x : ℕ) (hx : 4 ≤ x) : jump (q-3) (q+Φ.len-4) x = x+(q+Φ.len-4) := raised _ _ hx
  have c (x : ℕ) (hx : x < 3) : jump (q-3) (q+Φ.len-4) x = x := id_low _ _ hx
  simp only [mvRows, relabel, List.map_append, List.map_cons, List.map_nil, nodeRow,
    if_neg (show (3:ℕ) ≠ 0 by decide), if_neg (show q ≠ 0 by omega), mapRow, a,
    c 0 (by decide), c 1 (by decide), c 2 (by decide), b (4+D.length) (by omega),
    b (4+D.length+1) (by omega)]
  congr 4
  simp only [List.cons.injEq, and_true, true_and]
  omega

theorem build_move (S : Φ.Sound) {b : O} (k : Block V b) (R : Ready Φ (stem++V)) :
    ∃ ρ : O, b = (ω:O)^ρ ∧ (mvOp Φ V (itr Φ ρ)).Sound := by
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · refine ⟨0, by rw [opow_zero]; exact hasRankRaw_unique k.rank Product.unit.rank, ?_⟩
    have e : mvOp Φ [] (itr Φ 0) = Φ := by
      rw [itr_zero]
      cases Φ
      simp [mvOp, mvRows, relabel]
    rw [e]
    exact S
  have v := k.root.valid
  rw [←List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with hi|⟨p,lo,fit,rfl⟩
  · obtain ⟨cs,_,same⟩ := upper_calls (pivot:=0) Product.unit k hi
    obtain ⟨Q,m,q⟩ := rank_m cs k.rank
    have st : rawStep (stem++(D++[t])) 0 = some Q := by simp [rawStep,cs,m]
    obtain ⟨W,rfl,_,lk⟩ := same Q m
    obtain ⟨ρ,e,_⟩ := R ⟨lk,k.root.child st,q⟩ ⟨0,st⟩ (.refl _)
    refine ⟨ρ,e,sound_of_takes S _ ρ ?_⟩
    intro T G J U z B E l
    have h := transfer_m ((S.jumps J).step B E l) k hi (prev S J R B E l)
    rw [e, gain_pow] at h
    rw [op_layer S]
    exact h
  have il : (stem++D).length+1 = 4+D.length := by simp; omega
  have big : 4 ≤ (stem++D).length+1 := by omega
  rcases lo.eq_or_lt with e|lo4
  · subst e
    obtain ⟨c',j,r⟩ := k.prefix
    obtain ⟨X,s,w⟩ := reach_split r (by
      intro eq
      have := congrArg List.length eq
      simp at this)
    obtain ⟨ρ,e,snd⟩ := R j s w
    refine ⟨ρ+1, ?_, sound_of_takes S _ _ ?_⟩
    · rw [hasRankRaw_unique k.rank j.first.rank, e, opow_add_one]
    intro T G J U z B E l
    have h := (snd.diag.jumps J).step B E l
    have g := slot_gt l
    rw [itr_succ S J]
    have eq : (mvOp Φ (D++[nodeRow 3 ((stem++D).length+1)]) (itr Φ (ρ+1))).op T (slot U) =
        (mvOp Φ D (itr Φ ρ)).diag.op T (slot U) := by
      simp only [TailOp.op, TailOp.diag, mvOp, il]
      rw [mv_node S.pos (by omega), List.append_assoc (Φ.rows _ _)]
    rw [eq]
    exact h
  · obtain ⟨_,j,_⟩ := k.prefix
    obtain ⟨z0,_⟩ := node_tags (pivot:=0) (U:=[]) (D:=D) lo big
    obtain ⟨f,q,rfl,e,r⟩ := rank_lim z0 k.rank
    have same := fun m => later_calls (pivot:=0) Product.unit j.root.valid j.linked lo4 fit big (m+1)
    have each : ∀ m, ∃ ρ : O, f m = (ω:O)^ρ := by
      intro m
      obtain ⟨W,eq,_,lk⟩ := same m (q m) (e m)
      have st : rawStep (stem++(D++[nodeRow p ((stem++D).length+1)])) m = some (stem++W) := by
        rw [← eq]
        simp only [rawStep, z0]
        exact e m
      obtain ⟨ρ,h,_⟩ := R ⟨lk,k.root.child st,eq ▸ r m⟩ ⟨m,st⟩ (.refl _)
      exact ⟨ρ,h⟩
    choose ρ hρ using each
    refine ⟨⨆ m, ρ m, ?_, sound_of_takes S _ _ ?_⟩
    · simp_rw [hρ]
      exact ((isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small).symm
    intro T G J U z B E l
    have B' := (S.jumps J).step B E l
    obtain ⟨_,g⟩ := node_tags (pivot:=slot U+(T (slot U)).length-3)
      (U:=U++Φ.op T (slot U)) (D:=D) lo big
    have s := fun m => later_calls (pivot:=slot U+(T (slot U)).length-3) B'
      j.root.valid j.linked lo4 fit big (m+1)
    choose w step safe ranked using fun m => (prev S J R B E l).matched (m:=m) k.root (r m)
      (by simp only [rawStep, z0]; exact e m) (e m) (s m)
    have h := assemble B' k (limit_free g fun m => ⟨_,step m,safe m⟩)
      (.lim _ w g step ranked)
    have c : (⨆ m, gainOf Φ G z (f m)) = nextOf (itr Φ (⨆ m, ρ m) G) z := by
      simp_rw [hρ, gain_pow]
      exact (next_sup S J ρ z).symm
    rw [c] at h
    rw [op_layer S]
    exact h

theorem move_aux (S : Φ.Sound) (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem++V) →
      ∃ ρ : O, b = (ω:O)^ρ ∧ (mvOp Φ V (itr Φ ρ)).Sound := by
  induction w with
  | intro P _ ih =>
    intro V b k r
    cases r with
    | refl => exact build_move S k fun W c q X e z => ih X e q z
    | tail w e => exact ih _ e k w

/-- **The move law.**  Let `Φ` be any sound tail change and `W` any linked, stable,
deletion-free tape over the stem.  Its rank is a power `ω ^ ρ`, and moving `W` under the first
row of `Φ` is again a sound tail change; its function is the `ρ`-th iterate of the diagonal
of `Φ`. -/
theorem move_law (S : Φ.Sound) (k : Block W c) :
    ∃ ρ : O, c = (ω:O)^ρ ∧ (mvOp Φ W (itr Φ ρ)).Sound :=
  move_aux S (raw_calls_accessible k.rank) k (.refl _)

theorem move_law_eps (S : Φ.Sound) (k : Block W c) (e : (ω:O)^c = c) :
    (mvOp Φ W (itr Φ c)).Sound := by
  obtain ⟨ρ,h,s⟩ := move_law S k
  have : ρ = c := (isNormal_opow one_lt_omega0).strictMono.injective (h.symm.trans e.symm)
  exact this ▸ s

end LogicUnity.CrossRepo.OpusRankWidthMove

namespace LogicUnity.CrossRepo.OpusRankWidthMove
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open BOPath.Projection (stableSup)
open Order (IsNormal)
open RoadRankA RoadRankB RoadRankC
open scoped Ordinal
variable {T : ℕ → Pat} {G : O → O} {Φ : TailOp} {z α β c : O} {U W : Pat} {n : ℕ}

/-! ### Closure of the ranks of linked tapes, at every row length -/

/-- Ranks of the linked, stable, deletion-free tapes over the stem with rows of length at
most `n`. -/
def blockRanks (n : ℕ) : Set O := {c | ∃ W, Block W c ∧ ∀ r ∈ W, r.1.length ≤ n}

noncomputable def blockSup (n : ℕ) : O := sSup (blockRanks n)

def Wide (n : ℕ) (T : ℕ → Pat) : Prop := ∀ j, ∀ r ∈ T j, r.1.length ≤ n
def WideOp (n : ℕ) (Φ : TailOp) : Prop := ∀ j q, ∀ r ∈ Φ.rows j q, r.1.length ≤ n

theorem block_narrow (h : 6 ≤ n) : blockRanks n ⊆ narrowRanks n := by
  rintro c ⟨W,k,w⟩
  refine ⟨_,k.root.valid,k.root.stable,?_,k.rank⟩
  intro r m
  rcases List.mem_append.mp m with m | m
  · exact (stem_len r m).trans h
  · exact w r m

theorem block_upper (n : ℕ) : stableSup ∈ upperBounds (blockRanks n) :=
  fun _ ⟨_,k,_⟩ => BOPath.Projection.stable_le k.root.valid k.root.stable k.rank

theorem le_blockSup (h : c ∈ blockRanks n) : c ≤ blockSup n := le_csSup ⟨_,block_upper n⟩ h

theorem core_mem (h : 6 ≤ n) : coreBound ∈ blockRanks n :=
  ⟨_,factor_block,fun r m => (factor_len r m).trans h⟩

theorem blockSup_le (h : 6 ≤ n) : blockSup n ≤ narrowSup n :=
  csSup_le_csSup ⟨_,narrow_upper n⟩ ⟨_,core_mem h⟩ (block_narrow h)

/-- Above every such rank there is another one which is an epsilon number. -/
theorem next_eps (h : 6 ≤ n) (m : c ∈ blockRanks n) :
    ∃ e ∈ blockRanks n, c < e ∧ (ω:O)^e = e := by
  by_cases l : ω ≤ c
  · obtain ⟨W,k,w⟩ := m
    refine ⟨endHeight c,⟨_,k.advance l,?_⟩,over_base (one_lt_omega0.trans_le l),?_⟩
    · intro r m
      simp only [Product.advance, closeAt, List.mem_append, List.mem_singleton] at m
      rcases m with (m | rfl) | rfl
      · exact w r m
      · exact (show (BOGainMultiplication.stub (slot W)).1.length ≤ 6 by
          simp [BOGainMultiplication.stub]).trans h
      · exact (node_len _ _).trans h
    · rw [end_spec l]
      exact nfp_fp (isNormal_opow one_lt_omega0) _
  · exact ⟨_,core_mem h,(not_le.mp l).trans ((omega0_lt_epsilon 0).trans Series.core_large),
      core_power⟩

theorem below_eps (h : 6 ≤ n) (l : α < blockSup n) :
    ∃ e ∈ blockRanks n, α < e ∧ (ω:O)^e = e := by
  obtain ⟨c,m,a⟩ := exists_lt_of_lt_csSup ⟨_,core_mem h⟩ l
  obtain ⟨e,k,b,p⟩ := next_eps h m
  exact ⟨e,k,a.trans b,p⟩

theorem lt_blockSup (h : 6 ≤ n) (m : c ∈ blockRanks n) : c < blockSup n := by
  obtain ⟨e,k,l,_⟩ := next_eps h m
  exact l.trans_le (le_blockSup k)

theorem one_lt_eps {z : O} (e : (ω:O)^z = z) : 1 < z := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [opow_zero] at e
    exact one_ne_zero e
  rw [← e]
  exact one_lt_omega0.trans_le (left_le_opow _ (lt_of_le_of_ne zero_le z0.symm))

/-- **Realisation.**  Move a tape of epsilon rank `e` under a sound tail change over any
block: the rank is the first value of the `e`-th diagonal iterate above the block. -/
theorem realise (S : Φ.Sound) (J : Jumps T G) (wΦ : WideOp n Φ) (wT : Wide n T)
    {y e : O} (hy : y ∈ blockRanks n) (ye : (ω:O)^y = y) (he : e ∈ blockRanks n)
    (ee : (ω:O)^e = e) : nextOf (itr Φ e G) y ∈ blockRanks n := by
  obtain ⟨U,B,u⟩ := hy
  obtain ⟨W,k,w⟩ := he
  have l : 0 < U.length := by
    by_contra! z
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z)
    exact (one_lt_eps ye).ne' (hasRankRaw_unique B.rank Product.unit.rank)
  refine ⟨_,((move_law_eps S k ee).jumps J).step B ye l,?_⟩
  intro r m
  rcases List.mem_append.mp m with m | m
  · exact u r m
  rw [op_eq] at m
  rcases List.mem_append.mp m with m | m
  · rcases List.mem_append.mp m with m | m
    · exact wT _ r m
    · exact wΦ _ _ r m
  · obtain ⟨s,t,rfl⟩ := List.mem_map.mp m
    simpa only [mapRow, List.length_map] using w s t

theorem next_base_mono {F : O → O} (v : IsNormal F) {x y : O} (l : x ≤ y) :
    nextOf F x ≤ nextOf F y := by
  have b := (next_spec v y).1
  exact (next_spec v x).2 ⟨l.trans_lt b.1,b.2⟩

/-- **Closure.**  At every row length `n ≥ 6`, and for every sound tail change `Φ` and base
`G` with rows of length at most `n`, the supremum of the ranks of linked tapes is closed under
`α, z ↦` the first value above `z` of the `α`-th diagonal iterate of `Φ` over `G`. -/
theorem closed (h : 6 ≤ n) (S : Φ.Sound) (J : Jumps T G) (wΦ : WideOp n Φ) (wT : Wide n T)
    (a : α < blockSup n) (b : z < blockSup n) : nextOf (itr Φ α G) z < blockSup n := by
  obtain ⟨e,he,ae,ee⟩ := below_eps h a
  obtain ⟨y,hy,zy,ye⟩ := below_eps h b
  exact (next_strict S J ae z).trans_le ((next_base_mono (itr_normal S J e) zy.le).trans
    (le_blockSup (realise S J wΦ wT hy ye he ee)))

theorem wide_large (h : 6 ≤ n) : WideOp n large := fun j q r m => (thin_large j q r m).trans h
theorem wide_eps (h : 6 ≤ n) : Wide n epsStep := fun j r m => (thin_eps j r m).trans h

/-- The conjecture of the forest lane for linked tapes, at every row length `n ≥ 6`: closure
under `α ↦` the first value of `iter α ε` above `C`. -/
theorem closed_iter (h : 6 ≤ n) (a : α < blockSup n) :
    nextOf (RoadRankC.iter α fun x : O => ε_ x) coreBound < blockSup n := by
  rw [← itr_large]
  exact closed h large_sound epsilon_jump (wide_large h) (wide_eps h) a
    (lt_blockSup h (core_mem h))

/-- Feeding the rank back in as the number of iterations. -/
noncomputable def ladder : ℕ → O
  | 0 => coreBound
  | k+1 => nextOf (RoadRankC.iter (ladder k) fun x : O => ε_ x) coreBound

theorem ladder_lt (k : ℕ) : ladder k < blockSup 6 := by
  induction k with
  | zero => exact lt_blockSup le_rfl (core_mem le_rfl)
  | succ k ih => exact closed_iter le_rfl ih

theorem ladder_strict : StrictMono ladder := by
  apply strictMono_nat_of_lt_succ
  intro k
  induction k with
  | zero =>
    simp only [ladder]
    rw [← itr_large]
    exact (next_spec (itr_normal large_sound epsilon_jump _) _).1.1
  | succ k ih =>
    simp only [ladder] at ih ⊢
    rw [← itr_large, ← itr_large]
    rw [← itr_large] at ih
    exact next_strict large_sound epsilon_jump ih _

theorem ladder_bound : (⨆ k, ladder k) ≤ narrowSup 6 :=
  (Ordinal.iSup_le fun k => (ladder_lt k).le).trans (blockSup_le le_rfl)

end LogicUnity.CrossRepo.OpusRankWidthMove

#print axioms LogicUnity.CrossRepo.OpusRankWidthMove.itr_large
#print axioms LogicUnity.CrossRepo.OpusRankWidthMove.next_sup
#print axioms LogicUnity.CrossRepo.OpusRankWidthMove.move_law
#print axioms LogicUnity.CrossRepo.OpusRankWidthMove.realise
#print axioms LogicUnity.CrossRepo.OpusRankWidthMove.closed
#print axioms LogicUnity.CrossRepo.OpusRankWidthMove.closed_iter
#print axioms LogicUnity.CrossRepo.OpusRankWidthMove.ladder_strict
#print axioms LogicUnity.CrossRepo.OpusRankWidthMove.ladder_bound
