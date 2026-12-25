import LogicUnity.CrossRepo.RoadWeakBaseLadUseGen
import LogicUnity.CrossRepo.RoadWeakBaseMaxTyTape

/-!
# WEAK BASE, use of the maximal order types, part 2: recognized tapes

* `rec_names`, `cod_names`, `kt_names`: names below φ(1,1,Γ₀+1,0) for the covering of the recognized tapes, below φ(1,1,φ(ω,0)+1,0) for that of the canonical codes, below φ(4,0,0,3) for the trees over Σ. They are the ones behind `rec_max`, `cod_max`, `kt_max`.
* **`rec_height`, `cod_height`**: a well-founded and transitive relation ◁ on these tapes, such that V ◁ U is excluded if U is covered by V, has a height of at most this ordinal.
* **`rec_values`, `cod_values`**: the values of a function to the ordinals that is monotone for the covering are ordered like ordinals below it.
* **`rec_ranks`**: for the ranks themselves the bound is not the exact value: over each supported base the ranks of the recognized tapes have the order type φ(1,0,1,0), and `rank_below` says that this is smaller.
* `base_names`: over any base the covering of the tapes that the parser accepts has names below φ(4,0,0,3). The smaller bound is proved here for the base ε only.
-/

namespace LogicUnity.CrossRepo.WeakBase.MaxTy
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase Ordinal RCA0 Ktc Uni
open LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Std.Lad
open LogicUnity.CrossRepo.WeakBase.Std.Mt (Q A A_eps A_pos)
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadFiniteProof.Reduce (Covers Recognized code_recognized)
open scoped Ordinal

set_option autoImplicit false
private abbrev O := Ordinal.{0}

/-- The names behind a row of the ladder. -/
theorem names {P : Q → Prop} {μ : O} {f : Q → O} (o : Onto P μ f) (e : ω ^ μ = μ) {X : Type} {r : X → X → Prop}
    (N : Q → Prop) (In : Q → X → Prop) (V : Q → Q) (hV : ∀ W, N W → P (V W))
    (top : ∀ t, (∀ x, r t x) ∨ ∃ W, N W ∧ ∀ x, ¬ r t x → In W x)
    (step : ∀ W t, N W → In W t → (∀ x, r t x) ∨ ∃ W', N W' ∧ cE (V W') (V W) = .lt ∧ ∀ x, In W x → ¬ r t x → In W' x) : Nonempty (Names r μ) :=
  ⟨{ N := {W // N W}
     In := fun W x => In W.1 x
     val := fun W => 1 + f (V W.1)
     pos := fun W => lt_of_lt_of_le zero_lt_one le_self_add
     lt := fun W => eps_add e (one_lt_eps e) ((o.2.2 _).mpr ⟨_, hV _ W.2, rfl⟩)
     top := fun t => (top t).imp id fun ⟨W, n, k⟩ => ⟨⟨W, n⟩, k⟩
     step := fun W t m => (step W.1 t W.2 m).imp id fun ⟨W', n, l, k⟩ => ⟨⟨W', n⟩, (add_lt_add_iff_left 1).mpr ((o.1 _ _ (hV _ n) (hV _ W.2)).mp l), k⟩ }⟩

theorem rec_names : Nonempty (Names cvR (phi 1 1 (Γ₀ + 1) 0)) := by
  obtain ⟨f, o⟩ := mg_rank
  let d (U : {U : TrackA.Raw.Pat // Recognized U}) : Q := D (sh (srcT (ct U.1)))
  have T (U : {U : TrackA.Raw.Pat // Recognized U}) : Nt (d U) := D_nt (M_sh (srcT_leg _)).1
  have cv {U V : {U : TrackA.Raw.Pat // Recognized U}} (h : Emb (d U) (d V)) : cvR U V :=
    (cov_std _ _).mp ⟨(rec_std _).mpr U.2, (rec_std _).mpr V.2, D_refl (M_sh (srcT_leg _)).1 (M_sh (srcT_leg _)).1 h⟩
  exact names o (phi_eps (a := 1) (b := 1) (c := Γ₀ + 1) (by simp) 0) SG.Nm (fun W x => SG.In (d x) W) SG.val SG.val_mg
    (fun t => (nt_top _ (T t)).imp (fun k x => cv (k _ (T x))) fun ⟨W, n, k⟩ => ⟨W, n, fun x c => k _ (T x) fun h => c (cv h)⟩)
    (fun W t n m => (nt_step W _ n (T t) m).imp (fun k x => cv (k _ (T x))) fun ⟨W', n', l, k⟩ => ⟨W', n', l, fun x a c => k _ (T x) a fun h => c (cv h)⟩)

theorem cod_names : Nonempty (Names cvC (phi 1 1 (veblen ω 0 + 1) 0)) := by
  obtain ⟨f, o⟩ := ml_rank
  let S : Cue.UpSys standard := Cup.Box.upSys Cup.Box.dw
  have T (U : QiCode) : S.T (S.tm (ct U.1)) := S.tm_T _ (cod_std.mpr ⟨U, rfl⟩)
  have cv {U V : QiCode} (h : S.le (S.tm (ct U.1)) (S.tm (ct V.1))) : cvC U V := (cov_std _ _).mp (S.tm_cov _ _ (cod_std.mpr ⟨U, rfl⟩) (cod_std.mpr ⟨V, rfl⟩) h)
  refine names o (phi_eps (a := 1) (b := 1) (c := veblen ω 0 + 1) (by simp) 0) S.Nm (fun W (x : QiCode) => S.In (S.tm (ct x.1)) W) S.val S.val_ml (fun t => ?_) (fun W t n m => ?_)
  · by_cases c : S.tm (ct t.1) = S.c
    · exact .inl fun x => cv (by rw [c]; exact S.c_le _ (T x))
    · exact .inr ⟨_, S.first _ (T t) c, fun x k => S.mem_quo _ _ _ (.inl rfl) (T x) (T t) (S.in_W0 _ (T x)) (S.in_W0 _ (T t)) fun h => k (cv h)⟩
  · by_cases c : S.tm (ct t.1) = S.c
    · exact .inl fun x => cv (by rw [c]; exact S.c_le _ (T x))
    · exact .inr ⟨_, (S.down _ _ (T t) c n m).1, (S.down _ _ (T t) c n m).2, fun x a k => S.mem_quo _ _ _ (.inr n) (T x) (T t) a m fun h => k (cv h)⟩

theorem kt_names : Nonempty (Names Four.Emb (phi 4 0 0 3)) := by
  obtain ⟨f, o⟩ := kp_rank
  have nc {s t : Four} (c : ¬ Four.Emb s t) : ¬ Emb (cd s) (cd t) := fun h => c (emb_std.mp h)
  exact names o (phi_eps (a := 4) (b := 0) (c := 0) (by simp) 3) Wob.Ktu.Nm (fun W x => Wob.Ktu.Q (cd x) W ≠ 0) Wob.Ktu.V (fun W _ => (Wob.Ktu.kp_V W).2)
    (fun t => .inr ⟨_, Wob.Ktu.nm_topT (cd_tr t), fun x c => Wob.Ktu.quo_memT (cd_tr t) (cd_tr x) (Wob.Ktu.mem_topT (cd_tr t)) (Wob.Ktu.mem_topT (cd_tr x)) (nc c)⟩)
    (fun W t n m => .inr ⟨_, (Wob.Ktu.V_quoT (cd_tr t) m n).2, (Wob.Ktu.V_quoT (cd_tr t) m n).1, fun x a c => Wob.Ktu.quo_memT (cd_tr t) (cd_tr x) m a (nc c)⟩)

/-- **Heights on the recognized tapes.** -/
theorem rec_height {b : {U : TrackA.Raw.Pat // Recognized U} → {U : TrackA.Raw.Pat // Recognized U} → Prop} [IsWellFounded _ b] (tr : ∀ U V W, b U V → b V W → b U W)
    (h : ∀ U V, Covers U.1 V.1 → ¬ b V U) (U) : IsWellFounded.rank b U < phi 1 1 (Γ₀ + 1) 0 := rec_names.elim fun S => S.rank_lt (A_pos _ _ _ _) tr h U
/-- **Heights on the canonical codes.** -/
theorem cod_height {b : QiCode → QiCode → Prop} [IsWellFounded _ b] (tr : ∀ U V W, b U V → b V W → b U W)
    (h : ∀ U V : QiCode, Covers U.1 V.1 → ¬ b V U) (U) : IsWellFounded.rank b U < phi 1 1 (veblen ω 0 + 1) 0 := cod_names.elim fun S => S.rank_lt (A_pos _ _ _ _) tr h U
/-- **Sets of values on the recognized tapes.** -/
theorem rec_values (f : {U : TrackA.Raw.Pat // Recognized U} → O) (h : ∀ U V, Covers U.1 V.1 → f U ≤ f V) :
    ∃ e : {U : TrackA.Raw.Pat // Recognized U} → O, (∀ U, e U < phi 1 1 (Γ₀ + 1) 0) ∧ ∀ U V, f U < f V ↔ e U < e V := rec_names.elim fun S => S.values (A_pos _ _ _ _) f h
/-- **Sets of values on the canonical codes.** -/
theorem cod_values (f : QiCode → O) (h : ∀ U V : QiCode, Covers U.1 V.1 → f U ≤ f V) :
    ∃ e : QiCode → O, (∀ U, e U < phi 1 1 (veblen ω 0 + 1) 0) ∧ ∀ U V, f U < f V ↔ e U < e V := cod_names.elim fun S => S.values (A_pos _ _ _ _) f h

/-- Over any base: the tapes that the parser accepts. -/
theorem base_names (B : TrackA.Raw.Pat) : Nonempty (Names (fun U V : {U : TrackA.Raw.Pat // (Parse.decode B U).isSome = true} => Parse.covers B B U.1 V.1 = true) (phi 4 0 0 3)) :=
  kt_names.map fun S => S.pull (fun U => (Parse.source B U.1).shape) fun U V h => Parse.covers_iff.mpr ⟨U.2, V.2, h⟩

/-- The type of the ranks is smaller than both bounds. -/
theorem rank_below (c : O) : phi 1 0 1 0 < phi 1 1 c 0 := by
  have e : ω ^ phi 1 1 c 0 = phi 1 1 c 0 := phi_eps (by simp) 0
  have h := one_lt_eps e
  exact A_lt (.inr ⟨rfl, .inl zero_lt_one⟩) h (zero_lt_one.trans h) h (zero_lt_one.trans h)

/-- **The ranks of the recognized tapes over a supported base have the order type φ(1,0,1,0).** e gives the place of the rank; each place below φ(1,0,1,0) occurs. -/
theorem rec_ranks {T : ℕ → TrackA.Raw.Pat} {F : O → O} (g : Jumps T F) :
    ∃ e : {U : TrackA.Raw.Pat // (Parse.decode (T 5) U).isSome = true} → O, (∀ v, (∃ U, e U = v) ↔ v < phi 1 0 1 0) ∧
      ∀ U V x y, HasRankRaw U.1 x → HasRankRaw V.1 y → (x < y ↔ e U < e V) := by
  letI : IsWellOrder (Code (T 5)) before := wellOrder g
  have ty : type (before : Code (T 5) → Code (T 5) → Prop) = phi 1 0 1 0 := (Calibration.supported_type g).trans Std.Mt.xi_eq
  have ex (U : {U : TrackA.Raw.Pat // (Parse.decode (T 5) U).isSome = true}) : ∃ V : Code (T 5), ∀ x, HasRankRaw U.1 x → value F V = x := by
    obtain ⟨p, l, e⟩ := (Parse.decode_spec g.toSegment _).mp U.2
    have r := (Mixed.literal g p l).2
    rw [e] at r
    obtain ⟨V, -, s, -, k⟩ := standard_exists g ⟨p, l, e⟩ r
    exact ⟨⟨V, s⟩, fun x h => (hasRankRaw_unique (represents g ⟨V, s⟩).2 k).trans (hasRankRaw_unique r h)⟩
  choose c hc using ex
  refine ⟨fun U => typein before (c U), fun v => ⟨?_, fun h => ?_⟩, fun U V x y a b => ?_⟩
  · rintro ⟨U, rfl⟩; rw [← ty]; exact typein_lt_type _ _
  · rw [← ty] at h
    obtain ⟨V, rfl⟩ := typein_surj before h
    have k : (Parse.decode (T 5) V.1).isSome = true := by
      obtain ⟨p, l, e, -⟩ := standard_source g V.2
      exact (Parse.decode_spec g.toSegment _).mpr ⟨p, l, e⟩
    exact ⟨⟨V.1, k⟩, congrArg _ (value_injective g (hc ⟨V.1, k⟩ _ (represents g V).2))⟩
  · rw [typein_lt_typein, before_iff g, hc U x a, hc V y b]

end LogicUnity.CrossRepo.WeakBase.MaxTy
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.rec_height
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.cod_height
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.rec_values
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.base_names
#print axioms LogicUnity.CrossRepo.WeakBase.MaxTy.rec_ranks
