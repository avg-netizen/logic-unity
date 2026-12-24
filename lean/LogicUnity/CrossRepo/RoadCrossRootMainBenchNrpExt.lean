import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpMul

/-!
# What the closure contains, the embeddings, and limits

* `clS_part`, `clS_floor`: a closed set of ξ ↦ ω·ξ contains with y all partial sums of its normal form, and **the largest x with ω·x ≤ y**. (For ξ ↦ β + ξ that x is y − β, and β + x = y: `clS_floor_add`.)
* `closed_rep`, `closed_parts`: **the representation theorem and the restriction theorem for ξ ↦ β + ξ, every β, and ξ ↦ ω·ξ**, without further hypotheses.
* `lift_emb`: embeddings from maps of the exponents. `mul_emb_fix`: **every embedding for ξ ↦ ω·ξ fixes the points below ω^ω**; `mul_moves`: there is one that moves ω^ω.
* `mul_self_not`: ξ ↦ ω·ξ is not an embedding of its own closed sets; `add_self_not`: nor is ξ ↦ β + ξ for β ≠ 0.
* `mul_hull_big`: a closed set with ω^n has at least n + 2 points.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc cast_strict lnorm)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u

theorem mulS : StrictMono fun x : Ordinal.{u} => ω * x := by rw [← mvo_mul]; exact mvo_strict 0 bs_strict

theorem addS (β : Ordinal.{u}) : StrictMono fun x : Ordinal.{u} => β + x := by rw [← mvo_id]; exact mvo_strict β strictMono_id

theorem add_agrees (β α : Ordinal.{u}) : (rep fun x : Ordinal.{u} => β + x).Least α := by rw [← mvo_id]; exact rep_least (minC_add β) α

theorem mul_agrees (α : Ordinal.{u}) : (rep fun x : Ordinal.{u} => ω * x).Least α := by rw [← mvo_mul]; exact rep_least (minC_lift bs_strict) α

/-! ### What a closed set contains -/

section
variable {α β : Ordinal.{u}}

theorem dn_drop {L : List Ordinal.{u}} (h : Dn L) (k : ℕ) : Dn (L.drop k) := h.sublist (List.drop_sublist _ _)

/-- **All partial sums.** -/
theorem clS_part {S : Ordinal.{u} → Ordinal.{u}} {A : Set (Iio α)} (cA : ClS S A) {p y : Iio α} (hy : y ∈ A) (h : Part (p : Ordinal.{u}) y) : p ∈ A := by
  obtain ⟨L, k, dL, e, ep⟩ := h
  have key : ∀ k, ∀ q : Iio α, (q : Ordinal.{u}) = sm id (L.take k) → q ∈ A := by
    intro k
    induction k with
    | zero => intro q hq; exact cA.2.1 q (hq.trans rfl)
    | succ k ih =>
      intro q hq
      rcases Nat.lt_or_ge k L.length with l | l
      · have split : (y : Ordinal.{u}) = sm id (L.take k) + sm id (L.drop k) := by rw [← smA_app, List.take_append_drop, e]
        have hd : L.drop k = L[k] :: L.drop (k+1) := List.drop_eq_getElem_cons l
        have pos : 0 < sm id (L.drop k) := by
          rw [hd]; exact (pw_pos L[k]).trans_le le_self_add
        have lt : sm id (L.take k) < (y : Ordinal.{u}) := by rw [split]; exact lt_add_of_pos_right _ pos
        have lα := lt.trans (show (y : Ordinal.{u}) < α from y.2)
        have := cl_iff.mp cA.1 ⟨_, lα⟩ (ih ⟨_, lα⟩ rfl) y hy lt
        convert this
        rw [hq]
        change _ = sm id (L.take k) + ω ^ log ω ((y : Ordinal.{u}) - sm id (L.take k))
        rw [split, Ordinal.add_sub_cancel, hd, sm_log (hd ▸ dn_drop dL k), List.take_succ_eq_append_getElem l, smA_app]
        simp [sm]
      · refine ih q (hq.trans ?_)
        rw [List.take_of_length_le l, List.take_of_length_le (by omega)]
  exact key k p ep

/-- **The largest x with ω·x ≤ y.** -/
theorem clS_floor {A : Set (Iio α)} (cA : ClS (fun x : Ordinal.{u} => ω * x) A) {x y : Iio α} (hy : y ∈ A) (h : ω * (x : Ordinal.{u}) ≤ y) (h' : (y : Ordinal.{u}) < ω * (x + 1)) : x ∈ A := by
  obtain ⟨X, dX, eX⟩ := exists_nf (x : Ordinal.{u})
  have e1 : ω * (x : Ordinal.{u}) = sm id (X.map (bar Nat.succ)) := by
    rw [← congrFun mvo_mul (x : Ordinal.{u}), mvo, zero_add, ← eX, lift_sm bs_strict, sm_map]; rfl
  have l : (y : Ordinal.{u}) - ω * x < ω := by
    rw [mul_add, mul_one] at h'
    exact (Ordinal.sub_lt_of_le h).mpr h'
  obtain ⟨n, hn⟩ := lt_omega0.mp l
  have en : sm id (List.replicate n (0 : Ordinal.{u})) = n := by
    clear hn
    induction n with
    | zero => simp [sm]
    | succ n ih =>
      change ω ^ (0 : Ordinal.{u}) + sm id (List.replicate n 0) = _
      rw [ih, opow_zero]; exact_mod_cast Nat.add_comm 1 n
  have ey : sm id (X.map (bar Nat.succ) ++ List.replicate n 0) = (y : Ordinal.{u}) := by
    rw [smA_app, en, ← hn, ← e1]; exact Ordinal.add_sub_cancel_of_le h
  have dy : Dn (X.map (bar Nat.succ) ++ List.replicate n 0) := by
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_replicate.mpr (Or.inr le_rfl), fun a _ b hb => ?_⟩
    · rw [List.pairwise_map]; exact dX.imp fun q => bs_strict.monotone q
    · rw [List.eq_of_mem_replicate hb]; exact zero_le
  have mem := clS_part cA (p := ⟨ω * x, h.trans_lt y.2⟩) hy ⟨_, X.length, dy, ey, by rw [List.take_left' (by simp)]; exact e1⟩
  exact cA.2.2 x _ rfl mem

theorem clS_floor_add {A : Set (Iio α)} (cA : ClS (fun x : Ordinal.{u} => β + x) A) {x y : Iio α} (hy : y ∈ A) (h : β + (x : Ordinal.{u}) ≤ y) (h' : (y : Ordinal.{u}) < β + (x + 1)) : x ∈ A := by
  refine cA.2.2 x y (le_antisymm h ?_) hy
  rw [← add_assoc] at h'
  exact Order.lt_succ_iff.mp (h'.trans_eq (Order.succ_eq_add_one _).symm)

/-- **Closed sets are large.** -/
theorem mul_hull_big {A : Set (Iio α)} (cA : ClS (fun x : Ordinal.{u} => ω * x) A) (fA : A.Finite) {n : ℕ} {y : Iio α} (hy : y ∈ A) (e : (y : Ordinal.{u}) = ω ^ (n : Ordinal.{u})) : n + 2 ≤ A.ncard := by
  have pw (k : ℕ) (hk : k ≤ n) : (ω ^ (k : Ordinal.{u}) : Ordinal.{u}) < α := lt_of_le_of_lt (opow_le_opow_right omega0_pos (Nat.cast_le.mpr hk)) (e ▸ y.2)
  have down : ∀ j, ∀ k (hk : k ≤ n), k + j = n → (⟨_, pw k hk⟩ : Iio α) ∈ A := by
    intro j
    induction j with
    | zero => intro k hk h; convert hy; rw [e]; congr 2
    | succ j ih =>
      intro k hk h
      refine cA.2.2 _ _ ?_ (ih (k+1) (by omega) (by omega))
      change ω * ω ^ (k : Ordinal.{u}) = ω ^ ((k + 1 : ℕ) : Ordinal.{u})
      rw [show ((k + 1 : ℕ) : Ordinal.{u}) = 1 + k by exact_mod_cast Nat.add_comm k 1, opow_add, opow_one]
  have h0 : (0 : Ordinal.{u}) < α := (pw_pos _).trans (pw 0 (Nat.zero_le n))
  let f : Option (Fin (n+1)) → Iio α := fun i => i.elim ⟨0, h0⟩ fun k => ⟨_, pw k.val (Nat.lt_succ_iff.mp k.2)⟩
  have inj : Function.Injective f := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (congrArg (fun z : Iio α => (z : Ordinal.{u})) h) (pw_pos _).ne
    · exact absurd (congrArg (fun z : Iio α => (z : Ordinal.{u})) h) (pw_pos _).ne'
    · have h := congrArg (fun z : Iio α => (z : Ordinal.{u})) h
      have := (opow_right_inj one_lt_omega0).mp h
      exact congrArg some (Fin.ext (Nat.cast_injective this))
  have sub : Set.range f ⊆ A := by
    rintro _ ⟨_ | i, rfl⟩
    · exact cA.2.1 _ rfl
    · exact down (n - i.val) i.val (Nat.lt_succ_iff.mp i.2) (by have := i.2; omega)
  have := Set.ncard_le_ncard sub fA
  rwa [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin] at this

end

/-! ### Embeddings -/

section
variable {H K : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) (hK : StrictMono K) (comm : ∀ e, K (H e) = H (K e)) (refl : ∀ e, K e ∈ Set.range H → e ∈ Set.range H)
include hH hK comm refl

/-- **Embeddings from maps of the exponents.** -/
theorem lift_emb {α β : Ordinal.{u}} (hg : ∀ x : Iio α, lift K x < β) : (rep (mvo 0 H)).Emb α β fun x : Iio α => (⟨lift K x, hg x⟩ : Iio β) := by
  have app (x y : Ordinal.{u}) : lift K (x + y) = lift K x + lift K y := by
    obtain ⟨L, -, rfl⟩ := exists_nf x
    obtain ⟨M, -, rfl⟩ := exists_nf y
    rw [← smA_app, lift_sm hK, lift_sm hK, lift_sm hK, smA_app]
  have com (x : Ordinal.{u}) : lift H (lift K x) = lift K (lift H x) := by
    obtain ⟨L, -, rfl⟩ := exists_nf x
    have a {F G : Ordinal.{u} → Ordinal.{u}} (hF : StrictMono F) (hG : StrictMono G) : lift F (lift G (sm id L)) = sm id (L.map (F ∘ G)) := by
      rw [lift_sm hG, show sm G L = sm id (L.map G) by rw [sm_map]; rfl, lift_sm hF, sm_map, sm_map]; rfl
    rw [a hH hK, a hK hH, show H ∘ K = K ∘ H from funext fun e => (comm e).symm]
  refine ⟨⟨K, fun _ _ _ _ l => hK l, fun x ε h => ?_⟩, fun x hx => ?_, fun x y e => ?_, fun y ⟨z, e⟩ => ?_⟩
  · change lift K (x + ω ^ ε) = lift K x + _
    rw [app, lift_pw hK]
  · change lift K x = 0
    rw [hx, lift_zero hK]
  · change mvo 0 H (lift K x) = lift K y
    rw [← e, mvo, mvo, zero_add, zero_add, com]
  · obtain ⟨Y, dY, eY⟩ := exists_nf (y : Ordinal.{u})
    obtain ⟨Z, dZ, rfl⟩ := exists_nf z
    have e : mvo 0 H (sm id Z) = lift K y := e
    have m {F : Ordinal.{u} → Ordinal.{u}} (hF : StrictMono F) {M : List Ordinal.{u}} (h : Dn M) : Dn (M.map F) := by
      rw [Dn, List.pairwise_map]; exact h.imp fun q => hF.monotone q
    have q : Z.map H = Y.map K := sm_dn_inj (m hH dZ) (m hK dY) (by
      rw [sm_map, sm_map]; change sm H Z = sm K Y
      rw [← lift_sm hH, ← lift_sm hK, eY, ← e, mvo, zero_add])
    have : Y ∈ Set.range (List.map H) := by
      rw [Set.range_list_map]
      intro a ha
      refine refl a ?_
      have : K a ∈ Z.map H := by rw [q]; exact List.mem_map_of_mem ha
      obtain ⟨b, -, hb⟩ := List.mem_map.mp this
      exact ⟨b, hb⟩
    obtain ⟨X, rfl⟩ := this
    exact ⟨sm id X, by rw [mvo, zero_add, lift_sm hH, ← eY, sm_map]; rfl⟩

end

/-- Finite exponents are the same in all copies. -/
theorem mul_same {P : Nam} (g : GoodN P) {V W : ℕ → Ordinal.{u}} (hV : Val (mvo 0 (bar Nat.succ)) P V) (hW : Val (mvo 0 (bar Nat.succ)) P W) {a : ℕ} (ha : a < top (rankOf P.1)) (l : V a < ω) : W a = V a := by
  have l' : W a < ω := by
    by_contra q
    obtain ⟨s, h1, -, h3⟩ := mul_loop g hW ha (not_lt.mp q)
    have := lowm_bound hV (a, (1, 0)) (List.mem_flatMap.mpr ⟨_, h3, by rw [if_pos rfl]; exact List.mem_map.mpr ⟨a, h1, rfl⟩⟩)
    rw [ph_one] at this
    exact absurd l (not_lt.mpr this)
  obtain ⟨n, hn⟩ := lt_omega0.mp l
  obtain ⟨m, hm⟩ := lt_omega0.mp l'
  have := mul_fixed g hV n a ha hn
  rw [hn, hm, ← this, ← mul_fixed g hW m a ha hm]

/-- **Every embedding fixes the points below ω^ω.** -/
theorem mul_emb_fix {α β : Ordinal.{u}} {g : Iio α → Iio β} (hg : (rep fun x : Ordinal.{u} => ω * x).Emb α β g) (x : Iio α) (hx : (x : Ordinal.{u}) < ω ^ (ω : Ordinal.{u})) : (g x : Ordinal.{u}) = x := by
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), s, hc, e, -⟩ := hull_copyE mulS (m := 1) (by omega) fun _ => x
  have hd : CopyE (fun x : Ordinal.{u} => ω * x) P.1 (g ∘ c) := (rep_recover mulS α β g).mpr hg P c hc
  have hc : CopyE (fun x : Ordinal.{u} => ω * x) P.1 c := hc
  rw [← mvo_mul] at hc hd
  obtain ⟨V, hV, eV⟩ := (copyE_val P.2 _).mp hc
  obtain ⟨W, hW, eW⟩ := (copyE_val P.2 _).mp hd
  have ex : x = c (s 0) := congrFun e 0
  rw [ex] at hx ⊢
  refine (eW (s 0)).trans (Eq.trans ?_ (eV (s 0)).symm)
  refine sm_congr fun a ha => mul_same P.2 hV hW (lt_top (List.mem_of_mem_take ha)) ?_
  refine (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt ?_ hx)
  rw [eV]
  change _ ≤ sm V ((rankOf P.1.1).take _)
  obtain ⟨u, t, e⟩ := List.append_of_mem ha
  rw [e, smA_app]
  exact le_trans (le_self_add (a := ω ^ (V a))) (le_add_self)

/-- **An embedding that moves ω^ω.** -/
theorem mul_moves : ∃ (α β : Ordinal.{u}) (g : Iio α → Iio β) (x : Iio α), (rep fun x : Ordinal.{u} => ω * x).Emb α β g ∧ (x : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) ∧ (g x : Ordinal.{u}) = ω ^ (ω + 1 : Ordinal.{u}) := by
  classical
  let K : Ordinal.{u} → Ordinal.{u} := fun e => if e < ω then e else e + 1
  have k1 {e : Ordinal.{u}} (h : e < ω) : K e = e := if_pos h
  have k2 {e : Ordinal.{u}} (h : ω ≤ e) : K e = e + 1 := if_neg (not_lt.mpr h)
  have up {e : Ordinal.{u}} (h : ω ≤ e) : ω ≤ e + 1 := h.trans le_self_add
  have hK : StrictMono K := by
    intro x y l
    rcases lt_or_ge y ω with hy | hy
    · rw [k1 hy, k1 (l.trans hy)]; exact l
    · rw [k2 hy]
      rcases lt_or_ge x ω with hx | hx
      · rw [k1 hx]; exact l.trans_le le_self_add
      · rw [k2 hx, ← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ l
  have comm (e : Ordinal.{u}) : K (bar Nat.succ e) = bar Nat.succ (K e) := by
    rcases lt_or_ge e ω with h | h
    · obtain ⟨n, rfl⟩ := lt_omega0.mp h
      rw [k1 h, bar_nat, k1 (natCast_lt_omega0 _)]
    · rw [bar_big _ h, k2 h, bar_big _ (up h)]
  have refl (e : Ordinal.{u}) (h : K e ∈ Set.range (bar.{u} Nat.succ)) : e ∈ Set.range (bar.{u} Nat.succ) := by
    refine (bs_zero e).mpr ?_
    rintro rfl
    exact (bs_zero _).mp h (k1 omega0_pos)
  let α : Ordinal.{u} := ω ^ (ω : Ordinal.{u}) + 1
  have hx : (ω ^ (ω : Ordinal.{u}) : Ordinal.{u}) < α := (Order.lt_succ _).trans_eq (Order.succ_eq_add_one _)
  refine ⟨α, lift K α, fun x => ⟨lift K x, lift_strict hK x.2⟩, ⟨_, hx⟩, ?_, rfl, ?_⟩
  · rw [← mvo_mul]; exact lift_emb bs_strict hK comm refl fun x => lift_strict hK x.2
  · change lift K (ω ^ (ω : Ordinal.{u})) = _
    rw [lift_pw hK, k2 le_rfl]

/-- **The map itself is not an embedding.** -/
theorem mul_self_not {α : Ordinal.{u}} (h1 : 1 < α) : ¬ (rep fun x : Ordinal.{u} => ω * x).Emb α (ω * α) fun x : Iio α => (⟨ω * x, mulS x.2⟩ : Iio (ω * α)) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨x, hx⟩ := h ⟨1, h1⟩ ⟨1, rfl⟩
  have hx : ω * x = 1 := hx
  rcases eq_or_ne x 0 with rfl | n
  · rw [mul_zero] at hx; exact zero_ne_one hx
  · have : ω * 1 ≤ ω * x := mul_le_mul_right (Order.one_le_iff_ne_zero.mpr n) _
    rw [mul_one, hx] at this
    exact absurd one_lt_omega0 (not_lt.mpr this)

theorem add_self_not {β α : Ordinal.{u}} (hβ : β ≠ 0) (h1 : 0 < α) : ¬ (rep fun x : Ordinal.{u} => β + x).Emb α (β + α) fun x : Iio α => (⟨β + x, addS β x.2⟩ : Iio (β + α)) := by
  rintro ⟨-, h, -⟩
  have : β + 0 = 0 := h ⟨0, h1⟩ rfl
  rw [add_zero] at this; exact hβ this

/-! ### Summary -/

/-- The maps of this section: ξ ↦ β + ξ for an ordinal β, and ξ ↦ ω·ξ. -/
def Shift (S : Ordinal.{u} → Ordinal.{u}) : Prop := (∃ β, S = fun x => β + x) ∨ S = fun x => ω * x

theorem Shift.strict {S : Ordinal.{u} → Ordinal.{u}} : Shift S → StrictMono S := by
  rintro (⟨β, rfl⟩ | rfl)
  exacts [addS β, mulS]

theorem Shift.least {S : Ordinal.{u} → Ordinal.{u}} : Shift S → ∀ α : Ordinal.{u}, (rep S).Least α := by
  rintro (⟨β, rfl⟩ | rfl)
  exacts [add_agrees β, mul_agrees]

/-- **The representation theorem.** The level passes the five parts. (1) The copies are exactly the finite closed sets (and the empty set). (2) Two of them, in any two worlds, are copies of one pattern iff they
are isomorphic. (3) The maps that keep the copies are the embeddings. (4) Every finite set has a finite least closed superset, which does not go above it. (5) Every finite set lies in a copy whose pattern determines
what its copies look like, and there are finitely many kinds for each size. -/
theorem closed_rep {S : Ordinal.{u} → Ordinal.{u}} (h : Shift S) : (rep S).Passes ∧
    (∀ (α : Ordinal.{u}) (A : Set (Iio α)), (A.Finite ∧ (A = ∅ ∨ ClS S A)) ↔ ∃ (P : (rep S).Pat) (c : Fin ((rep S).size P) → Iio α), (rep S).Copy P α c ∧ Set.range c = A) ∧
    (∀ (α β : Ordinal.{u}) (A : Set (Iio α)) (B : Set (Iio β)), A.Finite → ClS S A → ClS S B →
      ((∃ (P : (rep S).Pat) (c : Fin ((rep S).size P) → Iio α) (d : Fin ((rep S).size P) → Iio β), (rep S).Copy P α c ∧ (rep S).Copy P β d ∧ Set.range c = A ∧ Set.range d = B) ↔ IsoS S A B)) ∧
    (∀ α β : Ordinal.{u}, (rep S).Recover α β) ∧
    (∀ (α : Ordinal.{u}) (F : Set (Iio α)), F.Finite → ∃ A : Set (Iio α), A.Finite ∧ ClS S A ∧ F ⊆ A ∧ (∀ B, ClS S B → F ⊆ B → A ⊆ B) ∧ ∀ a ∈ A, (a : Ordinal.{u}) = 0 ∨ ∃ x ∈ F, a ≤ x) ∧
    (rep S).Lies ∧ (rep S).Few := by
  refine ⟨?_, fun α A => rep_closed h.strict A, fun α β A B hA cA cB => rep_iso h.strict hA (Or.inr cA) (Or.inr cB), rep_recover h.strict, fun α F hF => exists_hullE h.strict hF, rep_lies h.strict, rep_few⟩
  rcases h with ⟨β, rfl⟩ | rfl
  exacts [add_passes β, mul_passes]

/-- **The restriction theorem.** Φ is a property of m points that depends only on the pattern of a closed set around them and their places in it. -/
theorem closed_parts {S : Ordinal.{u} → Ordinal.{u}} (h : Shift S) {m : ℕ} (hm : 0 < m) (Φ : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop)
    (inv : ∀ (P : (rep S).Pat) (α β : Ordinal.{u}) (c : Fin ((rep S).size P) → Iio α) (d : Fin ((rep S).size P) → Iio β) (s : Fin m → Fin ((rep S).size P)),
      (rep S).Copy P α c → (rep S).Copy P β d → Φ α (c ∘ s) → Φ β (d ∘ s)) :
    ∃ T : Set (Σ P : (rep S).Pat, Fin m → Fin ((rep S).size P)), T.Finite ∧
      (∀ q ∈ T, ∀ (α : Ordinal.{u}) (c : Fin ((rep S).size q.1) → Iio α), (rep S).Copy q.1 α c → Φ α (c ∘ q.2)) ∧
      (∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Minimal (Φ α) ρ ↔ ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
      ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Φ α ρ → ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i :=
  rep_parts h.strict h.least hm Φ inv

/-- ρ has the type (P, s): its least closed superset is a copy of P, with ρ at the places s. -/
def HasType (S : Ordinal.{u} → Ordinal.{u}) (P : (rep S).Pat) {m : ℕ} (s : Fin m → Fin ((rep S).size P)) (α : Ordinal.{u}) (ρ : Fin m → Iio α) : Prop :=
  ∃ x : Fin ((rep S).size P) → Iio α, (rep S).Copy P α x ∧ ρ = x ∘ s ∧ ∀ B, ClS S B → Set.range ρ ⊆ B → Set.range x ⊆ B

/-- **Every tuple has a type.** -/
theorem exists_type {S : Ordinal.{u} → Ordinal.{u}} (h : StrictMono S) {α : Ordinal.{u}} {m : ℕ} (ρ : Fin m → Iio α) : ∃ (P : (rep S).Pat) (s : Fin m → Fin ((rep S).size P)), HasType S P s α ρ := by
  obtain ⟨A, fA, cA, h1, h2, -⟩ := exists_hullE h (Set.finite_range ρ)
  obtain ⟨P, c, hc, rfl⟩ := (rep_closed h A).mp ⟨fA, Or.inr cA⟩
  choose s hs using fun i => h1 ⟨i, rfl⟩
  exact ⟨P, s, c, hc, funext fun i => (hs i).symm, h2⟩

/-- **The hypothesis of `closed_parts` holds for the types**, so also for all unions of types. -/
theorem hasType_inv {S : Ordinal.{u} → Ordinal.{u}} (h : StrictMono S) (P : (rep S).Pat) {m : ℕ} (hm : 0 < m) (s : Fin m → Fin ((rep S).size P)) (Q : (rep S).Pat) (α β : Ordinal.{u})
    (c : Fin ((rep S).size Q) → Iio α) (d : Fin ((rep S).size Q) → Iio β) (t : Fin m → Fin ((rep S).size Q)) (hc : (rep S).Copy Q α c) (hd : (rep S).Copy Q β d)
    (H : HasType S P s α (c ∘ t)) : HasType S P s β (d ∘ t) := by
  have hc : CopyE S Q.1 c := hc
  have hd : CopyE S Q.1 d := hd
  have ic : Function.Injective c := hc.1.1.1.1.injective
  have id' : Function.Injective d := hd.1.1.1.1.injective
  obtain ⟨x, hx, e, low⟩ := H
  have q0 : 0 < Q.1.1.1 := Nat.zero_lt_of_lt (show (t ⟨0, hm⟩).val < Q.1.1.1 from (t ⟨0, hm⟩).2)
  have sub (j) : ∃ k, c k = x j := low _ (copyE_closed h Q.2 q0 hc) (Set.range_comp_subset_range _ _) ⟨j, rfl⟩
  choose r hr using sub
  obtain rfl : c ∘ r = x := funext hr
  have ts : t = r ∘ s := funext fun i => ic (congrFun e i)
  refine ⟨d ∘ r, copyE_same h hc hd r hx, by rw [ts]; rfl, fun B cB hB => ?_⟩
  -- the least closed superset in β comes from one in α
  obtain ⟨A, fA, cA, h1, h2, -⟩ := exists_hullE h (Set.finite_range (d ∘ t))
  have Ad : A ⊆ Set.range d := h2 _ (copyE_closed h Q.2 q0 hd) (Set.range_comp_subset_range _ _)
  obtain ⟨R, (e' : Fin R.1.1.1 → Iio β), he, rfl⟩ := (rep_closed h A).mp ⟨fA, Or.inr cA⟩
  choose r' hr' using fun k => Ad ⟨k, rfl⟩
  obtain rfl : d ∘ r' = e' := funext hr'
  have hk (i : Fin m) : ∃ k, r' k = t i := by
    obtain ⟨k, hk⟩ := h1 ⟨i, rfl⟩
    exact ⟨k, id' hk⟩
  have r0 : 0 < R.1.1.1 := by obtain ⟨k, -⟩ := hk ⟨0, hm⟩; exact Nat.zero_lt_of_lt k.2
  have := low _ (copyE_closed h R.2 r0 (copyE_same h hd hc r' he)) (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hk i
    exact ⟨k, congrArg c hk⟩)
  rintro _ ⟨j, rfl⟩
  obtain ⟨k, hk⟩ := this ⟨j, rfl⟩
  have : r' k = r j := ic hk
  refine h2 B cB hB ⟨k, ?_⟩
  exact congrArg d this

end LogicUnity.CrossRepo.MainBenchMrp
