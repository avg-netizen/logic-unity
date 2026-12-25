import LogicUnity.CrossRepo.RoadWeakBaseNamStd
import LogicUnity.CrossRepo.RoadWeakBaseNamTab

/-!
# WEAK BASE: finite closed supersets for ξ ↦ β + ξ, in every model of RCA₀

* `ClsF`: closed tuples by a bounded condition: 0, all beginnings of a member, and for each member that is not below β its preimage. `closed_iff`: this is `ClosedB`.
* **`closed_sup`**: for every linear order X, every β and every finite set of names there is a finite closed set that contains it. The reason: the preimage of x under β + · is a part of x at its end. So the connected parts of the given names, together with 0, form a closed set;
  no search and no induction along the steps is needed, also if β has a nonstandard number of terms.
* **`least_sup`**: there is a least one: it is contained in every finite closed set that contains the given names.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **Closed tuples, as a bounded condition.** -/
def ClsF (D L : Set 𝔐.N) (B y : 𝔐.N) : Prop := Tup (Pw D L) (LexL L) (len y) y ∧ ((∃ p, p < len y ∧ len (ent y p) = 0) ∧
  ((∀ p, p < len y → ∀ k, k < len (ent y p) + 1 → ∃ q, q < len y ∧ (len (ent y q) = k ∧ ∀ i, i < k → ent (ent y q) i = ent (ent y p) i)) ∧
    ∀ q, q < len y → ¬ LexS L (ent y q) B → ∃ r, r < len y ∧ AddR L B (ent y r) (ent y q)))

section
variable {D L : Set 𝔐.N} (l : Lin D L) {B y : 𝔐.N}
include l

theorem clsF_sig (B : 𝔐.N) {k : ℕ} {a : (Fin k → 𝔐.N) → 𝔐.N} (ha : Fn0 a) : Sig0 𝔐 fun v => ClsF D L B (a v) := by
  refine Sig0.app1 (P := ClsF D L B) ?_ ha
  have hL := l.graph
  unfold ClsF; bdd [Fn0.tup (pw_lin l), Fn0.lexS hL, Fn0.addR hL, Fn0.len, Fn0.ent]

theorem closed_iff (hB : B ∈ Pw D L) : ClosedB D L B y ↔ ClsF D L B y := by
  constructor
  · intro h
    refine ⟨h.tup, h.zero, fun p hp k hk => h.prefixes hp k ((lt_succ_le _ _).mp hk), fun q hq b => ?_⟩
    obtain ⟨z, hz, a⟩ := (val_iff l hB (h.tup.dom q hq)).mpr b
    obtain ⟨r, hr, rfl⟩ := h.pre z hz q hq a
    exact ⟨r, hr, a⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun p _ q hq z hz s => ?_, fun z hz q hq a => ?_⟩
    · obtain ⟨k, k1, k2, k3⟩ := stop_pre s
      obtain ⟨r, hr, r1, r2⟩ := h3 q hq (k + 1) ((lt_succ_le _ _).mpr ((succ_le _ _).mpr k1))
      exact ⟨r, hr, seq_ext (h1.dom r hr).1 hz.1 (r1.trans k2.symm) fun i hi => (r2 i (r1 ▸ hi)).trans (k3 i (r1 ▸ hi)).symm⟩
    · obtain ⟨r, hr, b⟩ := h4 q hq ((val_iff l hB (h1.dom q hq)).mp ⟨z, hz, a⟩)
      exact ⟨r, hr, add_canc l hB (h1.dom r hr).1 hz.1 b a⟩

/-- A finite set of names that contains 0, the beginnings and the preimages is closed, listed in increasing order. -/
theorem closed_mk (hB : B ∈ Pw D L) {S : 𝔐.N → Prop} (hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0)) (sub : ∀ z, S z → z ∈ Pw D L) {b : 𝔐.N} (bd : ∀ z, S z → z < b) (z0 : S 0)
    (pre : ∀ x z, S x → IsSeq z → len z ≤ len x → (∀ i, i < len z → ent z i = ent x i) → S z) (inv : ∀ x z, S x → z ∈ Pw D L → AddR L B z x → S z) :
    ∃ y, ClosedB D L B y ∧ ∀ z, (∃ p, p < len y ∧ ent y p = z) ↔ S z := by
  obtain ⟨y, y1, y2⟩ := sort_ex (pw_lin l) hS sub b
  have y2 (z : 𝔐.N) : (∃ p, p < len y ∧ ent y p = z) ↔ S z := (y2 z).trans ⟨fun h => h.2, fun h => ⟨bd z h, h⟩⟩
  refine ⟨y, (closed_iff l hB).mpr ⟨y1, ?_, fun p hp k hk => ?_, fun q hq h => ?_⟩, y2⟩
  · obtain ⟨p, hp, e⟩ := (y2 0).mpr z0; exact ⟨p, hp, by rw [e, len_zero]⟩
  · obtain ⟨z, h1, h2, h3⟩ := seq_fn (g := fun i => ent (ent y p) i) (.ent (.const _) (.var 0)) k
    obtain ⟨q, hq, rfl⟩ := (y2 z).mpr (pre _ z ((y2 _).mp ⟨p, hp, rfl⟩) h1 (h2 ▸ (lt_succ_le _ _).mp hk) fun i hi => h3 i (h2 ▸ hi))
    exact ⟨q, hq, h2, h3⟩
  · obtain ⟨z, hz, a⟩ := (val_iff l hB (y1.dom q hq)).mpr h
    obtain ⟨r, hr, rfl⟩ := (y2 z).mpr (inv _ z ((y2 _).mp ⟨q, hq, rfl⟩) hz a)
    exact ⟨r, hr, a⟩

/-- **Finite closed supersets.** s lists finitely many names. -/
theorem closed_sup (hB : B ∈ Pw D L) {s : 𝔐.N} (hs : ∀ i, i < len s → ent s i ∈ Pw D L) : ∃ y, ClosedB D L B y ∧ ∀ i, i < len s → ∃ p, p < len y ∧ ent y p = ent s i := by
  let S (z : 𝔐.N) : Prop := z ∈ Pw D L ∧ (len z = 0 ∨ ∃ i, i < len s ∧ ∃ k, k < len (ent s i) + 1 ∧ (k + len z ≤ len (ent s i) ∧ ∀ j, j < len z → ent z j = ent (ent s i) (k + j)))
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0) := by simp only [S]; bdd [Fn0.memF (pw_lin l).dom, Fn0.len, Fn0.ent]
  obtain ⟨w, hw⟩ := cert_ex (s + 1) s
  have bd (z : 𝔐.N) (h : S z) : z < w + 1 := by
    obtain ⟨h1, h | ⟨i, -, k, -, h2, h3⟩⟩ := h
    · rw [eq_nil h1.1 h]; exact pos_iff_ne_zero.mpr (succ_ne_zero _)
    · exact (hw.bd h1.1 (le_add_self.trans (h2.trans ((len_le _).trans (ent_le _ _)))) fun j hj => by
        rw [h3 j hj]; exact (lt_succ_le _ _).mpr ((ent_le _ _).trans (ent_le _ _))).trans (lt_succ_self w)
  have pre (x z : 𝔐.N) (h : S x) (hz : IsSeq z) (le : len z ≤ len x) (e : ∀ i, i < len z → ent z i = ent x i) : S z := by
    obtain ⟨h1, h⟩ := h
    refine ⟨⟨hz, fun i hi => e i hi ▸ h1.2.1 i (hi.trans_le le), fun i hi j hj => ?_⟩, ?_⟩
    · rw [e i hi, e j (hj.trans hi)]; exact h1.2.2 i (hi.trans_le le) j hj
    · rcases h with h | ⟨i, hi, k, hk, h2, h3⟩
      · exact .inl (le_antisymm (h ▸ le) zero_le)
      · exact .inr ⟨i, hi, k, hk, (add_le_add_right le k).trans h2, fun j hj => (e j hj).trans (h3 j (hj.trans_le le))⟩
  have inv (x z : 𝔐.N) (h : S x) (hz : z ∈ Pw D L) (a : AddR L B z x) : S z := by
    obtain ⟨h1, h⟩ := h
    refine ⟨hz, ?_⟩
    obtain ⟨c, c1, -, c2, c3⟩ := add_tail a hz.1
    rcases h with h | ⟨i, hi, k, hk, h2, h3⟩
    · exact .inl (le_antisymm (h ▸ c2 ▸ le_add_self) zero_le)
    · have q : k + c + len z ≤ len (ent s i) := by rw [_root_.add_assoc, c2]; exact h2
      exact .inr ⟨i, hi, k + c, (lt_succ_le _ _).mpr (le_self_add.trans q), q, fun j hj => by
        rw [c3 j hj, h3 _ (c2 ▸ add_lt_add_right hj c), _root_.add_assoc]⟩
  obtain ⟨y, y1, y2⟩ := closed_mk l hB hS (fun z h => h.1) bd ⟨pw_nil, .inl len_zero⟩ pre inv
  exact ⟨y, y1, fun i hi => (y2 _).mpr ⟨hs i hi, .inr ⟨i, hi, 0, pos_iff_ne_zero.mpr (succ_ne_zero _), by rw [zero_add], fun j _ => by rw [zero_add]⟩⟩⟩

/-- **The least finite closed superset.** -/
theorem least_sup (hB : B ∈ Pw D L) {s : 𝔐.N} (hs : ∀ i, i < len s → ent s i ∈ Pw D L) : ∃ y, (ClosedB D L B y ∧ ∀ i, i < len s → ∃ p, p < len y ∧ ent y p = ent s i) ∧
    ∀ y', ClosedB D L B y' → (∀ i, i < len s → ∃ p, p < len y' ∧ ent y' p = ent s i) → ∀ p, p < len y → ∃ q, q < len y' ∧ ent y' q = ent y p := by
  have o := pw_lin l
  obtain ⟨x, x1, x2⟩ := closed_sup l hB hs
  obtain ⟨w, hw⟩ := cert_ex (x + 1) x
  let S (z : 𝔐.N) : Prop := (∃ p, p < len x ∧ ent x p = z) ∧ ∀ y, y < w → ClsF D L B y → (∀ i, i < len s → ∃ p, p < len y ∧ ent y p = ent s i) → ∃ p, p < len y ∧ ent y p = z
  have hS : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => S (v 0) := by simp only [S]; bdd [clsF_sig l B, Fn0.len, Fn0.ent]
  have mk {y : 𝔐.N} (hy : ClosedB D L B y) (z : 𝔐.N) : (∃ p, p < len y ∧ ent y p = z) → z ∈ Pw D L := by rintro ⟨p, hp, rfl⟩; exact hy.tup.dom p hp
  -- closed sets contain 0, beginnings and preimages
  have c0 {y : 𝔐.N} (hy : ClosedB D L B y) : ∃ p, p < len y ∧ ent y p = 0 := by obtain ⟨p, hp, e⟩ := hy.zero; exact ⟨p, hp, eq_nil (hy.tup.dom p hp).1 e⟩
  have c1 {y u z : 𝔐.N} (hy : ClosedB D L B y) (h : ∃ p, p < len y ∧ ent y p = u) (hz : IsSeq z) (le : len z ≤ len u) (e : ∀ i, i < len z → ent z i = ent u i) : ∃ p, p < len y ∧ ent y p = z := by
    obtain ⟨p, hp, rfl⟩ := h
    obtain ⟨q, hq, q1, q2⟩ := hy.prefixes hp _ le
    exact ⟨q, hq, seq_ext (hy.tup.dom q hq).1 hz q1 fun i hi => (q2 i (q1 ▸ hi)).trans (e i (q1 ▸ hi)).symm⟩
  have c2 {y u z : 𝔐.N} (hy : ClosedB D L B y) (h : ∃ p, p < len y ∧ ent y p = u) (hz : z ∈ Pw D L) (a : AddR L B z u) : ∃ p, p < len y ∧ ent y p = z := by
    obtain ⟨p, hp, rfl⟩ := h; exact hy.pre z hz p hp a
  have cl {y : 𝔐.N} (h : ClsF D L B y) : ClosedB D L B y := (closed_iff l hB).mpr h
  obtain ⟨y, y1, y2⟩ := closed_mk l hB hS (fun z h => mk x1 z h.1) (b := x + 1) (fun z ⟨⟨p, _, h⟩, _⟩ => h ▸ (lt_succ_le _ _).mpr (ent_le _ _)) ⟨c0 x1, fun y _ h _ => c0 (cl h)⟩
    (fun u z h hz le e => ⟨c1 x1 h.1 hz le e, fun y hy k k' => c1 (cl k) (h.2 y hy k k') hz le e⟩) (fun u z h hz a => ⟨c2 x1 h.1 hz a, fun y hy k k' => c2 (cl k) (h.2 y hy k k') hz a⟩)
  refine ⟨y, ⟨y1, fun i hi => (y2 _).mpr ⟨x2 i hi, fun y' _ _ h => h i hi⟩⟩, fun y' h1 h2 p hp => ?_⟩
  -- the common part of x and y'
  obtain ⟨t, t1, t2⟩ := closed_mk l hB (S := fun z => (∃ p, p < len x ∧ ent x p = z) ∧ ∃ p, p < len y' ∧ ent y' p = z) (by bdd [Fn0.len, Fn0.ent]) (fun z h => mk x1 z h.1) (b := x + 1)
    (fun z ⟨⟨p, _, h⟩, _⟩ => h ▸ (lt_succ_le _ _).mpr (ent_le _ _)) ⟨c0 x1, c0 h1⟩ (fun u z h hz le e => ⟨c1 x1 h.1 hz le e, c1 h1 h.2 hz le e⟩) (fun u z h hz a => ⟨c2 x1 h.1 hz a, c2 h1 h.2 hz a⟩)
  have tl : len t ≤ len x := by
    rcases zero_or_succ (len t) with e | ⟨k, e⟩
    · rw [e]; exact zero_le
    · obtain ⟨i, hi, q⟩ := ((t2 _).mp ⟨k, e ▸ lt_succ_self k, rfl⟩).1
      rw [e]; exact (succ_le _ _).mpr ((idx o t1.tup x1.tup le_rfl (fun j hj => ((t2 _).mp ⟨j, hj, rfl⟩).1) k (e ▸ lt_succ_self k) i hi q).trans_lt hi)
  have tw : t < w := hw.bd t1.tup.seq (tl.trans (len_le x)) fun i hi => by obtain ⟨j, -, q⟩ := ((t2 _).mp ⟨i, hi, rfl⟩).1; rw [← q]; exact (lt_succ_le _ _).mpr (ent_le _ _)
  exact ((t2 _).mp (((y2 _).mp ⟨p, hp, rfl⟩).2 t tw ((closed_iff l hB).mp t1) fun i hi => (t2 _).mpr ⟨x2 i hi, h2 i hi⟩)).2
end

end LogicUnity.CrossRepo.WeakBase
