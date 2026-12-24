import LogicUnity.CrossRepo.RoadWeakBaseCltOrd

/-!
# WEAK BASE: two additions on closed sets in models of RCA₀

* **`ca_iff_closD`**: "along every well-order one function gives the least copies of all data D" is equivalent to ACA₀. `ca_iff_clos` says this for patterns given as closed tuples; `closD_iff`: the two forms agree.
* **`occ_set`**: along each linear order the data that occur form a set of the model.
-/

namespace LogicUnity.CrossRepo.WeakBase.More
open LogicUnity.CrossRepo.WeakBase RCA0
universe u
variable {𝔐 : Model.{u}} [RCA0 𝔐]
set_option autoImplicit false

variable (𝔐) in
/-- One function to all least copies, with data D as patterns. -/
def ClosFunD : Prop := ∀ D' L : Set 𝔐.N, WO D' L → ∃ F, ∃ f : IsFun F, ∀ D, AxD D → (∃ c, CopD D' L D c) → LeaD D' L D (f.val D)

theorem lea_iff {D' L : Set 𝔐.N} {D y c : 𝔐.N} (h : CopD Set.univ (NLt 𝔐) D y) : LeaD D' L D c ↔ LeastCop (NLt 𝔐) D' L y c := by
  unfold LeaD LeastCop
  rw [h.1.len]
  exact and_congr (copD_iff h) (forall_congr' fun c' => imp_congr_left (copD_iff h))

/-- The two forms agree, so `ca_iff_clos` holds for data too. -/
theorem closD_iff : ClosFunD 𝔐 ↔ ClosFun 𝔐 := by
  have l₀ := nlt_lin (𝔐 := 𝔐)
  constructor
  · intro H D' L w
    obtain ⟨F, f, hf⟩ := H D' L w
    obtain ⟨g, hg⟩ := fun1 (𝔐 := 𝔐) (R := fun y D => (Pat Set.univ (NLt 𝔐) y ∧ (AxD D ∧ CopD Set.univ (NLt 𝔐) D y)) ∨ (¬ Pat Set.univ (NLt 𝔐) y ∧ D = 0))
      (Sig0.sig1 (by bdd [sig_pat l₀, sig_axD, sig_copD l₀]))
      (fun y => by
        by_cases h : Pat Set.univ (NLt 𝔐) y
        · obtain ⟨D, h1, -⟩ := ax_of_closed l₀ h; exact ⟨D, .inl ⟨h, h1⟩⟩
        · exact ⟨0, .inr ⟨h, rfl⟩⟩)
      (by
        rintro y D E (⟨h, a, b⟩ | ⟨h, a⟩) (⟨k, a', b'⟩ | ⟨k, a'⟩)
        · obtain ⟨D₀, -, q⟩ := ax_of_closed l₀ h; exact (q D a.1 b).trans (q E a'.1 b').symm
        · exact absurd h k
        · exact absurd k h
        · exact a.trans a'.symm)
    obtain ⟨k, hk⟩ := g.comp f
    refine ⟨_, k, fun y hy ⟨c, hc⟩ => ?_⟩
    obtain ⟨-, a, b⟩ := (hg y).resolve_right fun q => q.1 hy
    rw [hk]
    exact (lea_iff b).mp (hf _ a ⟨c, (copD_iff b).mpr hc⟩)
  · intro H D' L w
    obtain ⟨F, f, hf⟩ := H D' L w
    obtain ⟨K, g, hg⟩ := can_fun (𝔐 := 𝔐)
    obtain ⟨k, hk⟩ := g.comp f
    refine ⟨_, k, fun D A ⟨c, hc⟩ => ?_⟩
    have b := (hg D A).2.1
    rw [hk]
    exact (lea_iff b).mpr (hf _ (copD_closed l₀ A b) ⟨c, (copD_iff b).mp hc⟩)

theorem ca_iff_closD : SigmaCA 𝔐 ↔ ClosFunD 𝔐 := ca_iff_clos.trans closD_iff.symm

theorem sig_sdL {n : ℕ} {a b c : (Fin n → 𝔐.N) → 𝔐.N} (ha : Fn0 a) (hb : Fn0 b) (hc : Fn0 c) : Sig0 𝔐 fun v => SdL (a v) (b v) (c v) := by
  refine Sig0.app3 (P := SdL) ?_ ha hb hc
  unfold SdL Sdp datR
  bdd [Fn0.tup nlt_lin, Fn0.ent, Fn0.fst, Fn0.snd, fn_d3, fn_d5, Fn0.tri]

/-- An initial part of an increasing tuple. -/
theorem tup_cut {D' L : Set 𝔐.N} {m k e : 𝔐.N} (h : Tup D' L m e) (hk : k ≤ m) : ∃ e', Tup D' L k e' := by
  obtain ⟨e', h1, h2, h3⟩ := seq_fn (g := fun i => ent e i) (.ent (.const e) (.var 0)) k
  exact ⟨e', h1, h2, fun i hi => by rw [h3 i hi]; exact h.dom i (hi.trans_le hk), fun i hi j hj => by rw [h3 i hi, h3 j (hj.trans hi)]; exact h.inc i (hi.trans_le hk) j hj⟩

/-- **Along each linear order the patterns that occur form a set of the model.** The proof distinguishes whether the order has m elements for every m. -/
theorem occ_set {D' L : Set 𝔐.N} (l : Lin D' L) : {D | AxD D ∧ ∃ c, CopD D' L D c} ∈ 𝔐.sets := by
  by_cases all : ∀ m, ∃ e, Tup D' L m e
  · have : {D : 𝔐.N | AxD D ∧ ∃ c, CopD D' L D c} = {D | AxD D} := Set.ext fun D => and_iff_left_of_imp fun A => by
      obtain ⟨m, h, -⟩ := sdN_ex D; exact (occ_names l A h).mpr (all m)
    rw [this]; exact set0 (sig_axD (.var 0))
  · push Not at all
    obtain ⟨m, hm⟩ := all
    have char (D : 𝔐.N) : (AxD D ∧ ∃ c, CopD D' L D c) ↔ AxD D ∧ ∀ w, SdL D (fst w) (snd w) → ∃ e, Tup D' L (fst w) e := by
      refine and_congr_right fun A => ⟨fun h w hw => (occ_names l A ⟨_, hw⟩).mp h, fun h => ?_⟩
      obtain ⟨k, ⟨e, he⟩, -⟩ := sdN_ex D
      exact (occ_names l A ⟨e, he⟩).mpr (by have := h (pair k e); rw [fst_pair, snd_pair] at this; exact this he)
    -- the least number without a tuple
    obtain ⟨k, hk, mk⟩ := pi_least (P := fun m => ∀ e, ¬ Tup D' L m e) (Pi1.mk (R := fun v e => ¬ Tup D' L (v 0) e) (by bdd [Fn0.tup l])) (a := m) hm
    have ex (j : 𝔐.N) : (∃ e, Tup D' L j e) ↔ j < k := by
      constructor
      · rintro ⟨e, he⟩; by_contra c; obtain ⟨e', h'⟩ := tup_cut he (not_lt.mp c); exact hk e' h'
      · intro h; by_contra c; exact mk j h fun e he => c ⟨e, he⟩
    refine comprehension _ ((Sig1.mk (R := fun v c => AxD (v 0) ∧ CopD D' L (v 0) c) (by bdd [sig_axD, sig_copD l])).of_iff fun v => ⟨fun ⟨a, c, h⟩ => ⟨c, a, h⟩, fun ⟨c, a, h⟩ => ⟨a, c, h⟩⟩)
      ((Pi1.mk (R := fun v w => AxD (v 0) ∧ (SdL (v 0) (fst w) (snd w) → fst w < k)) (by bdd [sig_axD, sig_sdL, Fn0.fst, Fn0.snd])).of_iff fun v => ?_)
    rw [char]
    exact ⟨fun ⟨a, h⟩ w => ⟨a, fun q => (ex _).mp (h w q)⟩, fun h => ⟨(h 0).1, fun w q => (ex _).mpr ((h w).2 q)⟩⟩

#print axioms ca_iff_closD
#print axioms occ_set
end LogicUnity.CrossRepo.WeakBase.More
