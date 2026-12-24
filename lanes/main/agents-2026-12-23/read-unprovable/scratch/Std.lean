import LogicUnity.CrossRepo.RoadWeakBaseUnprovRest
import LogicUnity.CrossRepo.RoadWeakBaseUnpSetMain
import LogicUnity.CrossRepo.RoadWeakBaseLoeStd
import LogicUnity.CrossRepo.RoadWeakBaseMain
/-! Second reading of `finite_unprov`: what the sentences say on ℕ, in the types of the library. No step uses that a sentence is true. -/
namespace ReadUnprov
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Ktc LogicUnity.CrossRepo.WeakBase.Kcn LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal LogicUnity.CrossRepo.PointerCover.Stack
set_option autoImplicit false

/-! ### Terms over c and f -/
section
open Ftm Ftm.T3
theorem tcf_cod (t : T3) : Tcf t.cod ↔ t.NoG := by
  have e : ¬ ((1:standard.N) + 1 + 1 = 1 + 1) := by change ¬ ((3:ℕ) = 2); decide
  induction t with
  | c => exact iff_of_true (cx_cc sig_f3 sig_all) trivial
  | g x _ => exact iff_of_false (fun h => e ((cx_gg sig_f3 sig_all (x := x.cod)).mp h).1) id
  | f x y z a b d =>
    refine (cx_ff sig_f3 sig_all (x := x.cod) (y := y.cod) (z := z.cod)).trans ?_
    exact ⟨fun h => ⟨a.mp h.2.1, b.mp h.2.2.1, d.mp h.2.2.2⟩, fun h => ⟨rfl, a.mpr h.1, b.mpr h.2.1, d.mpr h.2.2⟩⟩
theorem ftc_std : Tru standard ftcSent ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ t : ℕ → T3, (∀ i, i < n → (t i).NoG ∧ (t i).size ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Le (t i) (t j) := by
  classical
  rw [tru_ftcSent]
  refine forall_congr' fun k => exists_congr fun n => ⟨fun h t ht => ?_, fun h s hs => ?_⟩
  · obtain ⟨-, -, val⟩ := mkS_spec (𝔐 := standard) (g := fun i => (t i).cod) (Std.fn_all fun i => (t i).cod) n
    obtain ⟨i, j, l, l', e⟩ := h (mkS (𝔐 := standard) n fun i => (t i).cod) fun i hi => by
      rw [val i hi]; exact ⟨(tcf_cod _).mpr (ht i hi).1, by rw [sy_cod]; exact Std.nn_le.mpr (ht i hi).2⟩
    rw [val i (l.trans l'), val j l'] at e
    exact ⟨i, j, l, l', emb_cod.mp e⟩
  · have c (i : ℕ) : ∃ t : T3, i < n → t.cod = ent (𝔐 := standard) s i := by
      by_cases hi : i < n
      · obtain ⟨t, e⟩ := (tgf_cod _).mp (tcf_tgf (hs i hi).1); exact ⟨t, fun _ => e⟩
      · exact ⟨.c, fun h => absurd h hi⟩
    choose t e using c
    obtain ⟨i, j, l, l', r⟩ := h t fun i hi => by
      have := hs i hi
      rw [← e i hi, sy_cod, tcf_cod] at this; exact ⟨this.1, Std.nn_le.mp this.2⟩
    exact ⟨i, j, l, l', by rw [← e i (l.trans l'), ← e j l']; exact emb_cod.mpr r⟩
end

/-! ### Tapes -/
section
open RoadFiniteProof.Reduce
theorem ls_ct : ∀ U : LogicUnity.TrackA.Raw.Pat, Ls (ct U)
  | [] => ls_nil
  | _ :: U => ls_cons.mpr (ls_ct U)
theorem rcg_ct (U : LogicUnity.TrackA.Raw.Pat) : Rcg (ct U) ↔ Recognized U := by
  rw [Rcg, prs_std, Ne, oc_zero, Recognized, Option.isSome_iff_ne_none]
theorem fin_std (B : ℕ → ℕ → ℕ) : (∀ k : standard.N, ∃ n : standard.N, ∀ s : standard.N, (∀ i, i < n → Ls (ent s i) ∧ Rcg (ent s i) ∧ leng (ent s i) ≤ nn (B k i)) → ∃ i j, i < j ∧ j < n ∧ Cov (ent s i) (ent s j)) ↔
    ∀ k : ℕ, ∃ n : ℕ, ∀ f : ℕ → LogicUnity.TrackA.Raw.Pat, (∀ i, i < n → Recognized (f i) ∧ (f i).length ≤ B k i) → ∃ i j, i < j ∧ j < n ∧ Covers (f i) (f j) := by
  classical
  refine forall_congr' fun k => exists_congr fun n => ⟨fun h t ht => ?_, fun h s hs => ?_⟩
  · obtain ⟨-, -, val⟩ := mkS_spec (𝔐 := standard) (g := fun i => ct (t i)) (Std.fn_all fun i => ct (t i)) n
    obtain ⟨i, j, l, l', e⟩ := h (mkS (𝔐 := standard) n fun i => ct (t i)) fun i hi => by
      rw [val i hi, ct_len]; exact ⟨ls_ct _, (rcg_ct _).mpr (ht i hi).1, nn_le.mpr (ht i hi).2⟩
    rw [val i (l.trans l'), val j l'] at e
    exact ⟨i, j, l, l', (cov_std _ _).mp e⟩
  · have c (i : ℕ) : ∃ t : LogicUnity.TrackA.Raw.Pat, i < n → ct t = ent (𝔐 := standard) s i := by
      by_cases hi : i < n
      · obtain ⟨t, -, e⟩ := Fnf.rcg_pat (hs i hi).1 (hs i hi).2.1; exact ⟨t, fun _ => e⟩
      · exact ⟨[], fun h => absurd h hi⟩
    choose t e using c
    obtain ⟨i, j, l, l', r⟩ := h t fun i hi => by
      have := (hs i hi).2
      rw [← e i hi, ct_len] at this; exact ⟨(rcg_ct _).mp this.1, nn_le.mp this.2⟩
    exact ⟨i, j, l, l', by rw [← e i (l.trans l'), ← e j l']; exact (cov_std _ _).mpr r⟩
/-- `flmArSent` on ℕ. -/
theorem flm_std : Tru standard Fnl.flmArSent ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ f : ℕ → LogicUnity.TrackA.Raw.Pat, (∀ i, i < n → Recognized (f i) ∧ (f i).length ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Covers (f i) (f j) :=
  (Fnl.tru_flmArSent _).trans (fin_std fun k i => k + i)
theorem pw_nn (a : ℕ) : ∀ b : ℕ, Fnf.pw (nn a) (nn b) = nn (a ^ b)
  | 0 => Fnf.pw_zero _
  | b+1 => by rw [show nn (b+1) = nn b + 1 from rfl, Fnf.pw_succ, pw_nn a b]; exact (pow_succ a b).symm
/-- `ffmArSent` on ℕ. -/
theorem ffm_std : Tru standard Fnf.ffmArSent ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ f : ℕ → LogicUnity.TrackA.Raw.Pat, (∀ i, i < n → Recognized (f i) ∧ (f i).length ≤ 2 ^ (k ^ (i + 1))) → ∃ i j, i < j ∧ j < n ∧ Covers (f i) (f j) := by
  refine (Fnf.tru_ffmArSent _).trans (Iff.trans ?_ (fin_std fun k i => 2 ^ (k ^ (i + 1))))
  have e (k i : standard.N) : Fnf.pw (1 + 1) (Fnf.pw k (i + 1)) = nn (2 ^ ((show ℕ from k) ^ ((show ℕ from i) + 1))) := by
    rw [show Fnf.pw k (i+1) = nn ((show ℕ from k) ^ ((show ℕ from i) + 1)) from pw_nn _ _]; exact pw_nn 2 _
  simp only [e]
end

/-! ### Descending sequences -/
theorem desc_std {A : Type} {c : A → standard.N} {P : standard.N → Prop} {R : standard.N → standard.N → Prop} {S : A → A → Prop} (hP : ∀ x, P x ↔ ∃ a, c a = x) (hR : ∀ a b, R (c a) (c b) ↔ S a b) :
    (¬ ∃ F : Set standard.N, ∃ f : IsFun F, (∀ n, P (f.val n)) ∧ ∀ n, R (f.val (n + 1)) (f.val n)) ↔ ¬ ∃ f : ℕ → A, ∀ n, S (f (n + 1)) (f n) := by
  refine not_congr ⟨fun ⟨F, f, p, r⟩ => ?_, fun ⟨g, r⟩ => ?_⟩
  · choose g e using fun n => (hP _).mp (p n)
    exact ⟨g, fun n => by have t := r (nn n); rw [← e (nn n + 1), ← e (nn n)] at t; exact (hR _ _).mp t⟩
  · have f : IsFun (𝔐 := standard) (relSet fun x y => y = c (g x)) := ⟨Set.mem_univ _, fun x => ⟨_, mem_relSet.mpr rfl⟩, fun x y z a b => (mem_relSet.mp a).trans (mem_relSet.mp b).symm⟩
    have v (n : standard.N) : f.val n = c (g n) := (mem_relSet (R := fun x y => y = c (g x))).mp (f.pair_val n)
    exact ⟨_, f, fun n => by rw [v]; exact (hP _).mpr ⟨_, rfl⟩, fun n => by rw [v, v]; exact (hR _ _).mpr (r n)⟩
theorem eps_std : Tru standard Uni.epsSent ↔ ¬ ∃ f : ℕ → NONote, ∀ n, (f (n + 1)).repr < (f n).repr :=
  (Uni.tru_epsSent _).trans (desc_std (c := fun a : NONote => cn a.val) nf_std nLt_std)
theorem nd_std : Tru standard Uni.ndSent ↔ ¬ ∃ f : ℕ → QiCode, ∀ n, before (f (n + 1)) (f n) :=
  (Uni.tru_ndSent _).trans (desc_std (c := fun U : QiCode => ct U.val) (fun _ => cod_std) clt_std)

/-! ### The systems -/
/-- In a model of `PAx` the symbol < is the order defined from +. -/
theorem pax_lt {𝔐 : Model.{0}} (M : Mod 𝔐 Unprov.PAx) (x y : 𝔐.N) : x < y ↔ ∃ d, y = x + d + 1 :=
  haveI := Unprov.exm_rca M
  RCA0.lt_iff (𝔐 := Unprov.exm 𝔐) x y
/-- Every axiom of ACA₀ is one of `SOx`; `SOx` has induction for sets with quantifiers over sets. -/
theorem sub : ACA ⊆ Unprov.SOx := fun _ h => .inl h
theorem all_true : (Tru standard Ftm.ftcSent ∧ Tru standard Ftm.ftmSent ∧ Tru standard Fnl.flmArSent ∧ Tru standard Fnf.ffmArSent) ∧ Tru standard Uni.epsSent ∧ Tru standard Uni.ndSent ∧ Tru standard Gtz.patArSent ∧ Tru standard Gts.Pit.sPi1 ∧ Tru standard Gts.sSent :=
  ⟨⟨Ftm.ftcSent_nat, Ftm.ftmSent_nat, Fnl.flmArSent_nat, Fnf.ffmArSent_nat⟩, Uni.epsSent_nat, Uni.lsrcSent_nat.2, Gtz.patArSent_nat, Gts.Pit.spi_nat.1, Gts.Std.sSent_nat⟩
/-- PA derives none of them, and refutes none. -/
theorem not_refuted {φ : Sentence} (h : Tru standard φ) : ¬ Prv Unprov.PAx ∼φ ∧ ¬ Prv ACA ∼φ ∧ ¬ Prv Unprov.SOx ∼φ :=
  ⟨fun p => p.sound _ Unprov.pax_nat h, fun p => p.sound _ (fun χ k => Unprov.sox_nat χ (.inl k)) h, fun p => p.sound _ Unprov.sox_nat h⟩
end ReadUnprov
#print axioms ReadUnprov.ftc_std
#print axioms ReadUnprov.flm_std
#print axioms ReadUnprov.ffm_std
#print axioms ReadUnprov.eps_std
#print axioms ReadUnprov.nd_std
#print axioms ReadUnprov.pax_lt
#print axioms ReadUnprov.all_true
#print axioms ReadUnprov.not_refuted
open LogicUnity.CrossRepo.WeakBase in
#print axioms Unprov.finite_unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.eps_unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.condPA
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.condS
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.sox_finite
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.sox_nd
#print axioms LogicUnity.CrossRepo.WeakBase.Syn.prv_iff
