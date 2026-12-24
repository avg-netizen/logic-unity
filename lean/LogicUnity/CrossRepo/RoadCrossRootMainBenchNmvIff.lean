import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvRule

/-!
# Comparison needs a computable rule

* `chain_least`: for large n with n < h n the pattern 0, 1, ω, …, ω^n, S(ω^n) occurs, and the last point of its least copy is ω^(h n).
* `rule_of_compare`: **so a program that compares the names in one world α ≥ ω^ω gives a program for h.** `nmv_compare_iff`, `nmv_passes_iff`: the equivalences.
* `exists_not_computable`, `nmv_fails`: a level of this kind in which all worlds agree and all least copies exist, but the names cannot be compared by a program.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb sm_lt)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ plc_zero cast_strict sm_app right_nl)
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u

theorem Rank.unique {D : Dat} {e e' : List ℕ} (r : Rank D e) (r' : Rank D e') : e = e' := by
  have le {e e' : List ℕ} (r : Rank D e) (r' : Rank D e') (t : ℕ) (ht : t < D.1 - 1) : e.getD t 0 ≤ e'.getD t 0 :=
    Nat.cast_le.mp (r.least (ε := fun t => ((e'.getD t 0 : ℕ) : Ordinal.{0})) (fun s hs t ht => Nat.cast_le.trans (r'.2.1 s hs t ht)) t ht)
  refine List.ext_getElem (r.1.trans r'.1.symm) fun i h1 h2 => ?_
  have hi : i < D.1 - 1 := r.1 ▸ h1
  have := le_antisymm (le r r' i hi) (le r' r i hi)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

/-- The places of the chain of k steps. -/
theorem chain_val {V : ℕ → Ordinal.{u}} (hV : StrictMono V) {k t : ℕ} (ht : t < k) : plc V (List.range k) (t+1) = ω ^ V t := by
  have e : (List.range k).take (t+1) = List.range t ++ [t] := by rw [List.take_range, min_eq_left (by omega), List.range_succ]
  rw [plc, e, sm_app]
  have : sm V (List.range t) < ω ^ V t := sm_lt (right_nl hV) fun a ha => hV (List.mem_range.mp ha)
  simp only [sm, add_zero]
  exact pw_absorb this le_rfl

/-- The chain is a pattern. -/
theorem exists_chain (k : ℕ) : ∃ D : Dat, Good D ∧ D.1 = k + 1 ∧ Rank D (List.range k) := by
  obtain ⟨D, h1, h2⟩ := weak_orders.{0}.1 (List.range k)
  have h1 : D.1.1 = k + 1 := h1.trans (by simp)
  simp only [List.length_range] at h2
  have g (t : ℕ) (ht : t < k) : (List.range k).getD t 0 = t := by rw [List.getD_eq_getElem _ _ (by simpa using ht)]; simp
  refine ⟨D.1, D.2, h1, by simp [h1], fun s hs t ht => (h2 s (by omega) t (by omega)).symm, fun t ht => ?_⟩
  rcases Nat.eq_zero_or_pos t with rfl | p
  · left; exact g 0 (by omega)
  · right; exact ⟨t - 1, by omega, by rw [g t (by omega), g (t-1) (by omega)]; omega⟩

section
variable {b : List ℕ} {h : ℕ → ℕ} (hh : StrictMono h) {α : Ordinal.{u}}
include hh

/-- The mover at large powers. -/
theorem mv_pw {n : ℕ} (hn : top b ≤ n) : mv.{u} b h (ω ^ (n : Ordinal.{u})) = ω ^ (h n : Ordinal.{u}) := by
  rw [mv, lift_pw (bar_strict hh), bar_nat]
  refine pw_absorb (sm_lt (right_nl cast_strict) fun a ha => ?_) le_rfl
  exact Nat.cast_lt.mpr ((lt_top ha).trans_le (hn.trans (hh.id_le n)))

/-- **The value of h, read from a least copy.** -/
theorem chain_least (hα : ω ^ (ω : Ordinal.{u}) ≤ α) {n : ℕ} (hb : top b ≤ n) (hn : n < h n) {P : (nmv.{u} b h).Pat} (R : Rank P.1.1 (List.range (n+2))) (s : P.1.1.1 = n + 3)
    (l : P.1.2 = [(n+1, n+2)]) : (nmv b h).Occurs P α ∧ ∀ c : Fin ((nmv b h).size P) → Iio α, (nmv b h).LeastCopy P α c → (c ⟨n+2, by change _ < P.1.1.1; omega⟩ : Ordinal.{u}) = ω ^ (h n : Ordinal.{u}) := by
  let W (i : ℕ) : ℕ := if i ≤ n then i else h n + (i - n - 1)
  have hW : StrictMono W := by
    intro i j l
    simp only [W]
    split_ifs <;> omega
  have hW' : StrictMono fun i => (W i : Ordinal.{u}) := fun _ _ l => Nat.cast_lt.mpr (hW l)
  have w1 : W n = n := by simp [W]
  have w2 : W (n+1) = h n := by simp [W]
  have small (i : ℕ) : plc (fun i => (W i : Ordinal.{u})) (List.range (n+2)) i < α :=
    lt_of_lt_of_le (sm_lt (k := ω) (right_nl hW') fun a _ => natCast_lt_omega0 _) hα
  have C : CopyN (mv b h) P.1 fun i => (⟨plc (fun i => (W i : Ordinal.{u})) (List.range (n+2)) i.val, small _⟩ : Iio α) := by
    refine (copyN_iff P.2 R _).mpr ⟨_, hW', fun p hp => ?_, fun _ => rfl⟩
    rw [l] at hp
    obtain rfl := List.mem_singleton.mp hp
    dsimp only
    rw [chain_val hW' (by omega), chain_val hW' (by omega), w1, w2, mv_pw hh hb]
  refine ⟨⟨_, C⟩, fun c hc => ?_⟩
  obtain ⟨V, hV, eq, E⟩ := (copyN_iff P.2 R c).mp hc.1
  have a : (n : Ordinal.{u}) ≤ V n := by
    have : ∀ i : ℕ, (i : Ordinal.{u}) ≤ V i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (ih.trans_lt (hV (Nat.lt_succ_self i)))
    exact this n
  have b' : V n ≤ n := by
    have := hc.2 _ C ⟨n+1, by change _ < P.1.1.1; omega⟩
    have := Subtype.coe_le_coe.mpr this
    change ((c ⟨n+1, _⟩ : Iio α) : Ordinal.{u}) ≤ plc _ _ (n+1) at this
    rw [E, chain_val hV (by omega), chain_val hW' (by omega), w1] at this
    exact (opow_le_opow_iff_right one_lt_omega0).mp this
  have := eq (n+1, n+2) (by rw [l]; exact List.mem_singleton.mpr rfl)
  dsimp only at this
  rw [chain_val hV (by omega), le_antisymm b' a, mv_pw hh hb] at this
  rw [E]; exact this.symm

omit hh in
/-- The plain chain. -/
theorem plain_least (hα : ω ^ (ω : Ordinal.{u}) ≤ α) {m : ℕ} {P : (nmv.{u} b h).Pat} (R : Rank P.1.1 (List.range (m+1))) (s : P.1.1.1 = m + 2)
    (l : P.1.2 = []) : (nmv b h).Occurs P α ∧ ∀ c : Fin ((nmv b h).size P) → Iio α, (nmv b h).LeastCopy P α c → (c ⟨m+1, by change _ < P.1.1.1; omega⟩ : Ordinal.{u}) = ω ^ (m : Ordinal.{u}) := by
  have small (i : ℕ) : plc (Nat.cast : ℕ → Ordinal.{u}) (List.range (m+1)) i < α :=
    lt_of_lt_of_le (sm_lt (k := ω) (right_nl cast_strict) fun a _ => natCast_lt_omega0 _) hα
  have C : CopyN (mv b h) P.1 fun i => (⟨plc Nat.cast (List.range (m+1)) i.val, small _⟩ : Iio α) :=
    (copyN_iff P.2 R _).mpr ⟨_, cast_strict, fun p hp => by rw [l] at hp; exact absurd hp List.not_mem_nil, fun _ => rfl⟩
  refine ⟨⟨_, C⟩, fun c hc => ?_⟩
  obtain ⟨V, hV, -, E⟩ := (copyN_iff P.2 R c).mp hc.1
  have a : ∀ i : ℕ, (i : Ordinal.{u}) ≤ V i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (ih.trans_lt (hV (Nat.lt_succ_self i)))
  have b' : V m ≤ m := by
    have := Subtype.coe_le_coe.mpr (hc.2 _ C ⟨m+1, by change _ < P.1.1.1; omega⟩)
    change ((c ⟨m+1, _⟩ : Iio α) : Ordinal.{u}) ≤ plc _ _ (m+1) at this
    rw [E, chain_val hV (by omega), chain_val cast_strict (by omega)] at this
    exact (opow_le_opow_iff_right one_lt_omega0).mp this
  rw [E, chain_val hV (by omega), le_antisymm b' (a m)]

/-- **A program for the comparison gives a program for h.** -/
theorem rule_of_compare (hα : ω ^ (ω : Ordinal.{u}) ≤ α) (H : (nmv.{u} b h).Compare α) : Computable h := by
  classical
  letI := namCode
  by_cases fx : ∀ n, h n = n
  · exact Computable.id.of_eq fun n => (fx n).symm
  push Not at fx
  obtain ⟨n₀, h0⟩ := fx
  have big (n : ℕ) (hn : n₀ ≤ n) : n < h n := by
    induction n, hn using Nat.le_induction with
    | base => exact lt_of_le_of_ne (hh.id_le n₀) (Ne.symm h0)
    | succ n _ ih => have : h n < h (n+1) := hh (Nat.lt_succ_self n); omega
  obtain ⟨t, ct, T⟩ := H
  let N := max n₀ (top b)
  -- the patterns
  have mk (k : ℕ) (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < k + 1 ∧ p.2 < k + 1) : ∃ P : {P : Nam // GoodN P}, Rank P.1.1 (List.range k) ∧ P.1.1.1 = k + 1 ∧ P.1.2 = l := by
    obtain ⟨D, G, s, R⟩ := exists_chain k
    exact ⟨⟨(D, l), G, fun p hp => by dsimp only; rw [s]; exact hl p hp⟩, R, s, rfl⟩
  have find (f : ℕ → ℕ × List (ℕ × ℕ)) (hf : Primrec f) (ok : ∀ n, ∀ p ∈ (f n).2, p.1 < (f n).1 + 1 ∧ p.2 < (f n).1 + 1) :
      ∃ F : ℕ → {P : Nam // GoodN P}, Computable F ∧ ∀ n, Rank (F n).1.1 (List.range (f n).1) ∧ (F n).1.1.1 = (f n).1 + 1 ∧ (F n).1.2 = (f n).2 := by
    have v : Primrec fun x : ℕ × {P : Nam // GoodN P} => x.2.1 := nval_primrec.comp Primrec.snd
    have g : Primrec fun x : ℕ × {P : Nam // GoodN P} => f x.1 := hf.comp Primrec.fst
    have a1 := rank_primrec.comp (Primrec.fst.comp v) (Primrec.list_range.comp (Primrec.fst.comp g))
    have a2 := pr_eq (Primrec.fst.comp (Primrec.fst.comp v)) (Primrec.succ.comp (Primrec.fst.comp g))
    have a3 : PrimrecPred fun x : ℕ × {P : Nam // GoodN P} => x.2.1.2 = (f x.1).2 := Primrec.eq.comp (Primrec.snd.comp v) (Primrec.snd.comp g)
    obtain ⟨dp, k⟩ := a1.and (a2.and a3)
    obtain ⟨F, cF, hF⟩ := search_comp (K := fun n P => @decide _ (dp (n, P))) k.to_comp.to₂ fun n => by
      obtain ⟨P, hP⟩ := mk (f n).1 (f n).2 (ok n)
      exact ⟨P, decide_eq_true hP⟩
    exact ⟨F, cF, fun n => @of_decide_eq_true _ (dp (n, F n)) (hF n)⟩
  obtain ⟨F, cF, hF⟩ := find (fun n => (n + 2, [(n+1, n+2)]))
    ((Primrec.succ.comp Primrec.succ).pair (Primrec.list_cons.comp (Primrec.succ.pair (Primrec.succ.comp Primrec.succ)) (Primrec.const []))) fun n p hp => by
      obtain rfl := List.mem_singleton.mp hp; dsimp only; omega
  obtain ⟨Q, cQ, hQ⟩ := find (fun m => (m + 1, [])) (Primrec.succ.pair (Primrec.const [])) fun n p hp => absurd hp List.not_mem_nil
  -- the comparison
  have test (n m : ℕ) (hn : N ≤ n) : t ((F n, n+2), (Q m, m+1)) = true ↔ h n ≤ m := by
    obtain ⟨R1, s1, l1⟩ := hF n
    obtain ⟨R2, s2, l2⟩ := hQ m
    obtain ⟨o1, v1⟩ := chain_least hh hα ((le_max_right _ _).trans hn) (big n ((le_max_left _ _).trans hn)) (P := F n) R1 s1 l1
    obtain ⟨o2, v2⟩ := plain_least hα (P := Q m) R2 s2 l2
    obtain ⟨c, d, hc, hd, e⟩ := T (F n) (Q m) o1 o2
    have a1 : n + 2 < (F n).1.1.1 := by rw [s1]; dsimp only; omega
    have a2 : m + 1 < (Q m).1.1.1 := by rw [s2]; dsimp only; omega
    refine (e ⟨n+2, a1⟩ ⟨m+1, a2⟩).trans (Iff.trans (Subtype.coe_le_coe (p := fun z => z ∈ Iio α)).symm ?_)
    have w1 := v1 c hc
    have w2 := v2 d hd
    rw [w1, w2, opow_le_opow_iff_right one_lt_omega0]
    exact Nat.cast_le
  -- h n for n ≥ N
  let K (n m : ℕ) : Bool := decide (n < N) || (t ((F n, n+2), (Q m, m+1)) && (decide (m = 0) || !t ((F n, n+2), (Q (m-1), m-1+1))))
  have cK : Computable₂ K := by
    have x : Computable fun p : ℕ × ℕ => (F p.1, p.1 + 2) := (cF.comp Computable.fst).pair (Computable.succ.comp (Computable.succ.comp Computable.fst))
    have y : Computable fun p : ℕ × ℕ => (Q p.2, p.2 + 1) := (cQ.comp Computable.snd).pair (Computable.succ.comp Computable.snd)
    have pd : Computable fun p : ℕ × ℕ => p.2 - 1 := (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp
    have z : Computable fun p : ℕ × ℕ => (Q (p.2 - 1), p.2 - 1 + 1) := (cQ.comp pd).pair (Computable.succ.comp pd)
    have d1 : Computable fun p : ℕ × ℕ => decide (p.1 < N) := (pr_lt Primrec.fst (Primrec.const N)).decide.to_comp
    have d2 : Computable fun p : ℕ × ℕ => decide (p.2 = 0) := (pr_eq Primrec.snd (Primrec.const 0)).decide.to_comp
    exact (Primrec.or.to_comp.comp d1 (Primrec.and.to_comp.comp (ct.comp (x.pair y)) (Primrec.or.to_comp.comp d2 (Primrec.not.to_comp.comp (ct.comp (x.pair z)))))).to₂
  obtain ⟨g, cg, hg⟩ := search_comp cK fun n => by
    rcases Nat.lt_or_ge n N with l | l
    · exact ⟨0, by simp [K, l]⟩
    · refine ⟨h n, ?_⟩
      have a := (test n (h n) l).mpr le_rfl
      have b : h n = 0 ∨ t ((F n, n+2), (Q (h n - 1), h n - 1 + 1)) = false := by
        rcases Nat.eq_zero_or_pos (h n) with z | p
        · exact Or.inl z
        · right; rw [← Bool.not_eq_true, test n _ l]; omega
      simp only [K, a, Bool.true_and, Bool.or_eq_true, decide_eq_true_iff, Bool.not_eq_true']
      exact Or.inr b
  have eq (n : ℕ) (l : N ≤ n) : g n = h n := by
    have := hg n
    simp only [K, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', not_lt.mpr l, false_or] at this
    obtain ⟨a, b⟩ := this
    have a := (test n _ l).mp a
    rcases b with z | b
    · omega
    · rw [← Bool.not_eq_true, test n _ l] at b; omega
  -- finitely many values
  refine (Computable.cond (pr_lt Primrec.id (Primrec.const N)).decide.to_comp (pr_get (Primrec.const ((List.range N).map h)) Primrec.id).to_comp cg).of_eq fun n => ?_
  rcases Nat.lt_or_ge n N with l | l
  · simp [l]
  · simp [not_lt.mpr l, eq n l]

/-- **For α ≥ ω^ω the names can be compared by a program iff h is computable.** -/
theorem nmv_compare_iff (hα : ω ^ (ω : Ordinal.{u}) ≤ α) : (nmv.{u} b h).Compare α ↔ Computable h :=
  ⟨rule_of_compare hh hα, fun c => (nmv_uniform b hh c).compare α⟩

/-- **The level passes the five parts iff h is computable.** -/
theorem nmv_passes_iff : (nmv.{u} b h).Passes ↔ Computable h :=
  ⟨fun H => rule_of_compare hh le_rfl (H.2.2.1 (ω ^ (ω : Ordinal.{u}) : Ordinal.{u})), nmv_passes b hh⟩

end

/-- **A strictly increasing h that is not computable.** -/
theorem exists_not_computable : ∃ h : ℕ → ℕ, StrictMono h ∧ ¬ Computable h := by
  classical
  let H (c : Nat.Partrec.Code) : Prop := (c.eval 0).Dom
  let χ (n : ℕ) : ℕ := if ∃ c, Encodable.decode (α := Nat.Partrec.Code) n = some c ∧ H c then 1 else 0
  have hχ (n : ℕ) : χ n ≤ 1 := by simp only [χ]; split_ifs <;> omega
  refine ⟨fun n => 2 * n + χ n, fun i j l => by dsimp only; have := hχ i; omega, fun c => ?_⟩
  refine ComputablePred.halting_problem 0 (computablePred_of (f := fun c : Nat.Partrec.Code => decide (2 * Encodable.encode c + χ (Encodable.encode c) = 2 * Encodable.encode c + 1)) ?_ fun c => ?_)
  · have two : Primrec fun c : Nat.Partrec.Code => 2 * Encodable.encode c + 1 := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode)
    exact (Primrec.eq (α := ℕ)).decide.to_comp.comp (c.comp Computable.encode) two.to_comp
  · rw [decide_eq_true_iff]
    simp only [χ, Encodable.encodek, Option.some.injEq, exists_eq_left']
    split_ifs with q
    · exact iff_of_true rfl q
    · exact iff_of_false (by omega) q

/-- **A level of this kind where only the program is missing**: least copies exist, all worlds agree, the embeddings are recovered, and in no world α ≥ ω^ω a program compares the names. -/
theorem nmv_fails : ∃ h : ℕ → ℕ, StrictMono h ∧ ∀ b, (∀ α, (nmv.{u} b h).Least α) ∧ (∀ α β, (nmv.{u} b h).Agree α β) ∧ (∀ α β, (nmv.{u} b h).Recover α β) ∧
    ∀ α : Ordinal.{u}, ω ^ (ω : Ordinal.{u}) ≤ α → ¬ (nmv.{u} b h).Compare α := by
  obtain ⟨h, hh, H⟩ := exists_not_computable
  exact ⟨h, hh, fun b => ⟨nmv_least hh, nmv_agree hh, fam_recover _, fun α hα c => H ((nmv_compare_iff hh hα).mp c)⟩⟩

end LogicUnity.CrossRepo.MainBenchMrp
