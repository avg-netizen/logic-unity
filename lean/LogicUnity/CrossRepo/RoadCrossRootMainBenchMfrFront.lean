import LogicUnity.CrossRepo.RoadCrossRootMainBenchMfrProg

/-!
# Patterns with moving maps have the second score along every infinite ordinal

* `movers_front_all`: for every infinite index order α a program lists the minimal copies of the patterns of the level `movers`, and every copy lies
  above one of them (`Level.Front`). `movers_occ_all`: so occurrence is decidable along every α.
* `movers_uniform`: this is one program, which gets a code of α as input.
* `closed_bound`: each copy of D lies above the restriction of the least copy of one of finitely many closed patterns: the patterns `filled D P e`
  with at most `size D.1` gaps, a bound that depends only on the number of seeds of D.
-/

namespace LogicUnity.CrossRepo.MainMfr

set_option autoImplicit false

open Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos sm_lt)
open LogicUnity.CrossRepo.MainMeasMov LogicUnity.CrossRepo.MainMeasBoth
open LogicUnity.CrossRepo.MainBench (Level Inf movers oneMover allMovers single single_comp)
universe u

/-! ### Copies in a world -/

theorem copy_iff {α : Ordinal.{u}} {D : Data} (c : Fin D.1 → Iio α) :
    (StrictMono c ∧ Ext (rel D) c) ↔ Cop α (rel D) fun i => (c i : Ordinal.{u}) :=
  ⟨fun ⟨h, E⟩ => ⟨fun _ _ l => h l, fun i => (c i).2, (ext_iff h).mp E⟩, fun ⟨h, _, E⟩ => ⟨fun _ _ l => h l, (ext_iff fun _ _ l => h l).mpr E⟩⟩

theorem minimal_iff {α : Ordinal.{u}} {D : Data} (c : Fin D.1 → Iio α) :
    Minimal (fun c : Fin D.1 → Iio α => StrictMono c ∧ Ext (rel D) c) c ↔ Minimal (Cop α (rel D)) fun i => (c i : Ordinal.{u}) := by
  constructor
  · intro m
    refine ⟨(copy_iff c).mp m.prop, fun ρ hρ le i => ?_⟩
    exact m.le_of_le (y := fun i => ⟨ρ i, hρ.2.1 i⟩) ((copy_iff _).mpr hρ) (fun i => le i) i
  · intro m
    exact ⟨(copy_iff c).mpr m.prop, fun d hd le i => m.le_of_le ((copy_iff d).mp hd) (fun i => le i) i⟩

/-- The index with the name w, if it is below α. -/
noncomputable def nu (α : Ordinal.{u}) (w : List ℕ) : Option (Iio α) := by
  classical exact if h : vl w < α then some ⟨vl w, h⟩ else none

theorem nu_some {α : Ordinal.{u}} {w : List ℕ} {x : Iio α} : nu α w = some x ↔ vl w = x := by
  unfold nu
  split_ifs with h
  · exact ⟨fun e => by rw [← Option.some.inj e], fun e => congrArg some (Subtype.ext e)⟩
  · exact ⟨fun e => absurd e (by simp), fun e => absurd (e ▸ x.2) h⟩

section
variable {Q : Type} [Primcodable Q] (f : Q → Data) (hf : Computable f)

/-- **One program for all infinite index orders.** F gets a code of α (`exists_code`: every α has one) and a pattern. -/
theorem movers_uniform : ∃ F : Option (List ℕ) × Q → List (List (List ℕ)), Computable F ∧ ∀ (w : Inf.{u}) (a : Option (List ℕ)), Code a w.1 → ∀ q,
    (∀ v ∈ F (a, q), ∃ c, Minimal ((movers.{u} f hf).Copy q w) c ∧ Level.Names (L := movers.{u} f hf) (w := w) (nu w.1) v c) ∧
    ∀ d, (movers.{u} f hf).Copy q w d → ∃ c ≤ d, Minimal ((movers.{u} f hf).Copy q w) c ∧
      ∃ v ∈ F (a, q), Level.Names (L := movers.{u} f hf) (w := w) (nu w.1) v c := by
  refine ⟨fun x => front (x.1, f x.2), front_primrec.to_comp.comp (Computable.fst.pair (hf.comp Computable.snd)), fun w a ha q => ?_⟩
  have nm (v : List (List ℕ)) (c : Fin (f q).1 → Iio w.1) (e : v.map vl = List.ofFn fun i => (c i : Ordinal.{u})) :
      Level.Names (L := movers.{u} f hf) (w := w) (nu w.1) v c := by
    have l : v.length = (f q).1 := by simpa using congrArg List.length e
    refine List.ext_getElem (by simpa using l) fun i h1 h2 => ?_
    have h1 : i < v.length := by simpa using h1
    have := List.getElem_of_eq e (i := i) (by simpa using h1)
    simp only [List.getElem_map, List.getElem_ofFn] at this ⊢
    exact nu_some.mpr this
  have ent {c : Fin (f q).1 → Iio w.1} (m : Minimal ((movers.{u} f hf).Copy q w) c) :
      ∃ v ∈ front (a, f q), Level.Names (L := movers.{u} f hf) (w := w) (nu w.1) v c := by
    obtain ⟨v, hv, e⟩ := (front_sound ha (f q) _).mp ((minimal_iff c).mp m)
    exact ⟨v, hv, nm v c e⟩
  constructor
  · intro v hv
    obtain ⟨M, rfl, hM, m⟩ := (mem_front ha (f q) v).mp hv
    let c : Fin (f q).1 → Iio w.1 := fun i => ⟨plg (gp M) i, m.prop.2.1 i⟩
    exact ⟨c, (minimal_iff c).mpr m, nm _ c (front_vals M (f q).1)⟩
  · intro d hd
    obtain ⟨c, le, m⟩ := (minimal_finite (I := Iio w.1) (rel (f q))).2 d hd.1 hd.2
    exact ⟨c, le, m, ent m⟩

/-- **The second score holds along every infinite ordinal.** -/
theorem movers_front_all (w : Inf.{u}) : (movers.{u} f hf).Front w := by
  obtain ⟨F, hF, H⟩ := movers_uniform.{u} f hf
  obtain ⟨a, ha⟩ := exists_code w.1
  refine ⟨List ℕ, inferInstance, nu w.1, fun p => leB p.1 p.2, fun q => F (a, q), leB_primrec.to_comp,
    hF.comp ((Computable.const a).pair Computable.id), fun x y i j hi hj => ?_, H w a ha⟩
  rw [leB_vl.{u}, nu_some.mp hi, nu_some.mp hj]
  exact Iff.rfl

/-- **Occurrence is decidable along every infinite ordinal.** -/
theorem movers_occ_all (w : Inf.{u}) : (movers.{u} f hf).Occ w := (movers_front_all f hf w).occ
end

theorem oneMover_front (w : Inf.{u}) : oneMover.Front w := movers_front_all single single_comp w
theorem allMovers_front (w : Inf.{u}) : allMovers.Front w := movers_front_all id Computable.id w

/-! ### Finitely many closed patterns are enough -/

/-- The bound for the number of gaps. -/
def size (m : ℕ) : ℕ := m * (lev m * (2 ^ m * lev m))

theorem blk_app (l l' : List ℕ) : blk (l ++ l') = blk l ++ blk l' := List.flatMap_append

theorem blk_len {N : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x < N) → (blk l).length ≤ l.length * N
  | [], _ => Nat.zero_le _
  | x :: l, H => by
    have h1 := blk_len fun y hy => H y (List.mem_cons_of_mem _ hy)
    have h2 := H x List.mem_cons_self
    have e : (blk (x :: l)).length = (x + 1) + (blk l).length := by simp [blk]
    rw [e, List.length_cons, Nat.add_mul, one_mul]
    omega

theorem gw_len {B : ℕ} : ∀ {M : List (List ℕ)} {t : ℕ}, (∀ r ∈ M, rd r t ≤ B) → (gw M t).length ≤ M.length * B
  | [], _, _ => Nat.zero_le _
  | r :: M, t, H => by
    have h1 := gw_len fun y hy => H y (List.mem_cons_of_mem _ hy)
    have h2 := H r List.mem_cons_self
    have e : (gw (r :: M) t).length = rd r t + (gw M t).length := by simp [gw]
    rw [e, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- **Each copy of D lies above the restriction of the least copy of a closed pattern of bounded size.** e has at most `size D.1` entries, all below
`lev D.1`, and the closed pattern `filled D P e` is computed from D, P and e. So finitely many closed patterns, computed from D, are enough for
all copies along all ordinals. -/
theorem closed_bound (D : Data) {α : Ordinal.{u}} (pos : 0 < α) {ρ : Fin D.1 → Iio α} (hρ : StrictMono ρ) (E : Ext (rel D) ρ) :
    ∃ (P : ℕ → ℕ) (e : List ℕ), e.length ≤ size D.1 ∧ (∀ x ∈ e, x < lev D.1) ∧ (∀ i < D.1, P i ≤ e.length) ∧
      Gaps (filled D P e) e ∧ (∃ X : Fin (filled D P e).1 → Iio α, StrictMono X ∧ Ext (rel (filled D P e)) X) ∧
      Cop α (rel D) (fun i => pl e (P i)) ∧ ∀ i : Fin D.1, pl e (P i) ≤ ρ i := by
  obtain ⟨M, hM, c, le⟩ := cand_below ((copy_iff ρ).mp ⟨hρ, E⟩)
  obtain ⟨M1, M2⟩ := mem_cands.mp hM
  let B (k : ℕ) : List ℕ := (List.range k).flatMap fun t => blk (gw M t)
  have B1 (k : ℕ) : B (k+1) = B k ++ blk (gw M k) := by simp [B, List.range_succ, List.flatMap_append]
  have val (k : ℕ) : vl.{u} (B k) = gs (gp M) 0 k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [B1, vl, sm_app, ← vl, ih, sm_blk cast_strict, ← vl, vl_gw, gs_succ (Nat.zero_le _)]
  have pre : ∀ {k n : ℕ}, k ≤ n → B k <+: B n := by
    intro k n kn
    induction n, kn using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih => rw [B1]; exact ih.trans (List.prefix_append _ _)
  have tk {k n : ℕ} (kn : k ≤ n) : pl.{u} (B n) (B k).length = gs (gp M) 0 k := by
    rw [pl, plc, ← List.prefix_iff_eq_take.mp (pre kn)]; exact val k
  have S : Stair (B D.1) := stair_flat _ (fun k => stair_flat _ (fun x => stair_range _) _) _
  let P (i : ℕ) : ℕ := (B (i+1)).length
  have hP (i : Fin D.1) : pl.{u} (B D.1) (P i) = plg (gp M) i := tk i.2
  have ce : (fun i : Fin D.1 => plg (gp.{u} M) i) = fun i : Fin D.1 => pl (B D.1) (P i) := funext fun i => (hP i).symm
  let τ : Fin D.1 → Iio α := fun i => ⟨plg (gp M) i, c.2.1 i⟩
  obtain ⟨hτ, Eτ⟩ := (copy_iff τ).mpr c
  have hP' : ∀ i : Fin D.1, P i ≤ (B D.1).length ∧ plc Nat.cast (B D.1) (P i) = τ i := fun i => ⟨(pre i.2).length_le, hP i⟩
  have lt : plc.{u} Nat.cast (B D.1) (B D.1).length < α := by
    have := tk (le_refl D.1)
    rw [show plc.{u} Nat.cast (B D.1) (B D.1).length = _ from this]
    rcases Nat.eq_zero_or_pos D.1 with z | z
    · rw [z]; exact pos
    · have : plg (gp.{u} M) (D.1 - 1) < α := c.2.1 ⟨D.1 - 1, by omega⟩
      rwa [plg, show D.1 - 1 + 1 = D.1 by omega] at this
  have ent (t x : ℕ) (h : x ∈ blk (gw M t)) : x < lev D.1 := by
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp h
    have := gw_lt hy
    have := List.mem_range.mp h
    omega
  have len (k : ℕ) (hk : k ≤ D.1) : (B k).length ≤ k * (lev D.1 * (2 ^ D.1 * lev D.1)) := by
    induction k with
    | zero => simp [B]
    | succ k ih =>
      rw [B1, List.length_append, Nat.add_mul, one_mul]
      refine Nat.add_le_add (ih (by omega)) ((blk_len fun x hx => (gw_lt hx).trans_le M1).trans ?_)
      have := gw_len (B := 2 ^ D.1) (M := M) (t := k) fun r hr => by
        obtain ⟨l, b⟩ := mem_box.mp (M2 r hr)
        rw [rd, List.getD_eq_getElem _ _ (by omega)]
        exact (b _ (List.getElem_mem _)).le
      calc (gw M k).length * lev D.1 ≤ (M.length * 2 ^ D.1) * lev D.1 := Nat.mul_le_mul_right _ this
        _ ≤ (lev D.1 * 2 ^ D.1) * lev D.1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ M1)
        _ = _ := Nat.mul_assoc _ _ _
  obtain ⟨X, h1, h2, -⟩ := filled_copy hτ Eτ S cast_strict hP' lt
  exact ⟨P, B D.1, len D.1 le_rfl, fun x hx => by obtain ⟨t, -, h⟩ := List.mem_flatMap.mp hx; exact ent t x h,
    fun i hi => (hP' ⟨i, hi⟩).1, filled_gaps hτ Eτ S cast_strict hP' lt, ⟨X, h1, h2⟩, ce ▸ c, fun i => by rw [hP]; exact le i⟩

#print axioms movers_uniform
#print axioms movers_front_all
#print axioms movers_occ_all
#print axioms closed_bound
end LogicUnity.CrossRepo.MainMfr
