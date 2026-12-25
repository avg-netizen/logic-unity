import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothBench
import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothPat
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContMov

/-!
# Benchmark level for closed patterns with order, sums, and moving maps

Defines `closedBoth`, the benchmark `Level` for closed patterns with order, ordinal addition,
the exponentiation maps `x ↦ x·ω^(ω^j)`, and moving maps (shifts of the index order), using
`gen D v N` from `RoadCrossRootMainMeasBothPat` with `Closed D` and `Pw N (v ++ sds D.1)`.

## Main results
* `closedBoth_occ`: along every infinite ordinal `α` and regular uncountable `θ`, occurrence is decidable.
* `closedBoth_uniform`: one primitive recursive program compares coordinates of least copies across all worlds `(θ, α)`.
* `closedBoth_recover`: the recovered embeddings are exactly the shifts induced by index maps `σ` satisfying `Follows σ` (for same `θ`, `ext hσ` with `Follows σ`).
* `closedBoth_passes`, `closedBoth_front`, `closedBoth_common`: `closedBoth` passes all five parts of the benchmark test, and any two worlds embed in a common world.
* `closedBoth_covers_jpat`, `closedMovers_embed`: every copy of any arbitrary `JPat n` lies inside a copy of a `closedBoth` pattern (`gen_in`), and `closedMovers` embeds into `closedBoth`.
* Honest audit: `closedBoth_not_few`, `closedBoth_not_types`, `closedBoth_not_omit` (all three fail), `closedBoth_occurs_om` / `closedBoth_least_om` (along `ω`, `Closed D` collapses to `0, …, D.1 - 1` being a copy), and `closedBoth_towD_example` (non-trivial transfinite least copy `0, 1, ω` along `ω + 1`).
-/

namespace LogicUnity.CrossRepo.GeminiMeasBothBench

open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainMeasMov (Data rel Ext Along pr_all pr_ex pr_all_lt pr_imp pr_lt)
open LogicUnity.CrossRepo.MainMeasBoth
open LogicUnity.CrossRepo.MainBench (Level Inf om computablePred_of lt_ren eq_ren)
open LogicUnity.CrossRepo.MainBenchCont (place_om closed_om towD towD_least follows_incl)

set_option autoImplicit false

universe u v w

/-! ### 1. Normalized ordinal exponent lists `LOrd` -/

theorem lnorm_idem (l : List ℕ) : lnorm (lnorm l) = lnorm l := by
  have h1 := lnorm_spec.{0} cast_strict l
  have h2 := lnorm_spec.{0} cast_strict (lnorm l)
  have heq : sm.{0} Nat.cast (lnorm (lnorm l)) = sm.{0} Nat.cast (lnorm l) := h2.1
  have hmap := sm_inj (right_nl.{0} cast_strict) (fun _ _ => trivial) (fun _ _ => trivial) h2.2 h1.2 heq
  exact List.map_injective_iff.mpr cast_strict.injective hmap

theorem lnorm_fixed_primrec : PrimrecPred (fun l : List ℕ => lnorm l = l) :=
  Primrec.eq.comp lnorm_primrec Primrec.id

/-- Normalized lists of natural exponents, representing ordinals `< ω ^ ω`. -/
def LOrd : Type := {l : List ℕ // lnorm l = l}

def lOrdMk (l : List ℕ) (h : lnorm l = l) : LOrd := ⟨l, h⟩

def lOrdList (a : LOrd) : List ℕ := a.1

instance : Primcodable LOrd := Primcodable.subtype lnorm_fixed_primrec

theorem lOrd_mk_primrec {α : Type*} [Primcodable α] {f : α → List ℕ} (hf : Primrec f)
    (h : ∀ a, lnorm (f a) = f a) : Primrec fun a => lOrdMk (f a) (h a) := by
  letI : Primcodable {l : List ℕ // lnorm l = l} := Primcodable.subtype lnorm_fixed_primrec
  exact Primrec.subtype_mk hf

noncomputable def lOrdVal (a : LOrd) : Ordinal.{0} := sm.{0} Nat.cast a.1

theorem lOrdVal_injective : Function.Injective lOrdVal := by
  intro a b h
  have ha : Down nl a.1 := a.2 ▸ (lnorm_spec.{0} cast_strict a.1).2
  have hb : Down nl b.1 := b.2 ▸ (lnorm_spec.{0} cast_strict b.1).2
  have hmap := sm_inj (right_nl.{0} cast_strict) (fun _ _ => trivial) (fun _ _ => trivial) ha hb h
  exact Subtype.ext (List.map_injective_iff.mpr cast_strict.injective hmap)

noncomputable instance : LinearOrder LOrd := LinearOrder.lift' lOrdVal lOrdVal_injective

theorem lOrd_lt_iff (a b : LOrd) : a < b ↔ ltG nl a.1 b.1 = true := by
  have hlt : a < b ↔ lOrdVal a < lOrdVal b := Iff.rfl
  rw [hlt, ← not_le]
  have hle : lOrdVal b ≤ lOrdVal a ↔ leB b.1 a.1 = true := (leB_iff cast_strict.{0} b.1 a.1).symm
  rw [hle]
  unfold leB
  rw [a.2, b.2]
  cases ltG nl a.1 b.1 <;> simp

theorem lOrd_lt_primrec : PrimrecRel ((· < ·) : LOrd → LOrd → Prop) := by
  have hval : Primrec (fun a : LOrd => a.1) :=
    Primrec.subtype_val (hp := lnorm_fixed_primrec)
  exact (Primrec.eq.comp
    ((ltG_primrec nl_primrec).comp (hval.comp Primrec.fst) (hval.comp Primrec.snd))
    (Primrec.const true)).of_eq fun p => (lOrd_lt_iff p.1 p.2).symm

theorem lOrd_sm_strict : StrictMono (fun a : LOrd => sm.{v} Nat.cast (lOrdList a)) := by
  intro a b hab
  rw [lOrd_lt_iff] at hab
  by_contra hnot
  have hle : leB b.1 a.1 = true := (leB_iff cast_strict.{v} b.1 a.1).mpr (not_lt.mp hnot)
  unfold leB at hle
  rw [a.2, b.2, hab] at hle
  simp at hle

/-! ### 2. Lifting `Tm ℕ` to `Tm (Fin m)` and `clo` invariance -/

/-- The seed names `[(some 0, [])], …, [(some (m - 1), [])]` in `Tm ℕ`. -/
def sdsN (m : ℕ) : List (Tm ℕ) := (List.range m).map fun i => [(some i, [])]

theorem sdsN_primrec : Primrec sdsN :=
  Primrec.list_map Primrec.list_range
    (Primrec.list_cons.comp
      (Primrec.pair (Primrec.option_some.comp Primrec.snd) (Primrec.const []))
      (Primrec.const []))

/-- Every seed index appearing in `v : List (Tm ℕ)` is strictly below `m`. -/
def InSeeds (m : ℕ) (v : List (Tm ℕ)) : Prop :=
  ∀ L ∈ v, ∀ t ∈ L, ∀ i, t.1 = some i → i < m

theorem inSeeds_primrec : PrimrecRel InSeeds := by
  refine pr_all (P := fun (p : ℕ × List (Tm ℕ)) (L : Tm ℕ) => ∀ t ∈ L, ∀ i, t.1 = some i → i < p.1) Primrec.snd ?_
  refine pr_all (P := fun (q : (ℕ × List (Tm ℕ)) × Tm ℕ) (t : Nm ℕ) => ∀ i, t.1 = some i → i < q.1.1) Primrec.snd ?_
  have htest : Primrec fun r : ((ℕ × List (Tm ℕ)) × Tm ℕ) × Nm ℕ =>
      Option.casesOn (motive := fun _ => Bool) r.2.1 true (fun i => decide (i < r.1.1.1)) :=
    Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) (Primrec.const true)
      (Primrec.nat_lt.decide.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  refine (Primrec.eq.comp htest (Primrec.const true)).of_eq fun r => ?_
  rcases r with ⟨⟨⟨m, v⟩, L⟩, ⟨_ | i, l⟩⟩
  · exact iff_of_true rfl (fun _ h => absurd h (by simp))
  · exact decide_eq_true_iff.trans ⟨fun h i' hi => Option.some.inj hi ▸ h, fun h => h i rfl⟩

theorem pwN_primrec : PrimrecRel (fun (N : ℕ) (v : List (Tm ℕ)) => Pw N v) := by
  refine pr_all (P := fun (p : ℕ × List (Tm ℕ)) (L : Tm ℕ) => ∀ t ∈ nrm L, ∀ k ∈ t.2, k < p.1) Primrec.snd ?_
  refine pr_all (P := fun (q : (ℕ × List (Tm ℕ)) × Tm ℕ) (t : Nm ℕ) => ∀ k ∈ t.2, k < q.1.1)
    (nrm_pr.comp Primrec.snd) ?_
  refine pr_all (P := fun (r : ((ℕ × List (Tm ℕ)) × Tm ℕ) × Nm ℕ) (k : ℕ) => k < r.1.1.1)
    (Primrec.snd.comp Primrec.snd) ?_
  exact pr_lt Primrec.snd (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))

/-- Total lift of `Tm ℕ` to `Tm (Fin m)` (exact on terms with `InSeeds m`). -/
def liftTm (m : ℕ) (L : Tm ℕ) : Tm (Fin m) :=
  L.map fun t => (t.1.bind fun i => if h : i < m then some ⟨i, h⟩ else none, t.2)

/-- Total lift of `List (Tm ℕ)` to `List (Tm (Fin m))`. -/
def liftV (m : ℕ) (v : List (Tm ℕ)) : List (Tm (Fin m)) := v.map (liftTm m)

theorem liftTm_ren_val {m : ℕ} {L : Tm ℕ} (hL : ∀ t ∈ L, ∀ i, t.1 = some i → i < m) :
    (liftTm m L).map (ren Fin.val) = L := by
  unfold liftTm
  rw [List.map_map]
  conv_rhs => rw [← List.map_id L]
  refine List.map_congr_left fun t ht => ?_
  rcases t with ⟨_ | i, l⟩
  · rfl
  · have hi : i < m := hL (some i, l) ht i rfl
    simp [ren, hi]

theorem liftV_ren_val {m : ℕ} {v : List (Tm ℕ)} (hv : InSeeds m v) :
    (liftV m v).map (List.map (ren Fin.val)) = v := by
  unfold liftV
  rw [List.map_map]
  conv_rhs => rw [← List.map_id v]
  exact List.map_congr_left fun L hL => liftTm_ren_val (hv L hL)

theorem sds_ren_val (m : ℕ) : (sds m).map (List.map (ren Fin.val)) = sdsN m := by
  unfold sds sdsN
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [ren]

section RenComm
variable {I : Type*} {J : Type*} [LinearOrder I] [LinearOrder J]

theorem nlt_ren {f : I → J} (hf : StrictMono f) (a b : Nm I) :
    nlt (ren f a) (ren f b) = nlt a b := by
  rcases a with ⟨_ | i, l⟩ <;> rcases b with ⟨_ | j, l'⟩ <;> simp [nlt, ren]
  have h1 : (f i < f j) ↔ (i < j) := hf.lt_iff_lt
  have h2 : (f i = f j) ↔ (i = j) := hf.injective.eq_iff
  by_cases hij : i < j
  · simp [hij, h1.mpr hij]
  · by_cases heq : i = j
    · subst heq; simp
    · simp [hij, heq, h1.not.mpr hij, h2.not.mpr heq]

omit [LinearOrder I] [LinearOrder J] in
theorem nf_ren (f : I → J) (a : Nm I) : nf (ren f a) = ren f (nf a) := by
  rcases a with ⟨_ | i, l⟩ <;> rfl

theorem put_nlt_ren {f : I → J} (hf : StrictMono f) (a : Nm I) : ∀ L : Tm I,
    put nlt (ren f a) (L.map (ren f)) = (put nlt a L).map (ren f)
  | [] => rfl
  | b :: L => by
    simp only [List.map_cons, put, nlt_ren hf]
    split <;> rfl

theorem nrm_ren {f : I → J} (hf : StrictMono f) (L : Tm I) :
    nrm (L.map (ren f)) = (nrm L).map (ren f) := by
  unfold nrm
  have hmap : (L.map (ren f)).map nf = (L.map nf).map (ren f) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun a _ => nf_ren f a
  rw [hmap]
  induction (L.map nf) with
  | nil => rfl
  | cons a K ih =>
    simp only [List.map_cons, List.foldr_cons, ih, put_nlt_ren hf]

theorem ends_map {α β : Type*} (g : α → β) (L : List α) :
    ends (L.map g) = (ends L).map (List.map g) := by
  unfold ends
  rw [List.length_map, List.map_map]
  refine List.map_congr_left fun k _ => ?_
  exact List.map_drop.symm

theorem clo_ren {f : I → J} (hf : StrictMono f) (v : List (Tm I)) :
    clo (v.map (List.map (ren f))) = (clo v).map (List.map (ren f)) := by
  unfold clo
  rw [List.map_append, List.map_append]
  congr 1
  congr 1
  · rw [List.flatMap_map, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun L _ => ?_)
    rw [nrm_ren hf, ends_map]
  · have h1 : (v.map (List.map (ren f))).flatMap nrm = (v.flatMap nrm).map (ren f) := by
      rw [List.flatMap_map, List.map_flatMap]
      exact congrArg List.flatten (List.map_congr_left fun L _ => nrm_ren hf L)
    rw [h1, List.flatMap_map, List.map_flatMap]
    refine congrArg List.flatten (List.map_congr_left fun t _ => ?_)
    rcases t with ⟨_ | i, l⟩ <;> simp [ren, List.map_map]

end RenComm

theorem nms_ren_val {m : ℕ} {v : List (Tm ℕ)} (hv : InSeeds m v) :
    (nms (liftV m v)).map (List.map (ren Fin.val)) = clo (v ++ sdsN m) := by
  unfold nms
  rw [← clo_ren Fin.val_strictMono, List.map_append, liftV_ren_val hv, sds_ren_val]

theorem nms_length_eq {m : ℕ} {v : List (Tm ℕ)} (hv : InSeeds m v) :
    (nms (liftV m v)).length = (clo (v ++ sdsN m)).length := by
  rw [← nms_ren_val hv, List.length_map]

theorem nms_getElem_ren_val {m : ℕ} {v : List (Tm ℕ)} (hv : InSeeds m v)
    (a : Fin (clo (v ++ sdsN m)).length) :
    (clo (v ++ sdsN m))[a.1] = (nms (liftV m v))[a.cast (nms_length_eq hv).symm].map (ren Fin.val) := by
  have h := nms_ren_val hv
  have hget : (clo (v ++ sdsN m))[a.1] = ((nms (liftV m v)).map (List.map (ren Fin.val)))[a.1]'(by rw [h]; exact a.2) := by
    simp [h]
  rw [hget, List.getElem_map]
  rfl

theorem pw_lift_iff {m N : ℕ} {v : List (Tm ℕ)} (hv : InSeeds m v) :
    Pw N (liftV m v ++ sds m) ↔ Pw N (v ++ sdsN m) := by
  have heq : (liftV m v ++ sds m).map (List.map (ren Fin.val)) = v ++ sdsN m := by
    rw [List.map_append, liftV_ren_val hv, sds_ren_val]
  constructor
  · intro hPw L hL t ht k hk
    rw [← heq] at hL
    obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL
    rw [nrm_ren Fin.val_strictMono] at ht
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact hPw L' hL' t' ht' k hk
  · intro hPw L hL t ht k hk
    have hL' : L.map (ren Fin.val) ∈ v ++ sdsN m := by
      rw [← heq]; exact List.mem_map_of_mem hL
    have ht' : ren Fin.val t ∈ nrm (L.map (ren Fin.val)) := by
      rw [nrm_ren Fin.val_strictMono]; exact List.mem_map_of_mem ht
    exact hPw _ hL' (ren Fin.val t) ht' k hk

/-! ### 3. The benchmark level `closedBoth` -/

/-- Raw pattern code: seed pattern `D`, names `v` over `0, …, D.1 - 1`, and map bound `N`. -/
abbrev RawBothPat : Type := Data × List (Tm ℕ) × ℕ

/-- Admissibility of a raw pattern code for `closedBoth`. -/
def GoodBoth (p : RawBothPat) : Prop :=
  Closed p.1 ∧ InSeeds p.1.1 p.2.1 ∧ Pw p.2.2 (p.2.1 ++ sdsN p.1.1)

theorem goodBoth_primrec : PrimrecPred GoodBoth := by
  have hD : Primrec fun p : RawBothPat => p.1 := Primrec.fst
  have hm : Primrec fun p : RawBothPat => p.1.1 := Primrec.fst.comp hD
  have hv : Primrec fun p : RawBothPat => p.2.1 := Primrec.fst.comp Primrec.snd
  have hN : Primrec fun p : RawBothPat => p.2.2 := Primrec.snd.comp Primrec.snd
  exact (closed_primrec.comp hD).and
    ((inSeeds_primrec.comp hm hv).and
      (pwN_primrec.comp hN (Primrec.list_append.comp hv (sdsN_primrec.comp hm))))

open Classical in
@[implicit_reducible] noncomputable def bothPatCode : Primcodable {p : RawBothPat // GoodBoth p} :=
  Primcodable.subtype goodBoth_primrec

open Classical in
theorem bothVal_primrec :
    letI := bothPatCode
    Primrec (Subtype.val : {p : RawBothPat // GoodBoth p} → RawBothPat) :=
  Primrec.subtype_val (hp := goodBoth_primrec)

set_option linter.checkUnivs false in
/-- Worlds of `closedBoth`: a regular uncountable `θ` and an infinite ordinal `α`. -/
structure BothWorld : Type max (u + 1) (v + 1) where
  θ : Cardinal.{u}
  reg : θ.IsRegular
  unc : ℵ₀ < θ
  α : Ordinal.{v}
  inf : ω ≤ α

theorem BothWorld.nonempty_Iio (w : BothWorld.{u, v}) : Nonempty (Iio w.α) :=
  ⟨⟨0, lt_of_lt_of_le omega0_pos w.inf⟩⟩

set_option linter.checkUnivs false in
/-- **The benchmark level of closed patterns with order, sums, and moving maps.** -/
noncomputable def closedBoth : Level.{max (u + 1) (v + 1), max (u + 1) (v + 1)} where
  Pat := {p : RawBothPat // GoodBoth p}
  code := bothPatCode
  size p := (clo (p.1.2.1 ++ sdsN p.1.1.1)).length
  size_comp := by
    letI := bothPatCode
    have hv : Primrec fun p : {p : RawBothPat // GoodBoth p} => p.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp bothVal_primrec)
    have hm : Primrec fun p : {p : RawBothPat // GoodBoth p} => p.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp bothVal_primrec)
    exact (Primrec.list_length.comp (clo_primrec.comp (Primrec.list_append.comp hv (sdsN_primrec.comp hm)))).to_comp
  World := BothWorld.{u, v}
  Pt w := (plus w.reg w.unc).Iter (Iio w.α)
  Copy p w y :=
    JCop w.reg w.unc (gen w.reg w.unc p.1.1 (liftV p.1.1.1 p.1.2.1) p.1.2.2)
      (y ∘ Fin.cast (nms_length_eq p.2.2.1))
  Emb w w' g :=
    ∃ σ : Iio w.α → Iio w'.α, Follows σ ∧ ∀ L, g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ))

/-- For a fixed `θ`, embeddings of `closedBoth` are exactly the shifts `ext hσ` with `Follows σ`. -/
theorem bothEmb_iff {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    {α β : Ordinal.{v}} (hα : ω ≤ α) (hβ : ω ≤ β)
    (g : (plus r h).Iter (Iio α) → (plus r h).Iter (Iio β)) :
    closedBoth.Emb ⟨θ, r, h, α, hα⟩ ⟨θ, r, h, β, hβ⟩ g ↔
      ∃ (σ : Iio α → Iio β) (hσ : StrictMono σ), Follows σ ∧ g = (plus r h).ext hσ := by
  refine exists_congr fun σ => ?_
  constructor
  · rintro ⟨hF, he⟩
    refine ⟨hF.1, hF, funext fun x => ?_⟩
    obtain ⟨L, rfl⟩ := all_named r h x
    exact (he L).trans (ext_name r h hF.1 L).symm
  · rintro ⟨hσ, hF, rfl⟩
    exact ⟨hF, fun L => ext_name r h hσ L⟩

/-! ### 4. Occurrence, uniform comparison, recovery, and common worlds -/

theorem closedBoth_copy_iff (p : closedBoth.{u, v}.Pat) (w : closedBoth.{u, v}.World)
    (y : Fin (closedBoth.size p) → closedBoth.Pt w) :
    closedBoth.Copy p w y ↔
      ∃ ρ : Fin p.1.1.1 → Iio w.α, StrictMono ρ ∧ Ext (rel p.1.1) ρ ∧
        y ∘ Fin.cast (nms_length_eq p.2.2.1) = ptr w.reg w.unc (liftV p.1.1.1 p.1.2.1) ρ := by
  haveI : Nonempty (Iio w.α) := w.nonempty_Iio
  exact gen_copy w.reg w.unc p.1.1 (liftV p.1.1.1 p.1.2.1) ((pw_lift_iff p.2.2.1).mpr p.2.2.2) _

theorem closedBoth_occurs_iff (p : closedBoth.{u, v}.Pat) (w : closedBoth.{u, v}.World) :
    closedBoth.Occurs p w ↔ Along w.α (rel p.1.1) := by
  haveI : Nonempty (Iio w.α) := w.nonempty_Iio
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨ρ, h1, h2, -⟩ := (closedBoth_copy_iff p w y).mp hy
    exact ⟨ρ, h1, h2⟩
  · rintro ⟨ρ, h1, h2⟩
    refine ⟨ptr w.reg w.unc (liftV p.1.1.1 p.1.2.1) ρ ∘ Fin.cast (nms_length_eq p.2.2.1).symm, ?_⟩
    refine (closedBoth_copy_iff p w _).mpr ⟨ρ, h1, h2, ?_⟩
    funext a
    simp

/-- **Occurrence along every world `(θ, α)` is decidable.** -/
theorem closedBoth_occ (w : closedBoth.{u, v}.World) : closedBoth.Occ w := by
  classical
  letI := bothPatCode
  have hD : Primrec fun p : closedBoth.{u, v}.Pat => p.1.1 := Primrec.fst.comp bothVal_primrec
  by_cases h : ω ^ (ω : Ordinal.{v}) ≤ w.α
  · refine computablePred_of (Computable.const true) fun p => iff_of_true rfl ?_
    exact (closedBoth_occurs_iff p w).mpr (closed_high h p.2.1)
  · obtain ⟨A, hA⟩ := MainMeasCalc.exists_val w.α (not_le.mp h)
    rw [← sm_val] at hA
    obtain ⟨_, k⟩ := occA_primrec A
    refine computablePred_of (k.comp hD).to_comp fun p =>
      decide_eq_true_iff.trans ((occA_iff.{v} p.2.1).trans ?_)
    rw [hA]
    exact (closedBoth_occurs_iff p w).symm

/-- The least copy of a `closedBoth` pattern in a world where it occurs. -/
theorem closedBoth_least_copy (p : closedBoth.{u, v}.Pat) (w : closedBoth.{u, v}.World)
    (o : closedBoth.Occurs p w) :
    ∃ (b : ∀ i : Fin p.1.1.1, pl.{v} (gapsOf p.1.1) i < w.α),
      closedBoth.LeastCopy p w
        (ptr w.reg w.unc (liftV p.1.1.1 p.1.2.1) (fun i => (⟨pl.{v} (gapsOf p.1.1) i, b i⟩ : Iio w.α)) ∘
          Fin.cast (nms_length_eq p.2.2.1).symm) := by
  haveI : Nonempty (Iio w.α) := w.nonempty_Iio
  obtain ⟨y, hy⟩ := o
  have hPw := (pw_lift_iff p.2.2.1).mpr p.2.2.2
  obtain ⟨b, hc, hmin⟩ := gen_least w.reg w.unc (gapsOf_spec p.2.1) (liftV p.1.1.1 p.1.2.1) hPw hy
  refine ⟨b, ?_, fun z hz a => ?_⟩
  · change JCop w.reg w.unc _ _
    convert hc using 1
    funext x; congr 1
  · have hle := hmin (z ∘ Fin.cast (nms_length_eq p.2.2.1)) hz (a.cast (nms_length_eq p.2.2.1).symm)
    dsimp only [Function.comp_apply] at hle
    have hcast : Fin.cast (nms_length_eq p.2.2.1) (a.cast (nms_length_eq p.2.2.1).symm) = a := by
      ext; rfl
    exact hcast ▸ hle

theorem primrec_option_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {o : α → Option β} {f : α → β → γ} (ho : Primrec o) (hf : Primrec₂ f) :
    Primrec fun a => (o a).map (f a) :=
  (Primrec.option_casesOn ho (Primrec.const none)
    (show Primrec₂ (fun a b => some (f a b)) from Primrec.option_some.comp hf)).of_eq fun a => by
    cases o a <;> rfl

/-- The `i`-th canonical gap placement of `D`, represented in `LOrd`. -/
noncomputable def gapLOrd (D : Data) (i : ℕ) : LOrd :=
  lOrdMk (lnorm ((gapsOf D).take i)) (lnorm_idem _)

theorem gapLOrd_primrec : Primrec₂ gapLOrd :=
  lOrd_mk_primrec (lnorm_primrec.comp (Primrec.list_take.comp Primrec.snd (gapsOf_primrec.comp Primrec.fst))) _

/-- Renaming a single monomial `Nm ℕ` along `gapLOrd D`. -/
noncomputable def renGapLOrd (D : Data) (t : Nm ℕ) : Nm LOrd :=
  ren (gapLOrd D) t

theorem renGapLOrd_primrec : Primrec₂ renGapLOrd := by
  have hopt : Primrec fun r : Data × Nm ℕ => r.2.1.map (gapLOrd r.1) :=
    primrec_option_map (Primrec.fst.comp Primrec.snd)
      (show Primrec₂ (fun (r : Data × Nm ℕ) (i : ℕ) => gapLOrd r.1 i) from
        gapLOrd_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact (Primrec.pair hopt (Primrec.snd.comp Primrec.snd)).of_eq fun ⟨_, ⟨_ | _, _⟩⟩ => rfl

/-- The name of coordinate `a` of a raw pattern's least copy, expressed over `LOrd`. -/
noncomputable def rawNmLOrd (p : RawBothPat) (a : ℕ) : Tm LOrd :=
  ((clo (p.2.1 ++ sdsN p.1.1)).getD a []).map (renGapLOrd p.1)

theorem rawNmLOrd_primrec : Primrec₂ rawNmLOrd := by
  have hD : Primrec fun q : RawBothPat × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hm : Primrec fun q : RawBothPat × ℕ => q.1.1.1 := Primrec.fst.comp hD
  have hv : Primrec fun q : RawBothPat × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hclo : Primrec fun q : RawBothPat × ℕ => clo (q.1.2.1 ++ sdsN q.1.1.1) :=
    clo_primrec.comp (Primrec.list_append.comp hv (sdsN_primrec.comp hm))
  have hget : Primrec fun q : RawBothPat × ℕ => (clo (q.1.2.1 ++ sdsN q.1.1.1)).getD q.2 [] :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp hclo Primrec.snd) (Primrec.const [])).of_eq fun q => by
      simp [List.getD_eq_getElem?_getD]
  exact (Primrec.list_map hget
    (show Primrec₂ (fun (q : RawBothPat × ℕ) (t : Nm ℕ) => renGapLOrd q.1.1 t) from
      renGapLOrd_primrec.comp (hD.comp Primrec.fst) Primrec.snd)).of_eq fun ⟨_, _⟩ => rfl

/-- The name of coordinate `a` of `p`'s least copy, expressed over `LOrd`. -/
noncomputable def bothNmLOrd (p : closedBoth.{u, v}.Pat) (a : ℕ) : Tm LOrd :=
  rawNmLOrd p.1 a

theorem bothNmLOrd_primrec :
    letI := bothPatCode
    Primrec₂ (bothNmLOrd.{u, v}) := by
  letI := bothPatCode
  exact rawNmLOrd_primrec.comp (bothVal_primrec.comp Primrec.fst) Primrec.snd

/-- The single uniform comparison program across all worlds `(θ, α)`. -/
noncomputable def cmpBoth (q : (closedBoth.{u, v}.Pat × ℕ) × (closedBoth.{u, v}.Pat × ℕ)) : Bool :=
  !cmp (bothNmLOrd q.2.1 q.2.2) (bothNmLOrd q.1.1 q.1.2)

theorem pl_eq_sm_lnorm (e : List ℕ) (i : ℕ) :
    pl.{v} e i = sm.{v} Nat.cast (lnorm (e.take i)) := by
  unfold pl plc
  exact (lnorm_spec.{v} cast_strict (e.take i)).1.symm

/-- **One primitive recursive program compares coordinates of least copies across all worlds.** -/
theorem closedBoth_uniform : closedBoth.{u, v}.Uniform := by
  letI := bothPatCode
  refine ⟨cmpBoth, ?_, fun w p p' o o' => ?_⟩
  · have hc : Primrec₂ (cmp (I := LOrd)) := cmp_primrec lOrd_lt_primrec
    exact (Primrec.not.comp (hc.comp
      (bothNmLOrd_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (bothNmLOrd_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)))).to_comp
  · obtain ⟨b, hb⟩ := closedBoth_least_copy p w o
    obtain ⟨b', hb'⟩ := closedBoth_least_copy p' w o'
    refine ⟨_, _, hb, hb', fun a a' => ?_⟩
    let c := ptr w.reg w.unc (liftV p.1.1.1 p.1.2.1) (fun i => (⟨pl.{v} (gapsOf p.1.1) i, b i⟩ : Iio w.α)) ∘
      Fin.cast (nms_length_eq p.2.2.1).symm
    let c' := ptr w.reg w.unc (liftV p'.1.1.1 p'.1.2.1) (fun i => (⟨pl.{v} (gapsOf p'.1.1) i, b' i⟩ : Iio w.α)) ∘
      Fin.cast (nms_length_eq p'.2.2.1).symm
    change (!cmp (bothNmLOrd p' a'.1) (bothNmLOrd p a.1)) = true ↔ c a ≤ c' a'
    have hval : ∀ (q : closedBoth.{u, v}.Pat) (bq : ∀ i : Fin q.1.1.1, pl.{v} (gapsOf q.1.1) i < w.α)
        (k : Fin (closedBoth.size q)),
        ((nms (liftV q.1.1.1 q.1.2.1))[k.cast (nms_length_eq q.2.2.1).symm].map
            (ren fun i : Fin q.1.1.1 => (⟨pl.{v} (gapsOf q.1.1) i, bq i⟩ : Iio w.α))).map (ren Subtype.val) =
        (bothNmLOrd q k.1).map (ren fun x : LOrd => sm.{v} Nat.cast (lOrdList x)) := by
      intro q bq k
      have hget : (bothNmLOrd q k.1) =
          ((nms (liftV q.1.1.1 q.1.2.1))[k.cast (nms_length_eq q.2.2.1).symm].map (ren Fin.val)).map
            (ren fun i => lOrdMk (lnorm ((gapsOf q.1.1).take i)) (lnorm_idem _)) := by
        rw [bothNmLOrd, rawNmLOrd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem k.2, Option.getD_some]
        exact congrArg (List.map _) (nms_getElem_ren_val q.2.2.1 k)
      rw [hget, ren_comp, ren_comp, ren_comp]
      exact ren_congr fun t ht i hi => pl_eq_sm_lnorm (gapsOf q.1.1) i.1
    have hlt_iff : c' a' < c a ↔ cmp (bothNmLOrd p' a'.1) (bothNmLOrd p a.1) = true := by
      have hsub : StrictMono (Subtype.val : Iio w.α → Ordinal.{v}) := fun _ _ h => h
      have h1 : c' a' < c a ↔
          pt w.reg w.unc (((nms (liftV p'.1.1.1 p'.1.2.1))[a'.cast (nms_length_eq p'.2.2.1).symm].map
              (ren fun i : Fin p'.1.1.1 => (⟨pl.{v} (gapsOf p'.1.1) i, b' i⟩ : Iio w.α))).map (ren Subtype.val)) <
          pt w.reg w.unc (((nms (liftV p.1.1.1 p.1.2.1))[a.cast (nms_length_eq p.2.2.1).symm].map
              (ren fun i : Fin p.1.1.1 => (⟨pl.{v} (gapsOf p.1.1) i, b i⟩ : Iio w.α))).map (ren Subtype.val)) :=
        (lt_ren w.reg w.unc w.reg w.unc hsub _ _).symm
      rw [h1, hval p' b' a', hval p b a, lt_ren w.reg w.unc w.reg w.unc lOrd_sm_strict, ← cmp_iff w.reg w.unc]
    rw [← not_lt, hlt_iff]
    cases cmp (bothNmLOrd p' a'.1) (bothNmLOrd p a.1) <;> simp

/-- A seed pattern with no movers is always closed. -/
theorem closed_nomov (m : ℕ) : Closed (m, []) :=
  ((closed_om (m, [])).mpr fun a => absurd a.2 List.not_mem_nil).1

/-- `Pw 1 ([] ++ sdsN m)` holds trivially. -/
theorem pw_one_sdsN (m : ℕ) : Pw 1 ([] ++ sdsN m) := by
  intro L hL t ht k hk
  simp only [List.nil_append, sdsN, List.mem_map, List.mem_range] at hL
  obtain ⟨i, -, rfl⟩ := hL
  rw [List.mem_singleton.mp ht] at hk
  exact absurd hk List.not_mem_nil

/-- **Recovery**: maps carrying copies of `closedBoth` patterns to copies are exactly shifts by `Follows` maps. -/
theorem closedBoth_recover (w w' : closedBoth.{u, v}.World) : closedBoth.Recover w w' := by
  haveI : Nonempty (Iio w.α) := w.nonempty_Iio
  haveI : Nonempty (Iio w'.α) := w'.nonempty_Iio
  intro g
  constructor
  · intro H
    -- Step 1: recover a StrictMono σ : Iio w.α → Iio w'.α with g (pt L) = pt (L.map (ren σ))
    have use (k : ℕ) (v : List (Tm ℕ)) (hv : InSeeds k v) (ρ : Fin k → Iio w.α) (hρ : StrictMono ρ) :
        ∃ τ : Fin k → Iio w'.α, StrictMono τ ∧
          ∀ L ∈ v ++ sdsN k,
            g (pt w.reg w.unc ((liftTm k L).map (ren ρ))) = pt w'.reg w'.unc ((liftTm k L).map (ren τ)) := by
      obtain ⟨N, hN⟩ := exists_pw (v ++ sdsN k)
      let p : closedBoth.{u, v}.Pat := ⟨((k, []), v, N), closed_nomov k, hv, hN⟩
      let y : Fin (closedBoth.size p) → closedBoth.Pt w :=
        ptr w.reg w.unc (liftV k v) ρ ∘ Fin.cast (nms_length_eq hv).symm
      have hy : closedBoth.Copy p w y := by
        refine (closedBoth_copy_iff p w y).mpr ⟨ρ, hρ, fun a => absurd a.2 List.not_mem_nil, ?_⟩
        funext a; rfl
      obtain ⟨τ, hτ, -, ey⟩ := (closedBoth_copy_iff p w' (g ∘ y)).mp (H p y hy)
      refine ⟨τ, hτ, fun L hL => ?_⟩
      have hL' : liftTm k L ∈ liftV k v ++ sds k := by
        rcases List.mem_append.mp hL with hLv | hLs
        · exact List.mem_append_left _ (List.mem_map_of_mem hLv)
        · simp only [sdsN, List.mem_map, List.mem_range] at hLs
          obtain ⟨i, hi, rfl⟩ := hLs
          refine List.mem_append_right _ ?_
          have : liftTm k [(some i, [])] = [(some ⟨i, hi⟩, [])] := by simp [liftTm, hi]
          rw [this]
          exact List.mem_map_of_mem (List.mem_finRange ⟨i, hi⟩)
      obtain ⟨a, ha⟩ := mem_nms (v := liftV k v) hL'
      have e1 := congrFun ey a
      dsimp only [Function.comp_apply, y] at e1
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at e1
      change g (pt w.reg w.unc ((nms (liftV k v))[a].map (ren ρ))) =
          pt w'.reg w'.unc ((nms (liftV k v))[a].map (ren τ)) at e1
      rwa [ha] at e1
    have seed_inj {j j' : Iio w'.α} (e : pt w'.reg w'.unc [(some j, [])] = pt w'.reg w'.unc [(some j', [])]) : j = j' := by
      have := (pt_eq_iff w'.reg w'.unc _ _).mp e
      have : ([(some j, [])] : Tm (Iio w'.α)) = [(some j', [])] := this
      simpa using this
    have one (i : Iio w.α) : ∃ j : Iio w'.α, g (pt w.reg w.unc [(some i, [])]) = pt w'.reg w'.unc [(some j, [])] := by
      obtain ⟨τ, -, e⟩ := use 1 [] (fun _ h => absurd h List.not_mem_nil) (fun _ => i) (fun a b h => by omega)
      refine ⟨τ 0, ?_⟩
      have := e [(some 0, [])] (by simp [sdsN])
      simpa [liftTm, ren] using this
    choose σ hσ using one
    have mono : StrictMono σ := fun i i' hi => by
      let ρ : Fin 2 → Iio w.α := ![i, i']
      have hρ : StrictMono ρ := Fin.strictMono_iff_lt_succ.mpr fun k => by fin_cases k; exact hi
      obtain ⟨τ, hτ, e⟩ := use 2 [] (fun _ h => absurd h List.not_mem_nil) ρ hρ
      have e0 := e [(some 0, [])] (by simp [sdsN])
      have e1 := e [(some 1, [])] (by simp [sdsN])
      simp only [liftTm, List.map_cons, List.map_nil, Option.bind_some, Nat.zero_lt_two, dite_true,
        Nat.one_lt_two, ren, ρ] at e0 e1
      have h0 : σ i = τ 0 := seed_inj ((hσ i).symm.trans e0)
      have h1 : σ i' = τ 1 := seed_inj ((hσ i').symm.trans e1)
      rw [h0, h1]
      exact hτ (show (0 : Fin 2) < 1 by decide)
    have hpt : ∀ L : Tm (Iio w.α), g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ)) := by
      intro L
      let i0 : Iio w.α := ⟨0, lt_of_lt_of_le omega0_pos w.inf⟩
      let S : Finset (Iio w.α) := insert i0 (MainMeasSum.supp L)
      let ρ : Fin S.card → Iio w.α := S.orderEmbOfFin rfl
      have hρ : StrictMono ρ := (S.orderEmbOfFin rfl).strictMono
      have sur : ∀ x ∈ S, ∃ i : Fin S.card, ρ i = x := fun x hx => by
        have : x ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hx
        exact this
      haveI : Nonempty (Fin S.card) := ⟨(sur i0 (Finset.mem_insert_self _ _)).choose⟩
      choose! inv hinv using sur
      let L0 : Tm ℕ := L.map fun t => (t.1.map fun x => (inv x).1, t.2)
      have hIn : InSeeds S.card [L0] := by
        intro K hK t ht i hi
        rw [List.mem_singleton.mp hK] at ht
        obtain ⟨⟨_ | x, l⟩, hx, rfl⟩ := List.mem_map.mp ht
        · simp at hi
        · simp only [Option.map_some, Option.some.injEq] at hi
          subst hi
          exact (inv x).2
      have hback : (liftTm S.card L0).map (ren ρ) = L := by
        unfold liftTm L0
        rw [List.map_map, List.map_map]
        conv_rhs => rw [← List.map_id L]
        refine List.map_congr_left fun t ht => ?_
        rcases t with ⟨_ | x, l⟩
        · rfl
        · have hx : x ∈ S := Finset.mem_insert_of_mem (MainMeasSum.over_supp L ht x rfl)
          simp [ren, (inv x).2, hinv x hx]
      obtain ⟨τ, -, e⟩ := use S.card [L0] hIn ρ hρ
      have hτσ : ∀ i : Fin S.card, τ i = σ (ρ i) := fun i => by
        have ei := e [(some i.1, [])] (List.mem_append_right _ (by simp [sdsN, i.2]))
        simp only [liftTm, List.map_cons, List.map_nil, Option.bind_some, i.2, dite_true, ren] at ei
        exact seed_inj (ei.symm.trans (hσ (ρ i)))
      have eL := e L0 (List.mem_append_left _ List.mem_cons_self)
      rw [hback] at eL
      rw [eL]
      congr 1
      rw [← hback, ren_comp]
      exact ren_congr fun t _ i _ => hτσ i
    -- Step 2: prove Follows σ using (D, [], 1) for every Closed D
    refine ⟨σ, (follows_iff σ).mpr fun D cD ρ hρ E => ?_, hpt⟩
    let p : closedBoth.{u, v}.Pat := ⟨(D, [], 1), cD, fun _ h => absurd h List.not_mem_nil, pw_one_sdsN D.1⟩
    let y : Fin (closedBoth.size p) → closedBoth.Pt w :=
      ptr w.reg w.unc (liftV D.1 []) ρ ∘ Fin.cast (nms_length_eq p.2.2.1).symm
    have hy : closedBoth.Copy p w y := by
      refine (closedBoth_copy_iff p w y).mpr ⟨ρ, hρ, E, ?_⟩
      funext a; rfl
    obtain ⟨τ, hτ, Eτ, ey⟩ := (closedBoth_copy_iff p w' (g ∘ y)).mp (H p y hy)
    have hτσ : τ = σ ∘ ρ := funext fun i => by
      obtain ⟨a, ha⟩ := seed_nms (liftV D.1 []) i
      have ea := congrFun ey a
      dsimp only [Function.comp_apply, y] at ea
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at ea
      change g (pt w.reg w.unc ((nms (liftV D.1 []))[a].map (ren ρ))) =
        pt w'.reg w'.unc ((nms (liftV D.1 []))[a].map (ren τ)) at ea
      rw [ha] at ea
      simp only [List.map_cons, List.map_nil, ren] at ea
      rw [hpt] at ea
      simp only [List.map_cons, List.map_nil, ren] at ea
      exact (seed_inj ea).symm
    rw [← hτσ]
    exact ⟨hτ, Eτ⟩
  · rintro ⟨σ, hF, hg⟩ p y hy
    obtain ⟨ρ, hρ, E, ey⟩ := (closedBoth_copy_iff p w y).mp hy
    obtain ⟨h1, h2⟩ := hF.carries p.1.1 hρ E
    refine (closedBoth_copy_iff p w' (g ∘ y)).mpr ⟨σ ∘ ρ, h1, h2, ?_⟩
    funext a
    change g (y (Fin.cast (nms_length_eq p.2.2.1) a)) = _
    have ea := congrFun ey a
    dsimp only [Function.comp_apply] at ea
    rw [ea, ptr, ptr, hg, ren_comp]

/-- **`closedBoth` passes all five parts of the benchmark test.** -/
theorem closedBoth_passes : closedBoth.{u, v}.Passes :=
  Level.passes_of closedBoth_occ closedBoth_uniform closedBoth_recover

theorem closedBoth_front (w : closedBoth.{u, v}.World) : closedBoth.Front w :=
  closedBoth_passes.front w

/-- **Any two worlds of `closedBoth` embed in a common world.** -/
theorem closedBoth_common : closedBoth.{u, v}.Common := by
  intro w w'
  let W : BothWorld.{u, v} := ⟨w.θ, w.reg, w.unc, max w.α w'.α, w.inf.trans (le_max_left _ _)⟩
  have go (x : BothWorld.{u, v}) (hl : x.α ≤ W.α) : ∃ g, closedBoth.Emb x W g := by
    let σ : Iio x.α → Iio W.α := fun i => ⟨i.1, i.2.trans_le hl⟩
    have hF : Follows σ := follows_incl hl
    choose nm hnm using all_named x.reg x.unc (I := Iio x.α)
    exact ⟨fun q => pt W.reg W.unc ((nm q).map (ren σ)), σ, hF,
      fun L => (eq_ren x.reg x.unc W.reg W.unc hF.1 _ _).mpr (hnm _)⟩
  obtain ⟨g, hg⟩ := go w (le_max_left _ _)
  obtain ⟨g', hg'⟩ := go w' (le_max_right _ _)
  exact ⟨W, g, g', hg, hg'⟩

/-! ### 5. Relationship to `JPat` and `closedMovers`, and honest audit -/

/-- Every copy of any arbitrary `JPat n` in a world of `closedBoth` lies inside a copy of a `closedBoth` pattern containing it. -/
theorem closedBoth_covers_jpat (w : closedBoth.{u, v}.World) {n : ℕ} (P : JPat n)
    (x : Fin n → closedBoth.Pt w) (hx : JCop w.reg w.unc P x) :
    ∃ (p : closedBoth.{u, v}.Pat) (e : Fin n → Fin (closedBoth.size p)) (y : Fin (closedBoth.size p) → closedBoth.Pt w),
      P.In (gen w.reg w.unc p.1.1 (liftV p.1.1.1 p.1.2.1) p.1.2.2) (Fin.cast (nms_length_eq p.2.2.1).symm ∘ e) ∧
        closedBoth.Copy p w y ∧ y ∘ e = x := by
  haveI : Nonempty (Iio w.α) := w.nonempty_Iio
  obtain ⟨D, v, N, e0, y0, cD, hN, hIn, hy0, he0⟩ := gen_in w.reg w.unc P x hx
  let vN : List (Tm ℕ) := v.map (List.map (ren Fin.val))
  have hvN : InSeeds D.1 vN := by
    intro L hL t ht i hi
    obtain ⟨L', -, rfl⟩ := List.mem_map.mp hL
    obtain ⟨⟨_ | j, l⟩, -, rfl⟩ := List.mem_map.mp ht
    · simp [ren] at hi
    · simp only [ren, Option.map_some, Option.some.injEq] at hi
      subst hi
      exact j.2
  have hlift : liftV D.1 vN = v := by
    unfold liftV vN
    rw [List.map_map]
    conv_rhs => rw [← List.map_id v]
    refine List.map_congr_left fun L _ => ?_
    dsimp only [Function.comp_apply, id_eq]
    unfold liftTm
    rw [List.map_map]
    conv_rhs => rw [← List.map_id L]
    refine List.map_congr_left fun t _ => ?_
    rcases t with ⟨_ | j, l⟩
    · rfl
    · simp [ren, j.2]
  have hPwN : Pw N (vN ++ sdsN D.1) := by
    rw [← pw_lift_iff hvN, hlift]
    exact hN
  let p : closedBoth.{u, v}.Pat := ⟨(D, vN, N), cD, hvN, hPwN⟩
  have hlen : (nms v).length = closedBoth.size p := by
    change (nms v).length = (clo (vN ++ sdsN D.1)).length
    rw [← hlift]
    exact nms_length_eq hvN
  have htrans : ∀ (v' : List (Tm (Fin D.1))) (hv' : v' = v)
      (h1 : closedBoth.size p = (nms v').length) (h2 : (nms v').length = closedBoth.size p),
      P.In (gen w.reg w.unc D v' N) (Fin.cast h1 ∘ Fin.cast hlen ∘ e0) ∧
        JCop w.reg w.unc (gen w.reg w.unc D v' N) ((y0 ∘ Fin.cast hlen.symm) ∘ Fin.cast h2) := by
    rintro _ rfl h1 h2
    refine ⟨?_, ?_⟩
    · have hfe : (Fin.cast h1 ∘ Fin.cast hlen ∘ e0) = e0 := by funext a; ext; rfl
      rw [hfe]; exact hIn
    · have hfy : ((y0 ∘ Fin.cast hlen.symm) ∘ Fin.cast h2) = y0 := by funext a; simp
      rw [hfy]; exact hy0
  obtain ⟨hIn', hy'⟩ := htrans (liftV D.1 vN) hlift (nms_length_eq hvN).symm (nms_length_eq hvN)
  refine ⟨p, Fin.cast hlen ∘ e0, y0 ∘ Fin.cast hlen.symm, hIn', hy', ?_⟩
  funext a
  simp [← he0]

/-- Embedding `closedMovers` into `closedBoth` via `D ↦ (D, [], 1)`. -/
def embedMovers (D : closedMovers.{v}.Pat) : closedBoth.{u, v}.Pat :=
  ⟨(D.1, [], 1), D.2, fun _ h => absurd h List.not_mem_nil, pw_one_sdsN D.1.1⟩

theorem embedMovers_occurs (D : closedMovers.{v}.Pat) (w : closedBoth.{u, v}.World) :
    closedBoth.Occurs (embedMovers D) w ↔ closedMovers.Occurs D ⟨w.α, w.inf⟩ :=
  closedBoth_occurs_iff (embedMovers D) w

/-- **Honest audit 1**: `closedBoth` fails `Level.Few` (infinitely many distinct size-5 seedless patterns). -/
theorem closedBoth_not_few (w : closedBoth.{u, v}.World) : ¬ closedBoth.{u, v}.Few := by
  intro hFew
  let mkP (m : ℕ) : closedBoth.{u, v}.Pat :=
    ⟨((0, []), [[(none, [m])]], m + 1), closed_nomov 0,
      fun L hL t ht i hi => by
        rw [List.mem_singleton.mp hL] at ht
        rw [List.mem_singleton.mp ht] at hi
        simp at hi,
      fun L hL t ht k hk => by
        simp only [sdsN, List.range_zero, List.map_nil, List.append_nil, List.mem_singleton] at hL
        subst hL
        simp [nrm, nf, MainMeasCalc.norm, MainMeasCalc.put, put] at ht
        subst ht
        rw [List.mem_singleton.mp hk]
        exact Nat.lt_succ_self m⟩
  have hsz (m : ℕ) : closedBoth.{u, v}.size (mkP m) = 5 := by
    change (clo ([[(none, [m])]] ++ sdsN 0)).length = 5
    simp [clo, sdsN, nrm, nf, MainMeasCalc.norm, MainMeasCalc.put, put, ends, begs]
  have hpos (m : ℕ) : 0 < closedBoth.{u, v}.size (mkP m) := by rw [hsz m]; decide
  have hval (m : ℕ) :
      ∃ y : Fin (closedBoth.{u, v}.size (mkP m)) → closedBoth.Pt w,
        closedBoth.Copy (mkP m) w y ∧
        y ⟨0, hpos m⟩ = pt w.reg w.unc [(none, [m])] ∧
        ∀ z, closedBoth.Copy (mkP m) w z → z ⟨0, hpos m⟩ = pt w.reg w.unc [(none, [m])] := by
    have h0 : (clo ([[(none, [m])]] ++ sdsN 0))[0]'(hpos m) = [(none, [m])] := rfl
    have heval (ρ : Fin 0 → Iio w.α) :
        ptr w.reg w.unc (liftV 0 [[(none, [m])]]) ρ (Fin.cast (nms_length_eq (mkP m).2.2.1).symm ⟨0, hpos m⟩) =
        pt w.reg w.unc [(none, [m])] := by
      have h1 : (clo ([[(none, [m])]] ++ sdsN 0))[0]'(hpos m) =
          ((nms (liftV 0 [[(none, [m])]]))[Fin.cast (nms_length_eq (mkP m).2.2.1).symm ⟨0, hpos m⟩]).map (ren Fin.val) :=
        nms_getElem_ren_val (mkP m).2.2.1 ⟨0, hpos m⟩
      change pt w.reg w.unc ((nms (liftV 0 [[(none, [m])]]))[Fin.cast _ _].map (ren ρ)) = _
      have h2 : (nms (liftV 0 [[(none, [m])]]))[Fin.cast (nms_length_eq (mkP m).2.2.1).symm ⟨0, hpos m⟩] =
          [(none, [m])] := by
        have hlen : ((nms (liftV 0 [[(none, [m])]]))[Fin.cast (nms_length_eq (mkP m).2.2.1).symm ⟨0, hpos m⟩]).map (ren Fin.val) =
            [(none, [m])] := h1.symm.trans h0
        cases hL : (nms (liftV 0 [[(none, [m])]]))[Fin.cast (nms_length_eq (mkP m).2.2.1).symm ⟨0, hpos m⟩] with
        | nil => rw [hL] at hlen; simp at hlen
        | cons t ts =>
          rw [hL] at hlen
          simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hlen
          rcases hlen with ⟨ht, rfl⟩
          rcases t with ⟨_ | j, l⟩
          · simp [ren] at ht; subst ht; rfl
          · exact Fin.elim0 j
      rw [h2]
      rfl
    refine ⟨ptr w.reg w.unc (liftV 0 [[(none, [m])]]) Fin.elim0 ∘ Fin.cast (nms_length_eq (mkP m).2.2.1).symm,
      (closedBoth_copy_iff (mkP m) w _).mpr ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => absurd a.2 List.not_mem_nil, funext fun a => rfl⟩,
      heval Fin.elim0, fun z hz => ?_⟩
    obtain ⟨ρ, -, -, ez⟩ := (closedBoth_copy_iff (mkP m) w z).mp hz
    have := congrFun ez (Fin.cast (nms_length_eq (mkP m).2.2.1).symm ⟨0, hpos m⟩)
    dsimp only [Function.comp_apply] at this
    simp only [Fin.cast_cast] at this
    exact this.trans (heval ρ)
  have hfin : (closedBoth.{u, v}.copyFam 5).Finite := hFew 5
  let F : ℕ → ∀ w' : closedBoth.{u, v}.World, Set (Fin 5 → closedBoth.Pt w') :=
    fun m w' => {c | closedBoth.Copy (mkP m) w' (c ∘ Fin.cast (hsz m))}
  have hmem : ∀ m, F m ∈ closedBoth.{u, v}.copyFam 5 := fun m => ⟨mkP m, hsz m, rfl⟩
  have hinj : Function.Injective F := by
    intro m1 m2 heq
    obtain ⟨y1, hy1, hy10, -⟩ := hval m1
    obtain ⟨-, -, -, huniq2⟩ := hval m2
    have hc1 : (y1 ∘ Fin.cast (hsz m1).symm) ∈ F m1 w := by
      change closedBoth.Copy (mkP m1) w ((y1 ∘ Fin.cast (hsz m1).symm) ∘ Fin.cast (hsz m1))
      have hcomp : (y1 ∘ Fin.cast (hsz m1).symm) ∘ Fin.cast (hsz m1) = y1 := by funext a; simp
      rwa [hcomp]
    have hc2 : closedBoth.Copy (mkP m2) w ((y1 ∘ Fin.cast (hsz m1).symm) ∘ Fin.cast (hsz m2)) := by
      have := congrFun heq w
      exact (Set.ext_iff.mp this _).mp hc1
    have hpt : pt w.reg w.unc ([(none, [m1])] : Tm (Iio w.α)) = pt w.reg w.unc ([(none, [m2])] : Tm (Iio w.α)) := by
      have h2 := huniq2 _ hc2
      have h1 : ((y1 ∘ Fin.cast (hsz m1).symm) ∘ Fin.cast (hsz m2)) ⟨0, hpos m2⟩ =
          y1 ⟨0, hpos m1⟩ := rfl
      rw [h1, hy10] at h2
      exact h2
    have hnrm := (pt_eq_iff w.reg w.unc ([(none, [m1])] : Tm (Iio w.α)) [(none, [m2])]).mp hpt
    simp [nrm, nf, MainMeasCalc.norm, MainMeasCalc.put, put] at hnrm
    exact hnrm
  exact Set.infinite_univ.not_finite (hfin.subset (Set.range_subset_iff.mpr hmem) |> fun hf =>
    Set.Finite.of_finite_image (s := Set.univ) (hf.subset (Set.image_subset_range F Set.univ)) hinj.injOn)

/-- **No `closedBoth` pattern has size 1**: `clo w` has length 0 (when `w = []`) or `≥ 2`. -/
theorem closedBoth_size_ne_one (p : closedBoth.{u, v}.Pat) : closedBoth.size p ≠ 1 := by
  change (clo (p.1.2.1 ++ sdsN p.1.1.1)).length ≠ 1
  cases hw : p.1.2.1 ++ sdsN p.1.1.1 with
  | nil => simp [clo]
  | cons L Ls =>
    have h1 : 1 ≤ (L :: Ls).length := by simp
    have h2 : 1 ≤ ((L :: Ls).flatMap fun K => ends (nrm K)).length := by
      simp only [List.flatMap_cons, List.length_append]
      have : 1 ≤ (ends (nrm L)).length := by simp [ends]
      omega
    simp only [clo, List.length_append]
    omega

/-- **Honest audit 2**: `closedBoth` fails `Level.Types` (no size-1 pattern exists). -/
theorem closedBoth_not_types (w : closedBoth.{u, v}.World) : ¬ closedBoth.{u, v}.Types := by
  intro hT
  obtain ⟨p, hp, -⟩ := hT w 1 (fun _ => pt w.reg w.unc []) Nat.zero_lt_one (fun a b h => by omega)
  exact closedBoth_size_ne_one p hp

/-- **Honest audit 3**: `closedBoth` fails `Level.Omit` (no size-1 pattern exists). -/
theorem closedBoth_not_omit : ¬ closedBoth.{u, v}.Omit := by
  intro hO
  let p : closedBoth.{u, v}.Pat := embedMovers ⟨(1, []), closed_nomov 1⟩
  have hpos : 0 < closedBoth.size p := by
    change 0 < (clo ([] ++ sdsN 1)).length
    simp [clo, sdsN, nrm, nf, ends, begs]
  obtain ⟨q, hq, -⟩ := hO p 1 (fun _ => ⟨0, hpos⟩) Nat.zero_lt_one (fun a b h => by omega)
  exact closedBoth_size_ne_one q hq

/-- **Honest audit 4 (along `ω`)**: `p` occurs along `ω` iff `0, …, D.1 - 1` is already a copy of `D`. -/
theorem closedBoth_occurs_om {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (p : closedBoth.{u, 0}.Pat) :
    closedBoth.Occurs p ⟨θ, r, h, ω, le_rfl⟩ ↔ Ext (rel p.1.1) (fun i : Fin p.1.1.1 => i.val) := by
  rw [closedBoth_occurs_iff]
  constructor
  · intro hA
    obtain ⟨ρ, hρ, E⟩ := hA
    let ν := LogicUnity.CrossRepo.MainBench.natIso.{0}
    refine (closed_om p.1.1).mp ⟨p.2.1, ν.symm ∘ ρ, ν.symm.strictMono.comp hρ, ?_⟩
    exact (LogicUnity.CrossRepo.MainBench.ext_iso ν.symm (rel p.1.1) ρ).mpr E
  · intro E
    let ν := LogicUnity.CrossRepo.MainBench.natIso.{0}
    exact ⟨ν ∘ fun i : Fin p.1.1.1 => i.val, ν.strictMono.comp Fin.val_strictMono,
      (LogicUnity.CrossRepo.MainBench.ext_iso ν (rel p.1.1) _).mpr E⟩

/-- **Honest audit 5 (along `ω`)**: the least copy of `p` along `ω` evaluates its names at seeds `0, …, D.1 - 1`. -/
theorem closedBoth_least_om {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    (p : closedBoth.{u, v}.Pat) (c : Fin (closedBoth.size p) → closedBoth.Pt ⟨θ, r, h, ω, le_rfl⟩)
    (hc : closedBoth.LeastCopy p ⟨θ, r, h, ω, le_rfl⟩ c) :
    ∀ a : Fin (closedBoth.size p),
      c a = pt r h ((nms (liftV p.1.1.1 p.1.2.1))[a.cast (nms_length_eq p.2.2.1).symm].map
        (ren fun i : Fin p.1.1.1 => (⟨(i.1 : Ordinal.{v}), natCast_lt_omega0 i.1⟩ : Iio (ω : Ordinal.{v})))) := by
  obtain ⟨b, hb⟩ := closedBoth_least_copy p ⟨θ, r, h, ω, le_rfl⟩ ⟨c, hc.1⟩
  have heq := Level.least_unique hc hb
  intro a
  rw [heq]
  change pt r h ((nms (liftV p.1.1.1 p.1.2.1))[a.cast (nms_length_eq p.2.2.1).symm].map
    (ren fun i : Fin p.1.1.1 => (⟨pl.{v} (gapsOf p.1.1) i, b i⟩ : Iio (ω : Ordinal.{v})))) = _
  obtain ⟨ρ, hρ, E, -⟩ := (closedBoth_copy_iff p ⟨θ, r, h, ω, le_rfl⟩ c).mp hc.1
  congr 1
  exact ren_congr fun t _ i _ => Subtype.ext (place_om (gapsOf_spec p.2.1) hρ E i.1 i.2)

/-- **Positive transfinite witness (above `ω`)**: along `ω + 1`, `towD` with sum term `s_0 + s_2` occurs and its least copy puts seeds at `0, 1, ω`. -/
theorem closedBoth_towD_example {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) :
    let w : BothWorld.{u, v} := ⟨θ, r, h, ω + 1, le_self_add⟩
    let p : closedBoth.{u, v}.Pat :=
      ⟨(towD, [[(some 0, []), (some 2, [])]], 1),
        Gaps.closed towD_least.1,
        fun L hL t ht i hi => by
          rw [List.mem_singleton.mp hL] at ht
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl <;> (simp only [Option.some.injEq] at hi; subst hi; decide),
        fun L hL t ht k hk => by
          simp only [List.mem_append, List.mem_singleton, sdsN, towD, List.mem_map, List.mem_range] at hL
          rcases hL with rfl | ⟨i, -, rfl⟩
          · simp [nrm, nf, MainMeasCalc.norm, put, nlt] at ht
            subst ht
            exact absurd hk List.not_mem_nil
          · simp [nrm, nf, MainMeasCalc.norm, put] at ht
            subst ht
            exact absurd hk List.not_mem_nil⟩
    closedBoth.Occurs p w ∧
      ∀ c, closedBoth.LeastCopy p w c →
        (pl.{v} [0, 1] 0 = 0 ∧ pl.{v} [0, 1] 1 = 1 ∧ pl.{v} [0, 1] 2 = ω) ∧
        c ⟨0, by change 0 < (clo ([[(some 0, []), (some 2, [])]] ++ sdsN 3)).length; decide⟩ =
          pt r h [(some (⟨0, lt_of_lt_of_le omega0_pos (le_self_add : (ω : Ordinal.{v}) ≤ ω + 1)⟩ : Iio (ω + 1)), []),
            (some (⟨ω, Order.lt_succ ω⟩ : Iio (ω + 1)), [])] := by
  intro w p
  haveI : Nonempty (Iio w.α) := w.nonempty_Iio
  have h1lt : (1 : Ordinal.{v}) < ω := by simp
  have hb0 : pl.{v} [0, 1] 0 < ω + 1 := by rw [towD_least.2.1]; exact lt_of_lt_of_le omega0_pos le_self_add
  have hb1 : pl.{v} [0, 1] 1 < ω + 1 := by rw [towD_least.2.2.1]; exact h1lt.trans_le le_self_add
  have hb2 : pl.{v} [0, 1] 2 < ω + 1 := by rw [towD_least.2.2.2]; exact Order.lt_succ ω
  have bfun : ∀ i : Fin 3, pl.{v} [0, 1] i < ω + 1 := fun i => by
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2
  have hE : Along.{v} (ω + 1) (rel towD) := by
    let ρ : Fin 3 → Iio (ω + 1) := fun i => ⟨pl.{v} [0, 1] i, bfun i⟩
    have hρ : StrictMono ρ := Fin.strictMono_iff_lt_succ.mpr fun i => by
      fin_cases i
      · change pl.{v} [0, 1] 0 < pl.{v} [0, 1] 1
        rw [towD_least.2.1, towD_least.2.2.1]; exact zero_lt_one
      · change pl.{v} [0, 1] 1 < pl.{v} [0, 1] 2
        rw [towD_least.2.2.1, towD_least.2.2.2]; exact h1lt
    refine ⟨ρ, hρ, (MainMeasMov.ext_iff hρ).mpr ?_⟩
    rintro ⟨l, hl⟩ i j hij
    obtain rfl := List.mem_singleton.mp hl
    change (i.1, j.1) ∈ [(0, 1), (2, 2)] at hij
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hij
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : i = 0 := Fin.ext h1; have hj : j = 1 := Fin.ext h2
      subst hi; subst hj
      refine ⟨by decide,
        by change pl.{v} [0, 1] 1 + ((ω + 1) - pl.{v} [0, 1] 0) ≤ ω + 1
           rw [towD_least.2.1, towD_least.2.2.1, Ordinal.sub_zero]
           have : (1 : Ordinal.{v}) + (ω + 1) = ω + 1 := by rw [← add_assoc, one_add_omega0]
           exact this.le,
        fun i' j' h' => ?_⟩
      change (i'.1, j'.1) ∈ [(0, 1), (2, 2)] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h'
      rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have : i' = 0 := Fin.ext h1'; have : j' = 1 := Fin.ext h2'
        subst_vars; simp [ρ, towD_least.2.1, towD_least.2.2.1]
      · have : i' = 2 := Fin.ext h1'; have : j' = 2 := Fin.ext h2'
        subst_vars; intro _
        change pl.{v} [0, 1] 1 + (pl.{v} [0, 1] 2 - pl.{v} [0, 1] 0) ≤ pl.{v} [0, 1] 2
        rw [towD_least.2.1, towD_least.2.2.1, towD_least.2.2.2, Ordinal.sub_zero, one_add_omega0]
    · have hi : i = 2 := Fin.ext h1; have hj : j = 2 := Fin.ext h2
      subst hi; subst hj
      refine ⟨le_rfl,
        by change pl.{v} [0, 1] 2 + ((ω + 1) - pl.{v} [0, 1] 2) ≤ ω + 1
           rw [Ordinal.add_sub_cancel_of_le (le_of_lt hb2)],
        fun i' j' h' => ?_⟩
      change (i'.1, j'.1) ∈ [(0, 1), (2, 2)] at h'
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h'
      rcases h' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · have : i' = 0 := Fin.ext h1'; subst_vars
        intro hle
        exact absurd hle (by decide)
      · have : i' = 2 := Fin.ext h1'; have : j' = 2 := Fin.ext h2'
        subst_vars; intro _
        simp [ρ]
  have hOcc : closedBoth.Occurs p w := (closedBoth_occurs_iff p w).mpr hE
  refine ⟨hOcc, fun c hc => ?_⟩
  have hPw := (pw_lift_iff p.2.2.1).mpr p.2.2.2
  obtain ⟨b, hbc, hmin⟩ := gen_least r h towD_least.{v}.1 (liftV towD.1 [[(some 0, []), (some 2, [])]]) hPw hc.1
  have hlc : closedBoth.LeastCopy p w
      (ptr r h (liftV towD.1 [[(some 0, []), (some 2, [])]]) (fun i : Fin towD.1 => (⟨pl.{v} [0, 1] i, b i⟩ : Iio (ω + 1))) ∘
        Fin.cast (nms_length_eq p.2.2.1).symm) := by
    refine ⟨?_, fun z hz a => ?_⟩
    · change JCop r h (gen r h towD (liftV towD.1 [[(some 0, []), (some 2, [])]]) 1)
        ((ptr r h (liftV towD.1 [[(some 0, []), (some 2, [])]]) (fun i : Fin towD.1 => (⟨pl.{v} [0, 1] i, b i⟩ : Iio (ω + 1))) ∘
          Fin.cast (nms_length_eq p.2.2.1).symm) ∘ Fin.cast (nms_length_eq p.2.2.1))
      have hcomp : ((ptr r h (liftV towD.1 [[(some 0, []), (some 2, [])]]) (fun i : Fin towD.1 => (⟨pl.{v} [0, 1] i, b i⟩ : Iio (ω + 1))) ∘
          Fin.cast (nms_length_eq p.2.2.1).symm) ∘ Fin.cast (nms_length_eq p.2.2.1)) =
          ptr r h (liftV towD.1 [[(some 0, []), (some 2, [])]]) (fun i : Fin towD.1 => (⟨pl.{v} [0, 1] i, b i⟩ : Iio (ω + 1))) := by
        funext x; dsimp only [Function.comp_apply]; congr 1
      rw [hcomp]
      exact hbc
    · have hle := hmin (z ∘ Fin.cast (nms_length_eq p.2.2.1)) hz (a.cast (nms_length_eq p.2.2.1).symm)
      dsimp only [Function.comp_apply] at hle
      have hcast : Fin.cast (nms_length_eq p.2.2.1) (a.cast (nms_length_eq p.2.2.1).symm) = a := by
        ext; rfl
      exact hcast ▸ hle
  have heq := Level.least_unique hc hlc
  refine ⟨towD_least.2, ?_⟩
  rw [heq]
  have h0 : (nms (liftV towD.1 [[(some 0, []), (some 2, [])]]))[Fin.cast (nms_length_eq p.2.2.1).symm ⟨0, by decide⟩] =
      [(some ⟨0, by decide⟩, []), (some ⟨2, by decide⟩, [])] := rfl
  change pt r h ((nms (liftV towD.1 [[(some 0, []), (some 2, [])]]))[Fin.cast (nms_length_eq p.2.2.1).symm ⟨0, by decide⟩].map
    (ren fun i : Fin towD.1 => (⟨pl.{v} [0, 1] i, b i⟩ : Iio (ω + 1)))) = _
  rw [h0]
  simp only [List.map_cons, List.map_nil, ren, Option.map_some]
  have e0 : (⟨pl.{v} [0, 1] (⟨0, by decide⟩ : Fin towD.1), b ⟨0, by decide⟩⟩ : Iio (ω + 1)) =
      ⟨0, lt_of_lt_of_le omega0_pos (le_self_add : (ω : Ordinal.{v}) ≤ ω + 1)⟩ :=
    Subtype.ext towD_least.2.1
  have e2 : (⟨pl.{v} [0, 1] (⟨2, by decide⟩ : Fin towD.1), b ⟨2, by decide⟩⟩ : Iio (ω + 1)) = ⟨ω, Order.lt_succ ω⟩ :=
    Subtype.ext towD_least.2.2.2
  rw [e0, e2]

#print axioms closedBoth_occ
#print axioms closedBoth_uniform
#print axioms closedBoth_recover
#print axioms closedBoth_passes
#print axioms closedBoth_front
#print axioms closedBoth_common
#print axioms bothEmb_iff
#print axioms closedBoth_covers_jpat
#print axioms embedMovers_occurs
#print axioms closedBoth_not_few
#print axioms closedBoth_not_types
#print axioms closedBoth_not_omit
#print axioms closedBoth_occurs_om
#print axioms closedBoth_least_om
#print axioms closedBoth_towD_example

end LogicUnity.CrossRepo.GeminiMeasBothBench
