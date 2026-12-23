import LogicUnity.CrossRepo.RoadCrossRootMainMeasLabWorld
import LogicUnity.CrossRepo.RoadCrossRootMainBenchFinConst
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef

/-!
# The finite language with all patterns

The level `lab`. Points, worlds, relations and embeddings are those of `fin`: the iterates of (order, addition) on a regular uncountable θ along all
well-orders, with x < y, x + y = z, "closed", x = 1, "indecomposable", x·m = y for a mark m, "m is a mark", "consecutive marks". The patterns are **all
finite sets of signed facts**, not only the decomposed ones.

* `lab_types`, `lab_few`: **it meets B and F** (`Level.Types`, `Level.Few`), for all its worlds. `lab_lang`: it is a level of a finite language.
* `lab_recover`, `lab_common`: recovery, and two worlds embed in one.
* `lab_front`: **the second score holds in every world**: a program lists the minimal copies of every pattern. `lab_occ`: which patterns occur is decidable.
* `Level.AgreeMin`: the minimal copies in two worlds correspond to each other, with the same comparison of all their points. It replaces `Agree` for levels without least
  copies: `AgreeMin.agree`: with least copies it gives `Agree`. `lab_agree`: **it holds for any two worlds with infinite index orders**, also for different θ, and
  for isomorphic index orders.
* `lab_not_least`: `Least` fails in every world, also for a pattern that decides all facts about its three points (`typ_no_least`). So `lab` does not pass
  the test, only the second score.
* `lab_const`: every point without a seed is a constant of the level.
* `lab_all`: these statements together.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab

set_option autoImplicit false

universe a b u v

/-! ### Agreement without least copies -/

/-- **Two worlds have the same minimal copies**: they correspond to each other, for all patterns at once, so that all points compare alike. -/
def Level.AgreeMin (L : Level.{a, b}) (w w' : L.World) : Prop :=
  ∃ β : ∀ p, {c // Minimal (L.Copy p w) c} ≃ {c // Minimal (L.Copy p w') c}, ∀ p q c d i j, c.1 i ≤ d.1 j ↔ (β p c).1 i ≤ (β q d).1 j

theorem Level.LeastCopy.minimal {L : Level.{a, b}} {p : L.Pat} {w : L.World} {c} (H : L.LeastCopy p w c) : Minimal (L.Copy p w) c := ⟨H.1, fun d hd _ => H.2 d hd⟩

/-- **With least copies it is agreement.** -/
theorem Level.AgreeMin.agree {L : Level.{a, b}} {w w' : L.World} (H : L.AgreeMin w w') (l : L.Least w) (l' : L.Least w') : L.Agree w w' := by
  obtain ⟨β, hβ⟩ := H
  intro p q hp hp' hq hq'
  have go {p} (hp : L.Occurs p w) (hp' : L.Occurs p w') : ∃ c : {c // Minimal (L.Copy p w) c}, L.LeastCopy p w c.1 ∧ L.LeastCopy p w' (β p c).1 := by
    obtain ⟨c, hc⟩ := l p hp
    obtain ⟨d, hd⟩ := l' p hp'
    refine ⟨⟨c, hc.minimal⟩, hc, ?_⟩
    have M := (β p ⟨c, hc.minimal⟩).2
    have := M.eq_of_le hd.1 (hd.2 _ M.prop)
    rw [← this]; exact hd
  obtain ⟨c, h1, h2⟩ := go hp hp'
  obtain ⟨d, h3, h4⟩ := go hq hq'
  exact ⟨_, _, _, _, h1, h3, h2, h4, fun i j => hβ p q c d i j⟩

/-! ### The level -/

set_option linter.checkUnivs false in
/-- **All patterns with order, sums and products by marks.** -/
noncomputable def lab : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := Dat
  size D := D.1
  size_comp := Computable.fst
  World := Iterate.{u, v}
  Pt w := (plus w.reg w.unc).Iter w.I
  Copy D w x := CopY w.reg w.unc D x
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ L, g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ))

/-! ### Conditions B and F -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The place of a relation: all codes from 7 on are the same one. -/
def low7 (c : Cd) : Cd := (min c.1 7, c.2)

theorem yh_low7 (x : Fin n → (plus r h).Iter I) (c : Cd) (hc : In n c) : yh r h x (low7 c) hc ↔ yh r h x c hc := by
  obtain ⟨k, a, b, d⟩ := c
  rcases Nat.lt_or_ge k 7 with l | l
  · have : min k 7 = k := min_eq_left l.le
    simp only [low7, this]
  · have : min k 7 = 7 := min_eq_right l
    unfold yh low7
    simp only [this]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- A fact after a choice of places. -/
theorem yh_comp {m : ℕ} (x : Fin n → (plus r h).Iter I) (s : Fin m → Fin n) (c : Cd) (hc : In m c) :
    yh r h (x ∘ s) c hc ↔ yh r h x (c.1, (s ⟨_, hc.1⟩).1, (s ⟨_, hc.2.1⟩).1, (s ⟨_, hc.2.2⟩).1) ⟨(s _).2, (s _).2, (s _).2⟩ := by
  by_cases l : c.1 < 5
  · refine (yh_low r h _ hc l).trans (Iff.trans ?_ (yh_low r h x (c := (c.1, (s ⟨_, hc.1⟩).1, (s ⟨_, hc.2.1⟩).1, (s ⟨_, hc.2.2⟩).1)) ⟨(s _).2, (s _).2, (s _).2⟩ l).symm)
    rw [← fholds_map]
    refine iff_of_eq (congrArg _ ?_)
    simp only [factx, fact]
    split_ifs <;> rfl
  · unfold yh
    rw [if_neg l, if_neg (show ¬ (c.1, (s ⟨_, hc.1⟩).1, (s ⟨_, hc.2.1⟩).1, (s ⟨_, hc.2.2⟩).1).1 < 5 from l)]
    rfl

open Classical in
/-- All facts about a tuple. -/
noncomputable def typ (x : Fin n → (plus r h).Iter I) : Dat := (n, (codes 3 n).map fun c => (c, decide (∃ hc : In n c, yh r h x c hc)))

theorem typ_copy (x : Fin n → (plus r h).Iter I) : CopY r h (typ r h x) x := by
  classical
  intro f hf hc
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hf
  exact ⟨fun t => decide_eq_true ⟨hc, t⟩, fun t => (of_decide_eq_true t).2⟩

theorem typ_same {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type v} [LinearOrder J] (x : Fin n → (plus r h).Iter I)
    (y : Fin n → (plus r' h').Iter J) (H : CopY r' h' (typ r h x) y) (c : Cd) (hc : In n c) : yh r h x c hc ↔ yh r' h' y c hc := by
  classical
  rw [← yh_low7 r h x, ← yh_low7 r' h' y]
  have m : (low7 c, decide (∃ hc : In n (low7 c), yh r h x (low7 c) hc)) ∈ (typ r h x).2 := List.mem_map.mpr ⟨low7 c, mem_codes.mpr ⟨by
    change min c.1 7 < 5 + 3; omega, hc⟩, rfl⟩
  exact ⟨fun t => (H _ m hc).mpr (decide_eq_true ⟨hc, t⟩), fun t => (of_decide_eq_true ((H _ m hc).mp t)).2⟩

end

/-- **Condition B, for all worlds**: the pattern of all facts about a tuple determines what its copies look like. -/
theorem lab_types : (lab.{u, v}).Types := by
  intro w n x _ _
  refine ⟨typ w.reg w.unc x, rfl, typ_copy w.reg w.unc x, fun w' y hy q s => ?_⟩
  refine forall_congr' fun f => forall_congr' fun _ => forall_congr' fun hc => iff_congr ?_ Iff.rfl
  refine (yh_comp w.reg w.unc x s f.1 hc).trans (Iff.trans ?_ (yh_comp w'.reg w'.unc y s f.1 hc).symm)
  exact typ_same w.reg w.unc w'.reg w'.unc x y hy _ _

/-- **It is a level of a finite language.** -/
theorem lab_lang : (lab.{u, v}).OfLang finLang := by
  let cc {A : Type} (f : A → ℕ) (s : Fin 8) (x : Fin 3 → A) : Cd := (s.val, f (x 0), f (x 1), f (x 2))
  have hi {n : ℕ} (s : Fin 8) (x : Fin 3 → Fin n) : In n (cc Fin.val s x) := ⟨(x 0).2, (x 1).2, (x 2).2⟩
  let Q (D : Dat) (b : Bool) (s : Fin 8) (x : Fin 3 → Fin D.1) : Prop := ∃ c, (c, b) ∈ D.2 ∧ low7 c = cc Fin.val s x
  refine ⟨fun (w : Iterate.{u, v}) s (y : Fin 3 → (plus w.reg w.unc).Iter w.I) => yh w.reg w.unc y (cc Fin.val s id) (hi s id),
    fun _ => True, fun (D : Dat) => Q D true, fun (D : Dat) => Q D false,
    fun (D : Dat) (w : Iterate.{u, v}) (x : Fin D.1 → (plus w.reg w.unc).Iter w.I) => ?_⟩
  have key (s : Fin 8) (e : Fin 3 → Fin D.1) (c : Cd) (hc : In D.1 c) (l : low7 c = cc Fin.val s e) :
      yh w.reg w.unc (x ∘ e) (cc Fin.val s id) (hi s id) ↔ yh w.reg w.unc x c hc := by
    rw [yh_comp, ← yh_low7 w.reg w.unc x c hc]
    exact iff_of_eq (by congr 1; exact l.symm)
  have inn {s : Fin 8} {e : Fin 3 → Fin D.1} {c : Cd} (l : low7 c = cc Fin.val s e) : In D.1 c := by
    have : In D.1 (low7 c) := l ▸ hi s e
    exact this
  constructor
  · intro H
    exact ⟨trivial, fun s e => ⟨fun ⟨c, m, l⟩ => (key s e c (inn l) l).mpr ((H _ m (inn l)).mpr rfl),
      fun ⟨c, m, l⟩ k => Bool.false_ne_true ((H _ m (inn l)).mp ((key s e c (inn l) l).mp k))⟩⟩
  · rintro ⟨-, H⟩ ⟨c, b⟩ hf hc
    have l : low7 c = cc Fin.val ⟨min c.1 7, by omega⟩ ![⟨_, hc.1⟩, ⟨_, hc.2.1⟩, ⟨_, hc.2.2⟩] := rfl
    have := H ⟨min c.1 7, by omega⟩ ![⟨_, hc.1⟩, ⟨_, hc.2.1⟩, ⟨_, hc.2.2⟩]
    cases b
    · exact iff_of_false (fun t => this.2 ⟨c, hf, l⟩ ((key _ _ c hc l).mpr t)) Bool.false_ne_true
    · exact iff_of_true ((key _ _ c hc l).mp (this.1 ⟨c, hf, l⟩)) rfl

/-- **Condition F.** -/
theorem lab_few : (lab.{u, v}).Few := lab_lang.few

/-! ### Recovery -/

/-- **Recovery**: the maps that carry copies to copies are the shifts. -/
theorem lab_recover (w w' : Iterate.{u, v}) : lab.Recover w w' := by
  intro g
  refine ⟨fun H => (fin_recover w w' g).mp fun D x hx => H D.1 x hx, ?_⟩
  rintro ⟨σ, hσ, e⟩ D x hx
  have : g ∘ x = shf w.reg w.unc w'.reg w'.unc σ ∘ x := funext fun a => by
    obtain ⟨L, hL⟩ := all_named w.reg w.unc (x a)
    change g (x a) = shf _ _ _ _ σ (x a)
    rw [← hL, e, shf_pt _ _ _ _ hσ]
  exact (iff_of_eq (congrArg (fun y => CopY w'.reg w'.unc D y) this)).mpr ((shf_copy w.reg w.unc w'.reg w'.unc hσ D x).mpr hx)

theorem lab_common : (lab.{u, v}).Common := decomp_common

/-! ### The second score -/

/-- The points of a list of names. -/
theorem names_of {L : Level.{a, b}} {w : L.World} {ν : Tm ℕ → Option (L.Pt w)} {n : ℕ} {v : List (Tm ℕ)} (len : v.length = n) {c : Fin n → L.Pt w}
    (H : ∀ a : Fin n, ν (nmA v a) = some (c a)) : Level.Names ν v c := by
  subst len
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have h1 : i < v.length := by simpa using h1
  have := H ⟨i, h1⟩
  simp only [nmA, List.getD_eq_getElem _ _ h1] at this
  simp [this]

/-- All points of the names lie before seed k. -/
theorem before_primrec (k : ℕ) : PrimrecRel fun (v : List (Tm ℕ)) (D : Dat) => Before D.1 k v :=
  MainMeasMov.pr_all_lt (P := fun (x : List (Tm ℕ) × Dat) a => cmp (nmA x.1 a) [(some k, [])] = true) (Primrec.fst.comp Primrec.snd)
    (Primrec.eq.comp (cmp_pr.comp (nmA_primrec (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const _)) (Primrec.const true))

/-- **The second score holds in every world.** -/
theorem lab_front (w : Iterate.{u, v}) : lab.Front w := by
  classical
  obtain ⟨θ, r, h, I⟩ := w
  have le_comp : Computable fun p : Tm ℕ × Tm ℕ => !cmp p.2 p.1 := Primrec.not.to_comp.comp (cmp_pr.comp Primrec.snd Primrec.fst).to_comp
  have le_ok (a b : Tm ℕ) : (!cmp b a) = true ↔ pt r h a ≤ pt r h b := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, cmp_iff r h]; exact not_lt
  have len {D : Dat} {v} (hv : v ∈ minY D) : v.length = D.1 := len_cndY (List.mem_filter.mp hv).1
  rcases finite_or_infinite I with fi | inf
  · obtain ⟨k, σ, hσ, hk⟩ := exists_begin I
    -- a name of a point below seed k names its preimage
    let ν (L : Tm ℕ) : Option ((plus r h).Iter I) := if H : ∃ q, shf r h r h σ q = pt r h L then some H.choose else none
    have hν {L q} : ν L = some q ↔ shf r h r h σ q = pt r h L := by
      by_cases H : ∃ q, shf r h r h σ q = pt r h L
      · simp only [ν, dif_pos H, Option.some.injEq]
        exact ⟨fun e => e ▸ H.choose_spec, fun e => (shf_strict r h r h hσ).injective (H.choose_spec.trans e.symm)⟩
      · simp only [ν, dif_neg H]
        exact iff_of_false (by simp) fun e => H ⟨q, e⟩
    let F (D : Dat) : List (List (Tm ℕ)) := (minY D).filter fun v => decide (Before D.1 k v)
    have hF : Computable F := ((before_primrec k).listFilter.comp minY_primrec Primrec.id).to_comp
    have bf (D : Dat) (v) : Before D.1 k v ↔ ∃ y, shf r h r h σ ∘ y = pts r h D.1 v :=
      (show Before D.1 k v ↔ ∀ a, pts r h D.1 v a < pt r h [(some k, [])] from
        ⟨fun H a => (cmp_iff r h _ _).mp (H a a.2), fun H a ha => (cmp_iff r h _ _).mpr (H ⟨a, ha⟩)⟩).trans (shf_ranges r h r h hσ hk (pts r h D.1 v))
    refine ⟨Tm ℕ, inferInstance, ν, fun p => !cmp p.2 p.1, F, le_comp, hF, fun a b x y ha hb => ?_, fun D => ⟨fun v hv => ?_, fun d hd => ?_⟩⟩
    · refine (le_ok a b).trans ?_
      rw [← hν.mp ha, ← hν.mp hb]; exact (shf_strict r h r h hσ).le_iff_le
    · obtain ⟨hv, b⟩ := List.mem_filter.mp hv
      obtain ⟨y, e⟩ := (bf D v).mp (of_decide_eq_true b)
      exact ⟨y, (min_fin r h r h hσ hk D y).mpr (e ▸ (minY_iff r h D _).mpr ⟨v, hv, rfl⟩), names_of (len hv) fun a => hν.mpr (congrFun e a)⟩
    · obtain ⟨c, l, M⟩ := below_min r h D hd
      obtain ⟨v, hv, e⟩ := (minY_iff r h D _).mp ((min_fin r h r h hσ hk D c).mp M)
      exact ⟨c, l, M, v, List.mem_filter.mpr ⟨hv, decide_eq_true ((bf D v).mpr ⟨c, e⟩)⟩, names_of (len hv) fun a => hν.mpr (congrFun e a)⟩
  · obtain ⟨en, hen⟩ := exists_first (J := I)
    have es := First.strict hen
    refine ⟨Tm ℕ, inferInstance, fun L => some (pt r h (L.map (ren en))), fun p => !cmp p.2 p.1, minY, le_comp, minY_primrec.to_comp, ?_,
      fun D => ⟨fun v hv => ?_, fun d hd => ?_⟩⟩
    · rintro a b x y ha hb
      obtain rfl := Option.some.inj ha
      obtain rfl := Option.some.inj hb
      have k : pt r h a ≤ pt r h b ↔ pt r h (a.map (ren en)) ≤ pt r h (b.map (ren en)) := by rw [← not_lt, ← not_lt, lt_ren r h r h es]
      exact (le_ok a b).trans k
    · exact ⟨_, (min_names r h hen D _).mpr ⟨v, hv, rfl⟩, names_of (len hv) fun a => rfl⟩
    · obtain ⟨c, l, M⟩ := below_min r h D hd
      obtain ⟨v, hv, rfl⟩ := (min_names r h hen D c).mp M
      exact ⟨_, l, M, v, hv, names_of (len hv) fun a => rfl⟩

/-- **Which patterns occur is decidable**, in every world. -/
theorem lab_occ (w : Iterate.{u, v}) : lab.Occ w := (lab_front w).occ

/-! ### The same minimal copies -/

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I J : Type*} [LinearOrder I] [LinearOrder J]

/-- A shift that gives exactly the minimal copies gives a correspondence. -/
noncomputable def minEq {σ : I → J} (hσ : StrictMono σ) (D : Dat)
    (H : ∀ y : Fin D.1 → (plus r' h').Iter J, Minimal (CopY r' h' D) y ↔
      ∃ x : Fin D.1 → (plus r h).Iter I, Minimal (CopY r h D) x ∧ y = shf r h r' h' σ ∘ x) :
    {c : Fin D.1 → (plus r h).Iter I // Minimal (CopY r h D) c} ≃ {c : Fin D.1 → (plus r' h').Iter J // Minimal (CopY r' h' D) c} :=
  Equiv.ofBijective (fun c => ⟨shf r h r' h' σ ∘ c.1, (H _).mpr ⟨c.1, c.2, rfl⟩⟩)
    ⟨fun _ _ e => Subtype.ext (shf_inj r h r' h' hσ (congrArg Subtype.val e)), fun ⟨y, hy⟩ => by
      obtain ⟨x, hx, rfl⟩ := (H y).mp hy; exact ⟨⟨x, hx⟩, rfl⟩⟩

end

/-- **Any two worlds with infinite index orders have the same minimal copies**, also for different θ. -/
theorem lab_agree (w w' : Iterate.{u, v}) [Infinite w.I] [Infinite w'.I] : lab.AgreeMin w w' := by
  obtain ⟨en, hen⟩ := exists_first (J := w.I)
  obtain ⟨en', hen'⟩ := exists_first (J := w'.I)
  have es := First.strict hen
  have es' := First.strict hen'
  let β (D : Dat) := minEq w.reg w.unc w.reg w.unc es D (min_inf w.reg w.unc w.reg w.unc hen D)
  let β' (D : Dat) := minEq w.reg w.unc w'.reg w'.unc es' D (min_inf w.reg w.unc w'.reg w'.unc hen' D)
  refine ⟨fun D => (β D).symm.trans (β' D), fun p q c d i j => ?_⟩
  obtain ⟨c, rfl⟩ := (β p).surjective c
  obtain ⟨d, rfl⟩ := (β q).surjective d
  have e1 (p : Dat) (c) : ((β p).symm.trans (β' p)) ((β p) c) = β' p c := congrArg (β' p) ((β p).symm_apply_apply c)
  have k : (β p c).1 i ≤ (β q d).1 j ↔ (β' p c).1 i ≤ (β' q d).1 j :=
    (shf_strict w.reg w.unc w.reg w.unc es).le_iff_le.trans (shf_strict w.reg w.unc w'.reg w'.unc es').le_iff_le.symm
  rw [← e1 p c, ← e1 q d] at k
  exact k

/-- **So have two worlds with isomorphic index orders**, also for different θ. -/
theorem lab_agree_iso (w w' : Iterate.{u, v}) (e : w.I ≃o w'.I) : lab.AgreeMin w w' := by
  have es := e.strictMono
  have onto (n : ℕ) (y : Fin n → (plus w'.reg w'.unc).Iter w'.I) : ∃ x, shf w.reg w.unc w'.reg w'.unc e ∘ x = y := by
    choose L hL using fun a => all_named w'.reg w'.unc (y a)
    choose L' hL' using fun a => pull_ren (σ := e) (L a) fun _ _ j _ => ⟨e.symm j, by simp⟩
    exact ⟨fun a => pt w.reg w.unc (L' a), funext fun a => by rw [Function.comp, shf_pt _ _ _ _ es, hL', hL]⟩
  have H (D : Dat) (y) : Minimal (CopY w'.reg w'.unc D) y ↔ ∃ x, Minimal (CopY w.reg w.unc D) x ∧ y = shf w.reg w.unc w'.reg w'.unc e ∘ x := by
    have cp := shf_copy w.reg w.unc w'.reg w'.unc es D
    have le {x y : Fin D.1 → _} := shf_le w.reg w.unc w'.reg w'.unc es (x := x) (y := y)
    constructor
    · intro M
      obtain ⟨x, rfl⟩ := onto _ y
      exact ⟨x, ⟨(cp x).mp M.prop, fun z hz l => le.mp (M.le_of_le ((cp z).mpr hz) (le.mpr l))⟩, rfl⟩
    · rintro ⟨x, M, rfl⟩
      refine ⟨(cp x).mpr M.prop, fun z hz l => ?_⟩
      obtain ⟨z, rfl⟩ := onto _ z
      exact le.mpr (M.le_of_le ((cp z).mp hz) (le.mp l))
  refine ⟨fun D => minEq w.reg w.unc w'.reg w'.unc es D (H D), fun p q c d i j => ?_⟩
  exact (shf_strict w.reg w.unc w'.reg w'.unc es).le_iff_le.symm

/-! ### Least copies fail -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem nt_ind (k : ℕ) : Ind r h (nt r h k : (plus r h).Iter I) → k = 1 := by
  rintro ⟨pos, H⟩
  have h0 : 0 < k := (nt_lt r h (j := 0) (k := k)).mp pos
  by_contra ne
  have := H (nt r h (k-1)) ((nt_lt r h).mpr (by omega)) (nt r h 1) ((nt_lt r h).mpr (by omega))
  rw [nt_add, nt_lt] at this; omega

/-- All facts about a triple like (2,3,7): only the order is true. -/
theorem three_yh {x : Fin 3 → (plus r h).Iter I} (H : IsThree r h x) (ni : ∀ a, ¬ Ind r h (x a)) (c : Cd) (hc : In 3 c) :
    yh r h x c hc ↔ c.1 < 4 ∧ three (fact c hc) = true := by
  have nm (a) : ¬ Mark r h (x a) := fun ⟨j, e⟩ => ni a (by rw [e]; exact ind_pt r h _)
  rw [yh_split]
  split_ifs with c1 c2 c3
  · unfold factx
    split_ifs with d1 d2
    · exact (H (fact c hc)).trans (by simp [d1])
    · exact iff_of_false (ni _) fun t => d1 t.1
    · omega
  · exact iff_of_false (fun ⟨j, e, _⟩ => nm _ ⟨j, e⟩) fun t => by omega
  · exact iff_of_false (fun ⟨j, e⟩ => nm _ ⟨j, e⟩) fun t => by omega
  · exact iff_of_false (fun ⟨v, _, e⟩ => nm _ ⟨v, e⟩) fun t => by omega

theorem tri_ind {a b c : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) (i : Fin 3) : ¬ Ind r h ((tri r h a b c : Fin 3 → (plus r h).Iter I) i) := by
  fin_cases i
  exacts [fun t => ha (nt_ind r h a t), fun t => hb (nt_ind r h b t), fun t => hc (nt_ind r h c t)]

/-- **A pattern that decides all facts of the language about its points, and has copies, but no least one**: the pattern of (2,3,7), of which (3,4,5) is a
copy as well. -/
theorem typ_no_least : CopY r h (typ r h (tri r h 2 3 7 : Fin 3 → (plus r h).Iter I)) (tri r h 2 3 7 : Fin 3 → (plus r h).Iter I) ∧
    ¬ ∃ x : Fin 3 → (plus r h).Iter I, CopY r h (typ r h (tri r h 2 3 7 : Fin 3 → (plus r h).Iter I)) x ∧
      ∀ y : Fin 3 → (plus r h).Iter I, CopY r h (typ r h (tri r h 2 3 7 : Fin 3 → (plus r h).Iter I)) y → x ≤ y := by
  refine ⟨typ_copy r h _, ?_⟩
  rintro ⟨x, H, le⟩
  have Y := three_yh r h (three_237 r h (I := I)) (tri_ind r h (by omega) (by omega) (by omega))
  have Z := three_yh r h (three_345 r h (I := I)) (tri_ind r h (by omega) (by omega) (by omega))
  have cp : CopY r h (typ r h (tri r h 2 3 7 : Fin 3 → (plus r h).Iter I)) (tri r h 3 4 5 : Fin 3 → (plus r h).Iter I) := fun f hf hc =>
    ((Z f.1 hc).trans (Y f.1 hc).symm).trans (typ_copy r h _ f hf hc)
  have S := typ_same r h r h (tri r h 2 3 7 : Fin 3 → (plus r h).Iter I) x H
  have T : IsThree r h x := fun f => by
    refine Iff.trans ?_ (three_237 r h (I := I) f)
    rcases f with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a
    · exact (S (0, a, b, a) ⟨a.2, b.2, a.2⟩).symm
    · exact (S (1, a, b, c) ⟨a.2, b.2, c.2⟩).symm
    · exact (S (2, a, a, a) ⟨a.2, a.2, a.2⟩).symm
    · exact (S (3, a, a, a) ⟨a.2, a.2, a.2⟩).symm
  have a := le _ (typ_copy r h _)
  have b := le _ cp
  have a0 : x 0 ≤ nt r h 2 := a (0 : Fin 3)
  have a1 : x 1 ≤ nt r h 3 := a (1 : Fin 3)
  have b2 : x 2 ≤ nt r h 5 := b (2 : Fin 3)
  rcases three_low r h T with c | c | c
  · exact absurd ((c 2).trans b2) (by rw [show tri r h 2 3 7 2 = nt r h 7 from rfl, nt_le]; omega)
  · exact absurd ((c 1).trans a1) (by rw [show tri r h 2 5 6 1 = nt r h 5 from rfl, nt_le]; omega)
  · exact absurd ((c 0).trans a0) (by rw [show tri r h 3 4 5 0 = nt r h 3 from rfl, nt_le]; omega)

end

/-- **In no world does every pattern that occurs have a least copy.** -/
theorem lab_not_least (w : Iterate.{u, v}) : ¬ lab.Least w := fun H => by
  obtain ⟨c, n⟩ := typ_no_least w.reg w.unc (I := w.I)
  exact n (H (typ w.reg w.unc (tri w.reg w.unc 2 3 7 : Fin 3 → (plus w.reg w.unc).Iter w.I)) ⟨_, c⟩)

theorem lab_not_passes : ¬ (lab.{u, v}).Passes := fun H => by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  exact lab_not_least w (H.2.1 w)

/-! ### Constants -/

/-- **A pattern with the maps x ↦ x·ω^(ω^j) inside a pattern of the finite language**: all facts about its points together with 1 and enough marks. -/
theorem mul_pat {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] (D : Dat) (x : Fin D.1 → (plus r h).Iter I)
    (hx : Cop r h (patx D) x) : ∃ (P : Dat) (e : Fin D.1 → Fin P.1) (X : Fin P.1 → (plus r h).Iter I), CopY r h P X ∧ X ∘ e = x ∧
      ∀ {θ' : Cardinal.{u}} (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {J : Type v} [LinearOrder J] (Y : Fin P.1 → (plus r' h').Iter J),
        CopY r' h' P Y → Cop r' h' (patx D) (Y ∘ e) := by
  obtain ⟨N, hN⟩ := exists_bound (patx D)
  let X : Fin (N + 1 + D.1) → (plus r h).Iter I := Fin.append (fun k : Fin (N+1) => qp r h k) x
  let e : Fin D.1 → Fin (N + 1 + D.1) := Fin.natAdd (N+1)
  let m : Fin (N+1) → Fin (N + 1 + D.1) := Fin.castAdd D.1
  have Xm (k) : X (m k) = qp r h k := Fin.append_left _ _ k
  have Xe : X ∘ e = x := funext fun a => Fin.append_right _ _ a
  refine ⟨typ r h X, e, X, typ_copy r h X, Xe, fun {θ'} r' h' {J} _ (Y : Fin (N + 1 + D.1) → (plus r' h').Iter J) K => ?_⟩
  have same := typ_same r h r' h' X Y K
  have fix (k : ℕ) : ∀ hk : k < N + 1, Y (m ⟨k, hk⟩) = qp r' h' k := by
    induction k with
    | zero =>
      intro hk
      have hc : In (N + 1 + D.1) (3, (m ⟨0, hk⟩).1, (m ⟨0, hk⟩).1, (m ⟨0, hk⟩).1) := ⟨(m ⟨0, hk⟩).2, (m ⟨0, hk⟩).2, (m ⟨0, hk⟩).2⟩
      have := same _ hc
      rw [yh_low r h X hc (by norm_num), yh_low r' h' _ hc (by norm_num)] at this
      exact this.mp (Xm ⟨0, hk⟩)
    | succ k ih =>
      intro hk
      have hc : In (N + 1 + D.1) (7, (m ⟨k, by omega⟩).1, (m ⟨k+1, hk⟩).1, (m ⟨k+1, hk⟩).1) :=
        ⟨(m ⟨k, by omega⟩).2, (m ⟨k+1, hk⟩).2, (m ⟨k+1, hk⟩).2⟩
      have := same _ hc
      rw [yh_next r h X hc rfl, yh_next r' h' _ hc rfl] at this
      obtain ⟨i, e1, e2⟩ := this.mp ⟨k, Xm ⟨k, by omega⟩, Xm ⟨k+1, hk⟩⟩
      have e1 : Y (m ⟨k, by omega⟩) = qp r' h' i := e1
      have e2 : Y (m ⟨k+1, hk⟩) = qp r' h' (i+1) := e2
      rw [e2, ← (qp_strict r' h').injective ((ih (by omega)).symm.trans e1)]
  intro f hf
  rw [← hx f hf, ← Xe]
  have fN := hN f hf
  obtain ⟨f, s⟩ := f
  rcases f with f | a | ⟨j, a, b⟩
  · obtain ⟨hc, k⟩ := factx_codex (Fx.map e (.base f))
    have l : (codex (Fx.map e (.base f))).1 < 5 := by
      rcases f with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a
      · exact (by norm_num : 0 < 5)
      · exact (by norm_num : 1 < 5)
      · exact (by norm_num : 2 < 5)
      · exact (by norm_num : 3 < 5)
    have := same _ hc
    rw [yh_low r h X hc l, yh_low r' h' _ hc l, k, fholds_map, fholds_map] at this
    exact this.symm
  · have hc : In (N + 1 + D.1) (4, (e a).1, (e a).1, (e a).1) := ⟨(e a).2, (e a).2, (e a).2⟩
    have := same _ hc
    rw [yh_low r h X hc (by norm_num), yh_low r' h' _ hc (by norm_num)] at this
    exact this.symm
  · have hj : j + 1 < N + 1 := Nat.succ_lt_succ fN
    have hc : In (N + 1 + D.1) (5, (e a).1, (m ⟨j+1, hj⟩).1, (e b).1) := ⟨(e a).2, (m ⟨j+1, hj⟩).2, (e b).2⟩
    have := same _ hc
    rw [yh_tim r h X hc rfl, yh_tim r' h' _ hc rfl] at this
    have this : Tim r h (X (e a)) (X (m ⟨j+1, hj⟩)) (X (e b)) ↔ Tim r' h' (Y (e a)) (Y (m ⟨j+1, hj⟩)) (Y (e b)) := this
    rw [fix (j+1) hj, Xm ⟨j+1, hj⟩, show qp r h (j+1) = pow r h j from rfl, show qp r' h' (j+1) = pow r' h' j from rfl, tim_pow, tim_pow] at this
    exact this.symm

/-- **A pattern with a copy along ω, for some θ, occurs in all worlds with infinite index orders.** -/
theorem lab_occurs_inf {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {D : Dat} {x : Fin D.1 → (plus r h).Iter ℕ} (H : CopY r h D x)
    (w : Iterate.{u, v}) [Infinite w.I] : lab.Occurs D w := by
  obtain ⟨en, hen⟩ := exists_first (J := w.I)
  exact ⟨_, (shf_copy r h w.reg w.unc (First.strict hen) D x).mpr H⟩

/-- **The same patterns occur in all worlds with infinite index orders**, for all θ. -/
theorem lab_occurs_eq (w w' : Iterate.{u, v}) [Infinite w.I] [Infinite w'.I] (D : Dat) : lab.Occurs D w ↔ lab.Occurs D w' := by
  have go (w w' : Iterate.{u, v}) [Infinite w.I] [Infinite w'.I] : lab.Occurs D w → lab.Occurs D w' := by
    rintro ⟨y, hy⟩
    obtain ⟨en, hen⟩ := exists_first (J := w.I)
    obtain ⟨x, e, -⟩ := low_inf w.reg w.unc w.reg w.unc hen y
    exact lab_occurs_inf w.reg w.unc (x := x) (fun f hf hc => (e _ hc).trans (hy f hf hc)) w'
  exact ⟨go w w', go w' w⟩

/-- **Every point without a seed is a constant of the level**: some pattern occurs in all worlds with infinite index orders and has a place with this value in
every copy, in every world. -/
theorem lab_const (L : List (List ℕ)) : ∃ (D : Dat) (i : Fin D.1), (∀ w : Iterate.{u, v}, Infinite w.I → lab.Occurs D w) ∧
    ∀ (w : Iterate.{u, v}) (x : Fin D.1 → (plus w.reg w.unc).Iter w.I), lab.Copy D w x → x i = pt w.reg w.unc (con L w.I) := by
  obtain ⟨D, i, ⟨θ, r, h, x, hx⟩, H⟩ := decomp_const.{u, v} L
  -- the pattern is taken from a world of the same kind
  let w0 : Iterate.{u, v} := ⟨θ, r, h, ULift.{v} ℕ⟩
  have up : StrictMono (ULift.up.{v} : ℕ → ULift.{v} ℕ) := fun _ _ l => l
  choose K hK using fun a => all_named r h (x a)
  obtain rfl : (fun a => pt r h (K a)) = x := funext hK
  obtain ⟨P, e, X, hX, -, F⟩ := mul_pat r h D.1 _ ((cop_map r h r h up K _).mpr hx)
  have : Infinite w0.I := inferInstanceAs (Infinite (ULift ℕ))
  exact ⟨P, e i, fun w hw => (lab_occurs_eq w0 w P).mp ⟨X, hX⟩, fun w y hy => H w (y ∘ e) (F w.reg w.unc y hy)⟩

/-! ### Together -/

/-- **What holds for the finite language with all patterns.** B and F, the second score in every world (so occurrence), the same minimal copies in all worlds with
infinite index orders, recovery, common worlds. What fails: least copies, in every world. -/
theorem lab_all : (lab.{u, v}).Types ∧ (lab.{u, v}).Few ∧ (∀ w : Iterate.{u, v}, lab.Front w ∧ lab.Occ w) ∧
    (∀ w w' : Iterate.{u, v}, Infinite w.I → Infinite w'.I → lab.AgreeMin w w') ∧ (∀ w w' : Iterate.{u, v}, lab.Recover w w') ∧ (lab.{u, v}).Common ∧
    ∀ w : Iterate.{u, v}, ¬ lab.Least w :=
  ⟨lab_types, lab_few, fun w => ⟨lab_front w, lab_occ w⟩, fun w w' _ _ => lab_agree w w', lab_recover, lab_common, lab_not_least⟩

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.lab_front
#print axioms LogicUnity.CrossRepo.MainBench.lab_agree
#print axioms LogicUnity.CrossRepo.MainBench.lab_not_passes
#print axioms LogicUnity.CrossRepo.MainBench.lab_const
#print axioms LogicUnity.CrossRepo.MainBench.lab_all
