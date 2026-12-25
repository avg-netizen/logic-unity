import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpSub
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMfrProg

/-!
# A program for the minimal copies of a diagram of points and maps

A diagram: m points and finitely many partial maps, each of which has to belong to a mover into a longer order (`Data`, `rel`). By `min_parts` there is one finite set of patterns of the
calculus `mrp` with places whose least copies give exactly the minimal copies of the diagram, in all worlds.

* `ext_high`: along ω^ω movers into longer orders and movers into ω^ω itself give the same copies.
* `min_program`: **a program computes this finite set from the diagram.** It takes the list of minimal copies along ω^ω from `MainMfr.front` and searches for each of them a pattern around it.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (pl plc pl_dl leB leB_iff leB_primrec cast_strict)
open LogicUnity.CrossRepo.MainMfr (front front_sound front_primrec mem_front Cop vl)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u v w

/-! ### Search -/

/-- A search that always ends is a program. -/
theorem exists_search {A B : Type} [Primcodable A] [Primcodable B] {K : A → B → Prop} (hK : PrimrecRel K) (h : ∀ a, ∃ b, K a b) : ∃ F : A → B, Computable F ∧ ∀ a, K a (F a) := by
  classical
  let p (a : A) (n : ℕ) : Bool := Option.casesOn (Encodable.decode (α := B) n) false fun b => decide (K a b)
  have hp : Primrec₂ p := by
    refine Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false) ?_
    exact (PrimrecRel.comp hK (Primrec.fst.comp Primrec.fst) Primrec.snd).decide.to₂
  let g (a : A) : Part B := (Nat.rfind fun n => Part.some (p a n)).bind fun n => (Encodable.decode (α := B) n : Part B)
  have hg : Partrec g := by
    refine Partrec.bind (Partrec.rfind hp.to_comp.partrec₂) ?_
    exact (Computable.ofOption (Computable.decode.comp Computable.snd)).to₂
  have spec (a : A) : ∃ b, b ∈ g a ∧ K a b := by
    obtain ⟨b, hb⟩ := h a
    have ex : ∃ n, true ∈ (Part.some (p a n)) := ⟨Encodable.encode b, by simp [p, hb]⟩
    obtain ⟨n, hn⟩ := Part.dom_iff_mem.mp (Nat.rfind_dom.mpr ⟨ex.choose, ex.choose_spec, fun _ => trivial⟩ : (Nat.rfind fun n => Part.some (p a n)).Dom)
    have q := Part.mem_some_iff.mp (Nat.rfind_spec hn)
    cases hd : Encodable.decode (α := B) n with
    | none => simp [p, hd] at q
    | some b' =>
      refine ⟨b', Part.mem_bind hn (by rw [hd]; exact Part.mem_some _), ?_⟩
      simpa [p, hd] using q.symm
  choose F h1 h2 using spec
  exact ⟨F, hg.of_eq fun a => Part.eq_some_iff.mpr (h1 a), h2⟩

/-! ### Both kinds of movers along ω^ω -/

/-- No maps that must not belong to movers. -/
def noMaps (m : ℕ) : Empty → Fin m → Fin m → Prop := fun e => e.elim

theorem high_sub {x : Ordinal.{u}} (h : x < ω ^ (ω : Ordinal.{u})) : ω ^ (ω : Ordinal.{u}) - x = ω ^ (ω : Ordinal.{u}) := by
  have e := pw_absorb h (le_refl (ω ^ (ω : Ordinal.{u})))
  conv_lhs => rw [← e, Ordinal.add_sub_cancel]

/-- **Along ω^ω the maps into longer orders give the same copies as the maps into ω^ω.** -/
theorem ext_high {ι : Type v} {m : ℕ} (G : ι → Fin m → Fin m → Prop) (ρ : Fin m → Iio (ω ^ (ω : Ordinal.{u}))) :
    Obs G (noMaps m) ρ ↔ StrictMono ρ ∧ Ext G ρ := by
  constructor
  · rintro ⟨h, H, -⟩
    refine ⟨h, (ext_iff h).mpr fun a i j g => ?_⟩
    obtain ⟨k1, k2⟩ := (has_iff _ _).mp (H a) i j g
    refine ⟨h.le_iff_le.mp (Subtype.coe_le_coe.mp k1), ?_, fun i' j' g' l => k2 i' j' g' (Subtype.coe_le_coe.mpr (h.monotone l))⟩
    rw [high_sub (ρ i).2]
    exact (pw_absorb (ρ j).2 le_rfl).le
  · rintro ⟨h, E⟩
    refine ⟨h, fun a => (has_iff _ _).mpr fun i j g => ?_, fun b => b.elim⟩
    obtain ⟨k1, -, k3⟩ := (ext_iff h).mp E a i j g
    exact ⟨Subtype.coe_le_coe.mpr (h.monotone k1), fun i' j' g' l => k3 i' j' g' (h.le_iff_le.mp (Subtype.coe_le_coe.mp l))⟩

theorem cop_high (D : Data) (ρ : Fin D.1 → Iio (ω ^ (ω : Ordinal.{u}))) :
    Minimal (Obs (rel D) (noMaps D.1)) ρ ↔ Minimal (Cop (ω ^ (ω : Ordinal.{u})) (rel D)) fun i => (ρ i : Ordinal.{u}) := by
  have c (ρ : Fin D.1 → Iio (ω ^ (ω : Ordinal.{u}))) : Obs (rel D) (noMaps D.1) ρ ↔ Cop (ω ^ (ω : Ordinal.{u})) (rel D) fun i => (ρ i : Ordinal.{u}) := by
    rw [ext_high]
    exact ⟨fun ⟨h, E⟩ => ⟨fun _ _ l => h l, fun i => (ρ i).2, (ext_iff h).mp E⟩, fun ⟨h, _, E⟩ => ⟨fun _ _ l => h l, (ext_iff fun _ _ l => h l).mpr E⟩⟩
  constructor
  · intro m
    refine ⟨(c ρ).mp m.prop, fun τ hτ le i => ?_⟩
    exact m.le_of_le (y := fun i => ⟨τ i, hτ.2.1 i⟩) ((c _).mpr hτ) (fun i => le i) i
  · intro m
    refine ⟨(c ρ).mpr m.prop, fun τ hτ le i => ?_⟩
    exact m.le_of_le (y := fun i => (τ i : Ordinal.{u})) ((c _).mp hτ) (fun i => le i) i

/-! ### The minimal copies along ω^ω are enough -/

section
variable {ι : Type v} {ι' : Type w} {m : ℕ} (G : ι → Fin m → Fin m → Prop) (N : ι' → Fin m → Fin m → Prop)

/-- The part s of the least copy of D along ω^ω is the tuple μ, and the least copy does not go above μ. -/
def Around (q : Σ D : mrp.{u}.Pat, Fin m → Fin (mrp.size D)) (μ : Fin m → Iio (ω ^ (ω : Ordinal.{u}))) : Prop :=
  ∃ c : Fin (mrp.size q.1) → Iio (ω ^ (ω : Ordinal.{u})), mrp.LeastCopy q.1 (ω ^ (ω : Ordinal.{u})) c ∧ μ = c ∘ q.2 ∧ ∀ i, ∃ j, c i ≤ μ j

/-- Each minimal copy has a pattern around it. -/
theorem exists_around {μ : Fin m → Iio (ω ^ (ω : Ordinal.{u}))} (h : Minimal (Obs G N) μ) : ∃ q, Around q μ := by
  obtain ⟨D, c, s, h1, h2, h3, h4⟩ := part_below G N h.1
  exact ⟨⟨D, s⟩, c, h1, le_antisymm (h.2 h2 h3) h3, h4⟩

/-- **From ω^ω to all worlds.** If L consists of patterns around minimal copies along ω^ω, and has one for each minimal copy, then L does what `min_parts` says. -/
theorem parts_all (L : Set (Σ D : mrp.{u}.Pat, Fin m → Fin (mrp.size D))) (h1 : ∀ q ∈ L, ∃ μ, Minimal (Obs G N) μ ∧ Around q μ) (h2 : ∀ μ, Minimal (Obs G N) μ → ∃ q ∈ L, Around q μ) :
    (∀ q ∈ L, ∀ (α : Ordinal.{u}) (c : Fin (mrp.size q.1) → Iio α), mrp.Copy q.1 α c → Obs G N (c ∘ q.2)) ∧
    (∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Minimal (Obs G N) ρ ↔ ∃ q ∈ L, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
    ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Obs G N ρ → ∃ q ∈ L, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
  let W : Ordinal.{u} := ω ^ (ω : Ordinal.{u})
  have one : ∀ q ∈ L, ∀ (α : Ordinal.{u}) (c : Fin (mrp.size q.1) → Iio α), mrp.Copy q.1 α c → Obs G N (c ∘ q.2) := by
    intro q hq α c hc
    obtain ⟨μ, hμ, d, k1, k2, -⟩ := h1 q hq
    exact obs_copy G N k1.1 hc _ (k2 ▸ hμ.1)
  have three : ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Obs G N ρ → ∃ q ∈ L, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
    intro α ρ h
    obtain ⟨D, c, s, l1, l2, l3, -⟩ := part_below G N h
    let ν : Fin m → Iio W := fun i => ⟨c (s i), by rw [least_val l1]; exact pl_dl _ _⟩
    obtain ⟨μ, l, hμ⟩ := exists_minimal_le_of_wellFoundedLT (Obs G N) ν (obs_world G N (ρ := c ∘ s) (ρ' := ν) (fun _ => rfl) l2)
    obtain ⟨q, hq, d, k1, k2, k3⟩ := h2 μ hμ
    have o : mrp.Occurs q.1 α := by
      refine (occurs_iff q.1.2 (rankOf_spec q.1.2)).mpr fun i hi => ?_
      obtain ⟨j, lj⟩ := k3 ⟨i, hi⟩
      rw [← least_val k1 ⟨i, hi⟩]
      exact (Subtype.coe_le_coe.mpr (lj.trans (l j))).trans_lt (c (s j)).2
    obtain ⟨e, he, ve⟩ := mrp_least _ α o
    refine ⟨q, hq, e, he, fun i => le_trans (Subtype.coe_le_coe.mp ?_) (l3 i)⟩
    have a : (μ i : Ordinal.{u}) = d (q.2 i) := congrArg (fun x : Fin m → Iio W => (x i : Ordinal.{u})) k2
    rw [ve, ← least_val k1, ← a]
    exact Subtype.coe_le_coe.mpr (l i)
  refine ⟨one, fun α ρ => ⟨fun h => ?_, ?_⟩, three⟩
  · obtain ⟨q, hq, c, hc, l⟩ := three α ρ h.1
    exact ⟨q, hq, c, hc, le_antisymm (h.2 (one q hq α c hc.1) l) l⟩
  · rintro ⟨q, hq, c, hc, rfl⟩
    refine ⟨one q hq α c hc.1, fun ρ' h' l i => ?_⟩
    obtain ⟨μ, hμ, d, k1, k2, -⟩ := h1 q hq
    have a (i : Fin m) : (μ i : Ordinal.{u}) = c (q.2 i) := by
      rw [least_val hc, ← least_val k1]; exact congrArg (fun x : Fin m → Iio W => (x i : Ordinal.{u})) k2
    let ν : Fin m → Iio W := fun i => ⟨ρ' i, by have := (Subtype.coe_le_coe.mpr (l i)).trans_eq (a i).symm; exact this.trans_lt (μ i).2⟩
    have := hμ.2 (obs_world G N (ρ := ρ') (ρ' := ν) (fun _ => rfl) h') (fun i => Subtype.coe_le_coe.mp ((Subtype.coe_le_coe.mpr (l i)).trans_eq (a i).symm)) i
    exact Subtype.coe_le_coe.mp ((a i).symm.trans_le (Subtype.coe_le_coe.mpr this))

end

/-! ### The program -/

/-- The test for one minimal copy v, given by m words: the structure q.1 has the laws, and the places q.2 of its least copy are v. -/
def Hit (m : ℕ) (v : List (List ℕ)) (q : Dat × List ℕ) : Prop := Good q.1 ∧
  (∀ i < m, q.2.getD i 0 < q.1.1 ∧ leB ((rankOf q.1).take (q.2.getD i 0)) (v.getD i []) = true ∧ leB (v.getD i []) ((rankOf q.1).take (q.2.getD i 0)) = true) ∧
  ∀ i < q.1.1, ∃ j < m, leB ((rankOf q.1).take i) (v.getD j []) = true

/-- An entry for empty places. -/
def dflt : Dat × List ℕ := ((0, [], []), [])

/-- The test for a list of minimal copies. -/
def Hits (x : ℕ × List (List (List ℕ))) (Q : List (Dat × List ℕ)) : Prop := Q.length = x.2.length ∧ ∀ i < x.2.length, Hit x.1 (x.2.getD i []) (Q.getD i dflt)

theorem hit_primrec : PrimrecPred fun x : (ℕ × List (List ℕ)) × (Dat × List ℕ) => Hit x.1.1 x.1.2 x.2 := by
  have m : Primrec fun x : (ℕ × List (List ℕ)) × (Dat × List ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have v : Primrec fun x : (ℕ × List (List ℕ)) × (Dat × List ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have D : Primrec fun x : (ℕ × List (List ℕ)) × (Dat × List ℕ) => x.2.1 := Primrec.fst.comp Primrec.snd
  have s : Primrec fun x : (ℕ × List (List ℕ)) × (Dat × List ℕ) => x.2.2 := Primrec.snd.comp Primrec.snd
  have r := rankOf_primrec.comp D
  have tt {A : Type} [Primcodable A] {a b : A → List ℕ} (ha : Primrec a) (hb : Primrec b) : PrimrecPred fun x => leB (a x) (b x) = true :=
    Primrec.eq.comp (leB_primrec.comp ha hb) (Primrec.const true)
  refine (good_primrec.comp D).and (PrimrecPred.and ?_ ?_)
  · refine pr_all_lt (P := fun (x : (ℕ × List (List ℕ)) × (Dat × List ℕ)) i => x.2.2.getD i 0 < x.2.1.1 ∧ leB ((rankOf x.2.1).take (x.2.2.getD i 0)) (x.1.2.getD i []) = true ∧
      leB (x.1.2.getD i []) ((rankOf x.2.1).take (x.2.2.getD i 0)) = true) m ?_
    have g := pr_get (s.comp Primrec.fst) (Primrec.snd (α := (ℕ × List (List ℕ)) × (Dat × List ℕ)) (β := ℕ))
    have t := Primrec.list_take.comp g (r.comp Primrec.fst)
    have w := (Primrec.list_getD ([] : List ℕ)).comp (v.comp Primrec.fst) (Primrec.snd (α := (ℕ × List (List ℕ)) × (Dat × List ℕ)) (β := ℕ))
    exact (pr_lt g (Primrec.fst.comp (D.comp Primrec.fst))).and ((tt t w).and (tt w t))
  · refine pr_all_lt (P := fun (x : (ℕ × List (List ℕ)) × (Dat × List ℕ)) i => ∃ j < x.1.1, leB ((rankOf x.2.1).take i) (x.1.2.getD j []) = true) (Primrec.fst.comp D) ?_
    refine pr_ex_lt (P := fun (y : ((ℕ × List (List ℕ)) × (Dat × List ℕ)) × ℕ) j => leB ((rankOf y.1.2.1).take y.2) (y.1.1.2.getD j []) = true) (m.comp Primrec.fst) ?_
    exact tt (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst) (r.comp (Primrec.fst.comp Primrec.fst)))
      ((Primrec.list_getD ([] : List ℕ)).comp (v.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

theorem hits_primrec : PrimrecRel Hits := by
  have V : Primrec fun x : (ℕ × List (List (List ℕ))) × List (Dat × List ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  refine (pr_eq (Primrec.list_length.comp Primrec.snd) (Primrec.list_length.comp V)).and ?_
  refine pr_all_lt (P := fun (x : (ℕ × List (List (List ℕ))) × List (Dat × List ℕ)) i => Hit x.1.1 (x.1.2.getD i []) (x.2.getD i dflt)) (Primrec.list_length.comp V) ?_
  have m : Primrec fun y : ((ℕ × List (List (List ℕ))) × List (Dat × List ℕ)) × ℕ => y.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact hit_primrec.comp (Primrec.pair (Primrec.pair m ((Primrec.list_getD ([] : List (List ℕ))).comp (V.comp Primrec.fst) Primrec.snd))
    ((Primrec.list_getD dflt).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

theorem vals_get {m : ℕ} {v : List (List ℕ)} {ρ : Fin m → Ordinal.{u}} (h : v.map vl = List.ofFn ρ) (i : Fin m) : vl (v.getD i []) = ρ i := by
  have l : v.length = m := by have := congrArg List.length h; simpa using this
  have := congrArg (fun l => l[i.val]?) h
  rw [List.getD_eq_getElem _ _ (by rw [l]; exact i.2)]
  simpa [l] using this

theorem leB_pl (e w : List ℕ) (i : ℕ) : (leB (e.take i) w = true ↔ pl.{u} e i ≤ vl w) ∧ (leB w (e.take i) = true ↔ vl.{u} w ≤ pl e i) := ⟨leB_iff cast_strict _ _, leB_iff cast_strict _ _⟩

theorem code_high : MainMfr.Code none (ω ^ (ω : Ordinal.{u})) := .inr ⟨rfl, le_rfl⟩

/-- A pattern around a minimal copy passes the test. -/
theorem around_hit {m : ℕ} {μ : Fin m → Iio (ω ^ (ω : Ordinal.{u}))} {q : Σ D : mrp.{u}.Pat, Fin m → Fin (mrp.size D)} (h : Around q μ) {v : List (List ℕ)}
    (hv : v.map vl = List.ofFn fun i => (μ i : Ordinal.{u})) : Hit m v (q.1.1, List.ofFn fun i => (q.2 i).val) := by
  obtain ⟨c, hc, e, top⟩ := h
  have sv (i : ℕ) (hi : i < m) : (List.ofFn fun i => (q.2 i).val).getD i 0 = (q.2 ⟨i, hi⟩).val := by rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  have ev (i : Fin m) : (μ i : Ordinal.{u}) = pl (rankOf q.1.1) (q.2 i).val := by
    rw [← least_val hc]; exact congrArg (fun x : Fin m → Iio (ω ^ (ω : Ordinal.{u})) => (x i : Ordinal.{u})) e
  refine ⟨q.1.2, fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only
    rw [sv i hi, (leB_pl.{u} _ _ _).1, (leB_pl.{u} _ _ _).2, vals_get hv ⟨i, hi⟩, ev]
    exact ⟨(q.2 ⟨i, hi⟩).2, le_rfl, le_rfl⟩
  · obtain ⟨j, l⟩ := top ⟨i, hi⟩
    refine ⟨j, j.2, ?_⟩
    rw [(leB_pl.{u} _ _ _).1, vals_get hv j, ← least_val hc ⟨i, hi⟩]
    exact l

/-- What passes the test is a pattern around the copy. -/
theorem hit_around {m : ℕ} {μ : Fin m → Iio (ω ^ (ω : Ordinal.{u}))} {v : List (List ℕ)} (hv : v.map vl = List.ofFn fun i => (μ i : Ordinal.{u})) {q : Dat × List ℕ} (h : Hit m v q) :
    ∃ (G : Good q.1) (s : Fin m → Fin q.1.1), (∀ i, (s i).val = q.2.getD i 0) ∧ Around ⟨⟨q.1, G⟩, s⟩ μ := by
  obtain ⟨G, h1, h2⟩ := h
  obtain ⟨c, hc, -⟩ := mrp_least.{u} ⟨q.1, G⟩ (ω ^ (ω : Ordinal.{u})) (mrp_rep.2.2.2 _ _ le_rfl)
  refine ⟨G, fun i => ⟨q.2.getD i 0, (h1 i i.2).1⟩, fun _ => rfl, c, hc, funext fun i => Subtype.ext ?_, fun i => ?_⟩
  · obtain ⟨-, a, b⟩ := h1 i i.2
    rw [(leB_pl.{u} _ _ _).1, vals_get hv i] at a
    rw [(leB_pl.{u} _ _ _).2, vals_get hv i] at b
    exact (le_antisymm b a).trans (least_val hc ⟨q.2.getD i 0, (h1 i i.2).1⟩).symm
  · obtain ⟨j, hj, a⟩ := h2 i.val i.2
    rw [(leB_pl.{u} _ _ _).1, vals_get hv ⟨j, hj⟩] at a
    exact ⟨⟨j, hj⟩, Subtype.coe_le_coe.mp ((least_val hc i).trans_le a)⟩

/-- Each entry of the list along ω^ω is a minimal copy. -/
theorem front_entry (D : Data) {v : List (List ℕ)} (hv : v ∈ front (none, D)) : ∃ μ : Fin D.1 → Iio (ω ^ (ω : Ordinal.{u})), Minimal (Obs (rel D) (noMaps D.1)) μ ∧
    v.map vl = List.ofFn fun i => (μ i : Ordinal.{u}) := by
  obtain ⟨M, rfl, -, m⟩ := (mem_front code_high.{u} D v).mp hv
  exact ⟨fun i => ⟨_, m.prop.2.1 i⟩, (cop_high D _).mpr m, MainMfr.front_vals M D.1⟩

/-- **The search ends for each diagram.** -/
theorem exists_prog : ∃ F : Data → List (Dat × List ℕ), Computable F ∧ ∀ D, Hits (D.1, front (none, D)) (F D) := by
  refine exists_search (K := fun D Q => Hits (D.1, front (none, D)) Q) ?_ fun D => ?_
  · exact hits_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (front_primrec.comp (Primrec.pair (Primrec.const none) Primrec.fst))) Primrec.snd
  · have ex (v : {v // v ∈ front (none, D)}) : ∃ q, Hit D.1 v.1 q := by
      obtain ⟨μ, hμ, e⟩ := front_entry.{0} D v.2
      obtain ⟨q, hq⟩ := exists_around (rel D) (noMaps D.1) hμ
      exact ⟨_, around_hit hq e⟩
    choose f hf using ex
    refine ⟨(front (none, D)).attach.map f, by simp, fun i hi => ?_⟩
    have hi : i < (front (none, D)).length := hi
    dsimp only
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi)]
    simpa using hf ⟨(front (none, D))[i], List.getElem_mem hi⟩

/-- **The program.** -/
noncomputable def prog : Data → List (Dat × List ℕ) := exists_prog.choose

theorem prog_computable : Computable prog := exists_prog.choose_spec.1

/-- The patterns with places that the program gives for D. -/
def Prog (D : Data) : Set (Σ E : mrp.{u}.Pat, Fin D.1 → Fin (mrp.size E)) := {p | ∃ q ∈ prog D, p.1.1 = q.1 ∧ ∀ i, (p.2 i).val = q.2.getD i 0}

/-- Each entry of the list is a pattern with places. -/
theorem prog_valid (D : Data) : ∀ q ∈ prog D, Good q.1 ∧ ∀ i < D.1, q.2.getD i 0 < q.1.1 := by
  intro q hq
  obtain ⟨l, H⟩ := exists_prog.choose_spec.2 D
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  have h := H i (hi.trans_eq l)
  change Hit _ _ ((prog D).getD i dflt) at h
  rw [List.getD_eq_getElem _ _ hi] at h
  exact ⟨h.1, fun i hi => (h.2.1 i hi).1⟩

/-- **A program for `min_parts`.** From a diagram D of m points and finitely many partial maps that have to belong to movers, `prog` computes a finite list of patterns with places, such that in
every world (1) these parts of all copies of the patterns are copies of D, (2) the minimal copies of D are exactly these parts of the least copies, (3) below each copy of D there is such a part. -/
theorem min_program (D : Data) :
    (∀ q ∈ Prog.{u} D, ∀ (α : Ordinal.{u}) (c : Fin (mrp.size q.1) → Iio α), mrp.Copy q.1 α c → Obs (rel D) (noMaps D.1) (c ∘ q.2)) ∧
    (∀ (α : Ordinal.{u}) (ρ : Fin D.1 → Iio α), Minimal (Obs (rel D) (noMaps D.1)) ρ ↔ ∃ q ∈ Prog.{u} D, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
    ∀ (α : Ordinal.{u}) (ρ : Fin D.1 → Iio α), Obs (rel D) (noMaps D.1) ρ → ∃ q ∈ Prog.{u} D, ∃ c : Fin (mrp.size q.1) → Iio α, mrp.LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
  obtain ⟨l, H⟩ := exists_prog.choose_spec.2 D
  refine parts_all (rel D) (noMaps D.1) (Prog.{u} D) ?_ fun μ hμ => ?_
  · rintro ⟨⟨E, G⟩, s⟩ ⟨q, hq, rfl, e⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi' : i < (front (none, D)).length := hi.trans_eq l
    have h := H i hi'
    change Hit D.1 ((front (none, D)).getD i []) ((prog D).getD i dflt) at h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
    obtain ⟨μ, hμ, ev⟩ := front_entry.{u} D (List.getElem_mem hi')
    obtain ⟨G', s', e', A⟩ := hit_around ev h
    obtain rfl : s = s' := funext fun i => Fin.ext ((e i).trans (e' i).symm)
    exact ⟨μ, hμ, A⟩
  · obtain ⟨v, hv, ev⟩ := (front_sound code_high.{u} D _).mp ((cop_high D μ).mp hμ)
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hv
    have hi : i < (prog D).length := hi'.trans_eq l.symm
    have h := H i hi'
    change Hit D.1 ((front (none, D)).getD i []) ((prog D).getD i dflt) at h
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
    obtain ⟨G, s, e', A⟩ := hit_around ev h
    exact ⟨⟨⟨_, G⟩, s⟩, ⟨_, List.getElem_mem hi, rfl, e'⟩, A⟩

end LogicUnity.CrossRepo.MainBenchMrp
