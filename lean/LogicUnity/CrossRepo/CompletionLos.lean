import LogicUnity.CrossRepo.CompletionLosRefl

/-! Łoś's theorem for the largest image system (the system with completion, A-R1329) on the
finite-support iterated ultrapower of a normal measure.

`los`: a list of elements of `IterUlt M` is a fact of `SubtleOmega.imageSystem` exactly when the
list of its values is a fact for almost every sequence.

The facts are defined by recursion on the top and, at each top, as a greatest fixed point.
The proof is by induction on the top.  From pointwise facts to a fact of the ultrapower it is
a coinduction: the answers to a completion request are chosen pointwise (`fact_up`).  In the
other direction, if the values failed to be facts almost everywhere, the spoiler would win
pointwise; its chosen requests form a request in the ultrapower, the answer given there is an
answer pointwise, and the pointwise ranks drop.  Repeating this gives countably many
measure-one sets, and a common point of them carries an infinite descending sequence of
ordinals (`fact_down`). -/

namespace LogicUnity.CrossRepo.CompletionLos

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.SubtleReflection

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape
local notation "Fct" => SubtleOmega.Fact

/-- The statement of the theorem at all tops below `c`. -/
def IH (M : NormalMeasure Ω) (c : IterUlt M) : Prop :=
  ∀ d < c, ∀ (zs : List (IterUlt M)) (l : ℕ), zs.getLast? = some d →
    (Fct zs l ↔ AE M {s | Fct (zs.map (val · s)) l})

theorem not_fact_nil {α : Type*} [LinearOrder α] [WellFoundedLT α] (m : ℕ) :
    ¬ Fct ([] : List α) m := by
  rintro ⟨c, e, -⟩
  simp at e

theorem top_map {zs : List (IterUlt M)} {c : IterUlt M} (top : zs.getLast? = some c)
    (s : ℕ → Ω) : (zs.map (val · s)).getLast? = some (val c s) := by
  rw [List.getLast?_map, top]
  rfl

/-- The facts below the top `c` satisfy the theorem, by the induction hypothesis. -/
theorem below_los {c : IterUlt M} (ih : IH M c) :
    LowLos M (BelowR Fct c) (fun s => BelowR Fct (val c s)) := by
  refine ⟨fun ys m => ?_, (rep c).arity, fun s s' a => ?_⟩
  · cases hlast : ys.getLast? with
    | none =>
      have e : ys = [] := List.getLast?_eq_none_iff.mp hlast
      subst e
      constructor
      · rintro ⟨f, -⟩
        exact absurd f (not_fact_nil m)
      · intro h
        obtain ⟨s, f, -⟩ := h.nonempty
        exact absurd f (not_fact_nil m)
    | some d =>
      constructor
      · rintro ⟨f, lt⟩
        have dc := lt d hlast
        refine (((ih d dc ys m hlast).mp f).inter ((lt_iff_ae d c).mp dc)).mono ?_
        rintro s ⟨f', l'⟩
        refine ⟨f', fun d' e => ?_⟩
        rw [top_map hlast s] at e
        cases e
        exact l'
      · intro h
        have dc : d < c := (lt_iff_ae d c).mpr (h.mono fun s hs => hs.2 _ (top_map hlast s))
        refine ⟨(ih d dc ys m hlast).mpr (h.mono fun s hs => hs.1), fun d' e => ?_⟩
        rw [hlast] at e
        cases e
        exact dc
  · change BelowR Fct (val c s) = BelowR Fct (val c s')
    rw [val_congr c a]

theorem good_iff {c : IterUlt M} (ih : IH M c) (ws : List (IterUlt M)) (k : ℕ) :
    (Shape ws k ∧ Refl (BelowR Fct c) ws.dropLast c k) ↔
      AE M {s | Shape (ws.map (val · s)) k ∧
        Refl (BelowR Fct (val c s)) (ws.map (val · s)).dropLast (val c s) k} := by
  constructor
  · rintro ⟨sh, r⟩
    refine ((mono_ae ws).inter (refl_down (below_los ih) r)).mono ?_
    rintro s ⟨kp, r'⟩
    refine ⟨(kp.shape (fun _ h => h) k).mpr sh, ?_⟩
    rw [← List.map_dropLast]
    exact r'
  · intro h
    refine ⟨?_, refl_up (below_los ih) (h.mono fun s hs => ?_)⟩
    · obtain ⟨s, hs, kp⟩ := (h.inter (mono_ae ws)).nonempty
      exact (kp.shape (fun _ h => h) k).mp hs.1
    · have r := hs.2
      rw [← List.map_dropLast] at r
      exact r

/-- **The basic clauses transfer.** -/
theorem basic_iff {c : IterUlt M} (ih : IH M c) (zs : List (IterUlt M)) (l : ℕ) :
    Basic (BelowR Fct c) c zs l ↔
      AE M {s | Basic (BelowR Fct (val c s)) (val c s) (zs.map (val · s)) l} := by
  constructor
  · rintro ⟨sh, r, ptr⟩
    have g1 := (good_iff ih zs l).mp ⟨sh, r⟩
    by_cases hp : l = 3 ∧ zs.length = 6
    · have g2 := (good_iff ih (zs.drop 3) 1).mp (ptr hp.1 hp.2)
      refine (g1.inter g2).mono ?_
      rintro s ⟨a, b⟩
      refine ⟨a.1, a.2, fun _ _ => ?_⟩
      rw [← List.map_drop]
      exact b
    · refine g1.mono ?_
      rintro s a
      exact ⟨a.1, a.2, fun e1 e2 => absurd ⟨e1, by simpa using e2⟩ hp⟩
  · intro h
    have g1 := (good_iff ih zs l).mpr (h.mono fun s hs => ⟨hs.1, hs.2.1⟩)
    refine ⟨g1.1, g1.2, fun e1 e2 => (good_iff ih (zs.drop 3) 1).mpr (h.mono fun s hs => ?_)⟩
    have p := hs.2.2 e1 (by simp [e2])
    rw [← List.map_drop] at p
    exact p

theorem fList_top {α : Type*} [LinearOrder α] {xs us ys : List α} {l : ℕ} {c : α}
    (s : Suitable xs l) (top : xs.getLast? = some c) : (fList xs us ys l).getLast? = some c := by
  obtain ⟨len, -⟩ := s
  have ne : xs ≠ [] := by intro h; simp [h] at len
  have last : xs.drop (2 * l) = [c] := by
    rw [List.getLast?_eq_some_getLast ne] at top
    have ec := Option.some.inj top
    apply List.ext_getElem (by simp [len])
    intro n h1 h2
    simp at h1 h2
    obtain rfl : n = 0 := by omega
    simp [← ec, List.getLast_eq_getElem, len]
  rw [fList, last, List.getLast?_append]
  simp

theorem range_getD {α : Type*} (Y : List α) (d : α) :
    (List.range Y.length).map (fun j => Y.getD j d) = Y := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

theorem map_ofList {n : ℕ} (u : ℕ → IterUlt M) {s : ℕ → Ω} {Y : List Ω} {d : Ω}
    (len : Y.length = n) (ev : ∀ j ∈ List.range n, val (u j) s = Y.getD j d) :
    ((List.range n).map u).map (val · s) = Y := by
  subst len
  rw [List.map_map]
  conv_rhs => rw [← range_getD Y d]
  exact List.map_congr_left ev

open Classical in
noncomputable def ansPick (c : Ω) (xs : List Ω) (l : ℕ) (us : List Ω) : List Ω :=
  if hex : ∃ ys, Answer (BelowR Fct c) xs l us ys ∧ Fct (fList xs us ys l) (l + us.length)
  then hex.choose else []

theorem ansPick_spec {c : Ω} {xs : List Ω} {l : ℕ} {us : List Ω}
    (hex : ∃ ys, Answer (BelowR Fct c) xs l us ys ∧ Fct (fList xs us ys l) (l + us.length)) :
    Answer (BelowR Fct c) xs l us (ansPick c xs l us) ∧
      Fct (fList xs us (ansPick c xs l us) l) (l + us.length) := by
  unfold ansPick
  rw [dif_pos hex]
  exact hex.choose_spec

/-- **Pointwise facts almost everywhere give a fact of the ultrapower.** -/
theorem fact_up {c : IterUlt M} (ih : IH M c) {zs : List (IterUlt M)} {l : ℕ}
    (top : zs.getLast? = some c) (h : AE M {s | Fct (zs.map (val · s)) l}) : Fct zs l := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let G : Set (List (IterUlt M) × ℕ) :=
    {q | q.1.getLast? = some c ∧ AE M {s | Fct (q.1.map (val · s)) q.2}}
  refine coinduct c G ?_ (zs, l) ⟨top, h⟩
  intro q hq
  obtain ⟨ws, k⟩ := q
  obtain ⟨tp, ae⟩ := hq
  change ws.getLast? = some c at tp
  change AE M {s | Fct (ws.map (val · s)) k} at ae
  refine ⟨tp, (basic_iff ih ws k).mpr (ae.mono fun s f => (fact_unfold (top_map tp s) f).1), ?_⟩
  intro suit us req
  change Suitable ws k at suit
  change ReqAt ws k us at req
  change ∃ ys, Answer (BelowR Fct c) ws k us ys ∧ (fList ws us ys k, k + us.length) ∈ G
  let N₁ := ar (c :: (ws ++ us))
  let Y : (ℕ → Ω) → List Ω := fun s =>
    ansPick (val c s) (ws.map (val · s)) k (us.map (val · s))
  have Ys : ∀ s s' : ℕ → Ω, (∀ i < N₁, s i = s' i) → Y s = Y s' := by
    intro s s' a
    have e1 : val c s = val c s' := val_supp (le_refl N₁) a (by simp)
    have e2 : ws.map (val · s) = ws.map (val · s') :=
      List.map_congr_left fun x hx => val_supp (le_refl N₁) a (by simp [hx])
    have e3 : us.map (val · s) = us.map (val · s') :=
      List.map_congr_left fun x hx => val_supp (le_refl N₁) a (by simp [hx])
    simp only [Y, e1, e2, e3]
  let y : ℕ → IterUlt M := fun j => ofFn M N₁ d (fun s => (Y s).getD j d)
  let ysU := (List.range us.length).map y
  have yval : ∀ j, AE M {s | val (y j) s = (Y s).getD j d} := fun j =>
    val_ofFn d fun s s' a => by rw [Ys s s' a]
  let A : List (IterUlt M) := c :: (ws ++ (us ++ ysU))
  have subW : ∀ x ∈ ws, x ∈ A := fun x hx => by simp [A, hx]
  have subU : ∀ x ∈ us, x ∈ A := fun x hx => by simp [A, hx]
  have subY : ∀ x ∈ ysU, x ∈ A := fun x hx => by simp [A, hx]
  have good : AE M {s | Fct (ws.map (val · s)) k ∧ Keeps A (val · s) ∧
      ∀ j ∈ List.range us.length, val (y j) s = (Y s).getD j d} := by
    refine (ae.inter ((mono_ae A).inter (AE.list (List.range us.length)
      (fun j => {s | val (y j) s = (Y s).getD j d}) fun j _ => yval j))).mono ?_
    rintro s ⟨a, b, c⟩
    exact ⟨a, b, c⟩
  have point : ∀ s, Fct (ws.map (val · s)) k → Keeps A (val · s) →
      (∀ j ∈ List.range us.length, val (y j) s = (Y s).getD j d) →
      ysU.map (val · s) = Y s ∧
        Answer (BelowR Fct (val c s)) (ws.map (val · s)) k (us.map (val · s)) (Y s) ∧
        Fct (fList (ws.map (val · s)) (us.map (val · s)) (Y s) k) (k + us.length) := by
    intro s f kp ev
    have suit' : Suitable (ws.map (val · s)) k := by simpa [Suitable] using suit
    have req' : ReqAt (ws.map (val · s)) k (us.map (val · s)) := (kp.reqAt subW subU k).mpr req
    have sp := ansPick_spec ((fact_unfold (top_map tp s) f).2 suit' _ req')
    have len : (Y s).length = us.length := by
      have := sp.1.1
      simpa using this
    refine ⟨map_ofList y len ev, sp.1, ?_⟩
    have fl := sp.2
    rw [List.length_map] at fl
    exact fl
  refine ⟨ysU, (answer_iff _ _ _ _ _).mpr ⟨?_, ?_⟩, fList_top suit tp, ?_⟩
  · obtain ⟨s, f, kp, ev⟩ := good.nonempty
    obtain ⟨e, ans, -⟩ := point s f kp ev
    have pl := ((answer_iff _ _ _ _ _).mp ans).1
    rw [← e] at pl
    exact (kp.place subW subY k).mp pl
  · intro j hj
    refine ((below_los ih).iff _ _).mpr (good.mono ?_)
    rintro s ⟨f, kp, ev⟩
    obtain ⟨e, ans, -⟩ := point s f kp ev
    have kl := ((answer_iff _ _ _ _ _).mp ans).2 j (by simpa using hj)
    rw [← e, kList_map] at kl
    exact kl
  · refine good.mono ?_
    rintro s ⟨f, kp, ev⟩
    obtain ⟨e, -, fl⟩ := point s f kp ev
    rw [← e, fList_map] at fl
    exact fl

/-- **A fact of the ultrapower is a fact pointwise almost everywhere.** -/
theorem fact_down {c : IterUlt M} (ih : IH M c) {zs : List (IterUlt M)} {l : ℕ}
    (top : zs.getLast? = some c) (f : Fct zs l) : AE M {s | Fct (zs.map (val · s)) l} := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have Ts : Supp (ar zs) {s | Fct (zs.map (val · s)) l} := by
    intro s s' a hs
    change Fct (zs.map (val · s')) l
    rw [← map_supp (le_refl (ar zs)) a]
    exact hs
  refine ae_of_not Ts fun hbad => ?_
  let Good : List (IterUlt M) × ℕ → Prop := fun q => q.1.getLast? = some c ∧ Fct q.1 q.2 ∧
    AE M {s | (q.1.map (val · s), q.2) ∈ S (val c s)}
  have step : ∀ q, Good q → ∃ q', Good q' ∧
      AE M {s | rank (val c s) (q'.1.map (val · s), q'.2) <
        rank (val c s) (q.1.map (val · s), q.2)} := by
    intro q hq
    obtain ⟨ws, k⟩ := q
    obtain ⟨tp, fU, aeS⟩ := hq
    change ws.getLast? = some c at tp
    change Fct ws k at fU
    change AE M {s | (ws.map (val · s), k) ∈ S (val c s)} at aeS
    obtain ⟨basicU, compU⟩ := fact_unfold tp fU
    have aeB := (basic_iff ih ws k).mp basicU
    let N₁ := ar (c :: ws)
    let Uq : (ℕ → Ω) → List Ω := fun s => choice (val c s) (ws.map (val · s), k)
    have Us : ∀ s s' : ℕ → Ω, (∀ i < N₁, s i = s' i) → Uq s = Uq s' := by
      intro s s' a
      have e1 : val c s = val c s' := val_supp (le_refl N₁) a (by simp)
      have e2 : ws.map (val · s) = ws.map (val · s') :=
        List.map_congr_left fun x hx => val_supp (le_refl N₁) a (by simp [hx])
      simp only [Uq, e1, e2]
    obtain ⟨n, hn⟩ := ae_nat_const (M := M) (N := N₁) (fun s => (Uq s).length)
      fun s s' a => by rw [Us s s' a]
    let u : ℕ → IterUlt M := fun j => ofFn M N₁ d (fun s => (Uq s).getD j d)
    let usU := (List.range n).map u
    have ulen : usU.length = n := by simp [usU]
    have uval : ∀ j, AE M {s | val (u j) s = (Uq s).getD j d} := fun j =>
      val_ofFn d fun s s' a => by rw [Us s s' a]
    let A : List (IterUlt M) := c :: (ws ++ usU)
    have subW : ∀ x ∈ ws, x ∈ A := fun x hx => by simp [A, hx]
    have subU : ∀ x ∈ usU, x ∈ A := fun x hx => by simp [A, hx]
    let T₁ : Set (ℕ → Ω) := {s | (ws.map (val · s), k) ∈ S (val c s) ∧
      Basic (BelowR Fct (val c s)) (val c s) (ws.map (val · s)) k ∧ (Uq s).length = n ∧
      Keeps A (val · s) ∧ ∀ j ∈ List.range n, val (u j) s = (Uq s).getD j d}
    have g1 : AE M T₁ := by
      refine (aeS.inter (aeB.inter (hn.inter ((mono_ae A).inter (AE.list (List.range n)
        (fun j => {s | val (u j) s = (Uq s).getD j d}) fun j _ => uval j))))).mono ?_
      rintro s ⟨a, b, c, d, e⟩
      exact ⟨a, b, c, d, e⟩
    have p1 : ∀ s ∈ T₁, usU.map (val · s) = Uq s ∧ Suitable (ws.map (val · s)) k ∧
        ReqAt (ws.map (val · s)) k (Uq s) ∧
        ∀ ys, Answer (BelowR Fct (val c s)) (ws.map (val · s)) k (Uq s) ys →
          (fList (ws.map (val · s)) (Uq s) ys k, k + (Uq s).length) ∈ S (val c s) ∧
          rank (val c s) (fList (ws.map (val · s)) (Uq s) ys k, k + (Uq s).length) <
            rank (val c s) (ws.map (val · s), k) := by
      rintro s ⟨inS, bas, len, kp, ev⟩
      have sp := choice_spec inS bas
      exact ⟨map_ofList u len ev, sp.1, sp.2.1, sp.2.2⟩
    obtain ⟨s₀, hs₀⟩ := g1.nonempty
    obtain ⟨e₀, suit₀, req₀, -⟩ := p1 s₀ hs₀
    have suit : Suitable ws k := by simpa [Suitable] using suit₀
    have req : ReqAt ws k usU := by
      rw [← e₀] at req₀
      exact (hs₀.2.2.2.1.reqAt subW subU k).mp req₀
    obtain ⟨ysU, ansU, factU⟩ := compU suit usU req
    obtain ⟨placeU, klU⟩ := (answer_iff _ _ _ _ _).mp ansU
    let A₂ : List (IterUlt M) := c :: (ws ++ (usU ++ ysU))
    have sW : ∀ x ∈ ws, x ∈ A₂ := fun x hx => by simp [A₂, hx]
    have sY : ∀ x ∈ ysU, x ∈ A₂ := fun x hx => by simp [A₂, hx]
    have g2 : AE M {s | s ∈ T₁ ∧ Keeps A₂ (val · s) ∧ ∀ j ∈ List.range n,
        BelowR Fct (val c s) ((kList ws usU ysU k j).map (val · s)) (k + j + 1)} := by
      refine (g1.inter ((mono_ae A₂).inter (AE.list (List.range n)
        (fun j => {s | BelowR Fct (val c s) ((kList ws usU ysU k j).map (val · s)) (k + j + 1)})
        fun j hj => ((below_los ih).iff _ _).mp
          (klU j (by rw [ulen]; exact List.mem_range.mp hj))))).mono ?_
      rintro s ⟨a, b, c⟩
      exact ⟨a, b, c⟩
    have fin : AE M {s | ((fList ws usU ysU k).map (val · s), k + usU.length) ∈ S (val c s) ∧
        rank (val c s) ((fList ws usU ysU k).map (val · s), k + usU.length) <
          rank (val c s) (ws.map (val · s), k)} := by
      refine g2.mono ?_
      rintro s ⟨h1, kp2, kl⟩
      obtain ⟨e, -, -, win⟩ := p1 s h1
      have len : (Uq s).length = n := h1.2.2.1
      have ans : Answer (BelowR Fct (val c s)) (ws.map (val · s)) k (Uq s)
          (ysU.map (val · s)) := by
        refine (answer_iff _ _ _ _ _).mpr ⟨?_, ?_⟩
        · rw [← e]
          exact (kp2.place sW sY k).mpr placeU
        · intro j hj
          have hj' : j ∈ List.range n := List.mem_range.mpr (len ▸ hj)
          rw [← e, kList_map]
          exact kl j hj'
      have w := win _ ans
      rw [← e, fList_map, List.length_map] at w
      exact w
    refine ⟨(fList ws usU ysU k, k + usU.length), ⟨fList_top suit tp, factU, ?_⟩, ?_⟩
    · exact fin.mono fun s hs => hs.1
    · exact fin.mono fun s hs => hs.2
  have g0 : Good (zs, l) := ⟨top, f, hbad.mono fun s hs => by
    by_contra out
    exact hs (fact_of_not_mem (top_map top s) out)⟩
  let seq : ℕ → {q // Good q} := fun n =>
    Nat.rec ⟨(zs, l), g0⟩ (fun _ q => ⟨(step q.1 q.2).choose, (step q.1 q.2).choose_spec.1⟩) n
  have hseq : ∀ n, AE M {s | rank (val c s) ((seq (n + 1)).1.1.map (val · s), (seq (n + 1)).1.2) <
      rank (val c s) ((seq n).1.1.map (val · s), (seq n).1.2)} :=
    fun n => (step (seq n).1 (seq n).2).choose_spec.2
  obtain ⟨s, hs⟩ := fusion (M := M) _ hseq
  let g : ℕ → Ordinal.{u} := fun n => rank (val c s) ((seq n).1.1.map (val · s), (seq n).1.2)
  obtain ⟨m, ⟨n, rfl⟩, hm⟩ := wellFounded_lt.has_min (Set.range g) ⟨g 0, 0, rfl⟩
  exact hm (g (n + 1)) ⟨n + 1, rfl⟩ (hs n)

/-- **Łoś's theorem for the image system with completion.** -/
theorem los : ∀ (c : IterUlt M) (zs : List (IterUlt M)) (l : ℕ), zs.getLast? = some c →
    (Fct zs l ↔ AE M {s | Fct (zs.map (val · s)) l}) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro zs l top
    exact ⟨fact_down ih top, fact_up ih top⟩

theorem los' (zs : List (IterUlt M)) (l : ℕ) :
    Fct zs l ↔ AE M {s | Fct (zs.map (val · s)) l} := by
  cases hlast : zs.getLast? with
  | none =>
    have e : zs = [] := List.getLast?_eq_none_iff.mp hlast
    subst e
    exact ⟨fun f => absurd f (not_fact_nil l), fun h => by
      obtain ⟨s, f⟩ := h.nonempty
      exact absurd f (not_fact_nil l)⟩
  | some c => exact los c zs l hlast

end LogicUnity.CrossRepo.CompletionLos

#print axioms LogicUnity.CrossRepo.CompletionLos.fusion
#print axioms LogicUnity.CrossRepo.CompletionLos.refl_up
#print axioms LogicUnity.CrossRepo.CompletionLos.refl_down
#print axioms LogicUnity.CrossRepo.CompletionLos.los
