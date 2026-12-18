import LogicUnity.CrossRepo.GenLosBase

/-! Łoś's theorem over an abstract ultrapower: facts of the image system with completion
(`los'`) and all first-order formulas over order and facts (`los_fm`).

The proofs are those of `CompletionLos` (A-R1525) and `FactLogic` (A-R1557), read over a
presentation `E : Pres Ω X D P`. -/

namespace LogicUnity.CrossRepo.GenLos

open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.SubtleReflection
open LogicUnity.CrossRepo.CompletionLos (Keeps Place answer_iff kList_map fList_map Resp pick
  pick_spec bad bad_spec not_fact_nil fList_top range_getD ansPick ansPick_spec)
open LogicUnity.CrossRepo.FactLogic (Fm Sat bd sat_congr push wit wit_spec)

set_option linter.unusedSectionVars false

universe u v w x

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {X : Type v} {D : Type w}
  [SemilatticeSup D] [OrderBot D] {P : Type x} [LinearOrder P] [WellFoundedLT P]
  (E : Pres Ω X D P)

local notation "Shape" => ReflectionCompletion.ShapedFacts.Shape
local notation "Fct" => SubtleOmega.Fact

/-- The statement of the theorem at all tops below `c`. -/
def IH (E : Pres Ω X D P) (c : P) : Prop :=
  ∀ d < c, ∀ (zs : List (P)) (l : ℕ), zs.getLast? = some d →
    (Fct zs l ↔ E.AE {s | Fct (zs.map (E.val · s)) l})

theorem top_map {zs : List (P)} {c : P} (top : zs.getLast? = some c)
    (s : X) : (zs.map (E.val · s)).getLast? = some (E.val c s) := by
  rw [List.getLast?_map, top]
  rfl

/-- The facts below the top `c` satisfy the theorem, by the induction hypothesis. -/
theorem below_los {c : P} (ih : IH E c) :
    LowLos E (BelowR Fct c) (fun s => BelowR Fct (E.val c s)) := by
  refine ⟨fun ys m => ?_, E.sup c, fun s s' a => ?_⟩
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
        refine (((ih d dc ys m hlast).mp f).inter ((E.lt_iff_ae d c).mp dc)).mono ?_
        rintro s ⟨f', l'⟩
        refine ⟨f', fun d' e => ?_⟩
        rw [top_map E hlast s] at e
        cases e
        exact l'
      · intro h
        have dc : d < c := (E.lt_iff_ae d c).mpr (h.mono fun s hs => hs.2 _ (top_map E hlast s))
        refine ⟨(ih d dc ys m hlast).mpr (h.mono fun s hs => hs.1), fun d' e => ?_⟩
        rw [hlast] at e
        cases e
        exact dc
  · change BelowR Fct (E.val c s) = BelowR Fct (E.val c s')
    rw [E.val_congr c a]

theorem good_iff {c : P} (ih : IH E c) (ws : List (P)) (k : ℕ) :
    (Shape ws k ∧ Refl (BelowR Fct c) ws.dropLast c k) ↔
      E.AE {s | Shape (ws.map (E.val · s)) k ∧
        Refl (BelowR Fct (E.val c s)) (ws.map (E.val · s)).dropLast (E.val c s) k} := by
  constructor
  · rintro ⟨sh, r⟩
    refine ((E.mono_ae ws).inter (refl_down E (below_los E ih) r)).mono ?_
    rintro s ⟨kp, r'⟩
    refine ⟨(kp.shape (fun _ h => h) k).mpr sh, ?_⟩
    rw [← List.map_dropLast]
    exact r'
  · intro h
    refine ⟨?_, refl_up E (below_los E ih) (h.mono fun s hs => ?_)⟩
    · obtain ⟨s, hs, kp⟩ := (h.inter (E.mono_ae ws)).nonempty
      exact (kp.shape (fun _ h => h) k).mp hs.1
    · have r := hs.2
      rw [← List.map_dropLast] at r
      exact r

/-- **The basic clauses transfer.** -/
theorem basic_iff {c : P} (ih : IH E c) (zs : List (P)) (l : ℕ) :
    Basic (BelowR Fct c) c zs l ↔
      E.AE {s | Basic (BelowR Fct (E.val c s)) (E.val c s) (zs.map (E.val · s)) l} := by
  constructor
  · rintro ⟨sh, r, ptr⟩
    have g1 := (good_iff E ih zs l).mp ⟨sh, r⟩
    by_cases hp : l = 3 ∧ zs.length = 6
    · have g2 := (good_iff E ih (zs.drop 3) 1).mp (ptr hp.1 hp.2)
      refine (g1.inter g2).mono ?_
      rintro s ⟨a, b⟩
      refine ⟨a.1, a.2, fun _ _ => ?_⟩
      rw [← List.map_drop]
      exact b
    · refine g1.mono ?_
      rintro s a
      exact ⟨a.1, a.2, fun e1 e2 => absurd ⟨e1, by simpa using e2⟩ hp⟩
  · intro h
    have g1 := (good_iff E ih zs l).mpr (h.mono fun s hs => ⟨hs.1, hs.2.1⟩)
    refine ⟨g1.1, g1.2, fun e1 e2 => (good_iff E ih (zs.drop 3) 1).mpr (h.mono fun s hs => ?_)⟩
    have p := hs.2.2 e1 (by simp [e2])
    rw [← List.map_drop] at p
    exact p

theorem map_ofList {n : ℕ} (u : ℕ → P) {s : X} {Y : List Ω} {d : Ω}
    (len : Y.length = n) (ev : ∀ j ∈ List.range n, E.val (u j) s = Y.getD j d) :
    ((List.range n).map u).map (E.val · s) = Y := by
  subst len
  rw [List.map_map]
  conv_rhs => rw [← range_getD Y d]
  exact List.map_congr_left ev

/-- **Pointwise facts almost everywhere give a fact of the ultrapower.** -/
theorem fact_up {c : P} (ih : IH E c) {zs : List (P)} {l : ℕ}
    (top : zs.getLast? = some c) (h : E.AE {s | Fct (zs.map (E.val · s)) l}) : Fct zs l := by
  classical
  obtain ⟨d⟩ := E.ne
  let G : Set (List (P) × ℕ) :=
    {q | q.1.getLast? = some c ∧ E.AE {s | Fct (q.1.map (E.val · s)) q.2}}
  refine coinduct c G ?_ (zs, l) ⟨top, h⟩
  intro q hq
  obtain ⟨ws, k⟩ := q
  obtain ⟨tp, ae⟩ := hq
  change ws.getLast? = some c at tp
  change E.AE {s | Fct (ws.map (E.val · s)) k} at ae
  refine ⟨tp, (basic_iff E ih ws k).mpr (ae.mono fun s f => (fact_unfold (top_map E tp s) f).1), ?_⟩
  intro suit us req
  change Suitable ws k at suit
  change ReqAt ws k us at req
  change ∃ ys, Answer (BelowR Fct c) ws k us ys ∧ (fList ws us ys k, k + us.length) ∈ G
  let N₁ := E.ar (c :: (ws ++ us))
  let Y : X → List Ω := fun s =>
    ansPick (E.val c s) (ws.map (E.val · s)) k (us.map (E.val · s))
  have Ys : ∀ s s' : X, E.Agr N₁ s s' → Y s = Y s' := by
    intro s s' a
    have e1 : E.val c s = E.val c s' := E.val_supp (le_refl N₁) a (by simp)
    have e2 : ws.map (E.val · s) = ws.map (E.val · s') :=
      List.map_congr_left fun x hx => E.val_supp (le_refl N₁) a (by simp [hx])
    have e3 : us.map (E.val · s) = us.map (E.val · s') :=
      List.map_congr_left fun x hx => E.val_supp (le_refl N₁) a (by simp [hx])
    simp only [Y, e1, e2, e3]
  let y : ℕ → P := fun j => E.ofFn N₁ (fun s => (Y s).getD j d)
  let ysU := (List.range us.length).map y
  have yval : ∀ j, E.AE {s | E.val (y j) s = (Y s).getD j d} := fun j =>
    E.val_ofFn fun s s' a => by rw [Ys s s' a]
  let A : List (P) := c :: (ws ++ (us ++ ysU))
  have subW : ∀ x ∈ ws, x ∈ A := fun x hx => by simp [A, hx]
  have subU : ∀ x ∈ us, x ∈ A := fun x hx => by simp [A, hx]
  have subY : ∀ x ∈ ysU, x ∈ A := fun x hx => by simp [A, hx]
  have good : E.AE {s | Fct (ws.map (E.val · s)) k ∧ Keeps A (E.val · s) ∧
      ∀ j ∈ List.range us.length, E.val (y j) s = (Y s).getD j d} := by
    refine (ae.inter ((E.mono_ae A).inter (E.ae_list (List.range us.length)
      (fun j => {s | E.val (y j) s = (Y s).getD j d}) fun j _ => yval j))).mono ?_
    rintro s ⟨a, b, c⟩
    exact ⟨a, b, c⟩
  have point : ∀ s, Fct (ws.map (E.val · s)) k → Keeps A (E.val · s) →
      (∀ j ∈ List.range us.length, E.val (y j) s = (Y s).getD j d) →
      ysU.map (E.val · s) = Y s ∧
        Answer (BelowR Fct (E.val c s)) (ws.map (E.val · s)) k (us.map (E.val · s)) (Y s) ∧
        Fct (fList (ws.map (E.val · s)) (us.map (E.val · s)) (Y s) k) (k + us.length) := by
    intro s f kp ev
    have suit' : Suitable (ws.map (E.val · s)) k := by simpa [Suitable] using suit
    have req' : ReqAt (ws.map (E.val · s)) k (us.map (E.val · s)) := (kp.reqAt subW subU k).mpr req
    have sp := ansPick_spec ((fact_unfold (top_map E tp s) f).2 suit' _ req')
    have len : (Y s).length = us.length := by
      have := sp.1.1
      simpa using this
    refine ⟨map_ofList E y len ev, sp.1, ?_⟩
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
    refine ((below_los E ih).iff _ _).mpr (good.mono ?_)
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
theorem fact_down {c : P} (ih : IH E c) {zs : List (P)} {l : ℕ}
    (top : zs.getLast? = some c) (f : Fct zs l) : E.AE {s | Fct (zs.map (E.val · s)) l} := by
  classical
  obtain ⟨d⟩ := E.ne
  have Ts : E.Supp (E.ar zs) {s | Fct (zs.map (E.val · s)) l} := by
    intro s s' a hs
    change Fct (zs.map (E.val · s')) l
    rw [← E.map_supp (le_refl (E.ar zs)) a]
    exact hs
  refine E.ae_of_not Ts fun hbad => ?_
  let Good : List (P) × ℕ → Prop := fun q => q.1.getLast? = some c ∧ Fct q.1 q.2 ∧
    E.AE {s | (q.1.map (E.val · s), q.2) ∈ S (E.val c s)}
  have step : ∀ q, Good q → ∃ q', Good q' ∧
      E.AE {s | rank (E.val c s) (q'.1.map (E.val · s), q'.2) <
        rank (E.val c s) (q.1.map (E.val · s), q.2)} := by
    intro q hq
    obtain ⟨ws, k⟩ := q
    obtain ⟨tp, fU, aeS⟩ := hq
    change ws.getLast? = some c at tp
    change Fct ws k at fU
    change E.AE {s | (ws.map (E.val · s), k) ∈ S (E.val c s)} at aeS
    obtain ⟨basicU, compU⟩ := fact_unfold tp fU
    have aeB := (basic_iff E ih ws k).mp basicU
    let N₁ := E.ar (c :: ws)
    let Uq : X → List Ω := fun s => choice (E.val c s) (ws.map (E.val · s), k)
    have Us : ∀ s s' : X, E.Agr N₁ s s' → Uq s = Uq s' := by
      intro s s' a
      have e1 : E.val c s = E.val c s' := E.val_supp (le_refl N₁) a (by simp)
      have e2 : ws.map (E.val · s) = ws.map (E.val · s') :=
        List.map_congr_left fun x hx => E.val_supp (le_refl N₁) a (by simp [hx])
      simp only [Uq, e1, e2]
    obtain ⟨n, hn⟩ := E.ae_nat_const (d := N₁) (fun s => (Uq s).length)
      fun s s' a => by rw [Us s s' a]
    let u : ℕ → P := fun j => E.ofFn N₁ (fun s => (Uq s).getD j d)
    let usU := (List.range n).map u
    have ulen : usU.length = n := by simp [usU]
    have uval : ∀ j, E.AE {s | E.val (u j) s = (Uq s).getD j d} := fun j =>
      E.val_ofFn fun s s' a => by rw [Us s s' a]
    let A : List (P) := c :: (ws ++ usU)
    have subW : ∀ x ∈ ws, x ∈ A := fun x hx => by simp [A, hx]
    have subU : ∀ x ∈ usU, x ∈ A := fun x hx => by simp [A, hx]
    let T₁ : Set X := {s | (ws.map (E.val · s), k) ∈ S (E.val c s) ∧
      Basic (BelowR Fct (E.val c s)) (E.val c s) (ws.map (E.val · s)) k ∧ (Uq s).length = n ∧
      Keeps A (E.val · s) ∧ ∀ j ∈ List.range n, E.val (u j) s = (Uq s).getD j d}
    have g1 : E.AE T₁ := by
      refine (aeS.inter (aeB.inter (hn.inter ((E.mono_ae A).inter (E.ae_list (List.range n)
        (fun j => {s | E.val (u j) s = (Uq s).getD j d}) fun j _ => uval j))))).mono ?_
      rintro s ⟨a, b, c, d, e⟩
      exact ⟨a, b, c, d, e⟩
    have p1 : ∀ s ∈ T₁, usU.map (E.val · s) = Uq s ∧ Suitable (ws.map (E.val · s)) k ∧
        ReqAt (ws.map (E.val · s)) k (Uq s) ∧
        ∀ ys, Answer (BelowR Fct (E.val c s)) (ws.map (E.val · s)) k (Uq s) ys →
          (fList (ws.map (E.val · s)) (Uq s) ys k, k + (Uq s).length) ∈ S (E.val c s) ∧
          rank (E.val c s) (fList (ws.map (E.val · s)) (Uq s) ys k, k + (Uq s).length) <
            rank (E.val c s) (ws.map (E.val · s), k) := by
      rintro s ⟨inS, bas, len, kp, ev⟩
      have sp := choice_spec inS bas
      exact ⟨map_ofList E u len ev, sp.1, sp.2.1, sp.2.2⟩
    obtain ⟨s₀, hs₀⟩ := g1.nonempty
    obtain ⟨e₀, suit₀, req₀, -⟩ := p1 s₀ hs₀
    have suit : Suitable ws k := by simpa [Suitable] using suit₀
    have req : ReqAt ws k usU := by
      rw [← e₀] at req₀
      exact (hs₀.2.2.2.1.reqAt subW subU k).mp req₀
    obtain ⟨ysU, ansU, factU⟩ := compU suit usU req
    obtain ⟨placeU, klU⟩ := (answer_iff _ _ _ _ _).mp ansU
    let A₂ : List (P) := c :: (ws ++ (usU ++ ysU))
    have sW : ∀ x ∈ ws, x ∈ A₂ := fun x hx => by simp [A₂, hx]
    have sY : ∀ x ∈ ysU, x ∈ A₂ := fun x hx => by simp [A₂, hx]
    have g2 : E.AE {s | s ∈ T₁ ∧ Keeps A₂ (E.val · s) ∧ ∀ j ∈ List.range n,
        BelowR Fct (E.val c s) ((kList ws usU ysU k j).map (E.val · s)) (k + j + 1)} := by
      refine (g1.inter ((E.mono_ae A₂).inter (E.ae_list (List.range n)
        (fun j => {s | BelowR Fct (E.val c s) ((kList ws usU ysU k j).map (E.val · s)) (k + j + 1)})
        fun j hj => ((below_los E ih).iff _ _).mp
          (klU j (by rw [ulen]; exact List.mem_range.mp hj))))).mono ?_
      rintro s ⟨a, b, c⟩
      exact ⟨a, b, c⟩
    have fin : E.AE {s | ((fList ws usU ysU k).map (E.val · s), k + usU.length) ∈ S (E.val c s) ∧
        rank (E.val c s) ((fList ws usU ysU k).map (E.val · s), k + usU.length) <
          rank (E.val c s) (ws.map (E.val · s), k)} := by
      refine g2.mono ?_
      rintro s ⟨h1, kp2, kl⟩
      obtain ⟨e, -, -, win⟩ := p1 s h1
      have len : (Uq s).length = n := h1.2.2.1
      have ans : Answer (BelowR Fct (E.val c s)) (ws.map (E.val · s)) k (Uq s)
          (ysU.map (E.val · s)) := by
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
    exact hs (fact_of_not_mem (top_map E top s) out)⟩
  let seq : ℕ → {q // Good q} := fun n =>
    Nat.rec ⟨(zs, l), g0⟩ (fun _ q => ⟨(step q.1 q.2).choose, (step q.1 q.2).choose_spec.1⟩) n
  have hseq : ∀ n, E.AE {s | rank (E.val c s) ((seq (n + 1)).1.1.map (E.val · s), (seq (n + 1)).1.2) <
      rank (E.val c s) ((seq n).1.1.map (E.val · s), (seq n).1.2)} :=
    fun n => (step (seq n).1 (seq n).2).choose_spec.2
  obtain ⟨s, hs⟩ := E.fusion _ hseq
  let g : ℕ → Ordinal.{u} := fun n => rank (E.val c s) ((seq n).1.1.map (E.val · s), (seq n).1.2)
  obtain ⟨m, ⟨n, rfl⟩, hm⟩ := wellFounded_lt.has_min (Set.range g) ⟨g 0, 0, rfl⟩
  exact hm (g (n + 1)) ⟨n + 1, rfl⟩ (hs n)

/-- **Łoś's theorem for the image system with completion.** -/
theorem los : ∀ (c : P) (zs : List (P)) (l : ℕ), zs.getLast? = some c →
    (Fct zs l ↔ E.AE {s | Fct (zs.map (E.val · s)) l}) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro zs l top
    exact ⟨fact_down E ih top, fact_up E ih top⟩

theorem los' (zs : List (P)) (l : ℕ) :
    Fct zs l ↔ E.AE {s | Fct (zs.map (E.val · s)) l} := by
  cases hlast : zs.getLast? with
  | none =>
    have e : zs = [] := List.getLast?_eq_none_iff.mp hlast
    subst e
    exact ⟨fun f => absurd f (not_fact_nil l), fun h => by
      obtain ⟨s, f⟩ := h.nonempty
      exact absurd f (not_fact_nil l)⟩
  | some c => exact los E c zs l hlast

/-- The values of an assignment at a sequence. -/
def vals (v : ℕ → P) (s : X) : ℕ → Ω := fun i => E.val (v i) s

theorem vals_push (p : P) (v : ℕ → P) (s : X) :
    vals E (push p v) s = push (E.val p s) (vals E v s) := by
  funext i
  cases i <;> rfl

/-- A bound for the arities of the first `n` values of an assignment. -/
def arv (v : ℕ → P) (n : ℕ) : D := E.ar ((List.range n).map v)

theorem vals_supp (v : ℕ → P) (n : ℕ) {s s' : X}
    (a : E.Agr (arv E v n) s s') : ∀ i < n, vals E v s i = vals E v s' i := fun i hi =>
  E.val_supp (le_refl _) a (List.mem_map_of_mem (List.mem_range.mpr hi))

theorem sat_supp (φ : Fm) (v : ℕ → P) :
    E.Supp (arv E v (bd φ)) {s | Sat φ (vals E v s)} := fun s s' a hs =>
  (sat_congr φ (vals_supp E v (bd φ) a)).mp hs

/-- **Łoś's theorem for first-order formulas over order and facts.** -/
theorem los_fm : ∀ (φ : Fm) (v : ℕ → P),
    Sat φ v ↔ E.AE {s | Sat φ (vals E v s)}
  | .lt i j, v => E.lt_iff_ae (v i) (v j)
  | .eq i j, v => E.eq_iff_ae (v i) (v j)
  | .fact I l, v => by
    have e : ∀ s : X, (I.map v).map (E.val · s) = I.map (vals E v s) := fun s => by
      rw [List.map_map]
      rfl
    change Fct (I.map v) l ↔ E.AE {s | Fct (I.map (vals E v s)) l}
    rw [los' E]
    simp only [e]
  | .neg φ, v => by
    change ¬ Sat φ v ↔ E.AE {s | Sat φ (vals E v s)}ᶜ
    rw [los_fm φ v]
    constructor
    · intro h
      rcases E.supp_dich (sat_supp E φ v) with a | a
      · exact absurd a h
      · exact a
    · intro h a
      exact a.not_compl h
  | .and φ ψ, v => by
    change Sat φ v ∧ Sat ψ v ↔ E.AE ({s | Sat φ (vals E v s)} ∩ {s | Sat ψ (vals E v s)})
    rw [los_fm φ v, los_fm ψ v]
    exact ⟨fun h => h.1.inter h.2, fun h => ⟨h.mono fun _ hs => hs.1, h.mono fun _ hs => hs.2⟩⟩
  | .ex φ, v => by
    classical
    obtain ⟨d⟩ := E.ne
    constructor
    · rintro ⟨p, hp⟩
      refine ((los_fm φ (push p v)).mp hp).mono fun s hs => ?_
      have hs' : Sat φ (vals E (push p v) s) := hs
      rw [vals_push E] at hs'
      exact ⟨E.val p s, hs'⟩
    · intro h
      let n := bd (Fm.ex φ)
      let N := arv E v n
      -- the truncated values
      let tr : X → ℕ → Ω := fun s i => if i < n then vals E v s i else d
      have trs : ∀ s s' : X, E.Agr N s s' → tr s = tr s' := by
        intro s s' a
        funext i
        by_cases hi : i < n
        · simp only [tr, if_pos hi]
          exact vals_supp E v n a i hi
        · simp only [tr, if_neg hi]
      have trc : ∀ (s : X) (x : Ω), Sat φ (push x (tr s)) ↔ Sat φ (push x (vals E v s)) := by
        intro s x
        refine sat_congr φ fun i hi => ?_
        cases i with
        | zero => rfl
        | succ k =>
          have hk : k < n := by simp only [n, bd]; omega
          simp only [push, tr, if_pos hk]
      let p : P := E.ofFn N fun s => wit φ d (tr s)
      have pv : E.AE {s | E.val p s = wit φ d (tr s)} :=
        E.val_ofFn fun s s' a => by rw [trs s s' a]
      refine ⟨p, (los_fm φ (push p v)).mpr ((h.inter pv).mono ?_)⟩
      rintro s ⟨⟨x, hx⟩, e⟩
      change Sat φ (vals E (push p v) s)
      rw [vals_push E, show E.val p s = wit φ d (tr s) from e]
      exact (trc s _).mp (wit_spec ⟨x, (trc s x).mpr hx⟩)


end LogicUnity.CrossRepo.GenLos

#print axioms LogicUnity.CrossRepo.GenLos.los'
#print axioms LogicUnity.CrossRepo.GenLos.los_fm
