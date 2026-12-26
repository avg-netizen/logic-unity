import LogicUnity.CrossRepo.RoadFoothillSub

/-!
# Nested collapses

`RoadFoothillPath` gives for each system D that keeps well-orders a collapse over each well-order X. Here the collapse itself, as an
operation on X, is made a system again.

* `nest D`: the constructors are the elements of the collapses over 0, 1, 2, … points in which all points occur. `nest_wf`: it keeps
  well-orders. So `nest (nest D)` and so on are defined, all have collapses (`exists_col`), and their sizes are unique (`type_unique`).
* `Nested`: the collapse of `nest D` over X, written out: two orders E₀ and E₁; E₁ is a collapse of D over the points of E₀, and E₀ is generated
  from X by one function ϑ : E₁ → E₀. ϑ(q) lies above all points of E₀ that occur in q, and q < q' gives ϑ(q) < ϑ(q') if the points in q
  lie below ϑ(q'). `Col.two`: every collapse of `nest D` has this form.
-/

namespace LogicUnity.FoothillSystems
open Set

section rel
variable {T : Type} {ar : T → ℕ} {D : Sys ar} {X X' X'' E E' E'' : Type} [LinearOrder X] [LinearOrder X'] [LinearOrder X''] [LinearOrder E] [LinearOrder E'] [LinearOrder E'']

/-- The same term over other points, `ρ` says which. -/
inductive Col.Rel (C : Col D X E) (C' : Col D X' E') (ρ : X → X' → Prop) : E → E' → Prop
  | pt (x x') : ρ x x' → Rel C C' ρ (C.at' x) (C'.at' x')
  | th (s : T) (v : Fin (ar s) → E) (hv : StrictMono v) (w : Fin (ar s) → E') (hw : StrictMono w) (h : ∀ i, Rel C C' ρ (v i) (w i)) :
      Rel C C' ρ (C.th ⟨s, v, hv⟩) (C'.th ⟨s, w, hw⟩)
/-- `x` occurs in the element. -/
inductive Col.Par (C : Col D X E) (x : X) : E → Prop
  | pt : Par C x (C.at' x)
  | th (p : Tm ar E) (i) : Par C x (p.v i) → Par C x (C.th p)

variable (C : Col D X E) (C' : Col D X' E') (C'' : Col D X'' E'')
theorem Col.at_ne {x p} : C.at' x ≠ C.th p := (C.at_th x p).ne

theorem Col.rel_lt {ρ : X → X' → Prop} (hρ : ∀ x x' y y', ρ x x' → ρ y y' → (x < y ↔ x' < y')) [WellFoundedLT E] :
    ∀ a b : E, ∀ a' b' : E', C.Rel C' ρ a a' → C.Rel C' ρ b b' → (a < b ↔ a' < b') ∧ (b < a ↔ b' < a') := by
  intro a
  induction a using WellFoundedLT.induction with
  | ind a iha =>
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ihb =>
  intro a' b' ha hb
  cases ha with
  | pt x x' hx =>
    cases hb with
    | pt y y' hy => exact ⟨C.at_lt.lt_iff_lt.trans ((hρ _ _ _ _ hx hy).trans C'.at_lt.lt_iff_lt.symm), C.at_lt.lt_iff_lt.trans ((hρ _ _ _ _ hy hx).trans C'.at_lt.lt_iff_lt.symm)⟩
    | th s v hv w hw h => exact ⟨iff_of_true (C.at_th _ _) (C'.at_th _ _), iff_of_false (C.at_th _ _).asymm (C'.at_th _ _).asymm⟩
  | th s v hv w hw h =>
    cases hb with
    | pt y => exact ⟨iff_of_false (C.at_th _ _).asymm (C'.at_th _ _).asymm, iff_of_true (C.at_th _ _) (C'.at_th _ _)⟩
    | th s1 v1 hv1 w1 hw1 h1 =>
      have pp : ∀ i j, (v i < v1 j ↔ w i < w1 j) ∧ (v1 j < v i ↔ w1 j < w i) := fun i j => iha _ (C.arg ⟨s, v, hv⟩ i) _ _ _ (h i) (h1 j)
      have p1 : ∀ i, (v i < C.th ⟨s1, v1, hv1⟩ ↔ w i < C'.th ⟨s1, w1, hw1⟩) ∧ (C.th ⟨s1, v1, hv1⟩ < v i ↔ C'.th ⟨s1, w1, hw1⟩ < w i) := fun i =>
        iha _ (C.arg ⟨s, v, hv⟩ i) _ _ _ (h i) (.th s1 v1 hv1 w1 hw1 h1)
      have p2 : ∀ j, (C.th ⟨s, v, hv⟩ < v1 j ↔ C'.th ⟨s, w, hw⟩ < w1 j) ∧ (v1 j < C.th ⟨s, v, hv⟩ ↔ w1 j < C'.th ⟨s, w, hw⟩) := fun j =>
        ihb _ (C.arg ⟨s1, v1, hv1⟩ j) _ _ (.th s v hv w hw h) (h1 j)
      constructor
      · rw [C.lt_iff, C'.lt_iff]
        refine or_congr (and_congr (D.pattern hv hv1 hw hw1 (fun i j => (pp i j).1) fun i j => (pp i j).2) (forall_congr' fun i => (p1 i).1)) (exists_congr fun j => ?_)
        rw [← not_lt, ← not_lt]; exact not_congr (p2 j).2
      · rw [C.lt_iff, C'.lt_iff]
        refine or_congr (and_congr (D.pattern hv1 hv hw1 hw (fun j i => (pp i j).2) fun j i => (pp i j).1) (forall_congr' fun j => (p2 j).2)) (exists_congr fun i => ?_)
        rw [← not_lt, ← not_lt]; exact not_congr (p1 i).1

variable {C C' C''}
theorem Col.Rel.mono {ρ σ : X → X' → Prop} (h : ∀ x y, ρ x y → σ x y) {a b} (r : C.Rel C' ρ a b) : C.Rel C' σ a b := by
  induction r with
  | pt x x' hx => exact .pt _ _ (h _ _ hx)
  | th s v hv w hw _ ih => exact .th s v hv w hw ih
/-- Two copies of one element are related to each other. -/
theorem Col.Rel.comp {ρ : X → X' → Prop} {σ : X → X'' → Prop} {a b} (r : C.Rel C' ρ a b) :
    ∀ {c}, C.Rel C'' σ a c → C'.Rel C'' (fun y z => ∃ x, ρ x y ∧ σ x z) b c := by
  induction r with
  | pt x x' hx =>
    intro c g
    generalize e : C.at' x = a at g
    cases g with
    | pt y y' hy => obtain rfl := C.at_lt.injective e; exact .pt _ _ ⟨_, hx, hy⟩
    | th => exact absurd e C.at_ne
  | th s v hv w hw _ ih =>
    intro c g
    generalize e : C.th ⟨s, v, hv⟩ = a at g
    cases g with
    | pt y y' hy => exact absurd e.symm C.at_ne
    | th s' v' hv' w' hw' h' =>
      cases C.th_inj e
      exact .th _ _ hw _ hw' fun i => ih i (h' i)
theorem Col.Rel.par {ρ : X → X' → Prop} {a b} (r : C.Rel C' ρ a b) : ∀ {y}, C'.Par y b → ∃ x, C.Par x a ∧ ρ x y := by
  induction r with
  | pt x x' hx =>
    intro y h
    generalize e : C'.at' x' = b at h
    cases h with
    | pt => obtain rfl := C'.at_lt.injective e; exact ⟨x, .pt, hx⟩
    | th => exact absurd e C'.at_ne
  | th s v hv w hw _ ih =>
    intro y h
    generalize e : C'.th ⟨s, w, hw⟩ = b at h
    cases h with
    | pt => exact absurd e.symm C'.at_ne
    | th p i h => cases C'.th_inj e; obtain ⟨x, h1, h2⟩ := ih i h; exact ⟨x, .th ⟨s, v, hv⟩ i h1, h2⟩
theorem Col.Rel.symm {ρ : X → X' → Prop} {a b} (r : C.Rel C' ρ a b) : C'.Rel C (fun y x => ρ x y) b a := by
  induction r with
  | pt x x' hx => exact .pt _ _ hx
  | th s v hv w hw _ ih => exact .th s w hw v hv ih
theorem graph_lt {f : X → X'} (hf : StrictMono f) : ∀ x x' y y', f x = x' → f y = y' → (x < y ↔ x' < y') := by
  rintro x _ y _ rfl rfl; exact hf.lt_iff_lt.symm
variable (C C')
theorem Col.push [WellFoundedLT E] {f : X → X'} (hf : StrictMono f) : ∀ e, ∃ e', C.Rel C' (fun x y => f x = y) e e' :=
  C.gen {e | ∃ e', C.Rel C' (fun x y => f x = y) e e'} (fun x => ⟨_, .pt x _ rfl⟩) fun p hp => by
    choose w hw using hp
    exact ⟨_, .th p.t p.v p.sm w (fun i j l => ((C.rel_lt C' (graph_lt hf) _ _ _ _ (hw i) (hw j)).1).1 (p.sm l)) hw⟩
theorem Col.pull [WellFoundedLT E'] {f : X → X'} (hf : StrictMono f) : ∀ e', (∀ y, C'.Par y e' → y ∈ range f) → ∃ e, C.Rel C' (fun x y => f x = y) e e' :=
  C'.gen {e' | (∀ y, C'.Par y e' → y ∈ range f) → ∃ e, C.Rel C' (fun x y => f x = y) e e'}
    (fun x h => by obtain ⟨y, rfl⟩ := h x .pt; exact ⟨_, .pt y _ rfl⟩) fun p hp h => by
    choose w hw using fun i => hp i fun y hy => h y (.th p i hy)
    exact ⟨_, .th p.t w (fun i j l => ((C'.rel_lt C (fun x x' y y' h h' => (graph_lt hf _ _ _ _ h h').symm) _ _ _ _ (hw i).symm (hw j).symm).1).1 (p.sm l)) p.v p.sm hw⟩
theorem Col.par_fin : ∀ e, {x | C.Par x e}.Finite :=
  C.gen {e | {x | C.Par x e}.Finite} (fun x => (finite_singleton x).subset fun y h => by
    change C.Par y _ at h
    generalize e : C.at' x = b at h
    cases h with
    | pt => exact (C.at_lt.injective e).symm
    | th => exact absurd e C.at_ne) fun p hp => (finite_iUnion hp).subset fun y h => by
    change C.Par y _ at h
    generalize e : C.th p = b at h
    cases h with
    | pt => exact absurd e.symm C.at_ne
    | th q i h => cases C.th_inj e; exact mem_iUnion.2 ⟨i, h⟩
end rel

section nest
variable {T : Type} {ar : T → ℕ} (D : Sys ar) (hD : ∀ (Y : Type) [LinearOrder Y] [WellFoundedLT Y], D.Wf Y)
/-- A collapse of D over n points. -/
def Fc (n : ℕ) : Type := (exists_col D hD (Fin n)).choose
noncomputable instance (n : ℕ) : LinearOrder (Fc D hD n) := (exists_col D hD (Fin n)).choose_spec.choose
noncomputable def fc (n : ℕ) : Col D (Fin n) (Fc D hD n) := (exists_col D hD (Fin n)).choose_spec.choose_spec.some
instance (n : ℕ) : WellFoundedLT (Fc D hD n) := (fc D hD n).wf hD
/-- The constructors of the nested system: elements over n points in which all n occur. -/
def NT : Type := Σ n, {e : Fc D hD n // ∀ i, (fc D hD n).Par i e}
abbrev nar : NT D hD → ℕ := fun t => t.1
variable {D hD}
variable {X Z E : Type} [LinearOrder X] [LinearOrder Z] [LinearOrder E]
/-- `e` is the element of the collapse over Z that the constructor of `p` gives with the points `a`. -/
def Is (C : Col D Z E) (t : NT D hD) (a : Fin t.1 → Z) (e : E) : Prop := (fc D hD t.1).Rel C (fun i z => a i = z) t.2.1 e
def Pat (p q : Tm (nar D hD) X) (a : Fin p.t.1 → Z) (b : Fin q.t.1 → Z) : Prop := ∀ i j, (p.v i < q.v j ↔ a i < b j) ∧ (q.v j < p.v i ↔ b j < a i)
def nlt (X : Type) [LinearOrder X] (p q : Tm (nar D hD) X) : Prop :=
  ∃ (N : ℕ) (a : Fin p.t.1 → Fin N) (b : Fin q.t.1 → Fin N), StrictMono a ∧ StrictMono b ∧ Pat p q a b ∧
    ∃ x y, Is (fc D hD N) p.t a x ∧ Is (fc D hD N) q.t b y ∧ x < y

theorem ex_is (C : Col D Z E) (t : NT D hD) {a : Fin t.1 → Z} (ha : StrictMono a) : ∃ e, Is C t a e := (fc D hD t.1).push C ha _
/-- The comparison depends only on how the points lie to each other. -/
theorem is_lt {Z' E' : Type} [LinearOrder Z'] [LinearOrder E'] [WellFoundedLT E] {C : Col D Z E} {C' : Col D Z' E'} {p q : Tm (nar D hD) X} {a b} {a' b'} (ha : StrictMono a) (hb : StrictMono b)
    (ha' : StrictMono a') (hb' : StrictMono b') (h : Pat p q a b) (h' : Pat p q a' b') {x y x' y'} (hx : Is C p.t a x) (hy : Is C q.t b y) (hx' : Is C' p.t a' x') (hy' : Is C' q.t b' y') :
    x < y ↔ x' < y' := by
  let ρ : Z → Z' → Prop := fun z z' => (∃ i, a i = z ∧ a' i = z') ∨ ∃ j, b j = z ∧ b' j = z'
  refine (C.rel_lt C' (ρ := ρ) ?_ _ _ _ _ ((hx.comp hx').mono fun _ _ h => .inl h) ((hy.comp hy').mono fun _ _ h => .inr h)).1
  rintro _ _ _ _ (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩)
  · rw [ha.lt_iff_lt, ha'.lt_iff_lt]
  · exact ((h i j).1).symm.trans (h' i j).1
  · exact ((h j i).2).symm.trans (h' j i).2
  · rw [hb.lt_iff_lt, hb'.lt_iff_lt]
theorem pat_comp {p q : Tm (nar D hD) X} {a : Fin p.t.1 → Z} {b : Fin q.t.1 → Z} {f : Z → X} (hf : StrictMono f) (ha : ∀ i, f (a i) = p.v i) (hb : ∀ i, f (b i) = q.v i) : Pat p q a b :=
  fun i j => by rw [← ha, ← hb, hf.lt_iff_lt, hf.lt_iff_lt]; exact ⟨Iff.rfl, Iff.rfl⟩
/-- Finitely many points of X are the image of some Fin N. -/
theorem fin_cover (S : Set X) (hS : S.Finite) : ∃ (N : ℕ) (f : Fin N → X), StrictMono f ∧ range f = S := by
  refine ⟨hS.toFinset.card, fun i => (hS.toFinset.orderIsoOfFin rfl i).1, fun i j l => (hS.toFinset.orderIsoOfFin rfl).strictMono l, ?_⟩
  ext x; constructor
  · rintro ⟨i, rfl⟩; exact hS.mem_toFinset.1 (hS.toFinset.orderIsoOfFin rfl i).2
  · exact fun h => ⟨(hS.toFinset.orderIsoOfFin rfl).symm ⟨x, hS.mem_toFinset.2 h⟩, by simp⟩
theorem lift_pt {N} {f : Fin N → X} (hf : StrictMono f) {n} {v : Fin n → X} (hv : StrictMono v) (h : ∀ i, v i ∈ range f) : ∃ a : Fin n → Fin N, StrictMono a ∧ ∀ i, f (a i) = v i := by
  choose a ha using h
  exact ⟨a, fun i j l => hf.lt_iff_lt.1 (by rw [ha, ha]; exact hv l), ha⟩
/-- Any place for comparison will do. -/
theorem nlt_iff [WellFoundedLT E] (C : Col D Z E) {p q : Tm (nar D hD) X} {a b} (ha : StrictMono a) (hb : StrictMono b) (h : Pat p q a b) {x y} (hx : Is C p.t a x) (hy : Is C q.t b y) :
    nlt X p q ↔ x < y := by
  constructor
  · rintro ⟨N, a', b', ha', hb', h', x', y', hx', hy', l⟩
    exact (is_lt ha hb ha' hb' h h' hx hy hx' hy').2 l
  · intro l
    obtain ⟨N, f, hf, hr⟩ := fin_cover (range p.v ∪ range q.v) ((finite_range _).union (finite_range _))
    obtain ⟨a', ha', ea⟩ := lift_pt hf p.sm fun i => hr ▸ .inl ⟨i, rfl⟩
    obtain ⟨b', hb', eb⟩ := lift_pt hf q.sm fun i => hr ▸ .inr ⟨i, rfl⟩
    obtain ⟨x', hx'⟩ := ex_is (fc D hD N) p.t ha'
    obtain ⟨y', hy'⟩ := ex_is (fc D hD N) q.t hb'
    exact ⟨N, a', b', ha', hb', pat_comp hf ea eb, x', y', hx', hy', (is_lt ha hb ha' hb' h (pat_comp hf ea eb) hx hy hx' hy').1 l⟩
theorem is_inj [WellFoundedLT E] (C : Col D Z E) {p q : Tm (nar D hD) X} {a b} (ha : StrictMono a) (hb : StrictMono b) (h : Pat p q a b) {x} (hx : Is C p.t a x) (hy : Is C q.t b x) : p = q := by
  have r : range a = range b := by
    have key : ∀ {t : NT D hD} {a : Fin t.1 → Z}, Is C t a x → range a = {z | C.Par z x} := fun {t a} h => by
      ext z; constructor
      · rintro ⟨i, rfl⟩
        obtain ⟨y, h1, h2⟩ := h.symm.par (t.2.2 i)
        exact h2 ▸ h1
      · intro hz; obtain ⟨i, -, h2⟩ := h.par hz; exact ⟨i, h2⟩
    rw [key hx, key hy]
  obtain ⟨⟨n, e, he⟩, v, hv⟩ := p; obtain ⟨⟨m, e', he'⟩, w, hw⟩ := q
  have nm : n = m := by
    have := congrArg Set.ncard r
    rwa [← image_univ, ← image_univ, ncard_image_of_injective _ ha.injective, ncard_image_of_injective _ hb.injective, ncard_univ, ncard_univ, Nat.card_fin, Nat.card_fin] at this
  subst nm
  obtain rfl : a = b := (ha.range_inj hb).1 r
  have e1 : e = e' := by
    have k := (fc D hD n).rel_lt C (graph_lt ha) e e' x x hx hy
    exact le_antisymm (not_lt.1 fun l => lt_irrefl _ (k.2.1 l)) (not_lt.1 fun l => lt_irrefl _ (k.1.1 l))
  subst e1
  have : v = w := funext fun i => le_antisymm (not_lt.1 fun l => lt_irrefl _ ((h i i).2.1 l)) (not_lt.1 fun l => lt_irrefl _ ((h i i).1.1 l))
  subst this; rfl
theorem place (p q r : Tm (nar D hD) X) : ∃ (N : ℕ) (a : Fin p.t.1 → Fin N) (b : Fin q.t.1 → Fin N) (c : Fin r.t.1 → Fin N), StrictMono a ∧ StrictMono b ∧ StrictMono c ∧ Pat p q a b ∧ Pat q r b c ∧ Pat p r a c := by
  obtain ⟨N, f, hf, hr⟩ := fin_cover (range p.v ∪ range q.v ∪ range r.v) (((finite_range _).union (finite_range _)).union (finite_range _))
  obtain ⟨a, ha, ea⟩ := lift_pt hf p.sm fun i => hr ▸ .inl (.inl ⟨i, rfl⟩)
  obtain ⟨b, hb, eb⟩ := lift_pt hf q.sm fun i => hr ▸ .inl (.inr ⟨i, rfl⟩)
  obtain ⟨c, hc, ec⟩ := lift_pt hf r.sm fun i => hr ▸ .inr ⟨i, rfl⟩
  exact ⟨N, a, b, c, ha, hb, hc, pat_comp hf ea eb, pat_comp hf eb ec, pat_comp hf ea ec⟩

variable (D hD)
/-- **The collapse of D is a system again.** -/
def nest : Sys (nar D hD) where
  lt X := nlt X
  nat X Y _ _ f hf p q := by
    have e : ∀ {N} {a : Fin p.t.1 → Fin N} {b : Fin q.t.1 → Fin N}, Pat p q a b ↔ Pat (p.map f hf) (q.map f hf) a b := fun {N a b} =>
      forall_congr' fun i => forall_congr' fun j => by
        show (_ ↔ _) ∧ (_ ↔ _) ↔ ((f _ < f _ ↔ _) ∧ (f _ < f _ ↔ _))
        rw [hf.lt_iff_lt, hf.lt_iff_lt]
    exact exists_congr fun N => exists_congr fun a => exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => e
  tr X _ p q r h g := by
    obtain ⟨N, a, b, c, ha, hb, hc, h1, h2, h3⟩ := place p q r
    obtain ⟨x, hx⟩ := ex_is (fc D hD N) p.t ha
    obtain ⟨y, hy⟩ := ex_is (fc D hD N) q.t hb
    obtain ⟨z, hz⟩ := ex_is (fc D hD N) r.t hc
    exact (nlt_iff _ ha hc h3 hx hz).2 (((nlt_iff _ ha hb h1 hx hy).1 h).trans ((nlt_iff _ hb hc h2 hy hz).1 g))
  irr X _ p h := by
    obtain ⟨x, hx⟩ := ex_is (fc D hD p.t.1) p.t strictMono_id
    exact lt_irrefl _ ((nlt_iff _ strictMono_id strictMono_id (fun i j => by rw [p.sm.lt_iff_lt, p.sm.lt_iff_lt]; exact ⟨Iff.rfl, Iff.rfl⟩) hx hx).1 h)
  tot X _ p q := by
    obtain ⟨N, a, b, c, ha, hb, hc, h1, h2, h3⟩ := place p q p
    obtain ⟨x, hx⟩ := ex_is (fc D hD N) p.t ha
    obtain ⟨y, hy⟩ := ex_is (fc D hD N) q.t hb
    rcases lt_trichotomy x y with l | rfl | l
    · exact .inl ((nlt_iff _ ha hb h1 hx hy).2 l)
    · exact .inr (.inl (is_inj _ ha hb h1 hx hy))
    · exact .inr (.inr ((nlt_iff _ hb ha (fun i j => (h1 j i).symm) hy hx).2 l))

theorem pat_self (p q : Tm (nar D hD) X) : Pat p q p.v q.v := fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
/-- **It keeps well-orders.** So it can be nested once more. -/
theorem nest_wf (X : Type) [LinearOrder X] [WellFoundedLT X] : (nest D hD).Wf X := by
  obtain ⟨E, _, ⟨C⟩⟩ := exists_col D hD X
  haveI := C.wf hD
  choose f hf using fun p : Tm (nar D hD) X => ex_is C p.t p.sm
  exact Subrelation.wf (r := InvImage (· < ·) f) (fun {p q} l => (nlt_iff C p.sm q.sm (pat_self D hD p q) (hf p) (hf q)).1 l) (InvImage.wf _ wellFounded_lt)
end nest

/-- **A collapse of the collapse of D over X, written out.** -/
structure Nested {T : Type} {ar : T → ℕ} (D : Sys ar) (X E₀ E₁ : Type) [LinearOrder X] [LinearOrder E₀] [LinearOrder E₁] where
  C : Col D E₀ E₁
  pt : X → E₀
  th : E₁ → E₀
  pt_lt : StrictMono pt
  pt_th : ∀ x q, pt x < th q
  arg : ∀ q e, C.Par e q → e < th q
  th_lt : ∀ q q', q < q' → (∀ e, C.Par e q → e < th q') → th q < th q'
  gen : ∀ S : Set E₀, (∀ x, pt x ∈ S) → (∀ q, (∀ e, C.Par e q → e ∈ S) → th q ∈ S) → ∀ e, e ∈ S

/-- Every collapse of `nest D` has this form. -/
theorem Col.two {T : Type} {ar : T → ℕ} {D : Sys ar} {hD : ∀ (Y : Type) [LinearOrder Y] [WellFoundedLT Y], D.Wf Y} {X E₀ : Type} [LinearOrder X] [LinearOrder E₀] [WellFoundedLT E₀]
    (K : Col (nest D hD) X E₀) : ∃ (E₁ : Type) (_ : LinearOrder E₁) (_ : WellFoundedLT E₁), Nonempty (Nested D X E₀ E₁) := by
  obtain ⟨E₁, _, ⟨C⟩⟩ := exists_col D hD E₀
  haveI := C.wf hD
  have ex : ∀ q : E₁, ∃ p : Tm (nar D hD) E₀, Is C p.t p.v q ∧ ∀ e, C.Par e q ↔ e ∈ range p.v := fun q => by
    obtain ⟨N, f, hf, hr⟩ := fin_cover {e | C.Par e q} (C.par_fin q)
    obtain ⟨e, he⟩ := (fc D hD N).pull C hf q fun y hy => by rw [hr]; exact hy
    refine ⟨⟨⟨N, e, fun i => ?_⟩, f, hf⟩, he, fun e => by change _ ↔ e ∈ range f; rw [hr]; rfl⟩
    have : C.Par (f i) q := by have : f i ∈ range f := ⟨i, rfl⟩; rw [hr] at this; exact this
    obtain ⟨j, h1, h2⟩ := he.par this
    exact hf.injective h2 ▸ h1
  choose g hg gr using ex
  refine ⟨E₁, inferInstance, inferInstance, ⟨{
    C := C
    pt := K.at'
    th := fun q => K.th (g q)
    pt_lt := K.at_lt
    pt_th := fun x q => K.at_th x _
    arg := fun q e h => by obtain ⟨i, rfl⟩ := (gr q e).1 h; exact K.arg _ i
    th_lt := fun q q' l h => K.th_lt _ _ ((nlt_iff C (g q).sm (g q').sm (pat_self D hD _ _) (hg q) (hg q')).2 l) fun i => h _ ((gr q _).2 ⟨i, rfl⟩)
    gen := fun S h1 h2 => K.gen S h1 fun p hp => ?_ }⟩⟩
  obtain ⟨q, hq⟩ := ex_is C p.t p.sm
  obtain rfl : g q = p := is_inj C (g q).sm p.sm (pat_self D hD _ _) (hg q) hq
  exact h2 q fun e he => by obtain ⟨i, rfl⟩ := (gr q e).1 he; exact hp i

end LogicUnity.FoothillSystems
