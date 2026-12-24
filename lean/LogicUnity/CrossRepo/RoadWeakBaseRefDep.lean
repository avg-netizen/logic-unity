import LogicUnity.CrossRepo.RoadWeakBaseRefOne

/-!
# WEAK BASE: ξ ↦ β + ξ: how the finite list depends on the well-order

In `RebAt D L B m` the list T for a set Θ of types may depend on the well-order X = (D, L) and on β = B. `Srv D L B m Θ T`: the list T serves for this world.

* `typB_sub`: types do not change if the well-order is made larger. X′ ⊆ X may be any subset that contains the exponents of β.
* **`srv_ini`**: if X′ is an initial segment of X that contains the exponents of β, a list for X serves for X′, too. The hypothesis `LeaAt` (each pattern has a least copy over X) follows from BΣ⁰₂, and holds for β with a standard number of terms.
* **`no_common`**: in general there is no common list, for one β = ω^b and one point. X = {b} and X′ = ω, b = 2, Θ = {type of β, type of ω + 1}: over X the point β is minimal; over X′ it is not, because ω + 1 is below β. So the gaps between the exponents of β matter.

The argument is that of the second reader (note `audit-combined-12`).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ref
open LogicUnity.CrossRepo.WeakBase Res Rea Reb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **The finite list T serves for the set Θ of types** in the world (D, L), for ξ ↦ B + ξ and m points. -/
def Srv (D L : Set 𝔐.N) (B m : 𝔐.N) (Θ : Set 𝔐.N) (T : 𝔐.N) : Prop := (∀ a, a < len T → ent T a ∈ Θ) ∧
  (∀ ρ, MinB D L B m Θ ρ ↔ ∃ a, a < len T ∧ LeaT D L B m (ent T a) ρ) ∧ ∀ s, Pts D L m s → TypInB D L B Θ s → ∃ a, a < len T ∧ ∃ ρ, LeaT D L B m (ent T a) ρ ∧ Abv L m ρ s
theorem rebAt_iff {D L : Set 𝔐.N} {B m : 𝔐.N} : RebAt D L B m ↔ ∀ Θ, Θ ∈ 𝔐.sets → ∃ T, Srv D L B m Θ T := Iff.rfl

section
variable {D D' L : Set 𝔐.N} (l : Lin D L) (hD' : D' ∈ 𝔐.sets) (sub : ∀ x, x ∈ D' → x ∈ D)
include sub
theorem pw_sub {x : 𝔐.N} (h : x ∈ Pw D' L) : x ∈ Pw D L := ⟨h.1, fun i hi => sub _ (h.2.1 i hi), h.2.2⟩
theorem pts_sub {m s : 𝔐.N} (h : Pts D' L m s) : Pts D L m s := ⟨h.1, h.2.1, fun i hi => pw_sub sub (h.2.2 i hi)⟩
omit sub
theorem pw_back {x : 𝔐.N} (h : x ∈ Pw D L) (k : ∀ i, i < len x → ent x i ∈ D') : x ∈ Pw D' L := ⟨h.1, k, h.2.2⟩
/-- The second summand of a name over X′ is over X′. -/
theorem add_back {x d z : 𝔐.N} (hd : d ∈ Pw D L) (hz : z ∈ Pw D' L) (a : AddR L x d z) : d ∈ Pw D' L := by
  obtain ⟨c, -, -, c2, c3⟩ := add_tail a hd.1
  exact pw_back hd fun i hi => by rw [c3 i hi]; exact hz.2.1 _ (c2 ▸ add_lt_add_right hi c)
include sub
theorem eas_sub {x x' y y' : 𝔐.N} (hx : x' ∈ Pw D' L) (hy : y' ∈ Pw D' L) : EasR D' L x x' y y' ↔ EasR D L x x' y y' :=
  ⟨fun ⟨d, e, d1, e1, a, b, c⟩ => ⟨d, e, pw_sub sub d1, pw_sub sub e1, a, b, c⟩, fun ⟨d, e, d1, e1, a, b, c⟩ => ⟨d, e, add_back d1 hx a, add_back e1 hy b, a, b, c⟩⟩
theorem tig_sub {x y : 𝔐.N} (hy : y ∈ Pw D' L) : TigR D' L x y ↔ TigR D L x y :=
  ⟨fun ⟨e, h, k, a⟩ => ⟨e, pw_sub sub h, k, a⟩, fun ⟨e, h, k, a⟩ => ⟨e, add_back h hy a, k, a⟩⟩
theorem val_sub {B y : 𝔐.N} (hy : y ∈ Pw D' L) : ValR D' L B y ↔ ValR D L B y :=
  ⟨fun ⟨z, h, a⟩ => ⟨z, pw_sub sub h, a⟩, fun ⟨z, h, a⟩ => ⟨z, add_back h hy a, a⟩⟩
/-- Data do not change. -/
theorem dat_sub {B P y : 𝔐.N} (hy : ∀ p, p < len y → ent y p ∈ Pw D' L) : DatB D' L B P y ↔ DatB D L B P y := by
  have F (f : 𝔐.N) : FctB D' L B y f ↔ FctB D L B y f := by
    unfold FctB
    refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr Iff.rfl ?_)))
    · exact exists_congr fun p => and_congr_right fun _ => exists_congr fun p' => and_congr_right fun hp' => exists_congr fun q => and_congr_right fun _ => exists_congr fun q' => and_congr_right fun hq' => and_congr_right fun _ => and_congr_right fun _ => eas_sub sub (hy p' hp') (hy q' hq')
    · exact exists_congr fun p => and_congr_right fun _ => exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => and_congr_right fun _ => tig_sub sub (hy q hq)
    · exact exists_congr fun q => and_congr_right fun hq => and_congr_right fun _ => val_sub sub (hy q hq)
  unfold DatB; simp only [F]
include l hD'
/-- Closed sets do not change. -/
theorem closed_sub {B y : 𝔐.N} (hB : B ∈ Pw D' L) (hy : ∀ p, p < len y → ent y p ∈ Pw D' L) : ClosedB D' L B y ↔ ClosedB D L B y := by
  have l' := l.sub hD' sub
  rw [closed_iff l' hB, closed_iff l (pw_sub sub hB)]
  exact and_congr_left fun _ => ⟨fun h => ⟨h.seq, h.len, fun i hi => pw_sub sub (hy i hi), h.inc⟩, fun h => ⟨h.seq, h.len, hy, h.inc⟩⟩
/-- **Types do not change if the well-order is made larger.** -/
theorem typB_sub {B m s t : 𝔐.N} (hB : B ∈ Pw D' L) (hs : Pts D' L m s) : TypB D' L B s t ↔ TypB D L B s t := by
  have l' := l.sub hD' sub
  have hB' := pw_sub sub hB
  have hs' := pts_sub sub hs
  have key {t : 𝔐.N} (h : TypB D L B s t) : TypB D' L B s t := by
    obtain ⟨y, ⟨⟨y1, y2⟩, y3⟩, h1, h2, h3⟩ := h
    obtain ⟨z, z1, z2, z3⟩ := own_sup l hB' hs'
    have hy (p : 𝔐.N) (hp : p < len y) : ent y p ∈ Pw D' L := by
      obtain ⟨q, hq, e⟩ := y3 z z1 z2 p hp
      refine pw_back (y1.tup.dom p hp) fun j hj => ?_
      rw [← e] at hj ⊢
      obtain ⟨i, hi, k, hk, e'⟩ := z3 q hq j hj
      rw [← e']; exact (hs.2.2 i hi).2.1 k hk
    exact ⟨y, ⟨⟨(closed_sub l hD' sub hB hy).mpr y1, y2⟩, fun y' k1 k2 => y3 y' ((closed_sub l hD' sub hB k1.tup.dom).mp k1) k2⟩, h1, (dat_sub sub hy).mpr h2, h3⟩
  refine ⟨fun h => ?_, key⟩
  obtain ⟨t', h'⟩ := typB_ex l hB' hs'
  exact typB_uniq l' h (key h') ▸ h'
end

/-- **A list for X serves for each initial segment that contains the exponents of β.** -/
theorem srv_ini {D D' L : Set 𝔐.N} (w : WO D L) (hD' : D' ∈ 𝔐.sets) (sub : ∀ x, x ∈ D' → x ∈ D) (ini : ∀ x y, x ∈ D → y ∈ D' → Less L x y → x ∈ D') {B : 𝔐.N} (hB : B ∈ Pw D' L)
    (H : ∀ y, ClosedB D L B y → ∃ c, LeastB D L B y c) {m T : 𝔐.N} {Θ : Set 𝔐.N} (S : Srv D L B m Θ T) : Srv D' L B m Θ T := by
  have l := w.toLin
  have l' := l.sub hD' sub
  have hB' := pw_sub sub hB
  have ty {s t : 𝔐.N} (hs : Pts D' L m s) : TypB D' L B s t ↔ TypB D L B s t := typB_sub l hD' sub hB hs
  have tyin {s : 𝔐.N} (hs : Pts D' L m s) : TypInB D' L B Θ s ↔ TypInB D L B Θ s := exists_congr fun _ => and_congr_right fun _ => ty hs
  -- what is below a tuple over X′ is over X′
  have dn {r s : 𝔐.N} (hr : Pts D L m r) (hs : Pts D' L m s) (a : Abv L m r s) : Pts D' L m r := by
    refine ⟨hr.1, hr.2.1, fun i hi => pw_back (hr.2.2 i hi) fun k hk => ?_⟩
    have pr := hr.2.2 i hi; have ps := hs.2.2 i hi
    have r0 := _root_.zero_le.trans_lt hk
    have s0 : 0 < len (ent s i) := pos_iff_ne_zero.mpr fun e => a i hi ⟨0, r0, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), .inl e.symm⟩
    have h0 : ¬ Less L (ent (ent s i) 0) (ent (ent r i) 0) := fun q => a i hi ⟨0, r0, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), .inr ⟨s0, q⟩⟩
    have hk0 := pw_le l pr hk _root_.zero_le
    have e0 := ps.2.1 0 s0
    have d0 := pr.2.1 0 r0; have dk := pr.2.1 k hk
    rcases l.tot _ _ dk (sub _ e0) with q | q | q
    · exact ini _ _ dk e0 q
    · exact q ▸ e0
    · exact absurd (lt_le l (sub _ e0) dk d0 q hk0) h0
  have lb {t ρ : 𝔐.N} (hρ : Pts D' L m ρ) (h : LeaT D L B m t ρ) : LeaT D' L B m t ρ := ⟨⟨hρ, (ty hρ).mpr h.1.2⟩, fun s hs k => h.2 s (pts_sub sub hs) ((ty hs).mp k)⟩
  obtain ⟨S1, S2, S3⟩ := S
  refine ⟨S1, fun ρ => ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ?_⟩, fun s hs k => ?_⟩
  · have hρ := h.1.1
    obtain ⟨a, ha, k⟩ := (S2 ρ).mp ⟨⟨pts_sub sub hρ, (tyin hρ).mp h.1.2⟩, fun s hs k q => by
      have hs' := dn hs hρ q
      exact h.2 s hs' ((tyin hs').mpr k) q⟩
    exact ⟨a, ha, lb hρ k⟩
  · have hρ := h.1.1
    obtain ⟨r, k⟩ := leaT_ex l hB' H (pts_sub sub hρ) ((ty hρ).mp h.1.2)
    have hr := dn k.1.1 hρ (k.2 ρ (pts_sub sub hρ) ((ty hρ).mp h.1.2))
    obtain rfl := abv_anti l' hr hρ (k.2 ρ (pts_sub sub hρ) ((ty hρ).mp h.1.2)) (h.2 r hr ((ty hr).mpr k.1.2))
    have M := (S2 r).mpr ⟨a, ha, k⟩
    exact ⟨⟨hρ, (tyin hρ).mpr M.1.2⟩, fun s hs k q => M.2 s (pts_sub sub hs) ((tyin hs).mp k) q⟩
  · obtain ⟨a, ha, ρ, k1, k2⟩ := S3 s (pts_sub sub hs) ((tyin hs).mp k)
    exact ⟨a, ha, ρ, lb (dn k1.1.1 hs k2) k1, k2⟩

/-- **There is no common list for all well-orders**, not even for one β = ω^b, one point and two well-orders with the same order relation: X = {2} and X′ = ω. -/
theorem no_common : ∃ (D D' : Set 𝔐.N) (B : 𝔐.N) (Θ : Set 𝔐.N), (WO D (NLt 𝔐) ∧ WO D' (NLt 𝔐)) ∧ (B ∈ Pw D (NLt 𝔐) ∧ B ∈ Pw D' (NLt 𝔐)) ∧ Θ ∈ 𝔐.sets ∧ ¬ ∃ T, Srv D (NLt 𝔐) B 1 Θ T ∧ Srv D' (NLt 𝔐) B 1 Θ T := by
  have one : (0 : 𝔐.N) < 1 := zero_lt_one'
  have w := nat_wo (𝔐 := 𝔐)
  have l := w.toLin
  have o := pw_lin l
  let D : Set 𝔐.N := {x | x = 1 + 1}
  have hD : D ∈ 𝔐.sets := set0 (by bdd)
  have sub (x : 𝔐.N) (_ : x ∈ D) : x ∈ (Set.univ : Set 𝔐.N) := Set.mem_univ _
  -- β and the point ω + 1
  obtain ⟨B, B1, B2, B3⟩ := one_term (1 + 1 : 𝔐.N)
  have hB : B ∈ Pw D (NLt 𝔐) := ⟨B1, fun i hi => by obtain rfl := lt_one (B2 ▸ hi); exact B3, fun i hi j hj => by obtain rfl := lt_one (B2 ▸ hi); exact absurd hj (not_lt_zero j)⟩
  have hB' := pw_sub sub hB
  obtain ⟨x, x1, x2, x3⟩ := exists_seq (R := fun i v : 𝔐.N => (i = 0 ∧ v = 1) ∨ (i = 1 ∧ v = 0)) (by bdd) (1 + 1) fun i hi => by
    rcases (lt_succ _ _).mp hi with q | q
    exacts [⟨1, .inl ⟨lt_one q, rfl⟩⟩, ⟨0, .inr ⟨q, rfl⟩⟩]
  have l1 : (1 : 𝔐.N) < 1 + 1 := lt_succ_self 1
  have l0 : (0 : 𝔐.N) < 1 + 1 := one.trans l1
  have e0 : ent x 0 = 1 := ((x3 0 l0).resolve_right fun q => one.ne q.1).2
  have e1 : ent x 1 = 0 := ((x3 1 l1).resolve_left fun q => one.ne q.1.symm).2
  have hx : x ∈ Pw Set.univ (NLt 𝔐) := ⟨x1, fun _ _ => trivial, fun i hi j hj q => by
    rcases (lt_succ _ _).mp (x2 ▸ hi) with p | rfl
    · obtain rfl := lt_one p; exact not_lt_zero j hj
    · obtain rfl := lt_one hj
      rw [e0, e1] at q; exact not_lt_zero _ (nlt.mp q)⟩
  obtain ⟨s, s1, s2, s3⟩ := one_term B; obtain ⟨r, r1, r2, r3⟩ := one_term x
  have hs : Pts D (NLt 𝔐) 1 s := ⟨s1, s2, fun i hi => by obtain rfl := lt_one hi; rw [s3]; exact hB⟩
  have hs' := pts_sub sub hs
  have hr : Pts Set.univ (NLt 𝔐) 1 r := ⟨r1, r2, fun i hi => by obtain rfl := lt_one hi; rw [r3]; exact hx⟩
  obtain ⟨t, ht⟩ := typB_ex l hB' hs'; obtain ⟨u, hu⟩ := typB_ex l hB' hr
  have ht' := (typB_sub l hD sub hB hs).mpr ht
  -- a point of the type of β is β
  have only {q : 𝔐.N} (hq : Pts Set.univ (NLt 𝔐) 1 q) (h : TypB Set.univ (NLt 𝔐) B q t) : q = s := by
    obtain ⟨-, -, -, -, a⟩ := typ_rel l hB' hs' hq ht h
    exact seq_ext hq.1 s1 (hq.2.1.trans s2.symm) fun i hi => by
      obtain rfl := lt_one (hq.2.1 ▸ hi); rw [a 0 one s3, s3]
  -- the type of ω + 1 needs two different exponents
  have no {q : 𝔐.N} (hq : Pts D (NLt 𝔐) 1 q) : ¬ TypB D (NLt 𝔐) B q u := fun h => by
    obtain ⟨_, -, P, a, -⟩ := typ_rel l hB' hr (pts_sub sub hq) hu ((typB_sub l hD sub hB hq).mp h)
    obtain ⟨-, -, a3, a4⟩ := a 0 one
    rw [r3, x2] at a3 a4
    have c0 := a4 0 l0; have c1 := a4 1 l1
    rw [e0] at c0; rw [e1] at c1
    have d := (hq.2.2 0 one).2.1
    have p := (P _ _ _ _ c1 c0).1.mp (nlt.mpr one)
    rw [show ent (ent q 0) 1 = 1 + 1 from d 1 (a3 ▸ l1), show ent (ent q 0) 0 = 1 + 1 from d 0 (a3 ▸ l0)] at p
    exact RCA0.irrefl _ (nlt.mp p)
  refine ⟨D, Set.univ, B, {y | y = t ∨ y = u}, ⟨w.sub hD sub, w⟩, ⟨hB, hB'⟩, set0 (by bdd), fun ⟨T, ⟨_, S2, _⟩, _, S2', _⟩ => ?_⟩
  obtain ⟨a, ha, k⟩ := (S2 s).mp ⟨⟨hs, t, .inl rfl, ht'⟩, fun q hq ⟨v, hv, h⟩ _ => by
    rcases hv with rfl | rfl
    · exact only (pts_sub sub hq) ((typB_sub l hD sub hB hq).mp h)
    · exact absurd h (no hq)⟩
  have et := typB_uniq (l.sub hD sub) k.1.2 ht'
  have M := (S2' s).mpr ⟨a, ha, ⟨hs', et ▸ ht⟩, fun q hq h => by rw [only hq (et ▸ h)]; exact abv_refl l hs'⟩
  have lt : LexS (NLt 𝔐) x B := ⟨0, B2 ▸ one, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), .inr ⟨x2 ▸ l0, by rw [e0, B3]; exact nlt.mpr l1⟩⟩
  have e := M.2 r hr ⟨u, .inr rfl, hu⟩ fun i hi q => by
    obtain rfl := lt_one hi
    rw [r3, s3] at q; exact o.asymm hx hB' (lexL.mpr lt) (lexL.mpr q)
  have : x = B := by rw [← r3, e, s3]
  rw [this] at lt; exact o.irr _ hB' (lexL.mpr lt)

end LogicUnity.CrossRepo.WeakBase.Ref
