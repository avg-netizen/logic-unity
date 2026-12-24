import LogicUnity.CrossRepo.RoadWeakBaseOnlMap

/-!
# WEAK BASE: ξ ↦ β + ξ: worlds with the same patterns have the same lists

* `SamP`: the same data have copies over (D, L), B and over (D′, L′), B′.
* `mate`: if s is the least tuple of a type t over the first world, t has a least tuple s′ over the second, and (s, β) and (s′, β′) correspond (`Bij`). **`ord_iff`**: for two such types t, u the least tuples have the same order in both worlds: s_t ≤ s_u at every place iff s′_t ≤ s′_u at every place.
* **`srv_same`**: if two worlds have the same patterns with a copy, and in both each pattern with a copy has a least one, then a list T serves the first world for Θ and m iff it serves the second. **`srv_bsig2`**: so in every model of RCA₀ with BΣ⁰₂.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Onl
open LogicUnity.CrossRepo.WeakBase Res Reb Ref Omc Omr Lsn
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- The datum P has a copy over (D, L) for β = B. -/
def Has1 (D L : Set 𝔐.N) (B P : 𝔐.N) : Prop := ∃ y, ClosedB D L B y ∧ DatB D L B P y
/-- **The same patterns have a copy** in both worlds. -/
def SamP (D L : Set 𝔐.N) (B : 𝔐.N) (D' L' : Set 𝔐.N) (B' : 𝔐.N) : Prop := ∀ P, Has1 D L B P ↔ Has1 D' L' B' P
/-- Each closed tuple has a least copy. -/
def LeaAt (D L : Set 𝔐.N) (B : 𝔐.N) : Prop := ∀ y, ClosedB D L B y → ∃ c, LeastB D L B y c

theorem SamP.symm {D L D' L' : Set 𝔐.N} {B B' : 𝔐.N} (h : SamP D L B D' L' B') : SamP D' L' B' D L B := fun P => (h P).symm

/-- A world: a well-order with a name for β, in which patterns with a copy have least copies. -/
structure Wld (D L : Set 𝔐.N) (B : 𝔐.N) : Prop where
  wo : WO D L
  nam : B ∈ Pw D L
  lea : LeaAt D L B

section
variable {D L D' L' : Set 𝔐.N} {B B' m : 𝔐.N}

theorem leaT_uniq (l : Lin D L) {t a b : 𝔐.N} (h : LeaT D L B m t a) (k : LeaT D L B m t b) : a = b := abv_anti l h.1.1 k.1.1 (h.2 b k.1.1 k.1.2) (k.2 a h.1.1 h.1.2)

/-- A type that occurs in the first world occurs in the second, if the patterns do. -/
theorem occ_pts (l : Lin D L) (l' : Lin D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (E : ∀ P, Has1 D L B P → Has1 D' L' B' P) {r τ : 𝔐.N} (hr : Pts D L m r) (h : TypB D L B r τ) : ∃ r', Pts D' L' m r' ∧ TypB D' L' B' r' τ := by
  obtain ⟨y, y1, y2, y3, y4, y5, y6⟩ := id h
  obtain ⟨y', z1, z2⟩ := E _ ⟨y, y1.1.1, y3⟩
  have e := ((dat_sam y3).mp z2).len
  obtain ⟨r', r1, r2, r3⟩ := seq_fn (g := fun i => ent y' (ent (snd τ) i)) (by bdd [Fn0.ent]) m
  have pl (i) (hi : i < m) : ent (snd τ) i < len y' := e.symm ▸ (y6 i (hr.2.1.symm ▸ hi)).1
  refine ⟨r', ⟨r1, r2, fun i hi => by rw [r3 i hi]; exact z1.tup.dom _ (pl i hi)⟩,
    typB_two l l' hB hB' y1.1.1 z1 y3 z2 (σ := snd τ) ⟨y4, y5, y6⟩ ⟨y4, y5.trans (hr.2.1.trans r2.symm), fun i hi => ?_⟩ h⟩
  have hi := r2 ▸ hi
  exact ⟨pl i hi, (r3 i hi).symm⟩
/-- And it has a least tuple there. -/
theorem occ_two (W : Wld D L B) (W' : Wld D' L' B') (E : ∀ P, Has1 D L B P → Has1 D' L' B' P) {r τ : 𝔐.N} (hr : Pts D L m r) (h : TypB D L B r τ) : ∃ r', LeaT D' L' B' m τ r' := by
  obtain ⟨r', a, b⟩ := occ_pts W.wo.toLin W'.wo.toLin W.nam W'.nam E hr h
  exact leaT_ex W'.wo.toLin W'.nam W'.lea a b

/-- If s is the least tuple of its type, (s, β) is the least tuple of its type. -/
theorem lea_snc (W : Wld D L B) {t s r τ : 𝔐.N} (h : LeaT D L B m t s) (hr : Pts D L (m + 1) r) (c : Snc m s B r) (hτ : TypB D L B r τ) : LeaT D L B (m + 1) τ r := by
  have l := W.wo.toLin
  refine ⟨⟨hr, hτ⟩, fun q hq hq' i hi => ?_⟩
  obtain ⟨s₁, a1, a2⟩ := snc_back hq
  obtain ⟨b1, b2⟩ := typ_cut l l W.nam W.nam h.1.1 hr c hq a1 a2 hτ hq' h.1.2
  rcases ((lt_succ_le _ _).mp hi).eq_or_lt with rfl | hi
  · rw [b1, c.2]; exact fun k => (pw_lin l).irr _ W.nam (lexL.mpr k)
  · rw [c.1 i hi, a2.1 i hi]; exact h.2 s₁ a1 b2 i hi

/-- **The least tuples of one type in two worlds, with β at the end, correspond.** -/
theorem mate (W : Wld D L B) (W' : Wld D' L' B') (E : SamP D L B D' L' B') {t s s' : 𝔐.N} (h : LeaT D L B m t s) (h' : LeaT D' L' B' m t s') :
    ∃ r r', Snc m s B r ∧ Snc m s' B' r' ∧ Bij D L B D' L' B' (m + 1) r r' := by
  have l := W.wo.toLin; have l' := W'.wo.toLin
  have mm := lt_succ_self m
  obtain ⟨r, r1, r2⟩ := snc_ex W.nam h.1.1
  obtain ⟨r', r1', r2'⟩ := snc_ex W'.nam h'.1.1
  obtain ⟨τ, hτ⟩ := typB_ex l W.nam r1
  obtain ⟨τ', hτ'⟩ := typB_ex l' W'.nam r1'
  have R := lea_snc W h r1 r2 hτ
  have R' := lea_snc W' h' r1' r2' hτ'
  -- the least tuple of the type of (s, β) over the second world, and that of (s′, β′) over the first
  obtain ⟨a, A⟩ := occ_two W W' (fun P => (E P).mp) r1 hτ
  obtain ⟨b, K⟩ := occ_two W' W (fun P => (E P).mpr) r1' hτ'
  obtain ⟨a₀, a1, a2⟩ := snc_back A.1.1
  obtain ⟨b₀, b1, b2⟩ := snc_back K.1.1
  obtain ⟨a3, a4⟩ := typ_cut l l' W.nam W'.nam h.1.1 r1 r2 A.1.1 a1 a2 hτ A.1.2 h.1.2
  obtain ⟨b3, b4⟩ := typ_cut l' l W'.nam W.nam h'.1.1 r1' r2' K.1.1 b1 b2 hτ' K.1.2 h'.1.2
  have G := bij_of W.wo W'.wo W.nam W'.nam R A mm r2.2 a3
  have H := bij_of W.wo W'.wo W.nam W'.nam K R' mm b3 r2'.2
  -- s ≤ b₀, so a₀ ≤ s′; and s′ ≤ a₀
  have le : Abv L' m a₀ s' := fun i hi q => by
    have hi' := hi.trans mm
    rw [← r2'.1 i hi, ← a2.1 i hi] at q
    have := (H.lex W.wo W'.wo G hi' hi').mpr q
    rw [b2.1 i hi, r2.1 i hi] at this
    exact h.2 b₀ b1 b4 i hi this
  have e : a₀ = s' := abv_anti l' a1 h'.1.1 le (h'.2 a₀ a1 a4)
  exact ⟨r, a, r2, ⟨fun i hi => (a2.1 i hi).trans (by rw [e]), a3⟩, G⟩

/-- **The least tuples of two types have the same order in both worlds.** -/
theorem ord_iff (W : Wld D L B) (W' : Wld D' L' B') (E : SamP D L B D' L' B') {t v s s' q q' : 𝔐.N} (h : LeaT D L B m t s) (h' : LeaT D' L' B' m t s') (k : LeaT D L B m v q) (k' : LeaT D' L' B' m v q') : Abv L m s q ↔ Abv L' m s' q' := by
  obtain ⟨r, r', a, a', G⟩ := mate W W' E h h'
  obtain ⟨p, p', b, b', H⟩ := mate W W' E k k'
  refine forall_congr' fun i => imp_congr_right fun hi => not_congr ?_
  have hi' := hi.trans (lt_succ_self m)
  rw [← a.1 i hi, ← a'.1 i hi, ← b.1 i hi, ← b'.1 i hi]
  exact H.lex W.wo W'.wo G hi' hi'

/-- Minimal tuples correspond. -/
theorem min_two (W : Wld D L B) (W' : Wld D' L' B') (E : SamP D L B D' L' B') {Θ : Set 𝔐.N} {t s s' : 𝔐.N} (ht : t ∈ Θ) (h : LeaT D L B m t s) (h' : LeaT D' L' B' m t s') (M : MinB D L B m Θ s) : MinB D' L' B' m Θ s' := by
  have l' := W'.wo.toLin
  refine ⟨⟨h'.1.1, t, ht, h'.1.2⟩, fun q hq ⟨v, hv, tq⟩ le => ?_⟩
  obtain ⟨p', hp'⟩ := leaT_ex l' W'.nam W'.lea hq tq
  obtain ⟨p, hp⟩ := occ_two W' W (fun P => (E P).mpr) hq tq
  have a := hp'.2 q hq tq
  have b := (ord_iff W W' E hp hp' h h').mpr (abv_tr l' hp'.1.1 hq h'.1.1 a le)
  have e : p = s := M.2 p hp.1.1 ⟨v, hv, hp.1.2⟩ b
  have c := (ord_iff W W' E h h' hp hp').mp (e ▸ abv_refl W.wo.toLin hp.1.1)
  exact abv_anti l' hq h'.1.1 le (abv_tr l' h'.1.1 hp'.1.1 hq c a)

theorem srv_two (W : Wld D L B) (W' : Wld D' L' B') (E : SamP D L B D' L' B') {Θ : Set 𝔐.N} {T : 𝔐.N} (S : Srv D L B m Θ T) : Srv D' L' B' m Θ T := by
  have l := W.wo.toLin; have l' := W'.wo.toLin
  have fw {r τ : 𝔐.N} (hr : Pts D L m r) (h : TypB D L B r τ) := occ_two W W' (fun P => (E P).mp) hr h
  have bw {r τ : 𝔐.N} (hr : Pts D' L' m r) (h : TypB D' L' B' r τ) := occ_two W' W (fun P => (E P).mpr) hr h
  obtain ⟨S1, S2, S3⟩ := S
  refine ⟨S1, fun ρ => ⟨fun M => ?_, fun ⟨a, ha, h⟩ => ?_⟩, fun q hq ⟨t, ht, tq⟩ => ?_⟩
  · obtain ⟨⟨hρ, t, ht, tρ⟩, mn⟩ := id M
    obtain ⟨p, hp⟩ := leaT_ex l' W'.nam W'.lea hρ tρ
    obtain rfl : p = ρ := mn p hp.1.1 ⟨t, ht, hp.1.2⟩ (hp.2 ρ hρ tρ)
    obtain ⟨s, hs⟩ := bw hρ tρ
    obtain ⟨a, ha, k⟩ := (S2 s).mp (min_two W' W E.symm ht hp hs M)
    exact ⟨a, ha, by rw [typB_uniq l k.1.2 hs.1.2]; exact hp⟩
  · obtain ⟨s, hs⟩ := bw h.1.1 h.1.2
    exact min_two W W' E (S1 a ha) hs h ((S2 s).mpr ⟨a, ha, hs⟩)
  · obtain ⟨s', hs'⟩ := leaT_ex l' W'.nam W'.lea hq tq
    obtain ⟨s, hs⟩ := bw hq tq
    obtain ⟨a, ha, ρ, h1, h2⟩ := S3 s hs.1.1 ⟨t, ht, hs.1.2⟩
    obtain ⟨ρ', h3⟩ := fw h1.1.1 h1.1.2
    exact ⟨a, ha, ρ', h3, abv_tr l' h3.1.1 hs'.1.1 hq ((ord_iff W W' E h1 h3 hs hs').mp h2) (hs'.2 q hq tq)⟩

/-- **Two worlds with the same patterns have the same lists**: T serves the one for Θ and m iff it serves the other. -/
theorem srv_same (W : Wld D L B) (W' : Wld D' L' B') (E : SamP D L B D' L' B') (m : 𝔐.N) (Θ : Set 𝔐.N) (T : 𝔐.N) : Srv D L B m Θ T ↔ Srv D' L' B' m Θ T := ⟨srv_two W W' E, srv_two W' W E.symm⟩

/-- **In every model of RCA₀ with BΣ⁰₂**, for all well-orders and all names for β and β′. -/
theorem srv_bsig2 (H : BSig2 𝔐) (w : WO D L) (w' : WO D' L') (hB : B ∈ Pw D L) (hB' : B' ∈ Pw D' L') (E : SamP D L B D' L' B') (m : 𝔐.N) (Θ : Set 𝔐.N) (T : 𝔐.N) : Srv D L B m Θ T ↔ Srv D' L' B' m Θ T :=
  have K := lea_iff.mpr H
  srv_same ⟨w, hB, K D L w B hB⟩ ⟨w', hB', K D' L' w' B' hB'⟩ E m Θ T
end
end LogicUnity.CrossRepo.WeakBase.Onl
