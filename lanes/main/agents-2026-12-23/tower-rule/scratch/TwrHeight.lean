import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwoMove

/-!
# Patterns without long chains of R₂ below the end of a chain

* `Tall P T n`: T contains a chain of n points in the relation R₂ of P. `Low h P`: P contains no chain of h+1 points.
* `cover_context`: c₀, …, c_h is a chain in the relation R₂. A finite set of points of a pattern, with labels that say to
  which of the c_i each point has to be related, is covered above each bound below c_r, if labels and chains have together
  at most h points. Induction on the number of points: the first point goes to c_r and is reflected down.
* `low_cover`: **a pattern without a chain of n+2 points in the relation R₂ is covered by ordinals below `block n`, above
  each bound below `block n`.** `low_iff`: **the least copy of a pattern lies below `block n` if and only if the pattern has
  no chain of n+2 points in the relation R₂.** The condition is about the finite pattern only.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

universe u

open Chain

namespace Twr

section
variable {α : Type u} [LinearOrder α]

/-- Y is a chain in the relation R₂. -/
def Line (P : Str α) (Y : Finset α) : Prop := ∀ x ∈ Y, ∀ y ∈ Y, x ≤ y → P.r₂ x y

/-- No chain of more than h points in the relation R₂. -/
def Low (h : ℕ) (P : Str α) : Prop := ∀ Y ⊆ P.U, Line P Y → Y.card ≤ h

/-- g keeps order and both relations on T, and has its values there in the interval from ξ to a. -/
structure Puts (P : Str α) (T : Finset α) (ξ a : Ordinal.{0}) (g : α → Ordinal.{0}) : Prop where
  above : ∀ p ∈ T, ξ < g p
  below : ∀ p ∈ T, g p < a
  mono : ∀ p ∈ T, ∀ q ∈ T, p < q → g p < g q
  one : ∀ p ∈ T, ∀ q ∈ T, P.r₁ p q → R1 (g p) (g q)
  two : ∀ p ∈ T, ∀ q ∈ T, P.r₂ p q → R2 (g p) (g q)

/-- The labels fit. -/
structure Fits (P : Str α) (h r : ℕ) (T : Finset α) (l : α → ℕ) : Prop where
  le : ∀ p ∈ T, l p ≤ r
  down : ∀ p ∈ T, ∀ q ∈ T, P.r₁ p q → l q ≤ l p
  room : ∀ Y ⊆ T, Line P Y → ∀ y ∈ Y, l y + Y.card ≤ h

variable {P : Str α} {h : ℕ} {c : ℕ → Ordinal.{0}}

theorem Fits.sub {r : ℕ} {T T' : Finset α} {l : α → ℕ} (F : Fits P h r T l) (s : T' ⊆ T) : Fits P h r T' l :=
  ⟨fun p m => F.le p (s m),fun p m q k => F.down p (s m) q (s k),fun Y hY => F.room Y (hY.trans s)⟩

/-- Reflection of a covering by R₁, with the points c_i as constants. -/
theorem puts_down {r : ℕ} {T : Finset α} {l : α → ℕ} {a b ξ ζ : Ordinal.{0}} (hR : R1 a b) (hξ : ξ < a)
    (hc : ∀ i < r, c i < a) (hl : ∀ p ∈ T, l p ≤ r) {g : α → Ordinal.{0}} (G : Puts P T ζ b g) (hζ : ξ ≤ ζ)
    (L : ∀ p ∈ T, ∀ i < l p, R2 (c i) (g p)) :
    ∃ g', Puts P T ξ a g' ∧ ∀ p ∈ T, ∀ i < l p, R2 (c i) (g' p) := by
  classical
  have ab := R1_le hR
  let F : Finset Ordinal.{0} := insert ξ ((Finset.range r).image c ∪ T.image g)
  have mξ : ξ ∈ F := Finset.mem_insert_self _ _
  have mc {i} (hi : i < r) : c i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)))
  have mg {p} (hp : p ∈ T) : g p ∈ F := Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
  obtain ⟨f,k₁,k₂,k₃,k₄,k₅⟩ := R1_copy' hR F (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hξ.trans_le ab
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz; exact (hc i (Finset.mem_range.mp hi)).trans_le ab
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz; exact G.below p hp)
  refine ⟨fun p => f (g p),⟨fun p hp => ?_,fun p hp => k₁ _ (mg hp),fun p hp q hq l => k₃ _ (mg hp) _ (mg hq) (G.mono p hp q hq l),
    fun p hp q hq r => k₄ _ (mg hp) _ (mg hq) (G.one p hp q hq r),fun p hp q hq r => k₅ _ (mg hp) _ (mg hq) (G.two p hp q hq r)⟩,
    fun p hp i hi => ?_⟩
  · have := k₃ _ mξ _ (mg hp) (hζ.trans_lt (G.above p hp))
    rwa [k₂ _ mξ hξ] at this
  · have hi' := hi.trans_le (hl p hp)
    have := k₅ _ (mc hi') _ (mg hp) (L p hp i hi)
    rwa [k₂ _ (mc hi') (hc i hi')] at this

/-- **Coverings go up along R₂**: from every bound below a to every bound below b. -/
theorem puts_up {r : ℕ} {T : Finset α} {l : α → ℕ} {a b : Ordinal.{0}} (hR : R2 a b) (p0 : 0 < a)
    (hc : ∀ i < r, c i < a) (hl : ∀ p ∈ T, l p ≤ r)
    (G : ∀ ξ < a, ∃ g, Puts P T ξ a g ∧ ∀ p ∈ T, ∀ i < l p, R2 (c i) (g p)) :
    ∀ ξ < b, ∃ g, Puts P T ξ b g ∧ ∀ p ∈ T, ∀ i < l p, R2 (c i) (g p) := by
  classical
  let X : Finset Ordinal.{0} := (Finset.range r).image c
  have hX : ∀ x ∈ X, x < a := by
    intro x hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx; exact hc i (Finset.mem_range.mp hi)
  have mX {i} (hi : i < r) : c i ∈ X := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have sX : X.sup id < a := (Finset.sup_lt_iff p0).mpr hX
  obtain ⟨g₀,G₀,-⟩ := G _ sX
  let Y : Finset Ordinal.{0} := T.image g₀
  have mY {p} (hp : p ∈ T) : g₀ p ∈ Y := Finset.mem_image_of_mem _ hp
  have xlt {x y ξ} (hx : x ∈ X) (l : max ξ (X.sup id) < y) : x < y :=
    (Finset.le_sup (f := id) hx).trans_lt ((le_max_right _ _).trans_lt l)
  have hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y := by
    intro x hx y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.le_sup (f := id) hx).trans_lt (G₀.above p hp)
  have inj : ∀ p ∈ T, ∀ q ∈ T, g₀ p = g₀ q → p = q := by
    intro p hp q hq e
    rcases lt_trichotomy p q with t|t|t
    · exact absurd e (G₀.mono p hp q hq t).ne
    · exact t
    · exact absurd e (G₀.mono q hq p hp t).ne'
  have refl {p q} (hp : p ∈ T) (hq : q ∈ T) (t : g₀ p < g₀ q) : p < q := by
    by_contra k
    rcases (not_lt.mp k).lt_or_eq with k|rfl
    · exact absurd (G₀.mono q hq p hp k) (not_lt.mpr t.le)
    · exact lt_irrefl _ t
  let S₁ : Ordinal.{0} → Ordinal.{0} → Prop := fun x y => ∃ p ∈ T, ∃ q ∈ T, g₀ p = x ∧ g₀ q = y ∧ P.r₁ p q
  let S₂ : Ordinal.{0} → Ordinal.{0} → Prop := fun x y => (∃ p ∈ T, ∃ q ∈ T, g₀ p = x ∧ g₀ q = y ∧ P.r₂ p q) ∨
    ∃ q ∈ T, ∃ i < l q, c i = x ∧ g₀ q = y
  have C : Cof a X Y S₁ S₂ := by
    intro ξ hξ
    obtain ⟨g₁,G₁,L₁⟩ := G _ (max_lt hξ sX)
    let f : Ordinal.{0} → Ordinal.{0} := fun y => if e : ∃ p ∈ T, g₀ p = y then g₁ e.choose else y
    have fY {p} (hp : p ∈ T) : f (g₀ p) = g₁ p := by
      have e : ∃ q ∈ T, g₀ q = g₀ p := ⟨p,hp,rfl⟩
      rw [show f (g₀ p) = g₁ e.choose from dif_pos e,inj _ e.choose_spec.1 _ hp e.choose_spec.2]
    have fX {x} (hx : x ∈ X) : f x = x := dif_neg fun ⟨p,hp,e⟩ => (hXY x hx _ (mY hp)).ne e.symm
    refine ⟨f,fun x hx => fX hx,?_,?_,?_⟩
    · intro y hy
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
      rw [fY hp]; exact ⟨(le_max_left _ _).trans_lt (G₁.above p hp),G₁.below p hp⟩
    · intro x hx y hy t
      rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
      · rwa [fX hx,fX hy]
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
        rw [fX hx,fY hq]; exact xlt hx (G₁.above q hq)
      · exact absurd (hXY y hy x hx) (not_lt.mpr t.le)
      · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
        rw [fY hp,fY hq]; exact G₁.mono p hp q hq (refl hp hq t)
    · intro x _ y _
      constructor
      · rintro ⟨p,hp,q,hq,rfl,rfl,t⟩
        rw [fY hp,fY hq]; exact G₁.one p hp q hq t
      · rintro (⟨p,hp,q,hq,rfl,rfl,t⟩|⟨q,hq,i,hi,rfl,rfl⟩)
        · rw [fY hp,fY hq]; exact G₁.two p hp q hq t
        · rw [fX (mX (hi.trans_le (hl q hq))),fY hq]; exact L₁ q hq i hi
  intro ξ hξ
  obtain ⟨f,f₁,f₂,f₃,f₄⟩ := R2_maps hR hX hXY p0 C ξ hξ
  have uY {p} (hp : p ∈ T) : g₀ p ∈ X ∪ Y := Finset.mem_union_right _ (mY hp)
  refine ⟨fun p => f (g₀ p),⟨fun p hp => (f₂ _ (mY hp)).1,fun p hp => (f₂ _ (mY hp)).2,
    fun p hp q hq t => f₃ _ (uY hp) _ (uY hq) (G₀.mono p hp q hq t),
    fun p hp q hq t => (f₄ _ (uY hp) _ (uY hq)).1 ⟨p,hp,q,hq,rfl,rfl,t⟩,
    fun p hp q hq t => (f₄ _ (uY hp) _ (uY hq)).2 (Or.inl ⟨p,hp,q,hq,rfl,rfl,t⟩)⟩,fun q hq i hi => ?_⟩
  have m := mX (hi.trans_le (hl q hq))
  have := (f₄ _ (Finset.mem_union_left Y m) _ (uY hq)).2 (Or.inr ⟨q,hq,i,hi,rfl,rfl⟩)
  rwa [f₁ _ m] at this

/-- **Coverings along a chain of R₂**, with labels. -/
theorem cover_context (pat : P.IsPattern) (hc : ∀ i j, i < j → j ≤ h → c i < c j ∧ R2 (c i) (c j)) :
    ∀ (n : ℕ) (T : Finset α), T.card = n → T ⊆ P.U → ∀ (r : ℕ) (l : α → ℕ), r ≤ h → Fits P h r T l →
      ∀ ξ < c r, ∃ g, Puts P T ξ (c r) g ∧ ∀ p ∈ T, ∀ i < l p, R2 (c i) (g p) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT sT r l hr F ξ hξ
  rcases T.eq_empty_or_nonempty with rfl|ne
  · exact ⟨fun _ => 0,by constructor <;> simp,by simp⟩
  let x := T.min' ne
  have mx : x ∈ T := T.min'_mem ne
  have lx : ∀ p ∈ T, x ≤ p := fun p hp => T.min'_le p hp
  by_cases tree : ∀ p ∈ T, P.r₁ x p
  swap
  · -- more than one tree
    let A := T.filter (P.r₁ x)
    let B := T.filter fun p => ¬ P.r₁ x p
    have sA : A ⊆ T := Finset.filter_subset _ _
    have sB : B ⊆ T := Finset.filter_subset _ _
    have xA : x ∈ A := Finset.mem_filter.mpr ⟨mx,pat.refl₁ x (sT mx)⟩
    push Not at tree
    obtain ⟨q,hq,nq⟩ := tree
    have cA : A.card < n := hT ▸ Finset.card_lt_card ⟨sA,fun s => nq (Finset.mem_filter.mp (s hq)).2⟩
    have cB : B.card < n := hT ▸ Finset.card_lt_card ⟨sB,fun s => (Finset.mem_filter.mp (s mx)).2 (pat.refl₁ x (sT mx))⟩
    obtain ⟨g,G,L⟩ := ih _ cA A rfl (sA.trans sT) r l hr (F.sub sA) ξ hξ
    have b0 : (⊥ : Ordinal.{0}) < c r := bot_le.trans_lt hξ
    obtain ⟨g',G',L'⟩ := ih _ cB B rfl (sB.trans sT) r l hr (F.sub sB) (max ξ (A.sup g))
      (max_lt hξ ((Finset.sup_lt_iff b0).mpr G.below))
    have split {p} (hp : p ∈ T) : p ∈ A ∨ p ∈ B := by
      by_cases t : P.r₁ x p
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp,t⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp,t⟩)
    have nAB {p q} (hp : p ∈ A) (hq : q ∈ B) : ¬ P.r₁ p q := fun t => (Finset.mem_filter.mp hq).2
      (pat.trans₁ x (sT mx) p (sT (sA hp)) q (sT (sB hq)) (Finset.mem_filter.mp hp).2 t)
    have lAB {p q} (hp : p ∈ A) (hq : q ∈ B) : p < q := by
      by_contra t
      exact (Finset.mem_filter.mp hq).2 (pat.convex₁ x (sT mx) q (sT (sB hq)) p (sT (sA hp)) (lx q (sB hq)) (not_lt.mp t)
        (Finset.mem_filter.mp hp).2)
    let k : α → Ordinal.{0} := fun p => if P.r₁ x p then g p else g' p
    have kA {p} (hp : p ∈ A) : k p = g p := if_pos (Finset.mem_filter.mp hp).2
    have kB {p} (hp : p ∈ B) : k p = g' p := if_neg (Finset.mem_filter.mp hp).2
    refine ⟨k,⟨fun p hp => ?_,fun p hp => ?_,fun p hp q hq t => ?_,fun p hp q hq t => ?_,fun p hp q hq t => ?_⟩,fun p hp i hi => ?_⟩
    · rcases split hp with a|a
      · rw [kA a]; exact G.above p a
      · rw [kB a]; exact (le_max_left _ _).trans_lt (G'.above p a)
    · rcases split hp with a|a
      · rw [kA a]; exact G.below p a
      · rw [kB a]; exact G'.below p a
    · rcases split hp with a|a <;> rcases split hq with b|b
      · rw [kA a,kA b]; exact G.mono p a q b t
      · rw [kA a,kB b]; exact (Finset.le_sup a).trans_lt ((le_max_right _ _).trans_lt (G'.above q b))
      · exact absurd (lAB b a) (not_lt.mpr t.le)
      · rw [kB a,kB b]; exact G'.mono p a q b t
    · rcases split hp with a|a <;> rcases split hq with b|b
      · rw [kA a,kA b]; exact G.one p a q b t
      · exact (nAB a b t).elim
      · exact absurd (lAB b a) (not_lt.mpr (pat.le₁ p (sT hp) q (sT hq) t))
      · rw [kB a,kB b]; exact G'.one p a q b t
    · have t' := pat.sub₂ p (sT hp) q (sT hq) t
      rcases split hp with a|a <;> rcases split hq with b|b
      · rw [kA a,kA b]; exact G.two p a q b t
      · exact (nAB a b t').elim
      · exact absurd (lAB b a) (not_lt.mpr (pat.le₁ p (sT hp) q (sT hq) t'))
      · rw [kB a,kB b]; exact G'.two p a q b t
    · rcases split hp with a|a
      · rw [kA a]; exact L p a i hi
      · rw [kB a]; exact L' p a i hi
  -- one tree with the root x
  let s := l x
  have hs : s ≤ r := F.le x mx
  have sh : s < h := by
    have := F.room {x} (Finset.singleton_subset_iff.mpr mx) (fun a ha b hb _ => by
      rw [Finset.mem_singleton.mp ha,Finset.mem_singleton.mp hb]; exact pat.refl₂ x (sT mx)) x (Finset.mem_singleton_self x)
    rw [Finset.card_singleton] at this
    exact this
  have ls : ∀ p ∈ T, l p ≤ s := fun p hp => F.down x mx p hp (tree p hp)
  -- first at c_s
  have main : ∀ ξ < c s, ∃ g, Puts P T ξ (c s) g ∧ ∀ p ∈ T, ∀ i < l p, R2 (c i) (g p) := by
    intro ξ hξ
    let T' := T.erase x
    have sT' : T' ⊆ T := Finset.erase_subset _ _
    have cT' : T'.card < n := hT ▸ Finset.card_erase_lt_of_mem mx
    let l' : α → ℕ := fun p => if P.r₂ x p then s + 1 else l p
    have l₁ {p} (t : P.r₂ x p) : l' p = s + 1 := if_pos t
    have l₂ {p} (t : ¬ P.r₂ x p) : l' p = l p := if_neg t
    have resp {p q} (hp : p ∈ T) (hq : q ∈ T) (a : P.r₂ x q) (b : P.r₁ p q) : P.r₂ x p :=
      pat.respect₂ x (sT mx) p (sT hp) q (sT hq) (lx p hp) (pat.le₁ p (sT hp) q (sT hq) b) a b
    have F' : Fits P h (s+1) T' l' := by
      refine ⟨fun p hp => ?_,fun p hp q hq t => ?_,fun Y hY line y hy => ?_⟩
      · by_cases t : P.r₂ x p
        · rw [l₁ t]
        · rw [l₂ t]; exact (ls p (sT' hp)).trans (Nat.le_succ s)
      · by_cases a : P.r₂ x q
        · rw [l₁ a,l₁ (resp (sT' hp) (sT' hq) a t)]
        · rw [l₂ a]
          by_cases b : P.r₂ x p
          · rw [l₁ b]; exact (ls q (sT' hq)).trans (Nat.le_succ s)
          · rw [l₂ b]; exact F.down p (sT' hp) q (sT' hq) t
      · by_cases a : P.r₂ x y
        · have all : ∀ z ∈ Y, P.r₂ x z := by
            intro z hz
            have hz' := sT' (hY hz)
            have hy' := sT' (hY hy)
            rcases le_total z y with k|k
            · exact resp hz' hy' a (pat.sub₂ z (sT hz') y (sT hy') (line z hz y hy k))
            · exact pat.trans₂ x (sT mx) y (sT hy') z (sT hz') a (line y hy z hz k)
          have nx : x ∉ Y := fun k => (Finset.mem_erase.mp (hY k)).1 rfl
          have := F.room (insert x Y) (Finset.insert_subset mx (hY.trans sT')) (by
            intro u hu v hv k
            rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hv with rfl|hv
            · exact pat.refl₂ _ (sT mx)
            · exact all v hv
            · have : u = x := le_antisymm k (lx u (sT' (hY hu)))
              exact (nx (this ▸ hu)).elim
            · exact line u hu v hv k) x (Finset.mem_insert_self _ _)
          rw [Finset.card_insert_of_notMem nx] at this
          rw [l₁ a]
          change s + _ ≤ _ at this
          omega
        · rw [l₂ a]; exact F.room Y (hY.trans sT') line y hy
    obtain ⟨cc,ct⟩ := hc s (s+1) (Nat.lt_succ_self s) sh
    obtain ⟨g,G,L⟩ := ih _ cT' T' rfl (sT'.trans sT) (s+1) l' sh F' (c s) cc
    let k : α → Ordinal.{0} := fun p => if p = x then c s else g p
    have kx : k x = c s := if_pos rfl
    have kn {p} (ne : p ≠ x) : k p = g p := if_neg ne
    have mT' {p} (hp : p ∈ T) (ne : p ≠ x) : p ∈ T' := Finset.mem_erase.mpr ⟨ne,hp⟩
    have r1 : R1 (c s) (c (s+1)) := R2_R1 ct
    have K : Puts P T ξ (c (s+1)) k := by
      refine ⟨fun p hp => ?_,fun p hp => ?_,fun p hp q hq t => ?_,fun p hp q hq t => ?_,fun p hp q hq t => ?_⟩
      · by_cases e : p = x
        · rw [e,kx]; exact hξ
        · rw [kn e]; exact hξ.trans (G.above p (mT' hp e))
      · by_cases e : p = x
        · rw [e,kx]; exact cc
        · rw [kn e]; exact G.below p (mT' hp e)
      · have eq : q ≠ x := fun e => absurd (lx p hp) (not_le.mpr (e ▸ t))
        by_cases e : p = x
        · rw [e,kx,kn eq]; exact G.above q (mT' hq eq)
        · rw [kn e,kn eq]; exact G.mono p (mT' hp e) q (mT' hq eq) t
      · by_cases eq : q = x
        · have : p = x := le_antisymm (eq ▸ pat.le₁ p (sT hp) q (sT hq) t) (lx p hp)
          rw [eq,this]; exact R1_refl _
        · by_cases e : p = x
          · rw [e,kx,kn eq]
            exact R1_between r1 (G.above q (mT' hq eq)).le (G.below q (mT' hq eq)).le
          · rw [kn e,kn eq]; exact G.one p (mT' hp e) q (mT' hq eq) t
      · by_cases eq : q = x
        · have : p = x := le_antisymm (eq ▸ pat.le₁ p (sT hp) q (sT hq) (pat.sub₂ p (sT hp) q (sT hq) t)) (lx p hp)
          rw [eq,this]; exact R2_refl _
        · by_cases e : p = x
          · rw [e,kx,kn eq]
            exact L q (mT' hq eq) s (by rw [l₁ (e ▸ t)]; exact Nat.lt_succ_self s)
          · rw [kn e,kn eq]; exact G.two p (mT' hp e) q (mT' hq eq) t
    refine puts_down (r := s) r1 hξ (fun i hi => (hc i s hi sh.le).1) ls K le_rfl fun p hp i hi => ?_
    have his := hi.trans_le (ls p hp)
    by_cases e : p = x
    · rw [e,kx]; exact (hc i s his sh.le).2
    · rw [kn e]
      refine L p (mT' hp e) i ?_
      by_cases t : P.r₂ x p
      · rw [l₁ t]; exact his.trans (Nat.lt_succ_self s)
      · rwa [l₂ t]
  rcases hs.lt_or_eq with t|t
  · obtain ⟨u,v⟩ := hc s r t hr
    have p0 : 0 < c s := by
      rcases zero_or (c s) with p|e
      · exact p
      · exact (zero_free (e ▸ u) (R2_R1 (e ▸ v))).elim
    exact puts_up (r := s) v p0 (fun i hi => (hc i s hi sh.le).1) ls main ξ hξ
  · rw [← t] at hξ ⊢; exact main ξ hξ

end

/-- The chain that ends with the tip, as a sequence. -/
theorem tip_seq (n : ℕ) : ∃ c : ℕ → Ordinal.{0}, (∀ i j, i < j → j ≤ n+1 → c i < c j ∧ R2 (c i) (c j)) ∧
    c (n+1) = tip n ∧ block n < c 0 ∧ ∀ i ≤ n+1, c i ≤ tip n := by
  classical
  obtain ⟨Y,cY,m,b,k⟩ := tip_chain n
  let e := Y.orderEmbOfFin cY
  have me (i) : e i ∈ Y := Finset.orderEmbOfFin_mem _ _ _
  let c : ℕ → Ordinal.{0} := fun i => if t : i < n+2 then e ⟨i,t⟩ else 0
  have cc {i} (t : i < n+2) : c i = e ⟨i,t⟩ := dif_pos t
  have last : c (n+1) = tip n := by
    rw [cc (Nat.lt_succ_self _)]
    refine le_antisymm (b _ (me _)) ?_
    obtain ⟨j,hj⟩ : ∃ j, e j = tip n := by
      have : tip n ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact m
      exact this
    rw [← hj]
    exact e.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp j.2))
  refine ⟨c,fun i j l hj => ?_,last,?_,fun i hi => ?_⟩
  · rw [cc (show i < n+2 by omega),cc (show j < n+2 by omega)]
    have := e.strictMono (Fin.mk_lt_mk.mpr l : (⟨i,by omega⟩ : Fin (n+2)) < ⟨j,by omega⟩)
    exact ⟨this,k _ (me _) _ (me _) this.le⟩
  · by_contra t
    rw [cc (Nat.succ_pos _)] at t
    refine block_wall n _ (not_lt.mp t) _ (block_lt_tip n) (k _ (me _) _ m (b _ (me _)))
  · rw [cc (show i < n+2 by omega)]; exact b _ (me _)

/-- **Patterns without a chain of n+2 points in the relation R₂ are covered below `block n`**, above each bound. -/
theorem low_cover {α : Type u} [LinearOrder α] {P : Str α} (n : ℕ) (pat : P.IsPattern) (low : Low (n+1) P)
    {ξ : Ordinal.{0}} (hξ : ξ < block n) : ∃ g, Puts P P.U ξ (block n) g := by
  obtain ⟨c,hc,-,bc,ct⟩ := tip_seq n
  obtain ⟨g,G,-⟩ := cover_context (h := n+1) (l := fun _ => 0) (r := 0) pat hc _ P.U rfl subset_rfl (Nat.zero_le _)
    ⟨fun _ _ => le_rfl,fun _ _ _ _ _ => le_rfl,fun Y hY t _ _ => by rw [Nat.zero_add]; exact low Y hY t⟩ ξ (hξ.trans bc)
  have G' : Puts P P.U ξ (tip n) g := ⟨G.above,fun p hp => (G.below p hp).trans_le (ct 0 (Nat.zero_le _)),G.mono,G.one,G.two⟩
  obtain ⟨g',K,-⟩ := puts_down (c := c) (r := 0) (l := fun _ => 0) (block_one n) hξ (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ _ => le_rfl) G' le_rfl fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  exact ⟨g',K⟩

/-- **The least copy lies below `block n` if and only if the pattern has no chain of n+2 points in the relation R₂.** -/
theorem low_iff (n : ℕ) (P : Str ℚ) (pat : P.IsPattern) {g : ℚ → Ordinal.{0}}
    (iso : P.IsIso (Str.ofOrdinals (P.U.image g)) g) (least : ∀ f, P.CoveringR f → ∀ q ∈ P.U, g q ≤ f q) :
    (∀ q ∈ P.U, g q < block n) ↔ Low (n+1) P := by
  classical
  constructor
  · intro b Y hY line
    by_contra t
    refine tip_least n (Long.less (n := Y.card) ⟨Y.image g,?_,?_,?_⟩ (by omega))
    · exact card_image_of_mono Y g fun x hx y hy l => iso.2.1 x (hY hx) y (hY hy) l
    · intro y hy
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      exact (b q (hY hq)).trans (block_lt_tip n)
    · intro x hx y hy l
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      have pq : p ≤ q := by
        by_contra t
        exact absurd (iso.2.1 q (hY hq) p (hY hp) (not_le.mp t)) (not_lt.mpr l)
      exact (iso.2.2 p (hY hp) q (hY hq)).2.mp (line p hp q hq pq)
  · intro low q hq
    obtain ⟨f,G⟩ := low_cover n pat low (block_pos n)
    exact (least f ⟨G.mono,G.one,G.two⟩ q hq).trans_lt (G.below q hq)

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.low_iff
