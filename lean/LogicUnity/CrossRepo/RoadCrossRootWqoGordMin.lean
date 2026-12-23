import LogicUnity.CrossRepo.RoadCrossRootWqoGapSeq
import Mathlib.Order.Zorn
/-!
# A minimal bad sequence for relations with a gap condition

`q : X → Λ` gives labels in a well-order, `le` is a relation on `X`, `sub y x` a well-founded relation ("`y` is a part of `x`, and no label between them is smaller than both of theirs").
* `lex_min`: among the bad sequences in a class there is one whose labels are least, one place after the other.
* **`min_gap`**: if `le` has an infinite sequence without a good pair, then it has one with labels that do not decrease, such that no choice of parts of infinitely many of its terms is again bad.

This is the minimality principle of I. Kříž (Annals of Mathematics 130, 1989), read in the version of A. Freund (*Reverse mathematics of a uniform Kruskal-Friedman theorem*, arXiv 2112.08727, section 3).
There it is proved by a recursion on ordinals; here by Zorn's lemma, with the property `St.inv`, which passes from one sequence to the next.
A sequence is a map `ℕ → Option X` that is not `none` at infinitely many places.
-/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGord
variable {X Λ : Type*} [LinearOrder Λ] {le sub : X → X → Prop} {q : X → Λ}

/-- Infinitely many terms and no good pair. -/
structure Bad (le : X → X → Prop) (g : ℕ → Option X) : Prop where
  inf : ∀ n, ∃ i, n ≤ i ∧ ∃ x, g i = some x
  bad : ∀ i j x y, i < j → g i = some x → g j = some y → ¬ le x y
/-- Each term of `h` is a part of the term of `g` at the same place. -/
def Below (sub : X → X → Prop) (h g : ℕ → Option X) : Prop := ∀ i y, h i = some y → ∃ x, g i = some x ∧ sub y x

/-- **Least labels, one place after the other**, among the bad sequences with terms in `C`. -/
theorem lex_min [WellFoundedLT Λ] (q : X → Λ) (C : ℕ → X → Prop) (H : ∃ h, Bad le h ∧ ∀ i y, h i = some y → C i y) :
    ∃ h, (Bad le h ∧ ∀ i y, h i = some y → C i y) ∧ ∀ k x, h k = some x → ∀ h', (Bad le h' ∧ ∀ i y, h' i = some y → C i y) → (∀ i, i < k → h' i = h i) →
      ∀ m y, k ≤ m → h' m = some y → q x ≤ q y := by
  classical
  let S : (ℕ → Option X) → Prop := fun h => Bad le h ∧ ∀ i y, h i = some y → C i y
  have step : ∀ (a : {h // S h} × ℕ), ∃ b : {h // S h} × ℕ, a.2 < b.2 ∧ (∀ i, i < a.2 → b.1.1 i = a.1.1 i) ∧ (∃ x, b.1.1 (b.2-1) = some x) ∧
      ∀ i x, a.2 ≤ i → i < b.2 → b.1.1 i = some x → ∀ h', S h' → (∀ j, j < i → h' j = b.1.1 j) → ∀ m y, i ≤ m → h' m = some y → q x ≤ q y := by
    rintro ⟨⟨h,hS⟩,K⟩
    let V : Set X := {y | ∃ h' m, S h' ∧ (∀ i, i < K → h' i = h i) ∧ K ≤ m ∧ h' m = some y}
    have ne : V.Nonempty := by
      obtain ⟨i,a,x,hx⟩ := hS.1.inf K
      exact ⟨x,h,i,hS,fun _ _ => rfl,a,hx⟩
    obtain ⟨x,⟨h',m,hS',ag,Km,hm⟩,least⟩ := (InvImage.wf q (wellFounded_lt (α:=Λ))).has_min V ne
    let c : ℕ → Option X := fun i => if K ≤ i ∧ i < m then none else h' i
    have cs : ∀ i y, c i = some y → h' i = some y := fun i y e => by
      by_cases w : K ≤ i ∧ i < m
      · simp [c,w] at e
      · simpa [c,w] using e
    have cm : ∀ i, m ≤ i → c i = h' i := fun i a => if_neg (by omega)
    have cK : ∀ i, i < K → c i = h' i := fun i a => if_neg (by omega)
    refine ⟨⟨⟨c,⟨⟨fun n => ?_,fun i j x y ij a b => hS'.1.bad i j x y ij (cs _ _ a) (cs _ _ b)⟩,fun i y a => hS'.2 i y (cs _ _ a)⟩⟩,m+1⟩,by simp only; omega,fun i a => by
      simp only at a ⊢; rw [cK i a,ag i a],⟨x,by simp only [Nat.add_sub_cancel]; rw [cm m le_rfl,hm]⟩,?_⟩
    · obtain ⟨i,a,x,hx⟩ := hS'.1.inf (max n m)
      exact ⟨i,by omega,x,by rw [cm i (by omega),hx]⟩
    · intro i x' a b e h'' S'' ag' m' y im e'
      simp only at a b e ag'
      obtain rfl : i = m := by
        by_contra w
        have : c i = none := if_pos ⟨a,by omega⟩
        rw [this] at e; cases e
      rw [cm i le_rfl,hm] at e
      cases e
      exact not_lt.mp (least y ⟨h'',m',S'',fun j hj => by rw [ag' j (by omega),cK j hj,ag j hj],by omega,e'⟩)
  choose nx n1 n2 n3 n4 using step
  obtain ⟨h₀,S₀⟩ := H
  let st : ℕ → {h // S h} × ℕ := fun n => nx^[n] (⟨h₀,S₀⟩,0)
  have ss : ∀ n, st (n+1) = nx (st n) := fun n => Function.iterate_succ_apply' _ _ _
  have K0 : (st 0).2 = 0 := rfl
  have Ks : ∀ n, (st n).2 < (st (n+1)).2 := fun n => by rw [ss]; exact n1 _
  have Km : StrictMono fun n => (st n).2 := strictMono_nat_of_lt_succ Ks
  have Kn : ∀ n, n ≤ (st n).2 := fun _ => Km.le_apply
  have agr : ∀ n d i, i < (st n).2 → (st (n+d)).1.1 i = (st n).1.1 i := by
    intro n d
    induction d with
    | zero => intro i _; rfl
    | succ d ih => intro i a; rw [← add_assoc,ss,n2 _ _ (a.trans_le (Km.monotone (by omega))),ih i a]
  let h : ℕ → Option X := fun i => (st (i+1)).1.1 i
  have he : ∀ n i, i < (st n).2 → h i = (st n).1.1 i := fun n i a => by
    rcases Nat.le_total n (i+1) with c|c
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le c
      change (st (i+1)).1.1 i = _
      rw [hd]; exact agr n d i a
    · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le c
      rw [hd]; exact (agr (i+1) d i (Kn (i+1))).symm
  refine ⟨h,⟨⟨fun n => ?_,fun i j x y ij a b => ?_⟩,fun i y a => ?_⟩,fun k x e h' hS' ag m y km e' => ?_⟩
  · obtain ⟨x,hx⟩ := n3 (st n)
    rw [← ss] at hx
    have := Ks n; have := Kn n
    exact ⟨(st (n+1)).2-1,by omega,x,by rw [he (n+1) _ (by omega)]; exact hx⟩
  · have := Kn (j+1)
    rw [he (j+1) _ (by omega)] at a b
    exact (st (j+1)).1.2.1.bad i j x y ij a b
  · have := Kn (i+1)
    rw [he (i+1) _ (by omega)] at a
    exact (st (i+1)).1.2.2 i y a
  · have ex : ∃ n, k < (st (n+1)).2 := ⟨k,Kn (k+1)⟩
    obtain ⟨n,h1,h2⟩ : ∃ n, (st n).2 ≤ k ∧ k < (st (n+1)).2 := by
      refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
      rcases c : Nat.find ex with _|n
      · rw [K0]; exact Nat.zero_le _
      · exact not_lt.mp (Nat.find_min ex (by omega))
    rw [he _ _ h2] at e
    rw [ss] at e h2
    exact n4 (st n) k x h1 h2 e h' hS' (fun j hj => by rw [ag j hj,he (n+1) j (hj.trans (by rw [ss]; exact h2)),ss]) m y km e'

/-- The sequences in the construction: bad, labels do not decrease, and a bad sequence of parts has no smaller labels. -/
structure St (le sub : X → X → Prop) (q : X → Λ) (g : ℕ → Option X) : Prop where
  bad : Bad le g
  reg : ∀ i j x y, i < j → g i = some x → g j = some y → q x ≤ q y
  inv : ∀ h, Bad le h → Below sub h g → ∀ k y x, h k = some y → g k = some x → q x ≤ q y
/-- `g'` agrees with `g` before the place `k`; from `k` on its terms are parts of those of `g`, with labels that are not smaller; there is a term at `k`. -/
structure PrecAt (sub : X → X → Prop) (q : X → Λ) (k : ℕ) (g' g : ℕ → Option X) : Prop where
  at' : ∃ x, g' k = some x
  old : ∀ i, i < k → g' i = g i
  new : ∀ i y, k ≤ i → g' i = some y → ∃ x, g i = some x ∧ sub y x ∧ q x ≤ q y
def Prec (sub : X → X → Prop) (q : X → Λ) (g' g : ℕ → Option X) : Prop := ∃ k, PrecAt sub q k g' g

variable {g g' g'' h : ℕ → Option X} {k k' B : ℕ}
/-- Two bad sequences, one before `k` and the other from `k` on. -/
theorem Bad.cut (a : Bad le g) (b : Bad le h) (k : ℕ) (c : ∀ i j x y, i < k → k ≤ j → g i = some x → h j = some y → ¬ le x y) : Bad le fun i => if i < k then g i else h i := by
  refine ⟨fun n => ?_,fun i j x y ij hx hy => ?_⟩
  · obtain ⟨i,h1,x,h2⟩ := b.inf (max n k)
    exact ⟨i,by omega,x,by rw [if_neg (by omega),h2]⟩
  · beta_reduce at hx hy
    by_cases cj : j < k
    · rw [if_pos cj] at hy; rw [if_pos (ij.trans cj)] at hx; exact a.bad i j x y ij hx hy
    · rw [if_neg cj] at hy
      by_cases ci : i < k
      · rw [if_pos ci] at hx; exact c i j x y ci (by omega) hx hy
      · rw [if_neg ci] at hx; exact b.bad i j x y ij hx hy
theorem PrecAt.trans (tr : ∀ a b c, sub a b → sub b c → q c ≤ q b → sub a c) (A : PrecAt sub q k' g'' g') (B : PrecAt sub q k g' g) : PrecAt sub q (min k' k) g'' g := by
  refine ⟨?_,fun i a => by rw [A.old i (by omega),B.old i (by omega)],fun i y a e => ?_⟩
  · rcases Nat.le_total k' k with c|c
    · rw [min_eq_left c]; exact A.at'
    · rw [min_eq_right c]
      rcases c.eq_or_lt with rfl|c
      · exact A.at'
      · rw [A.old k c]; exact B.at'
  · by_cases c' : k' ≤ i
    · obtain ⟨x,hx,s,l⟩ := A.new i y c' e
      by_cases c : k ≤ i
      · obtain ⟨z,hz,s',l'⟩ := B.new i x c hx
        exact ⟨z,hz,tr _ _ _ s s' l',l'.trans l⟩
      · rw [B.old i (by omega)] at hx; exact ⟨x,hx,s,l⟩
    · rw [A.old i (by omega)] at e
      exact B.new i y (by omega) e
theorem PrecAt.irr (wf : WellFounded sub) (A : PrecAt sub q k g g) : False := by
  obtain ⟨x,hx⟩ := A.at'
  obtain ⟨y,hy,s,_⟩ := A.new k x le_rfl hx
  rw [hx] at hy; cases hy
  exact wf.irrefl.irrefl _ s
/-- At `k` they differ. -/
theorem PrecAt.ne (wf : WellFounded sub) (A : PrecAt sub q k g' g) : g' k ≠ g k := fun e => by
  obtain ⟨x,hx⟩ := A.at'
  obtain ⟨y,hy,s,_⟩ := A.new k x le_rfl hx
  rw [← e,hx] at hy; cases hy
  exact wf.irrefl.irrefl _ s

/-- **The next sequence.** -/
theorem St.next [WellFoundedLT Λ] (up : ∀ r s t, le r s → sub s t → q r ≤ q t → le r t) (tr : ∀ a b c, sub a b → sub b c → q c ≤ q b → sub a c)
    (G : St le sub q g) (H : ∃ h, Bad le h ∧ Below sub h g) : ∃ g', St le sub q g' ∧ Prec sub q g' g := by
  obtain ⟨h,⟨hb,hC⟩,hm⟩ := lex_min (le:=le) q (fun i y => ∃ x, g i = some x ∧ sub y x) H
  have hreg : ∀ i j x y, i < j → h i = some x → h j = some y → q x ≤ q y := fun i j x y ij a b => hm i x a h ⟨hb,hC⟩ (fun _ _ => rfl) j y ij.le b
  have hq : ∀ i y x, h i = some y → g i = some x → q x ≤ q y := G.inv h hb hC
  have ex : ∃ k, ∃ x, h k = some x := by obtain ⟨i,_,x,e⟩ := hb.inf 0; exact ⟨i,x,e⟩
  classical
  let k := Nat.find ex
  have hk : ∃ x, h k = some x := Nat.find_spec ex
  have cr : ∀ i j x y, i < k → k ≤ j → g i = some x → h j = some y → ¬ le x y := fun i j x y a b e e' l => by
    obtain ⟨z,hz,s⟩ := hC j y e'
    exact G.bad.bad i j x z (by omega) e hz (up _ _ _ l s (G.reg i j x z (by omega) e hz))
  let g' : ℕ → Option X := fun i => if i < k then g i else h i
  have g1 : ∀ i, i < k → g' i = g i := fun i a => if_pos a
  have g2 : ∀ i, k ≤ i → g' i = h i := fun i a => if_neg (by omega)
  refine ⟨g',⟨G.bad.cut hb k cr,fun i j x y ij e e' => ?_,fun f fb fs n y x e e' => ?_⟩,k,by rw [g2 k le_rfl]; exact hk,g1,fun i y a e => ?_⟩
  · by_cases cj : j < k
    · rw [g1 _ cj] at e'; rw [g1 _ (ij.trans cj)] at e; exact G.reg i j x y ij e e'
    · rw [g2 _ (by omega)] at e'
      by_cases ci : i < k
      · rw [g1 _ ci] at e
        obtain ⟨z,hz,_⟩ := hC j y e'
        exact (G.reg i j x z ij e hz).trans (hq j y z e' hz)
      · rw [g2 _ (by omega)] at e; exact hreg i j x y ij e e'
  · have fg : Below sub f g := fun i y e => by
      obtain ⟨x,hx,s⟩ := fs i y e
      by_cases c : i < k
      · rw [g1 _ c] at hx; exact ⟨x,hx,s⟩
      · rw [g2 _ (by omega)] at hx
        obtain ⟨z,hz,s'⟩ := hC i x hx
        exact ⟨z,hz,tr _ _ _ s s' (hq i x z hx hz)⟩
    by_cases c : n < k
    · rw [g1 _ c] at e'; exact G.inv f fb fg n y x e e'
    · rw [g2 _ (by omega)] at e'
      refine hm n x e' (fun i => if i < n then h i else f i) ⟨hb.cut fb n fun i j x y a b e e' l => ?_,fun i y e => ?_⟩ (fun i a => if_pos a) n y le_rfl (by rw [if_neg (by omega)]; exact e)
      · obtain ⟨z,hz,s⟩ := fs j y e'
        rw [g2 _ (by omega)] at hz
        exact hb.bad i j x z (by omega) e hz (up _ _ _ l s (hreg i j x z (by omega) e hz))
      · beta_reduce at e
        by_cases w : i < n
        · rw [if_pos w] at e; exact hC i y e
        · rw [if_neg w] at e; exact fg i y e
  · rw [g2 i a] at e
    obtain ⟨x,hx,s⟩ := hC i y e
    exact ⟨x,hx,s,hq i y x e hx⟩

/-- **The limit of a chain.** -/
theorem St.limit (wf : WellFounded sub) (tr : ∀ a b c, sub a b → sub b c → q c ≤ q b → sub a c) (C : Set (ℕ → Option X)) (hC : ∀ g ∈ C, St le sub q g) (ne : C.Nonempty)
    (ch : ∀ g ∈ C, ∀ g' ∈ C, g = g' ∨ Prec sub q g g' ∨ Prec sub q g' g) : ∃ f, St le sub q f ∧ ∀ g ∈ C, f = g ∨ Prec sub q f g := by
  classical
  have ptr : ∀ {a b c : ℕ → Option X}, (a = b ∨ Prec sub q a b) → (b = c ∨ Prec sub q b c) → (a = c ∨ Prec sub q a c) := by
    rintro a b c (rfl|⟨k,A⟩) (rfl|⟨k',B⟩)
    · exact .inl rfl
    · exact .inr ⟨k',B⟩
    · exact .inr ⟨k,A⟩
    · exact .inr ⟨_,A.trans tr B⟩
  -- no later sequence changes anything before `B`
  let Sta : (ℕ → Option X) → ℕ → Prop := fun g B => ∀ g' ∈ C, Prec sub q g' g → ∀ i, i < B → g' i = g i
  have low : ∀ {g g' : ℕ → Option X} {B k}, g' ∈ C → Sta g B → PrecAt sub q k g' g → B ≤ k := fun {g g' B k} m st A => by
    by_contra c; exact A.ne wf (st g' m ⟨k,A⟩ k (by omega))
  have ex : ∀ B, ∀ g ∈ C, ∃ g' ∈ C, (g' = g ∨ Prec sub q g' g) ∧ Sta g' B := by
    intro B
    induction B with
    | zero => exact fun g m => ⟨g,m,.inl rfl,fun _ _ _ i a => by omega⟩
    | succ B ih =>
      intro g m
      obtain ⟨g₁,m₁,r₁,s₁⟩ := ih g m
      rcases c : g₁ B with _|x₁
      · refine ⟨g₁,m₁,r₁,fun g' m' ⟨k,A⟩ i a => ?_⟩
        have := low m' s₁ A
        rcases this.eq_or_lt with rfl|w
        · obtain ⟨y,hy⟩ := A.at'
          obtain ⟨x,hx,_⟩ := A.new _ y le_rfl hy
          rw [c] at hx; cases hx
        · exact A.old i (by omega)
      · let V : Set X := {x | ∃ g₂ ∈ C, (g₂ = g₁ ∨ Prec sub q g₂ g₁) ∧ g₂ B = some x}
        obtain ⟨x,⟨g₂,m₂,r₂,e₂⟩,least⟩ := wf.has_min V ⟨x₁,g₁,m₁,.inl rfl,c⟩
        refine ⟨g₂,m₂,ptr r₂ r₁,fun g' m' P i a => ?_⟩
        have r' := ptr (.inr P) r₂
        have below : ∀ {f}, f ∈ C → (f = g₁ ∨ Prec sub q f g₁) → ∀ i, i < B → f i = g₁ i := fun mf r i a => by
          rcases r with rfl|r
          · rfl
          · exact s₁ _ mf r i a
        obtain ⟨k,A⟩ := P
        have kB : B ≤ k := by
          by_contra w
          exact A.ne wf (by rw [below m' r' k (by omega),below m₂ r₂ k (by omega)])
        rcases kB.eq_or_lt with rfl|w
        · exfalso
          obtain ⟨y,hy⟩ := A.at'
          obtain ⟨z,hz,s,_⟩ := A.new _ y le_rfl hy
          rw [e₂] at hz; cases hz
          exact least y ⟨g',m',r',hy⟩ s
        · exact A.old i (by omega)
  obtain ⟨g₀,m₀⟩ := ne
  choose! G Gm Gr Gs using ex
  let f : ℕ → Option X := fun i => G (i+1) g₀ i
  have fe : ∀ {g B i}, g ∈ C → Sta g B → i < B → f i = g i := fun {g B i} m s a => by
    have h1 := Gs (i+1) g₀ m₀
    have h2 := Gm (i+1) g₀ m₀
    rcases ch _ h2 _ m with e|e|e
    · exact congrFun e i
    · exact s _ h2 e i a
    · exact (h1 _ m e i (by omega)).symm
  have rel : ∀ g ∈ C, ∀ i y, f i = some y → ∃ x, g i = some x ∧ (y = x ∨ sub y x ∧ q x ≤ q y) := fun g m i y e => by
    rw [fe (Gm (i+1) g m) (Gs (i+1) g m) (Nat.lt_succ_self i)] at e
    rcases Gr (i+1) g m with r|⟨k,A⟩
    · rw [r] at e; exact ⟨y,e,.inl rfl⟩
    · by_cases c : i < k
      · rw [A.old i c] at e; exact ⟨y,e,.inl rfl⟩
      · obtain ⟨x,hx,s⟩ := A.new i y (by omega) e; exact ⟨x,hx,.inr s⟩
  refine ⟨f,⟨⟨fun n => ?_,fun i j x y ij a b => ?_⟩,fun i j x y ij a b => ?_,fun h hb hs k y x e e' => ?_⟩,fun g m => ?_⟩
  · -- the first place from `n` on is never lost
    have m := Gm n g₀ m₀; have s := Gs n g₀ m₀
    have ex : ∃ b, n ≤ b ∧ ∃ x, G n g₀ b = some x := (hC _ m).bad.inf n
    let b := Nat.find ex
    obtain ⟨nb,x,hx⟩ : n ≤ b ∧ ∃ x, G n g₀ b = some x := Nat.find_spec ex
    refine ⟨b,nb,?_⟩
    rw [fe (Gm (b+1) _ m) (Gs (b+1) _ m) (Nat.lt_succ_self b)]
    have m' := Gm (b+1) _ m
    rcases Gr (b+1) _ m with r|⟨k,A⟩
    · rw [r]; exact ⟨x,hx⟩
    · have nk := low m' s A
      by_cases c : b < k
      · rw [A.old b c]; exact ⟨x,hx⟩
      · obtain ⟨y,hy⟩ := A.at'
        obtain ⟨z,hz,_⟩ := A.new k y le_rfl hy
        have : b ≤ k := Nat.find_min' ex ⟨nk,z,hz⟩
        obtain rfl : k = b := by omega
        exact ⟨y,hy⟩
  · have m := Gm (j+1) g₀ m₀; have s := Gs (j+1) g₀ m₀
    rw [fe m s (by omega)] at a b
    exact (hC _ m).bad.bad i j x y ij a b
  · have m := Gm (j+1) g₀ m₀; have s := Gs (j+1) g₀ m₀
    rw [fe m s (by omega)] at a b
    exact (hC _ m).reg i j x y ij a b
  · have m := Gm (k+1) g₀ m₀; have s := Gs (k+1) g₀ m₀
    rw [fe m s (by omega)] at e'
    refine (hC _ m).inv h hb (fun i y e => ?_) k y x e e'
    obtain ⟨z,hz,s1⟩ := hs i y e
    obtain ⟨w,hw,rfl|⟨s2,l⟩⟩ := rel _ m i z hz
    · exact ⟨z,hw,s1⟩
    · exact ⟨w,hw,tr _ _ _ s1 s2 l⟩
  · by_cases c : ∃ k, ∃ g' ∈ C, PrecAt sub q k g' g
    · let k := Nat.find c
      obtain ⟨g₁,m₁,A⟩ : ∃ g' ∈ C, PrecAt sub q k g' g := Nat.find_spec c
      have least : ∀ {k' g'}, g' ∈ C → PrecAt sub q k' g' g → k ≤ k' := fun m' A' => Nat.find_min' c ⟨_,m',A'⟩
      refine .inr ⟨k,?_,fun i a => ?_,fun i y a e => ?_⟩
      · rw [fe (Gm (k+1) _ m₁) (Gs (k+1) _ m₁) (Nat.lt_succ_self k)]
        rcases Gr (k+1) _ m₁ with r|⟨k₂,A₂⟩
        · rw [r]; exact A.at'
        · have := least (Gm (k+1) _ m₁) (A₂.trans tr A)
          rcases (show k ≤ k₂ by omega).eq_or_lt with w|w
          · have := A₂.at'; rw [← w] at this; exact this
          · rw [A₂.old k w]; exact A.at'
      · rw [fe (Gm (i+1) _ m) (Gs (i+1) _ m) (Nat.lt_succ_self i)]
        rcases Gr (i+1) _ m with r|⟨k₂,A₂⟩
        · rw [r]
        · exact A₂.old i (a.trans_le (least (Gm (i+1) _ m) A₂))
      · obtain ⟨x,hx,w⟩ := rel g₁ m₁ i y e
        obtain ⟨z,hz,s,l⟩ := A.new i x a hx
        rcases w with rfl|⟨s',l'⟩
        · exact ⟨z,hz,s,l⟩
        · exact ⟨z,hz,tr _ _ _ s' s l,l.trans l'⟩
    · refine .inl (funext fun i => fe (B:=i+1) m (fun g' m' ⟨k,A⟩ => (c ⟨k,g',m',A⟩).elim) (Nat.lt_succ_self i))

/-- **The minimality principle for labels in a well-order.** `up`: what goes into a part of `t` and has a label of at most that of `t` goes into `t`. `tr`: parts of parts are parts, if the label in the middle is at least the last. -/
theorem min_gap [WellFoundedLT Λ] (wf : WellFounded sub) (up : ∀ r s t, le r s → sub s t → q r ≤ q t → le r t) (tr : ∀ a b c, sub a b → sub b c → q c ≤ q b → sub a c)
    (H : ¬ WqoGap.Wq le) : ∃ g, Bad le g ∧ (∀ i j x y, i < j → g i = some x → g j = some y → q x ≤ q y) ∧ ∀ h, Bad le h → ¬ Below sub h g := by
  have ⟨f,hf⟩ : ∃ f : ℕ → X, ∀ i j, i < j → ¬ le (f i) (f j) := by unfold WqoGap.Wq at H; push Not at H; exact H
  obtain ⟨g,⟨gb,_⟩,gm⟩ := lex_min (le:=le) q (fun _ _ => True) ⟨fun i => some (f i),⟨fun n => ⟨n,le_rfl,_,rfl⟩,fun i j x y ij a b => by cases a; cases b; exact hf i j ij⟩,fun _ _ _ => trivial⟩
  have greg : ∀ i j x y, i < j → g i = some x → g j = some y → q x ≤ q y := fun i j x y ij a b => gm i x a g ⟨gb,fun _ _ _ => trivial⟩ (fun _ _ => rfl) j y ij.le b
  have g0 : St le sub q g := ⟨gb,greg,fun h hb hs k y x e e' => gm k x e' (fun i => if i < k then g i else h i) ⟨gb.cut hb k fun i j x y a b e e' l => by
      obtain ⟨z,hz,s⟩ := hs j y e'
      exact gb.bad i j x z (by omega) e hz (up _ _ _ l s (greg i j x z (by omega) e hz)),fun _ _ _ => trivial⟩
    (fun i a => if_pos a) k y le_rfl (by rw [if_neg (lt_irrefl k)]; exact e)⟩
  obtain ⟨m,hm⟩ := exists_maximal_of_chains_bounded (α:={g // St le sub q g}) (r:=fun a b => b.1 = a.1 ∨ Prec sub q b.1 a.1) (fun c hc => by
      rcases c.eq_empty_or_nonempty with rfl|ne
      · exact ⟨⟨g,g0⟩,fun _ a => a.elim⟩
      · obtain ⟨f,F,hf⟩ := St.limit wf tr (Subtype.val '' c) (by rintro _ ⟨a,_,rfl⟩; exact a.2) (ne.image _) (by
          rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
          by_cases w : a = b
          · exact .inl (congrArg _ w)
          · rcases hc ha hb w with (r|r)|(r|r)
            · exact .inl r.symm
            · exact .inr (.inr r)
            · exact .inl r
            · exact .inr (.inl r))
        exact ⟨⟨f,F⟩,fun a ha => hf _ ⟨a,ha,rfl⟩⟩) (by
      rintro a b c (r|⟨k,A⟩) (r'|⟨k',A'⟩)
      · exact .inl (r'.trans r)
      · rw [r] at A'; exact .inr ⟨k',A'⟩
      · rw [← r'] at A; exact .inr ⟨k,A⟩
      · exact .inr ⟨_,A'.trans tr A⟩)
  refine ⟨m.1,m.2.bad,m.2.reg,fun h hb hs => ?_⟩
  obtain ⟨g',G',⟨k,A⟩⟩ := m.2.next up tr ⟨h,hb,hs⟩
  rcases hm ⟨g',G'⟩ (.inr ⟨k,A⟩) with r|⟨k',A'⟩
  · simp only at r; rw [← r] at A; exact A.irr wf
  · exact (A'.trans tr A).irr wf
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGord

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.min_gap
