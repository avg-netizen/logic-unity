import LogicUnity.CrossRepo.RoadCrossRootWqoGordTree
import LogicUnity.CrossRepo.RoadCrossRootWqoGapMap
import Mathlib.SetTheory.Ordinal.Basic
/-!
# The gap theorem for maps of rows, labels in a well-order

A finite ordered tree is given by the depths `e` of its rows from row 2 on (`Gr`), the label `l r` of row `r ≥ 3` belongs to the edge from its parent to `r`, as in `GapThm`.
* `row_forest`: the rows `s, …, t-1` are the vertices of a forest; order and ancestors agree.
* `BMap`: a map as in `UMap` which also sends greatest common ancestors to greatest common ancestors, and keeps a further relation `D` of marks at the rows. `BMap.an`: ancestors in both directions. `BMap.apart`: different children of a row go above different children of its image.
* **`gap_rows`**: labels in any well-order `Λ`, marks in any well-quasi-order: in every infinite sequence of trees an earlier one has a `BMap` to a later one. The row 2 goes to row 2; the label of row 2 plays no part, its mark is kept.
* `gap_rows'`: without marks. `wf_of_gap`: for a linear order `Λ` well-foundedness is also necessary. `kept_rows`: finitely many labels, which are kept. **`gap_sum`**: labels from `ω+k`. **`gap_ord`**: labels are arbitrary ordinals. `gap_thm'`: `GapThm` as a case.
-/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGord
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest (Gr Par Up UMap GapThm)
open WqoGap (Wq)
open Fr
/-- `x` is `y` or on the way from `y` to the root. -/
def UpE (e : ℕ → ℕ) (x y : ℕ) : Prop := x = y ∨ Up e x y
theorem UpE.le {e : ℕ → ℕ} {x y : ℕ} (h : UpE e x y) : x ≤ y := by rcases h with h|h; exacts [h.le,h.1.le]

/-- The rows `s, …, t-1` as a forest; the entry of a vertex is `(i,r)` with its row `r`. -/
structure RF (e : ℕ → ℕ) (i s t : ℕ) (F : Fr (ℕ × ℕ)) : Prop where
  rng : ∀ p, (val F p).1 = i ∧ s ≤ (val F p).2 ∧ (val F p).2 < t
  sur : ∀ r, s ≤ r → r < t → ∃ p, (val F p).2 = r
  bf : ∀ p p', Bf F p p' ↔ (val F p).2 < (val F p').2
  an : ∀ p p', An F p p' ↔ UpE e (val F p).2 (val F p').2
/-- **The rows are a forest.** -/
theorem row_forest (e : ℕ → ℕ) (i : ℕ) : ∀ k d s t, t ≤ s+k → s ≤ t → (s < t → e s = d) → (∀ r, s ≤ r → r < t → d ≤ e r) → (∀ r, s ≤ r → r+1 < t → e (r+1) ≤ e r+1) → ∃ F, RF e i s t F := by
  intro k
  induction k with
  | zero => intro d s t a b _ _ _; exact ⟨.nil,fun p => p.elim,fun r a b => by omega,fun p => p.elim,fun p => p.elim⟩
  | succ k ih =>
    intro d s t a b c H H'
    rcases b.eq_or_lt with rfl|b
    · exact ⟨.nil,fun p => p.elim,fun r a b => by omega,fun p => p.elim,fun p => p.elim⟩
    have ex : ∃ m, s < m ∧ (m = t ∨ e m = d) := ⟨t,b,.inl rfl⟩
    classical
    let m := Nat.find ex
    obtain ⟨sm,hm⟩ : s < m ∧ (m = t ∨ e m = d) := Nat.find_spec ex
    have mt : m ≤ t := Nat.find_min' ex ⟨b,.inl rfl⟩
    have mn : ∀ r, s < r → r < m → d+1 ≤ e r := fun r p q => by
      have h1 := Nat.find_min ex q
      have h2 := H r p.le (by omega)
      have : e r ≠ d := fun h => h1 ⟨p,.inr h⟩
      omega
    obtain ⟨T,hT⟩ := ih (d+1) (s+1) m (by omega) sm (fun p => le_antisymm (by have := H' s le_rfl (by omega); rw [c b] at this; exact this) (mn _ (by omega) p)) (fun r p q => mn r p q) fun r p q => H' r (by omega) (by omega)
    obtain ⟨R,hR⟩ := ih d m t (by omega) mt (fun p => hm.resolve_left (by omega)) (fun r p q => H r (by omega) q) fun r p q => H' r (by omega) q
    refine ⟨.cons (i,s) T R,?_,?_,?_,?_⟩
    · rintro ((_|p)|p)
      · exact ⟨rfl,le_rfl,b⟩
      · have := hT.rng p; exact ⟨this.1,show s ≤ (val T p).2 by omega,show (val T p).2 < t by omega⟩
      · have := hR.rng p; exact ⟨this.1,show s ≤ (val R p).2 by omega,this.2.2⟩
    · intro r a b
      rcases a.eq_or_lt with rfl|a
      · exact ⟨.inl none,rfl⟩
      · rcases Nat.lt_or_ge r m with w|w
        · obtain ⟨p,h⟩ := hT.sur r a w; exact ⟨.inl (some p),h⟩
        · obtain ⟨p,h⟩ := hR.sur r w b; exact ⟨.inr p,h⟩
    · rintro ((_|p)|p) ((_|q)|q)
      · exact iff_of_false id (lt_irrefl s)
      · exact iff_of_true trivial (show s < (val T q).2 by have := hT.rng q; omega)
      · exact iff_of_true trivial (show s < (val R q).2 by have := hR.rng q; omega)
      · exact iff_of_false id (show ¬ (val T p).2 < s by have := hT.rng p; omega)
      · exact hT.bf p q
      · exact iff_of_true trivial (show (val T p).2 < (val R q).2 by have := hT.rng p; have := hR.rng q; omega)
      · exact iff_of_false id (show ¬ (val R p).2 < s by have := hR.rng p; omega)
      · exact iff_of_false id (show ¬ (val R p).2 < (val T q).2 by have := hR.rng p; have := hT.rng q; omega)
      · exact hR.bf p q
    · rintro ((_|p)|p) ((_|q)|q)
      · exact iff_of_true trivial (.inl rfl)
      · have := hT.rng q
        exact iff_of_true trivial (.inr ⟨show s < (val T q).2 by omega,fun r h1 h2 => by have h2 : r ≤ (val T q).2 := h2; have := mn r h1 (by omega); have := c b; change e s < _; omega⟩)
      · have := hR.rng q
        refine iff_of_false id fun h => ?_
        have h : UpE e s (val R q).2 := h
        rcases h with h|h
        · omega
        · have := h.2 m sm this.2.1; have := c b; have := hm.resolve_left (by omega); omega
      · have := hT.rng p
        exact iff_of_false id fun h => by have : (val T p).2 ≤ s := UpE.le h; omega
      · exact hT.an p q
      · have h1 := hT.rng p; have h2 := hR.rng q
        refine iff_of_false id fun h => ?_
        have h : UpE e (val T p).2 (val R q).2 := h
        rcases h with h|h
        · omega
        · have := h.2 m h1.2.2 h2.2.1; have := mn _ h1.2.1 h1.2.2; have := hm.resolve_left (by omega); omega
      · have := hR.rng p
        exact iff_of_false id fun h => by have : (val R p).2 ≤ s := UpE.le h; omega
      · have := hR.rng p; have := hT.rng q
        exact iff_of_false id fun h => by have : (val R p).2 ≤ (val T q).2 := UpE.le h; omega
      · exact hR.an p q

/-- A map of rows as in `UMap`, which also keeps marks (`mark`) and sends greatest common ancestors to greatest common ancestors (`mt`): if `x` is below or equal to `f i` and `f j`, then it is below or equal to `f c` for a common `c` of `i` and `j`. -/
structure BMap {Λ β : Type*} [LE Λ] (D : β → β → Prop) (e : ℕ → ℕ) (l : ℕ → Λ) (d : ℕ → β) (n : ℕ) (e' : ℕ → ℕ) (l' : ℕ → Λ) (d' : ℕ → β) (m : ℕ) (f : ℕ → ℕ) : Prop extends UMap e l n e' l' m f where
  mark : ∀ i, 2 ≤ i → i ≤ n → D (d i) (d' (f i))
  mt : ∀ i j x, 2 ≤ i → i ≤ n → 2 ≤ j → j ≤ n → 2 ≤ x → UpE e' x (f i) → UpE e' x (f j) → ∃ c, 2 ≤ c ∧ UpE e c i ∧ UpE e c j ∧ UpE e' x (f c)
section
variable {Λ β : Type*} [LE Λ] {D : β → β → Prop} {e e' : ℕ → ℕ} {l l' : ℕ → Λ} {d d' : ℕ → β} {n m : ℕ} {f : ℕ → ℕ}
/-- What goes below the image of `j` is an ancestor of `j`. -/
theorem BMap.an (M : BMap D e l d n e' l' d' m f) {i j : ℕ} (i2 : 2 ≤ i) (hi : i ≤ n) (j2 : 2 ≤ j) (hj : j ≤ n) (h : UpE e' (f i) (f j)) : UpE e i j := by
  have f2 : 2 ≤ f i := by
    rcases i2.eq_or_lt with rfl|w
    · exact M.two.ge
    · have := M.mono 2 i le_rfl w hi; rw [M.two] at this; omega
  obtain ⟨c,c2,h1,h2,h3⟩ := M.mt i j (f i) i2 hi j2 hj f2 (.inl rfl) h
  rcases h1.le.eq_or_lt with rfl|w
  · exact h2
  · have := M.mono c i c2 w hi; have := h3.le; omega
/-- **Branches stay apart**: a row that is below or equal to the images of two different children of `z` is below or equal to the image of `z`. -/
theorem BMap.apart (M : BMap D e l d n e' l' d' m f) {z i j x : ℕ} (z2 : 2 ≤ z) (hi : i ≤ n) (hj : j ≤ n) (ij : i ≠ j) (a : Par e z i) (b : Par e z j) (x2 : 2 ≤ x)
    (h : UpE e' x (f i)) (k : UpE e' x (f j)) : x ≤ f z := by
  have := a.1; have := b.1
  obtain ⟨c,c2,h1,h2,h3⟩ := M.mt i j x (by omega) hi (by omega) hj x2 h k
  have cz : c ≤ z := by
    have key : ∀ {i}, Par e z i → UpE e c i → c ≠ i → c ≤ z := fun {i} a h w => by
      by_contra q
      rcases h with h|h
      · exact w h
      · have := h.2 i h.1 le_rfl; have := a.2.2 c (by omega) h.1.le; have := a.2.1; omega
    by_cases w : c = i
    · exact key b h2 fun h => ij (w.symm.trans h)
    · exact key a h1 w
  rcases cz.eq_or_lt with rfl|w
  · exact h3.le
  · have := M.mono c z c2 w (by omega); have := h3.le; omega
end

/-- **The gap theorem for finite ordered trees with edge labels in a well-order**, with marks at the rows. -/
theorem gap_rows {Λ β : Type*} [LinearOrder Λ] [WellFoundedLT Λ] {D : β → β → Prop} (hD : Wq D) (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → Λ) (d : ℕ → ℕ → β) (n : ℕ → ℕ) (G : ∀ i, Gr (e i) (n i)) :
    ∃ i j f, i < j ∧ BMap D (e i) (l i) (d i) (n i) (e j) (l j) (d j) (n j) f := by
  by_cases c : ∃ i, n i < 2
  · obtain ⟨i,c⟩ := c
    exact ⟨i,i+1,id,by omega,⟨⟨rfl,fun i j a b c => b,fun i a b => by omega,fun i a b => by omega,fun z i a b P => by have := P.1; omega,fun z i a b P => by have := P.1; omega⟩,
      fun i a b => by omega,fun i j x a b => by omega⟩⟩
  push Not at c
  have key : ∀ i, ∃ F, RF (e i) i 3 (n i+1) F := fun i => by
    have g := G i; have := c i
    exact row_forest (e i) i (n i) (e i 2+1) 3 _ (by omega) (by omega) (fun h => le_antisymm (g.one 2 le_rfl (by omega)) (g.root 3 le_rfl (by omega)))
      (fun r a b => g.root r a (by omega)) fun r a b => g.one r (by omega) (by omega)
  choose F hF using key
  let q : ℕ × ℕ → Λ := fun v => l v.1 v.2
  let D' : ℕ × ℕ → ℕ × ℕ → Prop := fun v w => D (d v.1 v.2) (d w.1 w.2)
  have hD' : Wq D' := fun f => hD fun k => d (f k).1 (f k).2
  obtain ⟨g,gm,hg⟩ := (hD.on (P:=Set.univ)).hom (fun i => d i 2) fun _ => trivial
  obtain ⟨a,b,φ,ab,M⟩ := forest_maps q hD' fun k => F (g k)
  have ij := gm ab
  have mark := hg a b ab
  generalize g a = i, g b = j at *
  have Fi := hF i; have Fj := hF j; have ci := c i; have cj := c j
  classical
  let f : ℕ → ℕ := fun r => if r = 2 then 2 else if h : ∃ p, (val (F i) p).2 = r then (val (F j) (φ h.choose)).2 else 0
  have f2 : f 2 = 2 := if_pos rfl
  have inj : ∀ p p', (val (F i) p).2 = (val (F i) p').2 → p = p' := by
    -- the order of the vertices is total
    have tot : ∀ (F : Fr (ℕ × ℕ)) (p p' : Pos F), p = p' ∨ Bf F p p' ∨ Bf F p' p := by
      intro F
      induction F with
      | nil => exact fun p => p.elim
      | cons v t r ih ih' =>
        rintro ((_|p)|p) ((_|q)|q)
        · exact .inl rfl
        · exact .inr (.inl trivial)
        · exact .inr (.inl trivial)
        · exact .inr (.inr trivial)
        · exact (ih p q).imp (fun h => by rw [h]) id
        · exact .inr (.inl trivial)
        · exact .inr (.inr trivial)
        · exact .inr (.inr trivial)
        · exact (ih' p q).imp (fun h => by rw [h]) id
    intro p p' h
    rcases tot _ p p' with w|w|w
    · exact w
    · have := (Fi.bf _ _).mp w; omega
    · have := (Fi.bf _ _).mp w; omega
  have fv : ∀ p, f (val (F i) p).2 = (val (F j) (φ p)).2 := fun p => by
    have := Fi.rng p
    have h : ∃ p', (val (F i) p').2 = (val (F i) p).2 := ⟨p,rfl⟩
    have w : f (val (F i) p).2 = (val (F j) (φ h.choose)).2 := by
      change (if _ then _ else _) = _
      rw [if_neg (by omega),dif_pos h]
    rw [w,inj _ _ h.choose_spec]
  have row : ∀ r, 3 ≤ r → r ≤ n i → ∃ p, (val (F i) p).2 = r := fun r a b => Fi.sur r a (by omega)
  have lab : ∀ p, q (val (F i) p) = l i (val (F i) p).2 := fun p => by change l (val (F i) p).1 _ = _; rw [(Fi.rng p).1]
  have lab' : ∀ p, q (val (F j) p) = l j (val (F j) p).2 := fun p => by change l (val (F j) p).1 _ = _; rw [(Fj.rng p).1]
  have rt : ∀ {k x}, 2 < x → x ≤ n k → Up (e k) 2 x := fun {k x} a b => ⟨a,fun r p w => (G k).root r p (by omega)⟩
  refine ⟨i,j,f,ij,⟨⟨f2,fun r r' a b h => ?_,fun r a b => ?_,fun r a b => ?_,fun z r a b P => ?_,fun z r a b P => ?_⟩,fun r a b => ?_,fun r r' x a b a' b' x2 h h' => ?_⟩⟩
  · obtain ⟨p',rfl⟩ := row r' (by omega) h
    rw [fv]
    rcases a.eq_or_lt with rfl|a
    · rw [f2]; have := Fj.rng (φ p'); omega
    · obtain ⟨p,rfl⟩ := row r a (by omega)
      rw [fv]; exact (Fj.bf _ _).mp (M.bf _ _ ((Fi.bf _ _).mpr b))
  · rcases a.eq_or_lt with rfl|a
    · rw [f2]; exact cj
    · obtain ⟨p,rfl⟩ := row r a b
      rw [fv]; have := Fj.rng (φ p); omega
  · obtain ⟨p,rfl⟩ := row r a b
    rw [fv,← lab,← lab']; exact M.lb p
  · have zr := P.1
    obtain ⟨p',rfl⟩ := row r (by omega) b
    have R := Fj.rng (φ p')
    rcases a.eq_or_lt with rfl|a
    · rw [f2,fv]; exact rt (by omega) (by omega)
    · obtain ⟨p,rfl⟩ := row z a (by omega)
      rw [fv,fv]
      have h1 := (Fj.an _ _).mp ((M.an _ _).mp ((Fi.an p p').mpr (.inr ⟨P.1,P.2.2⟩)))
      have h2 := (Fj.bf _ _).mp (M.bf _ _ ((Fi.bf p p').mpr zr))
      rcases h1 with h1|h1
      · omega
      · exact h1
  · intro x fx U
    have zr := P.1
    obtain ⟨p',rfl⟩ := row r (by omega) b
    rw [fv] at U
    have R := Fj.rng (φ p')
    have x3 : 3 ≤ x := by
      rcases a.eq_or_lt with rfl|a
      · rw [f2] at fx; omega
      · obtain ⟨p,rfl⟩ := row z a (by omega)
        rw [fv] at fx; have := Fj.rng (φ p); omega
    obtain ⟨y,rfl⟩ := Fj.sur x x3 (by have := U.1; omega)
    rw [← lab,← lab']
    refine M.gp p' y ((Fj.an _ _).mpr (.inr U)) fun c h1 h2 h3 => ?_
    have cu := (Fi.an _ _).mp h1
    have cne : (val (F i) c).2 ≠ (val (F i) p').2 := fun h => h2 (inj _ _ h)
    have cu := cu.resolve_left cne
    have cz : (val (F i) c).2 ≤ z := by
      by_contra w
      have := cu.2 _ cu.1 le_rfl; have := P.2.2 _ (by omega) cu.1.le; have := P.2.1; omega
    have c3 := (Fi.rng c).2.1
    have yc := ((Fj.an _ _).mp h3).le
    obtain ⟨p,rfl⟩ := row z (by omega) (by omega)
    rw [fv] at fx
    rcases cz.eq_or_lt with w|w
    · rw [inj _ _ w] at yc; omega
    · have := (Fj.bf _ _).mp (M.bf _ _ ((Fi.bf c p).mpr w)); omega
  · rcases a.eq_or_lt with rfl|a
    · rw [f2]; exact mark
    · obtain ⟨p,rfl⟩ := row r a b
      have := M.dc p
      change D (d (val (F i) p).1 _) (d (val (F j) (φ p)).1 _) at this
      rw [(Fi.rng p).1,(Fj.rng (φ p)).1] at this
      rw [fv]; exact this
  · have low : ∀ {r}, 2 ≤ r → r ≤ n i → UpE (e i) 2 r := fun {r} a b => by
      rcases a.eq_or_lt with rfl|a
      · exact .inl rfl
      · exact .inr (rt a b)
    rcases x2.eq_or_lt with rfl|x3
    · exact ⟨2,le_rfl,low a b,low a' b',.inl f2.symm⟩
    have r3 : 3 ≤ r := by
      rcases a.eq_or_lt with rfl|a
      · rw [f2] at h; have := h.le; omega
      · exact a
    have r3' : 3 ≤ r' := by
      rcases a'.eq_or_lt with rfl|a
      · rw [f2] at h'; have := h'.le; omega
      · exact a
    obtain ⟨p,rfl⟩ := row r r3 b
    obtain ⟨p',rfl⟩ := row r' r3' b'
    rw [fv] at h h'
    obtain ⟨y,rfl⟩ := Fj.sur x x3 (by have := h.le; have := Fj.rng (φ p); omega)
    obtain ⟨c,h1,h2,h3⟩ := M.mt p p' y ((Fj.an _ _).mpr h) ((Fj.an _ _).mpr h')
    exact ⟨_,by have := Fi.rng c; omega,(Fi.an _ _).mp h1,(Fi.an _ _).mp h2,by rw [fv]; exact (Fj.an _ _).mp h3⟩

/-- Without marks. -/
theorem gap_rows' {Λ : Type*} [LinearOrder Λ] [WellFoundedLT Λ] (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → Λ) (n : ℕ → ℕ) (G : ∀ i, Gr (e i) (n i)) :
    ∃ i j f, i < j ∧ BMap (fun _ _ : Unit => True) (e i) (l i) (fun _ => ()) (n i) (e j) (l j) (fun _ => ()) (n j) f :=
  gap_rows (fun _ => ⟨0,1,by omega,trivial⟩) e l (fun _ _ => ()) n G
/-- **Labels are ordinals.** -/
theorem gap_ord (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → Ordinal.{0}) (n : ℕ → ℕ) (G : ∀ i, Gr (e i) (n i)) :
    ∃ i j f, i < j ∧ BMap (fun _ _ : Unit => True) (e i) (l i) (fun _ => ()) (n i) (e j) (l j) (fun _ => ()) (n j) f := gap_rows' e l n G
/-- A sum of two well-orders, the first before the second. -/
theorem sum_wf (α β : Type*) [LinearOrder α] [LinearOrder β] [WellFoundedLT α] [WellFoundedLT β] : WellFoundedLT (α ⊕ₗ β) :=
  ⟨Sum.lex_wf (wellFounded_lt (α:=α)) (wellFounded_lt (α:=β))⟩
/-- **Labels from `ω+k`**: the numbers, and above them `k` further labels. -/
theorem gap_sum (k : ℕ) (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → ℕ ⊕ₗ Fin k) (n : ℕ → ℕ) (G : ∀ i, Gr (e i) (n i)) :
    ∃ i j f, i < j ∧ BMap (fun _ _ : Unit => True) (e i) (l i) (fun _ => ()) (n i) (e j) (l j) (fun _ => ()) (n j) f :=
  have := sum_wf ℕ (Fin k); gap_rows' e l n G
/-- `GapThm` as a case: labels in `ℕ ∪ {⊤}`; the branches are forgotten. -/
theorem gap_thm' : GapThm := fun e l n G => by
  obtain ⟨i,j,f,ij,M⟩ := gap_rows' e l n G
  exact ⟨i,j,f,ij,M.toUMap⟩
/-- Labels of rows as marks, with a finite set of labels: they are kept. -/
theorem kept_rows {L : Type*} [LinearOrder L] [Finite L] (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → L) (n : ℕ → ℕ) (G : ∀ i, Gr (e i) (n i)) :
    ∃ i j f, i < j ∧ BMap Eq (e i) (l i) (l i) (n i) (e j) (l j) (l j) (n j) f := by
  refine gap_rows (fun f => ?_) e l l n G
  obtain ⟨i,j,ij,h⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases Nat.lt_or_gt_of_ne ij with w|w
  · exact ⟨i,j,w,h⟩
  · exact ⟨j,i,w,h.symm⟩
/-- **For a linear order of labels "well-founded" is also necessary**: trees with one edge show it, already for maps as in `UMap`. -/
theorem wf_of_gap {Λ : Type*} [LinearOrder Λ] (H : ∀ (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → Λ) (n : ℕ → ℕ), (∀ i, Gr (e i) (n i)) → ∃ i j f, i < j ∧ UMap (e i) (l i) (n i) (e j) (l j) (n j) f) : WellFoundedLT Λ := by
  refine ⟨RelEmbedding.wellFounded_iff_isEmpty.mpr ⟨fun g => ?_⟩⟩
  obtain ⟨i,j,f,ij,M⟩ := H (fun _ r => r) (fun i _ => g i) (fun _ => 3) fun i => ⟨fun r a _ => show 2 < r by omega,fun r _ _ => le_rfl⟩
  exact absurd (M.num 3 le_rfl le_rfl) (not_le.mpr (g.map_rel_iff.mpr ij))
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGord

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.gap_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.gap_ord
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.gap_thm'
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.kept_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.BMap.apart
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.wf_of_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGord.gap_sum
