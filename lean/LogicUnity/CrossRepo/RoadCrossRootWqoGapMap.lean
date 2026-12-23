import LogicUnity.CrossRepo.RoadCrossRootWqoGapTop
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftStat
/-!
# The gap theorem

Finite ordered trees are given by the depths `e` of the rows, as in `Gr`.
* `Enc e l d s t F`: the rows from `s` to `t-1` are the forest `F` with roots of depth `d`. `enc_ex`: there is such an `F`. `gp_map`: `Gp F G` gives a map of the rows.
* **`gap_thm : GapThm`**, **`gap_law_holds : GapLaw`**.
* **`gap_seq`**: the case of sequences with labels in `ℕ ∪ {⊤}`.
* `gap_eq_bad`: if the labels have to be kept, it is false, with trees of one edge.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGap
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest (Gr Par Up UMap GapThm GapLaw gap_law)
open Tr
variable {e e' : ℕ → ℕ} {l l' : ℕ → ℕ∞} {d d' s t u v m m' q r x z : ℕ} {F G : Tr} {f g : ℕ → ℕ}
inductive Enc (e : ℕ → ℕ) (l : ℕ → ℕ∞) : ℕ → ℕ → ℕ → Tr → Prop
  | nil (d s : ℕ) : Enc e l d s s .nil
  | cons {d s m t : ℕ} {T R : Tr} : e s = d → Enc e l (d+1) (s+1) m T → Enc e l d m t R → Enc e l d s t (.cons (l s) T R)
theorem Enc.le (h : Enc e l d s t F) : s ≤ t := by induction h with | nil => exact le_rfl | cons _ _ _ i j => omega
theorem Enc.low (h : Enc e l d s t F) : ∀ r, s ≤ r → r < t → d ≤ e r := by
  induction h with
  | nil => intro r a b; omega
  | @cons d s m t _ _ es _ _ i j =>
    intro r a b
    rcases a.eq_or_lt with rfl|a
    · exact es.ge
    · rcases Nat.lt_or_ge r m with c|c
      · have := i r a c; omega
      · exact j r c b
theorem Enc.first (h : Enc e l d s t F) (q : s < t) : e s = d := by
  cases h with
  | nil => omega
  | cons a _ _ => exact a
theorem Enc.split : ∀ (F : Tr) {G : Tr} {s : ℕ}, Enc e l d s t (F.app G) → ∃ m, Enc e l d s m F ∧ Enc e l d m t G
  | .nil,_,s,h => ⟨s,.nil _ _,h⟩
  | .cons _ _ R,_,_,h => by
    cases h with
    | cons a b c =>
      obtain ⟨m,p,q⟩ := Enc.split R c
      exact ⟨m,.cons a b p,q⟩
theorem Enc.app (h : Enc e l d s m F) (h' : Enc e l d m t G) : Enc e l d s t (F.app G) := by
  induction h with
  | nil => exact h'
  | cons a b _ _ i => exact .cons a b (i h')
theorem Enc.top (h : Enc e l d s t F) (L : ℕ∞) (q : F.Le L) : ∀ r, s ≤ r → r < t → e r = d → l r ≤ L := by
  induction h with
  | nil => intro r a b; omega
  | @cons d s m t _ _ es h1 _ i j =>
    intro r a b er
    rcases a.eq_or_lt with rfl|a
    · exact q.1
    · rcases Nat.lt_or_ge r m with c|c
      · have := h1.low r a c; omega
      · exact j q.2 r c b er
/-- Change the depths. -/
theorem Enc.re {k : ℕ → ℕ} (h : Enc e l d s t F) (c : ℕ) : (∀ r, s ≤ r → r < t → k r = e r+c) → Enc k l (d+c) s t F := by
  induction h with
  | nil => intro _; exact .nil _ _
  | @cons d s m t _ _ es h1 h2 i j =>
    intro H
    have := h1.le; have := h2.le
    refine .cons (by rw [H s le_rfl (by omega),es]) ?_ (j fun r a b => H r (by omega) b)
    rw [show d+c+1 = d+1+c by omega]
    exact i fun r a b => H r (by omega) (by omega)
/-- **The rows of a tree are a forest.** -/
theorem enc_ex (e : ℕ → ℕ) (l : ℕ → ℕ∞) : ∀ k d s t, t ≤ s+k → s ≤ t → (s < t → e s = d) → (∀ r, s ≤ r → r < t → d ≤ e r) → (∀ r, s ≤ r → r+1 < t → e (r+1) ≤ e r+1) → ∃ F, Enc e l d s t F := by
  intro k
  induction k with
  | zero => intro d s t a b _ _ _; obtain rfl : t = s := by omega
            exact ⟨_,.nil _ _⟩
  | succ k ih =>
    intro d s t a b c H H'
    rcases b.eq_or_lt with rfl|b
    · exact ⟨_,.nil _ _⟩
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
    exact ⟨_,.cons (c b) hT hR⟩

/-- A map of the rows of a forest to rows of a forest. -/
structure PM (e : ℕ → ℕ) (l : ℕ → ℕ∞) (d s t : ℕ) (e' : ℕ → ℕ) (l' : ℕ → ℕ∞) (u v : ℕ) (f : ℕ → ℕ) : Prop where
  rng : ∀ r, s ≤ r → r < t → u ≤ f r ∧ f r < v
  mono : ∀ r r', s ≤ r → r < r' → r' < t → f r < f r'
  root : ∀ r, s ≤ r → r < t → e r = d → ∀ q, u ≤ q → (q = f r ∨ Up e' q (f r)) → l r ≤ l' q
  par : ∀ z r, s ≤ z → r < t → Par e z r → Up e' (f z) (f r) ∧ ∀ q, f z < q → (q = f r ∨ Up e' q (f r)) → l r ≤ l' q
/-- Below one more row. -/
theorem PM.up (M : PM e l d s t e' l' (u+1) v f) (H : ∀ r, s ≤ r → r < t → e r = d → l r ≤ l' u) : PM e l d s t e' l' u v f :=
  ⟨fun r a b => by have := M.rng r a b; omega,M.mono,fun r a b c q p h => by
    rcases p.eq_or_lt with rfl|p
    · exact H r a b c
    · exact M.root r a b c q p h,M.par⟩
/-- Two maps side by side. -/
theorem PM.glue (M : PM e l d s m e' l' u m' f) (M' : PM e l d m t e' l' m' v g) (um : u ≤ m') (mv : m' ≤ v) (h1 : m < t → e m = d) (h2 : m' < v → e' m' = d')
    (h3 : ∀ r, s ≤ r → r < m → d ≤ e r) (h4 : ∀ r, u ≤ r → r < m' → d' ≤ e' r) : PM e l d s t e' l' u v fun r => if r < m then f r else g r := by
  refine ⟨fun r a b => ?_,fun r r' a b c => ?_,fun r a b c q p h => ?_,fun z r a b P => ?_⟩
  · by_cases c : r < m
    · have := M.rng r a c; simp only [if_pos c]; omega
    · have := M'.rng r (by omega) b; simp only [if_neg c]; omega
  · by_cases c1 : r' < m
    · simp only [if_pos c1,if_pos (b.trans c1)]; exact M.mono r r' a b c1
    · by_cases c2 : r < m
      · have := M.rng r a c2; have := M'.rng r' (by omega) c; simp only [if_pos c2,if_neg c1]; omega
      · simp only [if_neg c2,if_neg c1]; exact M'.mono r r' (by omega) b c
  · by_cases w : r < m
    · simp only [if_pos w] at h; exact M.root r a w c q p h
    · simp only [if_neg w] at h
      have R := M'.rng r (by omega) b
      refine M'.root r (by omega) b c q ?_ h
      by_contra k
      rcases h with h|h
      · omega
      · have := h.2 m' (by omega) R.1; have := h4 q p (by omega); have := h2 (by omega); omega
  · by_cases w : r < m
    · have := P.1; simp only [if_pos w,if_pos (this.trans w)]; exact M.par z r a w P
    · by_cases w' : z < m
      · exfalso; have := P.2.2 m w' (by omega); have := h1 (by omega); have := h3 z a w'; omega
      · simp only [if_neg w,if_neg w']; exact M'.par z r (by omega) b P

/-- **The rules give a map of the rows.** -/
theorem gp_map (H : Gp F G) : ∀ (e : ℕ → ℕ) (l : ℕ → ℕ∞) (d s t : ℕ) (e' : ℕ → ℕ) (l' : ℕ → ℕ∞) (d' u v : ℕ), Enc e l d s t F → Enc e' l' d' u v G → ∃ f, PM e l d s t e' l' u v f := by
  induction H with
  | nil G =>
    intro e l d s t e' l' d' u v h _
    cases h
    exact ⟨id,fun r a b => by omega,fun r r' a b c => by omega,fun r a b => by omega,fun z r a b P => by have := P.1; omega⟩
  | @chain k k' T r₁ r₂ T' r' kk top _ _ ih ih' =>
    intro e l d s t e' l' d' u v h h'
    cases h with
    | @cons _ _ m _ _ _ es hT hR =>
    cases h' with
    | @cons _ _ m' _ _ _ es' hT' hR' =>
    obtain ⟨n,hr,hr'⟩ := Enc.split r₁ hR
    have sm := hT.le; have mn := hr.le; have nt := hr'.le; have um := hT'.le; have mv := hR'.le
    let k : ℕ → ℕ := fun r => if r < m then e r else e r+1
    have k1 : ∀ r, r < m → k r = e r := fun r h => if_pos h
    have k2 : ∀ r, m ≤ r → k r = e r+1 := fun r h => if_neg (by omega)
    obtain ⟨g,M⟩ := ih k l (d+1) (s+1) n e' l' (d'+1) (u+1) m' ((hT.re (k:=k) 0 fun r _ b => k1 r b).app (hr.re 1 fun r a _ => k2 r a)) hT'
    obtain ⟨g',M'⟩ := ih' e l d n t e' l' d' m' v hr' hR'
    have N : PM e l d s n e' l' u m' fun r => if r = s then u else g r := by
      have ne : ∀ {r}, s+1 ≤ r → r ≠ s := fun h => by omega
      refine ⟨fun r a b => ?_,fun r r' a b c => ?_,fun r a b c q p h => ?_,fun z r a b P => ?_⟩
      · rcases a.eq_or_lt with rfl|a
        · simp only [if_true]; omega
        · have := M.rng r a b; simp only [if_neg (ne a)]; omega
      · have R := M.rng r' (by omega) c
        rcases a.eq_or_lt with rfl|a
        · simp only [if_true,if_neg (ne b)]; omega
        · simp only [if_neg (ne a),if_neg (ne (Nat.le_trans a (Nat.le_of_lt b)))]; exact M.mono r r' a b c
      · rcases a.eq_or_lt with rfl|a
        · simp only [if_true] at h
          obtain rfl : q = u := by rcases h with h|h; exacts [h,by have := h.1; omega]
          exact kk
        · simp only [if_neg (ne a)] at h
          have rm : m ≤ r := by by_contra w; have := hT.low r a (by omega); omega
          rcases p.eq_or_lt with rfl|p
          · exact hr.top _ top r rm b c
          · exact M.root r a b (by rw [k2 r rm,c]) q p h
      · have zr := P.1
        rcases a.eq_or_lt with rfl|a
        · have rm : r < m := by by_contra w; have := P.2.2 m (by omega) (by omega); have := hr.first (by omega); omega
          have R := M.rng r (by omega) b
          simp only [if_true,if_neg (ne zr)]
          refine ⟨⟨by omega,fun q p w => by have := hT'.low q p (by omega); omega⟩,fun q p w => M.root r zr b (by rw [k1 r rm,P.2.1,es]) q p w⟩
        · simp only [if_neg (ne a),if_neg (ne (Nat.le_trans a (Nat.le_of_lt zr)))]
          refine M.par z r a b ?_
          rcases Nat.lt_or_ge r m with w|w
          · exact ⟨zr,by rw [k1 r w,k1 z (by omega)]; exact P.2.1,fun q p p' => by rw [k1 q (by omega),k1 z (by omega)]; exact P.2.2 q p p'⟩
          · have zm : m ≤ z := by by_contra c; have := P.2.2 m (by omega) w; have := hr.first (by omega); have := hT.low z a (by omega); omega
            exact ⟨zr,by rw [k2 r w,k2 z zm,P.2.1],fun q p p' => by rw [k2 q (by omega),k2 z zm]; have := P.2.2 q p p'; omega⟩
    exact ⟨_,N.glue M' (d':=d') (by omega) mv hr'.first hR'.first (fun r a b => (hr.le.trans' le_rfl |> fun _ => by
      rcases a.eq_or_lt with rfl|a
      · exact es.ge
      · rcases Nat.lt_or_ge r m with w|w
        · have := hT.low r a w; omega
        · exact hr.low r w b)) fun r a b => by
      rcases a.eq_or_lt with rfl|a
      · exact es'.ge
      · have := hT'.low r a b; omega⟩
  | @split k' F₁ F₂ T' r' top _ _ ih ih' =>
    intro e l d s t e' l' d' u v h h'
    cases h' with
    | @cons _ _ m' _ _ _ es' hT' hR' =>
    obtain ⟨n,hr,hr'⟩ := Enc.split F₁ h
    have um := hT'.le; have mv := hR'.le
    obtain ⟨g,M⟩ := ih e l d s n e' l' (d'+1) (u+1) m' hr hT'
    obtain ⟨g',M'⟩ := ih' e l d n t e' l' d' m' v hr' hR'
    exact ⟨_,(M.up (hr.top _ top)).glue M' (d':=d') (by omega) mv hr'.first hR'.first hr.low fun r a b => by
      rcases a.eq_or_lt with rfl|a
      · exact es'.ge
      · have := hT'.low r a b; omega⟩

/-- **The gap theorem for finite ordered trees with edge labels in `ℕ ∪ {⊤}`.** -/
theorem gap_thm : GapThm := by
  intro e l n G
  by_cases c : ∃ i, n i < 2
  · obtain ⟨i,c⟩ := c
    exact ⟨i,i+1,id,by omega,rfl,fun i j a b c => b,fun i a b => by omega,fun i a b => by omega,fun z i a b P => by have := P.1; omega,fun z i a b P => by have := P.1; omega⟩
  push Not at c
  have key : ∀ i, ∃ F, Enc (e i) (l i) (e i 2+1) 3 (n i+1) F := fun i => by
    have g := G i; have := c i
    exact enc_ex (e i) (l i) (n i) _ 3 _ (by omega) (by omega) (fun h => le_antisymm (g.one 2 le_rfl (by omega)) (g.root 3 le_rfl (by omega)))
      (fun r a b => g.root r a (by omega)) fun r a b => g.one r (by omega) (by omega)
  choose F hF using key
  obtain ⟨i,j,ij,q⟩ := gp_wq F
  obtain ⟨f,M⟩ := gp_map q _ _ _ _ _ _ _ _ _ _ (hF i) (hF j)
  have cj := c j
  have ne : ∀ {r}, 3 ≤ r → r ≠ 2 := fun h => by omega
  refine ⟨i,j,fun r => if r = 2 then 2 else f r,ij,rfl,fun r r' a b h => ?_,fun r a b => ?_,fun r a b => ?_,fun z r a b P => ?_,fun z r a b P => ?_⟩
  · have R := M.rng r' (by omega) (by omega)
    rcases a.eq_or_lt with rfl|a
    · simp only [if_true,if_neg (ne b)]; omega
    · simp only [if_neg (ne a),if_neg (ne (Nat.le_trans a (Nat.le_of_lt b)))]; exact M.mono r r' a b (by omega)
  · rcases a.eq_or_lt with rfl|a
    · simp only [if_true]; omega
    · have := M.rng r a (by omega); simp only [if_neg (ne a)]; omega
  · simp only [if_neg (ne a)]
    have R := M.rng r a (by omega)
    -- the parent of the row
    have : ∃ z, 2 ≤ z ∧ Par (e i) z r := by
      obtain ⟨z,h1,h2,_⟩ := (G i).par a b
      exact ⟨z,h1,h2⟩
    obtain ⟨z,z2,P⟩ := this
    rcases z2.eq_or_lt with rfl|z3
    · exact M.root r a (by omega) P.2.1 _ R.1 (.inl rfl)
    · exact (M.par z r z3 (by omega) P).2 _ (M.par z r z3 (by omega) P).1.1 (.inl rfl)
  · have zr := P.1
    rcases a.eq_or_lt with rfl|a
    · have R := M.rng r zr (by omega)
      simp only [if_true,if_neg (ne zr)]
      exact ⟨by omega,fun q p w => (G j).root q p (by omega)⟩
    · simp only [if_neg (ne a),if_neg (ne (Nat.le_trans a (Nat.le_of_lt zr)))]
      exact (M.par z r a (by omega) P).1
  · have zr := P.1
    rcases a.eq_or_lt with rfl|a
    · simp only [if_true,if_neg (ne zr)]
      exact fun q p w => M.root r zr (by omega) P.2.1 q p (.inr w)
    · simp only [if_neg (ne a),if_neg (ne (Nat.le_trans a (Nat.le_of_lt zr)))]
      exact fun q p w => (M.par z r a (by omega) P).2 q p (.inr w)
/-- **The gap statement for the trees of the tapes holds.** -/
theorem gap_law_holds : GapLaw := gap_law gap_thm

/-- **Sequences with labels in `ℕ ∪ {⊤}`**: an earlier one goes into a later one by an increasing map `f`; all labels after the image of the row before `k` and up to the image of `k` are at least the label of `k`, also for the first row. -/
theorem gap_seq (n : ℕ → ℕ) (w : ℕ → ℕ → ℕ∞) : ∃ (i j : ℕ) (f : ℕ → ℕ), i < j ∧ (∀ k k', k < k' → k' < n i → f k < f k') ∧ (∀ k, k < n i → f k < n j) ∧
    ∀ k, k < n i → ∀ q, q ≤ f k → (∀ k', k' < k → f k' < q) → w i k ≤ w j q := by
  obtain ⟨i,j,f,ij,M⟩ := gap_thm (fun _ r => r) (fun i r => w i (r-3)) (fun i => n i+2) fun i => ⟨fun r a _ => (show 2 < r by omega),fun r _ _ => le_rfl⟩
  have P : ∀ k, Par (fun r => r) (k+2) (k+3) := fun k => ⟨by omega,rfl,fun r a _ => a⟩
  have f3 : ∀ k, k < n i → 3 ≤ f (k+3) := fun k h => by have := M.mono 2 (k+3) le_rfl (by omega) (by omega); rw [M.two] at this; omega
  refine ⟨i,j,fun k => f (k+3)-3,ij,fun k k' a b => ?_,fun k a => ?_,fun k a q b H => ?_⟩
  · beta_reduce; have := M.mono (k+3) (k'+3) (by omega) (by omega) (by omega); have := f3 k (by omega); omega
  · beta_reduce; have := M.le (k+3) (by omega) (by omega); have := f3 k a; omega
  · beta_reduce at b H
    have k3 := f3 k a
    have lo : f (k+2) < q+3 := by
      rcases k with _|k
      · rw [M.two]; omega
      · have := H k (by omega); have := f3 k (by omega); change f (k+3) < _; omega
    rcases (show q+3 ≤ f (k+3) by omega).eq_or_lt with h|h
    · have := M.num (k+3) (by omega) (by omega)
      rw [← h] at this; exact this
    · exact M.gap (k+2) (k+3) (by omega) (by omega) (P k) (q+3) lo ⟨h,fun r a _ => a⟩
/-- **If the labels have to be kept, it is false**: trees with one edge, with labels `0, 1, 2, …`. -/
theorem gap_eq_bad : ∃ (e : ℕ → ℕ → ℕ) (l : ℕ → ℕ → ℕ∞) (n : ℕ → ℕ), (∀ i, Gr (e i) (n i)) ∧
    ¬ ∃ i j f, i < j ∧ UMap (e i) (l i) (n i) (e j) (l j) (n j) f ∧ ∀ r, 3 ≤ r → r ≤ n i → l j (f r) = l i r := by
  refine ⟨fun _ r => r,fun i _ => (i : ℕ∞),fun _ => 3,fun i => ⟨fun r a _ => show 2 < r by omega,fun r _ _ => le_rfl⟩,?_⟩
  rintro ⟨i,j,f,ij,_,h⟩
  have := Nat.cast_injective (R:=ℕ∞) (h 3 le_rfl le_rfl)
  omega
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.gap_thm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.gap_law_holds
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.gap_seq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.gap_eq_bad
