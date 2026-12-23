import LogicUnity.CrossRepo.RoadCrossRootWqoVanti

/-!
# CROSS-ROOT: the covering below ε₀ as an embedding of rows

`Anc P i j`: row `j` of the tape `P` refers to row `i` by its first own entry, in one or more steps. `RowEmb P Q`: a strictly increasing map of the rows of `P`
into the rows of `Q` with `Anc P i j ↔ Anc Q (f i) (f j)`. The entry for the preceding row is not respected by such a map, and both directions of `↔` are needed.

* `tape_rows`: the canonical tape of a term without epsilon numbers is the base followed by the forest of the term, `Rows 0 3 t`.
* `anc_tape`: `Anc` on it is the order of the forest.
* **`rowEmb_iff`**: `RowEmb (tapeZ s) (tapeZ t) ↔ tzLe s t = true`.
* **`covP_rows`**: for tapes of `OrdP` of rank below ε₀, `covP` is `RowEmb` of their canonical tapes.
* `one_way`: if only `Anc P i j → Anc Q (f i) (f j)` is asked, the tape of 2 embeds in the tape of ω, and `covP` fails.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
namespace Te
variable {ι : Type} {r : ι → ι → Bool} {s t e x y : Te ι} {a b c d i j k : ℕ}

/-! ## Forests on labels -/

/-- No epsilon numbers. -/
def Pure : Te ι → Prop
  | .z => True
  | .pw e t => Pure e ∧ Pure t
  | .ep _ _ => False
/-- Number of nodes. -/
def sz : Te ι → ℕ
  | .z => 0
  | .pw e t => 1 + sz e + sz t
  | .ep _ _ => 0
/-- Node `a` is above node `x`; the nodes have the labels `c, c+1, …` in preorder. -/
def An (c : ℕ) : Te ι → ℕ → ℕ → Prop
  | .z, _, _ => False
  | .pw e t, a, x => (a = c ∧ c < x ∧ x < c+1+sz e) ∨ An (c+1) e a x ∨ An (c+1+sz e) t a x
  | .ep _ _, _, _ => False

theorem pure_app : ∀ {s t : Te ι}, Pure (app s t) ↔ Pure s ∧ Pure t
  | .z, t => by simp [app,Pure]
  | .pw e s, t => by simp [app,Pure,pure_app (s:=s),and_assoc]
  | .ep _ s, t => by simp [app,Pure]
theorem sz_app : ∀ {s t : Te ι}, Pure s → sz (app s t) = sz s+sz t
  | .z, t, _ => by simp [app,sz]
  | .pw e s, t, h => by simp only [app,sz,sz_app h.2]; omega
  | .ep _ s, t, h => h.elim
theorem an_bd : ∀ {t : Te ι} {c a x : ℕ}, An c t a x → c ≤ a ∧ a < x ∧ x < c+sz t
  | .z, _, _, _, h => h.elim
  | .ep _ _, _, _, _, h => h.elim
  | .pw e t, c, a, x, h => by
    rcases h with h|h|h
    · simp only [sz]; omega
    · have := an_bd h; simp only [sz]; omega
    · have := an_bd h; simp only [sz]; omega
theorem an_trans : ∀ {t : Te ι} {c a b x : ℕ}, An c t a b → An c t b x → An c t a x
  | .z, _, _, _, _, h, _ => h.elim
  | .ep _ _, _, _, _, _, h, _ => h.elim
  | .pw e t, c, a, b, x, h, k => by
    rcases h with h|h|h <;> rcases k with k|k|k
    · omega
    · have := an_bd k; exact .inl ⟨h.1,by omega,by omega⟩
    · have := an_bd k; omega
    · have := an_bd h; omega
    · exact .inr (.inl (an_trans h k))
    · have := an_bd h; have := an_bd k; omega
    · have := an_bd h; omega
    · have := an_bd h; have := an_bd k; omega
    · exact .inr (.inr (an_trans h k))
theorem an_app : ∀ {s t : Te ι} {c a x : ℕ}, Pure s → (An c (app s t) a x ↔ An c s a x ∨ An (c+sz s) t a x)
  | .z, t, c, a, x, _ => by simp [app,An,sz]
  | .ep _ _, _, _, _, _, h => h.elim
  | .pw e s, t, c, a, x, h => by
    simp only [app,An,sz,an_app (s:=s) h.2]
    rw [show c+1+sz e+sz s = c+(1+sz e+sz s) by omega]
    tauto

/-- An embedding of forests: increasing, and the order is respected in both directions. -/
def FE (c : ℕ) (s : Te ι) (d : ℕ) (t : Te ι) (f : ℕ → ℕ) : Prop :=
  (∀ i, c ≤ i → i < c+sz s → d ≤ f i ∧ f i < d+sz t) ∧ (∀ i j, c ≤ i → i < j → j < c+sz s → f i < f j) ∧
    ∀ i j, c ≤ i → i < c+sz s → c ≤ j → j < c+sz s → (An c s i j ↔ An d t (f i) (f j))

/-- An initial part that is closed downwards in the forest is a front of the sum. -/
theorem cut_at (T : ℕ → Prop) : ∀ (s : Te ι) (c : ℕ), Pure s → (∀ i j, c ≤ i → i < j → j < c+sz s → T j → T i) → (∀ i j, An c s i j → T i → T j) →
    ∃ x y, app x y = s ∧ ∀ i, c ≤ i → i < c+sz s → (T i ↔ i < c+sz x)
  | .z, c, _, _, _ => ⟨.z,.z,rfl,fun i h k => by simp only [sz] at k; omega⟩
  | .ep _ _, _, h, _, _ => h.elim
  | .pw e s, c, h, m, cl => by
    by_cases T0 : T c
    · obtain ⟨x,y,rfl,q⟩ := cut_at T s (c+1+sz e) h.2 (fun i j a b d k => m i j (by omega) b (by simp only [sz]; omega) k) (fun i j a k => cl i j (.inr (.inr a)) k)
      refine ⟨.pw e x,y,rfl,fun i a b => ?_⟩
      simp only [sz] at b ⊢
      by_cases l : i < c+1+sz e
      · refine iff_of_true ?_ (by omega)
        rcases a.eq_or_lt with rfl|a
        · exact T0
        · exact cl c i (.inl ⟨rfl,a,l⟩) T0
      · rw [q i (by omega) (by omega)]; omega
    · refine ⟨.z,.pw e s,rfl,fun i a b => iff_of_false (fun k => ?_) (by simp only [sz]; omega)⟩
      rcases a.eq_or_lt with rfl|a
      · exact T0 k
      · exact T0 (m c i le_rfl a b k)

theorem fe_of : ∀ (t : Te ι) {s : Te ι} (c d : ℕ), Pure t → Pure s → emb r s t = true → ∃ f, FE c s d t f
  | .z, s, c, d, _, _, h => by
    obtain rfl := emb_z.mp h
    exact ⟨id,fun i a b => by simp only [sz] at b; omega,fun i j a b k => by simp only [sz] at k; omega,fun i j a b => by simp only [sz] at b; omega⟩
  | .ep _ _, _, _, _, h, _, _ => h.elim
  | .pw e t, s, c, d, pt, ps, h => by
    rcases emb_pw.mp h with ⟨x,y,rfl,h1,h2⟩|⟨e',t',rfl,h1,h2⟩
    · obtain ⟨px,py⟩ := pure_app.mp ps
      obtain ⟨f,f1,f2,f3⟩ := fe_of e c (d+1) pt.1 px h1
      obtain ⟨g,g1,g2,g3⟩ := fe_of t (c+sz x) (d+1+sz e) pt.2 py h2
      have sa := sz_app (t:=y) px
      refine ⟨fun i => if i < c+sz x then f i else g i,fun i a b => ?_,fun i j a l b => ?_,fun i j a b a' b' => ?_⟩
      · rw [sa] at b
        simp only [sz]
        split
        · have := f1 i a (by omega); omega
        · have := g1 i (by omega) (by omega); omega
      · rw [sa] at b
        dsimp only
        split_ifs with p q q
        · exact f2 i j a l q
        · have := f1 i a p; have := g1 j (by omega) (by omega); omega
        · omega
        · exact g2 i j (by omega) l (by omega)
      · rw [sa] at b b'
        rw [an_app px]
        simp only [An]
        split_ifs with p q q
        · have A := f1 i a p; have B := f1 j a' q
          rw [f3 i j a p a' q]
          exact ⟨fun h => h.elim (fun h => .inr (.inl h)) fun h => by have := an_bd h; omega,
            fun h => by rcases h with h|h|h; exacts [by omega,.inl h,by have := an_bd h; omega]⟩
        · have A := f1 i a p; have B := g1 j (by omega) (by omega)
          refine iff_of_false (fun h => ?_) fun h => ?_
          · rcases h with h|h <;> have := an_bd h <;> omega
          · rcases h with h|h|h
            · omega
            all_goals have := an_bd h; omega
        · have A := g1 i (by omega) (by omega); have B := f1 j a' q
          refine iff_of_false (fun h => ?_) fun h => ?_
          · rcases h with h|h <;> have := an_bd h <;> omega
          · rcases h with h|h|h
            · omega
            all_goals have := an_bd h; omega
        · have A := g1 i (by omega) (by omega); have B := g1 j (by omega) (by omega)
          rw [g3 i j (by omega) (by omega) (by omega) (by omega)]
          exact ⟨fun h => h.elim (fun h => by have := an_bd h; omega) fun h => .inr (.inr h),
            fun h => by rcases h with h|h|h; exacts [by omega,by have := an_bd h; omega,.inr h]⟩
    · obtain ⟨f,f1,f2,f3⟩ := fe_of e (c+1) (d+1) pt.1 ps.1 h1
      obtain ⟨g,g1,g2,g3⟩ := fe_of t (c+1+sz e') (d+1+sz e) pt.2 ps.2 h2
      refine ⟨fun i => if i = c then d else if i < c+1+sz e' then f i else g i,fun i a b => ?_,fun i j a l b => ?_,fun i j a b a' b' => ?_⟩
      · simp only [sz] at b ⊢
        split_ifs with p q
        · omega
        · have := f1 i (by omega) q; omega
        · have := g1 i (by omega) (by omega); omega
      · simp only [sz] at b
        dsimp only
        rw [if_neg (show j ≠ c by omega)]
        split_ifs with p q q q
        · have := f1 j (by omega) q; omega
        · have := g1 j (by omega) (by omega); omega
        · exact f2 i j (by omega) l (by assumption)
        · have := f1 i (by omega) (by assumption); have := g1 j (by omega) (by omega); omega
        · omega
        all_goals first | omega | exact g2 i j (by omega) l (by omega)
      · simp only [sz] at b b'
        have E : ∀ i, c+1 ≤ i → i < c+1+sz e' → (if i = c then d else if i < c+1+sz e' then f i else g i) = f i ∧ d+1 ≤ f i ∧ f i < d+1+sz e := fun i a b =>
          ⟨by rw [if_neg (by omega),if_pos b],f1 i a b⟩
        have G : ∀ i, c+1+sz e' ≤ i → i < c+1+sz e'+sz t' → (if i = c then d else if i < c+1+sz e' then f i else g i) = g i ∧ d+1+sz e ≤ g i := fun i a b =>
          ⟨by rw [if_neg (by omega),if_neg (by omega)],(g1 i a b).1⟩
        have Z : (if c = c then d else if c < c+1+sz e' then f c else g c) = d := if_pos rfl
        dsimp only
        have ci : i = c ∨ (c+1 ≤ i ∧ i < c+1+sz e') ∨ (c+1+sz e' ≤ i ∧ i < c+1+sz e'+sz t') := by omega
        have cj : j = c ∨ (c+1 ≤ j ∧ j < c+1+sz e') ∨ (c+1+sz e' ≤ j ∧ j < c+1+sz e'+sz t') := by omega
        have nn : ∀ {u v : ℕ}, ¬ (u = c ∧ c < v ∧ v < c+1+sz e') → (An c (.pw e' t') u v ↔ An (c+1) e' u v ∨ An (c+1+sz e') t' u v) := fun h => by simp only [An]; tauto
        rcases ci with rfl|⟨i1,i2⟩|⟨i1,i2⟩ <;> rcases cj with rfl|⟨j1,j2⟩|⟨j1,j2⟩
        · exact iff_of_false (fun h => by have := an_bd h; omega) fun h => by have := an_bd h; omega
        · obtain ⟨w,w1,w2⟩ := E j j1 j2
          rw [Z,w]
          exact iff_of_true (.inl ⟨rfl,by omega,j2⟩) (.inl ⟨rfl,by omega,w2⟩)
        · obtain ⟨w,w1⟩ := G j j1 j2
          rw [Z,w]
          refine iff_of_false (fun h => ?_) fun h => ?_ <;> rcases h with h|h|h
          all_goals first | omega | (have := an_bd h; omega)
        · obtain ⟨w,w1,w2⟩ := E i i1 i2
          rw [Z,w]
          exact iff_of_false (fun h => by have := an_bd h; omega) fun h => by have := an_bd h; omega
        · obtain ⟨w,w1,w2⟩ := E i i1 i2
          obtain ⟨v,v1,v2⟩ := E j j1 j2
          rw [w,v]
          have := f3 i j i1 i2 j1 j2
          constructor
          · intro h; rcases h with h|h|h
            exacts [by omega,.inr (.inl (this.mp h)),by have := an_bd h; omega]
          · intro h; rcases h with h|h|h
            exacts [by omega,.inr (.inl (this.mpr h)),by have := an_bd h; omega]
        · obtain ⟨w,w1,w2⟩ := E i i1 i2
          obtain ⟨v,v1⟩ := G j j1 j2
          rw [w,v]
          refine iff_of_false (fun h => ?_) fun h => ?_ <;> rcases h with h|h|h
          all_goals first | omega | (have := an_bd h; omega)
        · obtain ⟨w,w1⟩ := G i i1 i2
          rw [Z,w]
          exact iff_of_false (fun h => by have := an_bd h; omega) fun h => by have := an_bd h; omega
        · obtain ⟨w,w1⟩ := G i i1 i2
          obtain ⟨v,v1,v2⟩ := E j j1 j2
          rw [w,v]
          refine iff_of_false (fun h => ?_) fun h => ?_ <;> rcases h with h|h|h
          all_goals first | omega | (have := an_bd h; omega)
        · obtain ⟨w,w1⟩ := G i i1 i2
          obtain ⟨v,v1⟩ := G j j1 j2
          rw [w,v]
          have := g3 i j i1 i2 j1 j2
          constructor
          · intro h; rcases h with h|h|h
            exacts [by omega,by have := an_bd h; omega,.inr (.inr (this.mp h))]
          · intro h; rcases h with h|h|h
            exacts [by omega,by have := an_bd h; omega,.inr (.inr (this.mpr h))]

theorem emb_fe : ∀ (t : Te ι) {s : Te ι} (c d : ℕ) (f : ℕ → ℕ), Pure t → Pure s → FE c s d t f → emb r s t = true
  | .z, s, c, d, f, _, ps, h => by
    cases s with
    | z => exact emb_z.mpr rfl
    | pw e s => have := h.1 c le_rfl (by simp only [sz]; omega); simp only [sz] at this; omega
    | ep _ _ => exact ps.elim
  | .ep _ _, _, _, _, _, h, _, _ => h.elim
  | .pw e t, s, c, d, f, pt, ps, ⟨h1,h2,h3⟩ => by
    by_cases top : ∃ e' t', s = .pw e' t' ∧ f c = d
    · obtain ⟨e',t',rfl,f0⟩ := top
      simp only [sz] at h1 h2 h3
      have lo : ∀ i, c < i → i < c+(1+sz e'+sz t') → (i < c+1+sz e' ↔ f i < d+1+sz e) := fun i a b => by
        have g := h3 c i le_rfl (by omega) a.le b
        have l := h2 c i le_rfl a b
        rw [f0] at g l
        constructor
        · intro k
          rcases g.mp (.inl ⟨rfl,a,k⟩) with q|q|q
          · exact q.2.2
          all_goals have := an_bd q; omega
        · intro k
          rcases g.mpr (.inl ⟨rfl,l,k⟩) with q|q|q
          · exact q.2.2
          all_goals have := an_bd q; omega
      have up : ∀ i, c < i → i < c+(1+sz e'+sz t') → d < f i := fun i a b => f0 ▸ h2 c i le_rfl a b
      refine emb_pw.mpr (.inr ⟨e',t',rfl,emb_fe e (c+1) (d+1) f pt.1 ps.1 ⟨fun i a b => ?_,fun i j a l b => h2 i j (by omega) l (by omega),fun i j a b a' b' => ?_⟩,
        emb_fe t (c+1+sz e') (d+1+sz e) f pt.2 ps.2 ⟨fun i a b => ?_,fun i j a l b => h2 i j (by omega) l (by omega),fun i j a b a' b' => ?_⟩⟩)
      · exact ⟨up i (by omega) (by omega),(lo i (by omega) (by omega)).mp b⟩
      · have g := h3 i j (by omega) (by omega) (by omega) (by omega)
        have := up i (by omega) (by omega)
        have := (lo i (by omega) (by omega)).mp b
        constructor
        · intro k; rcases g.mp (.inr (.inl k)) with q|q|q
          exacts [by omega,q,by have := an_bd q; omega]
        · intro k; rcases g.mpr (.inr (.inl k)) with q|q|q
          exacts [by omega,q,by have := an_bd q; omega]
      · have A := h1 i (by omega) (by omega)
        have := lo i (by omega) (by omega)
        omega
      · have g := h3 i j (by omega) (by omega) (by omega) (by omega)
        have := lo i (by omega) (by omega)
        constructor
        · intro k; rcases g.mp (.inr (.inr k)) with q|q|q
          exacts [by omega,by have := an_bd q; omega,q]
        · intro k; rcases g.mpr (.inr (.inr k)) with q|q|q
          exacts [by omega,by have := an_bd q; omega,q]
    · have low : ∀ i, c ≤ i → i < c+sz s → d < f i := fun i a b => by
        have h0 := h1 c le_rfl (by omega)
        have ne : f c ≠ d := fun q => by
          cases s with
          | z => simp only [sz] at b; omega
          | pw e' t' => exact top ⟨e',t',rfl,q⟩
          | ep _ _ => exact ps
        rcases a.eq_or_lt with rfl|a
        · omega
        · have := h2 c i le_rfl a b; omega
      simp only [sz] at h1
      obtain ⟨x,y,rfl,q⟩ := cut_at (fun i => f i < d+1+sz e) s c ps (fun i j a l b k => (h2 i j a l b).trans k) (fun i j a k => by
        have := an_bd a
        rcases (h3 i j (by omega) (by omega) (by omega) (by omega)).mp a with g|g|g
        · exact g.2.2
        · have := an_bd g; omega
        · have := an_bd g; omega)
      obtain ⟨px,py⟩ := pure_app.mp ps
      have sa := sz_app (t:=y) px
      rw [sa] at h1 h2 h3 low q
      refine emb_pw.mpr (.inl ⟨x,y,rfl,emb_fe e c (d+1) f pt.1 px ⟨fun i a b => ?_,fun i j a l b => h2 i j a l (by omega),fun i j a b a' b' => ?_⟩,
        emb_fe t (c+sz x) (d+1+sz e) f pt.2 py ⟨fun i a b => ?_,fun i j a l b => h2 i j (by omega) l (by omega),fun i j a b a' b' => ?_⟩⟩)
      · exact ⟨low i a (by omega),(q i a (by omega)).mpr b⟩
      · have g := h3 i j a (by omega) a' (by omega)
        rw [an_app px] at g
        have := low i a (by omega)
        have := (q i a (by omega)).mpr b
        constructor
        · intro k; rcases g.mp (.inl k) with q|q|q
          exacts [by omega,q,by have := an_bd q; omega]
        · intro k; rcases g.mpr (.inr (.inl k)) with q|q
          exacts [q,by have := an_bd q; omega]
      · have A := h1 i (by omega) (by omega)
        have := q i (by omega) (by omega)
        omega
      · have g := h3 i j (by omega) (by omega) (by omega) (by omega)
        rw [an_app px] at g
        have := low i (by omega) (by omega)
        have := q i (by omega) (by omega)
        constructor
        · intro k; rcases g.mp (.inr k) with q|q|q
          exacts [by omega,by have := an_bd q; omega,q]
        · intro k; rcases g.mpr (.inr (.inr k)) with q|q
          exacts [by have := an_bd q; omega,q]

/-- **The embedding of terms without epsilon numbers is the embedding of their forests.** -/
theorem emb_iff_fe (c d : ℕ) (ps : Pure s) (pt : Pure t) : emb r s t = true ↔ ∃ f, FE c s d t f :=
  ⟨fe_of t c d pt ps,fun ⟨f,h⟩ => emb_fe t c d f pt ps h⟩

/-! ## The rows of a forest -/

/-- The rows of a forest: labels `c, c+1, …`; the roots refer to `d`. -/
def Rows (d c : ℕ) : Te ι → Pat
  | .z => []
  | .pw e t => nodeRow d c :: (Rows c (c+1) e ++ Rows d (c+1+sz e) t)
  | .ep _ _ => []
theorem rows_len : ∀ (t : Te ι) (d c : ℕ), (Rows d c t).length = sz t
  | .z, _, _ => rfl
  | .ep _ _, _, _ => rfl
  | .pw e t, d, c => by simp only [Rows,sz,List.length_cons,List.length_append,rows_len e,rows_len t]; omega
theorem node_inj (h : nodeRow a b = nodeRow c d) : a = c ∧ b = d := by
  unfold nodeRow at h
  split_ifs at h <;> simp_all
theorem rows_get : ∀ (t : Te ι) (d c k : ℕ) (q : Row × ℕ), (Rows d c t)[k]? = some q → ∃ a, q = nodeRow a (c+k)
  | .z, _, _, _, _, h => by simp [Rows] at h
  | .ep _ _, _, _, _, _, h => by simp [Rows] at h
  | .pw e t, d, c, 0, q, h => ⟨d,by simpa [Rows] using h.symm⟩
  | .pw e t, d, c, k+1, q, h => by
    rw [Rows,List.getElem?_cons_succ] at h
    by_cases l : k < sz e
    · rw [List.getElem?_append_left (by rwa [rows_len])] at h
      obtain ⟨a,h⟩ := rows_get e _ _ _ _ h
      exact ⟨a,by rw [h]; congr 1; omega⟩
    · rw [List.getElem?_append_right (by rw [rows_len]; omega),rows_len] at h
      obtain ⟨a,h⟩ := rows_get t _ _ _ _ h
      exact ⟨a,by rw [h]; congr 1; omega⟩
theorem rows_an : ∀ (t : Te ι) {d c a x : ℕ}, nodeRow a x ∈ Rows d c t → (c ≤ x ∧ x < c+sz t) ∧ (a = d ∨ An c t a x)
  | .z, _, _, _, _, h => by simp [Rows] at h
  | .ep _ _, _, _, _, _, h => by simp [Rows] at h
  | .pw e t, d, c, a, x, h => by
    simp only [Rows,List.mem_cons,List.mem_append] at h
    simp only [sz]
    rcases h with h|h|h
    · obtain ⟨rfl,rfl⟩ := node_inj h; exact ⟨by omega,.inl rfl⟩
    · obtain ⟨u,v⟩ := rows_an e h
      refine ⟨by omega,.inr ?_⟩
      rcases v with rfl|v
      · exact .inl ⟨rfl,by omega,by omega⟩
      · exact .inr (.inl v)
    · obtain ⟨u,v⟩ := rows_an t h
      exact ⟨by omega,v.imp id fun v => .inr (.inr v)⟩
theorem mem_l (h : nodeRow a k ∈ Rows c (c+1) e) : nodeRow a k ∈ Rows d c (.pw e t) := by rw [Rows]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
theorem mem_r (h : nodeRow a k ∈ Rows d (c+1+sz e) t) : nodeRow a k ∈ Rows d c (.pw e t) := by rw [Rows]; exact List.mem_cons_of_mem _ (List.mem_append_right _ h)
theorem rows_reach {ρ : ℕ → ℕ → Prop} : ∀ (t : Te ι) {d c x : ℕ}, Pure t → d ≠ 0 → c ≠ 0 → (∀ a x, a ≠ 0 → nodeRow a x ∈ Rows d c t → ρ a x) →
    c ≤ x → x < c+sz t → Relation.TransGen ρ d x
  | .z, _, _, _, _, _, _, _, a, b => by simp only [sz] at b; omega
  | .ep _ _, _, _, _, p, _, _, _, _, _ => p.elim
  | .pw e t, d, c, x, p, d0, c0, H, a, b => by
    simp only [sz] at b
    have first : ρ d c := H d c d0 (by simp [Rows])
    rcases a.eq_or_lt with rfl|a
    · exact .single first
    · by_cases l : x < c+1+sz e
      · exact .head first (rows_reach e p.1 c0 (by omega) (fun a x h k => H a x h (mem_l k)) a l)
      · exact rows_reach t p.2 d0 (by omega) (fun a x h k => H a x h (mem_r k)) (by omega) (by omega)
theorem an_reach {ρ : ℕ → ℕ → Prop} : ∀ (t : Te ι) {d c a x : ℕ}, Pure t → c ≠ 0 → (∀ a x, a ≠ 0 → nodeRow a x ∈ Rows d c t → ρ a x) → An c t a x → Relation.TransGen ρ a x
  | .z, _, _, _, _, _, _, _, h => h.elim
  | .ep _ _, _, _, _, _, p, _, _, _ => p.elim
  | .pw e t, d, c, a, x, p, c0, H, h => by
    rcases h with ⟨rfl,h,k⟩|h|h
    · exact rows_reach e p.1 c0 (by omega) (fun a x h k => H a x h (mem_l k)) h k
    · exact an_reach e (d:=c) p.1 (by omega) (fun a x h k => H a x h (mem_l k)) h
    · exact an_reach t (d:=d) p.2 (by omega) (fun a x h k => H a x h (mem_r k)) h
theorem rows_sh {g : ℕ → ℕ} {m : ℕ} (g0 : g 0 = 0) (g1 : g 1 = 1) (g2 : g 2 = 2) : ∀ (t : Te ι) {d d' c : ℕ}, 3 ≤ c → (∀ x, c ≤ x → g x = x+m) → g d = d' → (d = 0 ↔ d' = 0) →
    (Rows d c t).map (mapRow g) = Rows d' (c+m) t
  | .z, _, _, _, _, _, _, _ => rfl
  | .ep _ _, _, _, _, _, _, _, _ => rfl
  | .pw e t, d, d', c, c3, hg, hd, h0 => by
    have hc := hg c le_rfl
    have hc' := hg (c+1) (by omega)
    simp only [Rows,List.map_cons,List.map_append]
    rw [rows_sh g0 g1 g2 e (d':=c+m) (by omega) (fun x h => hg x (by omega)) hc (by omega),rows_sh g0 g1 g2 t (d':=d') (by omega) (fun x h => hg x (by omega)) hd h0]
    congr 1
    · unfold nodeRow
      by_cases z : d = 0
      · rw [if_pos z,if_pos (h0.mp z)]; simp [mapRow,g0,g1,g2,hc,hc']; omega
      · rw [if_neg z,if_neg (fun k => z (h0.mpr k))]; simp [mapRow,g0,g1,g2,hc,hc',hd]; omega
    · congr 2 <;> omega
end Te

variable {P Q : Pat} {s t : Te Ix} {x y : O}
theorem powB_rows : ∀ {t : Te Ix}, Te.Pure t → powB t = Te.Rows 3 4 t
  | .z, _ => rfl
  | .ep _ _, h => h.elim
  | .pw e t, h => by
    rw [powB,product,layer,powB_rows h.1,powB_rows h.2,liftAt,relabel]
    rw [Te.rows_sh (g:=jump 1 atomRows.length) (m:=1) (d':=4) (by decide) (by decide) (by decide) e (by omega) (fun x h => by
      rw [jump,if_neg (by omega),sh,if_neg (by omega)]; rfl) (by decide) (by omega)]
    rw [Te.rows_sh (m:=1+Te.sz e) (d':=3) (by simp [sh]) (by simp [sh]) (by simp [sh]) t (by omega) (fun x h => by
      simp only [sh,if_neg (not_lt.mpr h),List.length_append,Te.rows_len]; rfl) (by simp [sh]) Iff.rfl]
    simp only [Te.Rows,atomRows,List.cons_append,List.nil_append]
    congr 3
    omega
/-- **The canonical tape is the base and the forest.** -/
theorem tape_rows : ∀ {t : Te Ix}, Te.Pure t → tapeZ t = base ++ Te.Rows 0 3 t := by
  have key : ∀ {t : Te Ix}, Te.Pure t → partsZ t = Te.Rows 0 3 t := by
    intro t
    induction t with
    | z => exact fun _ => rfl
    | ep _ _ => exact fun h => h.elim
    | pw e t _ ih =>
      intro h
      rw [partsZ,stack,powB_rows h.1,ih h.2,Lift]
      rw [Te.rows_sh (m:=1+Te.sz e) (d':=0) (by simp [sh]) (by simp [sh]) (by simp [sh]) t (by omega) (fun x h => by
        simp only [sh,if_neg (not_lt.mpr h),List.length_append,Te.rows_len]; rfl) (by simp [sh]) Iff.rfl]
      simp only [Te.Rows,Above.leaf,List.cons_append,List.nil_append]
      congr 3
      omega
  intro t h
  rw [tapeZ,key h]

/-! ## Rows of a tape -/

/-- Row `j` refers to row `i` by its first own entry. -/
def Par (P : Pat) (i j : ℕ) : Prop := ∃ q : Row, P[j]? = some (q,3) ∧ q[3]? = some (i+1)
def Anc (P : Pat) : ℕ → ℕ → Prop := Relation.TransGen (Par P)
/-- **An embedding of rows**: increasing, and `Anc` is respected in both directions. -/
def RowEmb (P Q : Pat) : Prop := ∃ f : ℕ → ℕ, (∀ i j, i < j → j < P.length → f i < f j) ∧ (∀ i, i < P.length → f i < Q.length) ∧
  ∀ i j, i < P.length → j < P.length → (Anc P i j ↔ Anc Q (f i) (f j))

theorem par_tape (h : Te.Pure t) (i j : ℕ) : Par (tapeZ t) i j ↔ nodeRow (i+1) (j+1) ∈ Te.Rows 0 3 t := by
  rw [tape_rows h]
  constructor
  · rintro ⟨q,g,e⟩
    match j, g with
    | 0, g => simp [base] at g
    | 1, g => simp [base] at g
    | j+2, g =>
      rw [List.getElem?_append_right (by simp [base])] at g
      have g' : (Te.Rows 0 3 t)[j]? = some (q,3) := g
      obtain ⟨a,k⟩ := Te.rows_get t _ _ _ _ g'
      have m := List.mem_of_getElem? g'
      rw [k] at m
      by_cases a0 : a = 0
      · subst a0; simp [nodeRow] at k
      · rw [nodeRow,if_neg a0] at k
        obtain ⟨rfl,_⟩ := Prod.mk.inj k
        have : a = i+1 := by simpa using e
        rw [← this,show j+2+1 = 3+j by omega]; exact m
  · intro m
    obtain ⟨k,g⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨a,e⟩ := Te.rows_get t _ _ _ _ g
    obtain ⟨_,e⟩ := Te.node_inj e
    obtain rfl : j = k+2 := by omega
    refine ⟨[0,1,2,i+1,k+2+1,k+2+1+1],?_,by simp⟩
    rw [List.getElem?_append_right (by simp [base])]
    exact g
/-- **Above in the tape is above in the forest.** -/
theorem anc_tape (h : Te.Pure t) (i j : ℕ) : Anc (tapeZ t) i j ↔ Te.An 3 t (i+1) (j+1) := by
  have one : ∀ {i j}, Par (tapeZ t) i j → Te.An 3 t (i+1) (j+1) := fun k => ((Te.rows_an t ((par_tape h _ _).mp k)).2).resolve_left (by omega)
  constructor
  · intro k
    induction k with
    | single k => exact one k
    | tail _ k ih => exact Te.an_trans ih (one k)
  · intro k
    have := Te.an_reach (ρ:=fun a x => Par (tapeZ t) (a-1) (x-1)) t (d:=0) h (by omega) (fun a x a0 m => by
      have := (Te.rows_an t m).1
      rw [par_tape h,show a-1+1 = a by omega,show x-1+1 = x by omega]; exact m) k
    exact this.lift (fun a => a-1) fun _ _ h => h
theorem tape_len (h : Te.Pure t) : (tapeZ t).length = 2+Te.sz t := by rw [tape_rows h,List.length_append,Te.rows_len]; rfl

/-- **The covering of canonical tapes is the embedding of rows.** -/
theorem rowEmb_iff (ps : Te.Pure s) (pt : Te.Pure t) : RowEmb (tapeZ s) (tapeZ t) ↔ tzLe s t = true := by
  rw [tzLe,Te.emb_iff_fe 3 3 ps pt]
  constructor
  · rintro ⟨f,f1,f2,f3⟩
    simp only [tape_len ps,tape_len pt] at f1 f2 f3
    have big : ∀ i, i < 2+Te.sz s → i ≤ f i := by
      intro i
      induction i with
      | zero => exact fun _ => Nat.zero_le _
      | succ i ih => intro l; have := ih (by omega); have := f1 i (i+1) (by omega) l; omega
    refine ⟨fun a => f (a-1)+1,fun i a b => ?_,fun i j a l b => ?_,fun i j a b a' b' => ?_⟩
    · have := big (i-1) (by omega); have := f2 (i-1) (by omega); dsimp only; omega
    · have := f1 (i-1) (j-1) (by omega) (by omega); dsimp only; omega
    · have g := f3 (i-1) (j-1) (by omega) (by omega)
      rw [anc_tape ps,anc_tape pt,show i-1+1 = i by omega,show j-1+1 = j by omega] at g
      exact g
  · rintro ⟨f,f1,f2,f3⟩
    refine ⟨fun i => if i < 2 then i else f (i+1)-1,fun i j l b => ?_,fun i b => ?_,fun i j b b' => ?_⟩
    · rw [tape_len ps] at b
      dsimp only
      split_ifs with p q q
      · exact l
      · have := f1 (j+1) (by omega) (by omega); omega
      · omega
      · have := f1 (i+1) (by omega) (by omega); have := f2 (i+1) (j+1) (by omega) (by omega) (by omega); omega
    · rw [tape_len ps] at b
      rw [tape_len pt]
      dsimp only
      split_ifs with p
      · omega
      · have := f1 (i+1) (by omega) (by omega); omega
    · rw [tape_len ps] at b b'
      rw [anc_tape ps,anc_tape pt]
      dsimp only
      split_ifs with p q q
      · exact iff_of_false (fun h => by have := Te.an_bd h; omega) fun h => by have := Te.an_bd h; omega
      · exact iff_of_false (fun h => by have := Te.an_bd h; omega) fun h => by have := Te.an_bd h; omega
      · exact iff_of_false (fun h => by have := Te.an_bd h; omega) fun h => by have := Te.an_bd h; omega
      · have A := f1 (i+1) (by omega) (by omega)
        have B := f1 (j+1) (by omega) (by omega)
        rw [show f (i+1)-1+1 = f (i+1) by omega,show f (j+1)-1+1 = f (j+1) by omega]
        exact f3 (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)

/-- Terms of value below ε₀ have no epsilon numbers. -/
theorem pure_of : ∀ {t : Te Ix}, vl t < ε_ 0 → Te.Pure t
  | .z, _ => trivial
  | .pw e t, h => by
    rw [vl,Te.val] at h
    have h1 : (ω:O)^Te.val Ix.pos e < ε_ 0 := le_self_add.trans_lt h
    exact ⟨pure_of ((right_le_opow _ one_lt_omega0).trans_lt h1),pure_of (le_add_self.trans_lt h)⟩
  | .ep D t, h => by
    rw [vl,Te.val] at h
    exact absurd (le_self_add.trans_lt h) (not_lt.mpr (epsilon_jump.normal.strictMono.monotone zero_le))
/-- **Below ε₀ the covering of `OrdP` is the embedding of rows of the canonical tapes.** -/
theorem covP_rows (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) (lx : x < ε_ 0) (ly : y < ε_ 0) :
    covP P Q p q = true ↔ RowEmb (tapeZ (termP P p)) (tapeZ (termP Q q)) := by
  rw [hasRankRaw_unique hx (termP_spec p).rank] at lx
  rw [hasRankRaw_unique hy (termP_spec q).rank] at ly
  exact (rowEmb_iff (pure_of lx) (pure_of ly)).symm
/-- **One direction is not enough**: the identity maps the rows of the tape of 2 to those of the tape of ω and respects `Anc` forwards; `covP` fails. -/
theorem one_way : (tapeZ (Te.mx 0 2)).length = (tapeZ (Te.mx 1 0)).length ∧ (∀ i j, Anc (tapeZ (Te.mx 0 2)) i j → Anc (tapeZ (Te.mx 1 0)) i j) ∧
    HasRankRaw (tapeZ (Te.mx 0 2)) 2 ∧ HasRankRaw (tapeZ (Te.mx 1 0)) ω ∧ covP _ _ (mx_in 0 2) (mx_in 1 0) = false := by
  have r := mx_rank 0 2
  have r' := mx_rank 1 0
  simp only [Nat.cast_zero,mul_zero,zero_add,Nat.cast_ofNat] at r
  simp only [Nat.cast_one,mul_one,Nat.cast_zero,add_zero] at r'
  refine ⟨by decide +kernel,fun i j h => ?_,r,r',(anti_tapes (k:=1) (i:=0) (j:=1) (by omega) (by omega)).1⟩
  rw [anc_tape (by simp [Te.mx,Te.nu,Te.Pure])] at h
  simp [Te.mx,Te.nu,Te.An,Te.sz] at h
  omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Te.emb_iff_fe
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tape_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.anc_tape
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowEmb_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covP_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.one_way
