import LogicUnity.CrossRepo.CodexCross37

/-!
# Moving an entire interval of a crossing diagram

The crossing may contain a linked block of arbitrary internal height.
All points in the block move in one existential quantifier. Only its
boundary relations to the retained diagram affect the complexity.
-/
namespace LogicUnity.CrossRepo.CodexCrossRelay
open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RnGeneralCoreHierarchy RoadWallsDef
open Walls3IsominimalCore Walls3IsoCoreDownwardCofinal Walls3CoverRepair RoadWalls3CoverExact
open RoadRowCrossing GeminiWallsAllRowArch CodexCross37
private abbrev O := Ordinal.{0}

variable {R : Rows} {n k : ℕ} {A B C E : O}
variable {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O}
variable {a b : O} {L : ι → Prop}

def Edges (R : Rows) (n : ℕ) (a : O) (η : ι → O) (p : O) (w : ι → O) :=
  ∀ j, ∀ l : Fin n, R (l.val+1) a (η j) → R (l.val+1) p (w j)

def Body (R : Rows) (n : ℕ) (a b : O) (η : ι → O) (L : ι → Prop) :
    Stmt (Unit ⊕ Unit) := fun β v =>
  ∃ w : ι → O, (∀ i, w i < β) ∧
    (((∀ j, v (.inr ()) < w j) ∧ Good R n η (fun _ => True) w) ∧
    Edges R n a η (v (.inl ())) w ∧ Edges R n b η (v (.inr ())) w) ∧
    (∀ j, L j → Top R 1 β (w j))

def Fan (R : Rows) (n : ℕ) (a b : O) (η : ι → O) (L : ι → Prop) : Stmt Unit :=
  fun β p => ∀ x : Unit → O, (∀ i, x i < β) → ¬ Top R 2 β (x ()) ∨
    Body R n a b η L β (Sum.elim p x)

lemma body_sg (hn : 4 ≤ n) : Sg R n 2 (Unit ⊕ Unit) (Body R n a b η L) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  refine Sg.ex_of_pg (κ:=ι) (ι:=Unit ⊕ Unit) (F:=fun β v =>
    (((∀ j, v (.inl (.inr ())) < v (.inr j)) ∧
      Good R n η (fun _ => True) (fun i => v (.inr i))) ∧
     Edges R n a η (v (.inl (.inl ()))) (fun i => v (.inr i)) ∧
     Edges R n b η (v (.inl (.inr ()))) (fun i => v (.inr i))) ∧
    (∀ j, L j → Top R 1 β (v (.inr j)))) ?_
  refine Pg.and (Pg.of_sg ?_) (Pg.all fun j => Pg.imp _ fun _ => pg_top (by omega) _)
  refine ((Sg.all fun i => Sg.lt _ _).and (sg_good _ Sum.inr)).and (Sg.and ?_ ?_)
  all_goals
    unfold Edges
    exact Sg.all fun j => Sg.all fun l => Sg.imp _ fun _ => Sg.row (by omega) _ _

lemma fan_pg (hn : 4 ≤ n) : Pg R n 3 Unit (Fan R n a b η L) := by
  have ng : Sg R n 2 (Unit ⊕ Unit) (fun β v => ¬ Top R 2 β (v (.inr ()))) :=
    pg_top (by omega) _
  exact Pg.all_of_sg (ng.or (body_sg hn))

lemma witnessed (h : presents (· ≤ n) false R) (hn : 4 ≤ n)
    (ab : A < B) (be : B < E) (be2 : R 2 B E)
    (w : ι → O) (gt : ∀ i, B < w i) (lt : ∀ i, w i < E)
    (g : Good R n η (fun _ => True) w) (u : Edges R n a η A w)
    (v : Edges R n b η B w) (r : ∀ j, L j → R 1 (w j) E)
    (cap : ∀ j, ∀ l : Fin n, R (l.val+1) b (η j) → l.val+1 ≤ 2) :
    Fan R n a b η L B (fun _ => A) := by
  intro x hx
  by_cases ht : Top R 2 B (x ())
  · right
    have vl : ∀ i, (Sum.elim (fun _ : Unit => A) x) i < B := by
      rintro (i|i); exacts [ab,hx _]
    have xb := (top_iff h (by omega : 2 ≤ n) (fun j hj =>
      (top_ends h (by decide) (by omega) be be2 j).1 (by omega)) _ (hx ())).mp ht
    apply (Sg.transfer h (by decide) (by omega) (body_sg hn)
      (bot_le.trans_lt ab) be2 vl).mpr
    refine ⟨w,lt,⟨⟨fun j => (hx ()).trans (gt j),g⟩,u,?_⟩,?_⟩
    · intro j l old
      exact presented_row_trans h (by omega)
        (presented_row_down h (by omega) (by omega : 2 ≤ n) (cap _ l old)
          (xb.resolve_left (by decide))) (v _ _ old)
    intro j lj
    exact (top_iff h (by omega : 1 ≤ n) (fun i hi =>
      (top_ends h (by decide) (by omega) be be2 i).2 (by omega)) _ (lt j)).mpr (.inr (r _ lj))
  exact .inl ht

lemma lower_fan (h : presents (· ≤ n) false R) (kn : k ≤ n) (k4 : 4 ≤ k)
    (ab : A < B) (abk : R k A B) (fan : Fan R n a b η L B (fun _ => A)) (q : O) (hq : q < A) :
    ∃ p, q < p ∧ p < A ∧ R (k-1) p A ∧ Fan R n a b η L A (fun _ => p) := by
  have form : Sg R n k Unit fun β v => ∃ p : Unit → O, (∀ i, p i < β) ∧
      (v () < p () ∧ Top R (k-1) β (p ())) ∧ Fan R n a b η L β p := by
    have aux : Pg R n (k-1) (Unit ⊕ Unit) fun β v => Fan R n a b η L β (fun i => v (.inr i)) :=
      pg_mono (by omega) (Sg.reindex Sum.inr (fan_pg (by omega) (a:=a) (b:=b) (η:=η) (L:=L)))
    have e := Sg.ex_of_pg (κ:=Unit) (ι:=Unit)
      (F:=fun β v => (v (.inl ()) < v (.inr ()) ∧ Top R (k-1) β (v (.inr ()))) ∧
        Fan R n a b η L β (fun i => v (.inr i)))
      (Pg.and (Pg.and (pg_mono (Nat.zero_le _) (Sg.lt _ _).zero_not)
        (pg_top (by omega) _)) aux)
    rwa [show k-1+1=k by omega] at e
  have fB : Top R (k-1) B A := by
    apply (top_iff h (by omega : k-1 ≤ n) (fun j hj =>
      (top_ends h (by omega) kn ab abk j).2 (by omega)) _ ab).mpr
    exact .inr (presented_row_down h (by omega) kn (by omega) abk)
  obtain ⟨p,pb,⟨qp,tp⟩,mv⟩ := (Sg.transfer h (by omega) kn form
    (bot_le.trans_lt hq) abk (v:=fun _ => q) (fun _ => hq)).mpr
    ⟨fun _ => A, fun _ => ab, ⟨hq,fB⟩, fan⟩
  refine ⟨p (),qp,pb (),?_,mv⟩
  exact ((top_iff h (by omega : k-1 ≤ n) (fun j hj =>
    (top_ends h (by omega) kn ab abk j).1 (by omega)) _ (pb ())).mp tp).resolve_left (by omega)


lemma place (h : presents (· ≤ n) false R) (hn : 4 ≤ n)
    (ab : A < B) (bc : B < C) (ac : R 4 A C) (bc2 : R 2 B C)
    {p : O} (pa : p < A) (fan : Fan R n a b η L A (fun _ => p)) :
    ∃ w : ι → O, (∀ i, B < w i) ∧ (∀ i, w i < C) ∧
      Good R n η (fun _ => True) w ∧ Edges R n a η p w ∧ Edges R n b η B w ∧
      (∀ i, L i → R 1 (w i) C) := by
  have ac' := presented_row_down h (by omega : 3 ≤ n) hn (by decide) ac
  have fan' := (Pg.transfer h (by decide) (by omega) (fan_pg hn)
    (bot_le.trans_lt pa) ac' (v:=fun _ => p) (fun _ => pa)).mp fan
  have bt : Top R 2 C B := (top_iff h (by omega : 2 ≤ n) (fun j hj =>
    (top_ends h (by decide) hn (ab.trans bc) ac j).2 (by omega)) _ bc).mpr (.inr bc2)
  obtain ⟨w,wc,⟨⟨bw,g⟩,u,v⟩,top⟩ := (fan' (fun _ => B) (fun _ => bc)).resolve_left (not_not.mpr bt)
  refine ⟨w,bw,wc,g,u,v,fun i li => ?_⟩
  exact ((top_iff h (by omega : 1 ≤ n) (fun j hj =>
    (top_ends h (by decide) hn (ab.trans bc) ac j).2 (by omega)) _ (wc i)).mp
      (top _ li)).resolve_left (by decide)

omit [LinearOrder ι] [Fintype ι] in
lemma Edges.get {w : ι → O} (h : Edges R n a η A w) (j : ι)
    {l : ℕ} (hl : 1 ≤ l) (ln : l ≤ n) (e : R l a (η j)) : R l A (w j) := by
  have p := h j ⟨l-1,by omega⟩
  simp only [show l-1+1=l by omega] at p
  exact p e

variable {U : Finset O} {f : O → O} {y e : O}

def LocalRows (R : Rows) (n : ℕ) (i j x y : O) :=
  ∀ l, 1 ≤ l → l ≤ n → R l i j → R l x y

/-- Move the whole selected block. No proper comparison within the
block has a height restriction other than the ambient n. -/
theorem move_block (h : presents (· ≤ n) false R) (kn : k ≤ n) (k4 : 4 ≤ k)
    (m : Minimal R n U f) (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (he : e ∈ U)
    (ab : a < b) (by' : b < y) (ye : y < e)
    (abk : R k (f a) (f b)) (ay : R 4 a y) (by2 : R 2 b y) (be2 : R 2 b e)
    (V : Finset O) (mem : ∀ i ∈ V, i ∈ U ∧ b < i ∧ i < e)
    (cap : ∀ i ∈ V, ∀ l, 1 ≤ l → l ≤ n → R l b i → l ≤ 2) :
    ∃ p : O, ∃ w : O → O, p < f a ∧ R (k-1) p (f a) ∧
      (∀ i ∈ U, i < a → f i < p) ∧
      (∀ i ∈ V, f b < w i ∧ w i < f y ∧ LocalRows R n a i p (w i) ∧
        LocalRows R n b i (f b) (w i) ∧ (R 1 i e → R 1 (w i) (f y))) ∧
      (∀ i ∈ V, ∀ j ∈ V, i < j → w i < w j ∧ LocalRows R n i j (w i) (w j)) := by
  have fab := m.1.1 _ ha _ hb ab
  have fby := m.1.1 _ hb _ hy by'
  have fbe := m.1.1 _ hb _ he (by'.trans ye)
  have fbe2 := m.1.2 _ hb _ he _ (by decide) (by omega) be2
  let η : Fin V.card → O := V.orderEmbOfFin rfl
  have mi : ∀ i, η i ∈ V := V.orderEmbOfFin_mem rfl
  have em : StrictMono η := (V.orderEmbOfFin rfl).strictMono
  let v := fun i => f (η i)
  have ui := fun i => (mem _ (mi i)).1
  have g : Good R n η (fun _ => True) v := by
    intro i j z
    exact ⟨m.1.1 _ (ui i) _ (ui j) (em z.2.2),
      fun l => m.1.2 _ (ui i) _ (ui j) _ (by omega) (by omega)⟩
  have fan : Fan R n a b η (fun j => R 1 (η j) e) (f b) (fun _ => f a) :=
    witnessed h (by omega) fab fbe fbe2 v
      (fun i => m.1.1 _ hb _ (ui i) (mem _ (mi i)).2.1)
      (fun i => m.1.1 _ (ui i) _ he (mem _ (mi i)).2.2) g
      (fun i l => m.1.2 _ ha _ (ui i) _ (by omega) (by omega))
      (fun i l => m.1.2 _ hb _ (ui i) _ (by omega) (by omega))
      (fun i => m.1.2 _ (ui i) _ he _ (by omega) (by omega))
      (fun i l => cap _ (mi i) _ (by omega) (by omega))
  obtain ⟨q,qa,qs⟩ := pred_bound m ha (strict_row_source_isLimit h (by omega) kn fab abk).bot_lt
  obtain ⟨p,qp,pa,pr,fp⟩ := lower_fan h kn k4 fab abk fan q qa
  obtain ⟨w,w1,w2,wg,wa,wb,wl⟩ := place h (by omega) fab fby
    (m.1.2 _ ha _ hy _ (by omega) (by omega) ay)
    (m.1.2 _ hb _ hy _ (by omega) (by omega) by2) pa fp
  have rng : ∀ i ∈ V, ∃ j, η j = i := by
    intro i hi
    change i ∈ Set.range (V.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact hi
  have rng' := rng
  choose j eq using rng'
  let W := fun i => if hi : i ∈ V then w (j i hi) else f i
  have Wj : ∀ l, W (η l) = w l := by
    intro l
    exact (dif_pos (mi l)).trans (congrArg w (em.injective (eq _ (mi l))))
  refine ⟨p,W,pa,pr,fun _ hi lt => (qs _ hi lt).trans_lt qp,?_,?_⟩
  · intro i hi
    obtain ⟨r,rfl⟩ := rng _ hi
    rw [Wj]
    exact ⟨w1 r,w2 r,fun _ l u => wa.get r l u,fun _ l u => wb.get r l u,wl r⟩
  intro i hi x hx ix
  obtain ⟨r,rfl⟩ := rng _ hi
  obtain ⟨s,rfl⟩ := rng _ hx
  rw [Wj,Wj]
  have d := wg r s ⟨trivial,trivial,em.lt_iff_lt.mp ix⟩
  refine ⟨d.1,?_⟩
  intro l l1 ln old
  have u := d.2 ⟨l-1,by omega⟩
  simp only [show l-1+1=l by omega] at u
  exact u old

/-- Exclude a new edge by moving the source together with the open
interval (b,e). Old high edges from a into that interval are allowed. -/
theorem exclude_interval (h : presents (· ≤ n) false R) (kn : k ≤ n) (k4 : 4 ≤ k)
    (m : Minimal R n U f) (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (he : e ∈ U)
    (ab : a < b) (by' : b < y) (ye : y < e)
    (abk : R k (f a) (f b)) (ay : R 4 a y) (by2 : R 2 b y) (be2 : R 2 b e)
    (first : ∀ i ∈ U, b < i → y ≤ i)
    (left : ∀ i ∈ U, i < a → ∀ l, 1 ≤ l → l ≤ n → R l i a → l ≤ k)
    (right : ∀ i ∈ U, a < i → ¬ (b < i ∧ i < e) → ¬ R k a i)
    (cap : ∀ i ∈ U, b < i → i < e → ¬ R 3 b i)
    (incoming : ∀ i ∈ U, i < b → i ≠ a → ∀ j ∈ U, b < j → j < e →
      ∀ l, 2 ≤ l → l ≤ n → R l i j →
      (i < a ∧ R l i a ∧ R l a j) ∨ (R l i b ∧ R l b j))
    (endlink : ∀ i ∈ U, b < i → i < e → ∀ j ∈ U, e ≤ j →
      R 1 i j → R 1 y j ∧ ¬ R 2 i j) : False := by
  let V := U.filter fun i => b < i ∧ i < e
  have sub : ∀ i ∈ V, i ∈ U ∧ b < i ∧ i < e := fun _ r => Finset.mem_filter.mp r
  have cap' : ∀ i ∈ V, ∀ l, 1 ≤ l → l ≤ n → R l b i → l ≤ 2 := by
    intro i v l l1 ln r
    obtain ⟨u,p,q⟩ := sub _ v
    by_contra! g
    exact cap _ u p q (presented_row_down h (by omega) ln (by omega) r)
  obtain ⟨p,w,pa,pt,pre,W,M⟩ :=
    move_block h kn k4 m ha hb hy he ab by' ye abk ay by2 be2 V sub cap'
  let G := fun i => if i = a then p else if i ∈ V then w i else f i
  have ga : G a = p := if_pos rfl
  have gw (i) (v : i ∈ V) : G i = w i := by
    simp only [G,if_neg (ab.trans (sub _ v).2.1).ne',if_pos v]
  have gf (i) (ne : i ≠ a) (v : i ∉ V) : G i = f i := by
    simp only [G,if_neg ne,if_neg v]
  have lo (i) (u : i ∈ U) : G i ≤ f i := by
    by_cases ai : i=a
    · subst i;rw [ga];exact pa.le
    by_cases vi : i ∈ V
    · rw [gw _ vi]
      exact (W _ vi).2.1.le.trans (by
        rcases (first _ u (sub _ vi).2.1).eq_or_lt with l|l
        · exact (congrArg f l).le
        exact (m.1.1 _ hy _ u l).le)
    rw [gf _ ai vi]
  have mono : ∀ i ∈ U, ∀ j ∈ U, i < j → G i < G j := by
    intro i hi j hj ij
    by_cases ja : j=a
    · subst j;rw [ga];exact (lo _ hi).trans_lt (pre _ hi ij)
    by_cases vj : j ∈ V
    · rw [gw _ vj]
      by_cases p : b < i
      · have vi : i ∈ V := Finset.mem_filter.mpr ⟨hi,p,ij.trans (sub _ vj).2.2⟩
        rw [gw _ vi]
        exact (M _ vi _ vj ij).1
      have ib : f i ≤ f b := by
        rcases (le_of_not_gt p).eq_or_lt with e | e
        · exact (congrArg f e).le
        exact (m.1.1 _ hi _ hb e).le
      exact ((lo _ hi).trans ib).trans_lt (W _ vj).1
    rw [gf _ ja vj]
    exact (lo _ hi).trans_lt (m.1.1 _ hi _ hj ij)
  have before (i) (hi : i ∈ U) (ia : i < a) : LocalRows R n i a (G i) p := by
    rw [gf _ ia.ne (fun v => (ia.trans ab).not_gt (sub _ v).2.1)]
    intro l l1 ln r
    have lk := left _ hi ia l l1 ln r
    exact keep h l1 ln (by omega : k-1 ≤ n) (by omega) (pre _ hi ia) pa.le
      (m.1.2 _ hi _ ha _ l1 ln r) (.inr pt)
  have cover : IsCoveringN R n U G := by
    refine ⟨mono,?_⟩
    intro i hi j hj l l1 ln r
    rcases (presented_row_le h ln r).eq_or_lt with eq|ij
    · rw [eq];exact RnHardWall.rows_refl_of_allowed h l1 ln _
    by_cases ja : j=a
    · subst j;rw [ga];exact before _ hi ij _ l1 ln r
    by_cases vj : j ∈ V
    · rw [gw _ vj]
      obtain ⟨_,bj,je⟩ := sub _ vj
      rcases lt_trichotomy i b with ib|ib|bi
      · by_cases ia : i=a
        · subst i;rw [ga];exact (W _ vj).2.2.1 _ l1 ln r
        have gi := gf _ ia (fun v => ib.not_gt (sub _ v).2.1)
        by_cases c : l=1
        · subst l
          rw [gi]
          have fj : f y ≤ f j := by
            rcases (first _ hj bj).eq_or_lt with d|d
            · exact (congrArg f d).le
            exact (m.1.1 _ hy _ hj d).le
          exact rowOne_between h (by omega)
            ((m.1.1 _ hi _ hb ib).trans (W _ vj).1).le
            ((W _ vj).2.1.le.trans fj) (m.1.2 _ hi _ hj _ l1 ln r)
        rcases incoming _ hi ib ia _ hj bj je l (by omega) ln r with ⟨it,u,v⟩|⟨u,v⟩
        · exact presented_row_trans h ln (before _ hi it _ l1 ln u) ((W _ vj).2.2.1 _ l1 ln v)
        rw [gi]
        exact presented_row_trans h ln (m.1.2 _ hi _ hb _ l1 ln u) ((W _ vj).2.2.2.1 _ l1 ln v)
      · subst i;rw [gf _ ab.ne' (fun v => (lt_irrefl b) (sub _ v).2.1)]
        exact (W _ vj).2.2.2.1 _ l1 ln r
      have vi : i ∈ V := Finset.mem_filter.mpr ⟨hi,bi,ij.trans je⟩
      rw [gw _ vi];exact (M _ vi _ vj ij).2 _ l1 ln r
    rw [gf _ ja vj]
    by_cases ia : i=a
    · subst i;rw [ga]
      have cap1 := right j hj ij (fun u => vj (Finset.mem_filter.mpr ⟨hj,u⟩))
      have lk : l < k := lt_of_not_ge fun kl => cap1 (presented_row_down h kn ln kl r)
      exact presented_row_trans h ln (presented_row_down h ln (by omega) (by omega) pt)
        (m.1.2 _ ha _ hj _ l1 ln r)
    by_cases vi : i ∈ V
    · rw [gw _ vi]
      obtain ⟨_,bi,ie⟩ := sub _ vi
      have ej : e ≤ j := le_of_not_gt fun je =>
        vj (Finset.mem_filter.mpr ⟨hj,bi.trans ij,je⟩)
      have r1 := presented_row_down h (by omega : 1 ≤ n) ln l1 r
      obtain ⟨yj,lo⟩ := endlink _ hi bi ie _ hj ej r1
      have l' : l=1 := by
        by_contra c
        exact lo (presented_row_down h (by omega) ln (by omega) r)
      subst l
      exact presented_row_trans h (by omega)
        ((W _ vi).2.2.2.2 (rowOne_between h (by omega) ie.le ej r1))
        (m.1.2 _ hy _ hj _ l1 ln yj)
    rw [gf _ ia vi]
    exact m.1.2 _ hi _ hj _ l1 ln r
  have la := m.2 G cover lo a ha
  rw [ga] at la
  exact pa.not_ge la

#print axioms move_block
#print axioms exclude_interval

/-! ## Lowering the anchor when the crossing has a continuation past the arch -/

variable {M : ℕ}
def Supply (R : Rows) (M : ℕ) : Stmt Unit := fun β x =>
  ∀ q : Unit → O, (∀ i, q i < β) → ∃ w : Unit → O, (∀ i, w i < β) ∧
    q () < w () ∧ R M (x ()) (w ())

lemma supply_pg (mn : M ≤ n) : Pg R n 2 Unit (Supply R M) :=
  Pg.all_of_sg (κ:=Unit) (F:=fun β v =>
    ∃ w : Unit → O, (∀ i, w i < β) ∧ v (.inr ()) < w () ∧ R M (v (.inl ())) (w ()))
    (Sg.ex_of_pg (κ:=Unit) (ι:=Unit ⊕ Unit) (F:=fun _ v => v (.inl (.inr ())) < v (.inr ()) ∧
      R M (v (.inl (.inl ()))) (v (.inr ()))) ((Sg.lt _ _).and (Sg.row mn _ _)).zero_not)

def Choice (R : Rows) (M : ℕ) : Stmt Unit := fun β p =>
  ∃ x : Unit → O, (∀ i, x i < β) ∧ p () < x () ∧ Top R 2 β (x ()) ∧ Supply R M β x

lemma choice_sg (hn : 4 ≤ n) (mn : M ≤ n) : Sg R n 3 Unit (Choice R M) := by
  refine Sg.ex_of_pg (κ:=Unit) (F:=fun β v =>
    v (.inl ()) < v (.inr ()) ∧ Top R 2 β (v (.inr ())) ∧ Supply R M β (fun i => v (.inr i))) ?_
  exact Pg.and (Pg.of_sg (Sg.lt _ _)).up
    (Pg.and (pg_top (by omega) _) (Sg.reindex Sum.inr (supply_pg mn)))

def Every (R : Rows) (M : ℕ) : Stmt Empty := fun β _ =>
  ∀ p : Unit → O, (∀ i, p i < β) → Choice R M β p

lemma every_pg (hn : 4 ≤ n) (mn : M ≤ n) : Pg R n 4 Empty (Every R M) :=
  Pg.all_of_sg (κ:=Unit) (F:=fun β v => Choice R M β (fun i => v (.inr i)))
    (Sg.reindex Sum.inr (choice_sg hn mn))

/-- The universal bound is essential. A single witness below A need
not lie between A and B after the transfer. -/
lemma anchor_above (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (mn : M ≤ n)
    {D : O} (ab : A < B) (bc : B < C) (cd : C < D) (de : D < E)
    (ab4 : R 4 A B) (ac4 : R 4 A C) (bc2 : R 2 B C) (ce2 : R 2 C E)
    (bd2 : R 2 B D) (bdM : R M B D) {v u : O} (vb : v < B) (ud : u < D) :
    ∃ x j, v < x ∧ x < B ∧ R 2 x B ∧ u < j ∧ j < D ∧ R M x j := by
  have a0 := (strict_row_source_isLimit h (by decide) hn ab ab4).bot_lt
  have b0 := a0.trans ab
  have c0 := b0.trans bc
  have sp : Supply R M C (fun _ => B) := by
    intro q hq
    have s : Sg R n 1 (Unit ⊕ Unit) fun β v =>
        ∃ w : Unit → O, (∀ i, w i < β) ∧ v (.inr ()) < w () ∧ R M (v (.inl ())) (w ()) :=
      Sg.ex_of_pg (κ:=Unit) (ι:=Unit ⊕ Unit) (F:=fun _ v => v (.inl (.inr ())) < v (.inr ()) ∧
        R M (v (.inl (.inl ()))) (v (.inr ()))) ((Sg.lt _ _).and (Sg.row mn _ _)).zero_not
    have vl : ∀ i, (Sum.elim (fun _ : Unit => B) q) i < C := by
      rintro (i|i); exacts [bc,hq _]
    have ce1 := presented_row_down h (by omega : 1 ≤ n) (by omega) (by decide) ce2
    exact (Sg.transfer h (by decide) (by omega) s c0 ce1 vl).mpr
      ⟨fun _ => D,fun _ => de,(hq ()).trans cd,bdM⟩
  have bt : Top R 2 C B := (top_iff h (by omega : 2 ≤ n) (fun i hi =>
    (top_ends h (by decide) hn (ab.trans bc) ac4 i).2 (by omega)) _ bc).mpr (.inr bc2)
  have all : Every R M A Empty.elim := by
    intro p hp
    have ac3 := presented_row_down h (by omega : 3 ≤ n) hn (by decide) ac4
    exact (Sg.transfer h (by decide) (by omega) (choice_sg hn mn) a0 ac3 hp).mpr
      ⟨fun _ => B,fun _ => bc,(hp ()).trans ab,bt,sp⟩
  have hi := (Pg.transfer h (by decide) hn (every_pg hn mn)
    a0 ab4 (v:=Empty.elim) (fun i => nomatch i)).mp all
  obtain ⟨x,xb,ax,tx,sx⟩ := hi (fun _ => v) (fun _ => vb)
  have x2 := ((top_iff h (by omega : 2 ≤ n) (fun i hi =>
    (top_ends h (by decide) hn ab ab4 i).2 (by omega)) _ (xb ())).mp tx).resolve_left (by decide)
  have sd := (Pg.transfer h (by decide) (by omega) (supply_pg mn) b0 bd2 xb).mp sx
  obtain ⟨j,jd,cj,xj⟩ := sd (fun _ => u) (fun _ => ud)
  exact ⟨_,_,ax,xb (),x2,cj,jd (),xj⟩

lemma anchor (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (mn : M ≤ n)
    {D : O} (ab : A < B) (bc : B < C) (cd : C < D) (de : D < E)
    (ab4 : R 4 A B) (ac4 : R 4 A C) (bc2 : R 2 B C) (ce2 : R 2 C E)
    (bd2 : R 2 B D) (bdM : R M B D) :
    ∃ x j, A < x ∧ x < B ∧ R 2 x B ∧ C < j ∧ j < D ∧ R M x j :=
  anchor_above h hn mn ab bc cd de ab4 ac4 bc2 ce2 bd2 bdM ab cd

#print axioms anchor

variable {x j z : O}

lemma on5 {i : O} (small : U.card ≤ 5)
    (ha : a ∈ U) (hx : x ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U)
    (ax : a < x) (xb : x < b) (by₀ : b < y) (yj : y < j) (hi : i ∈ U) : i=a ∨ i=x ∨ i=b ∨ i=y ∨ i=j := by
  have sub : ({a,x,b,y,j} : Finset O) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
  have card : ({a,x,b,y,j} : Finset O).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [(yj).ne]
    · simp [(by₀).ne,((by₀.trans yj)).ne]
    · simp [(xb).ne,((xb.trans by₀)).ne,(((xb.trans by₀).trans yj)).ne]
    · simp [(ax).ne,((ax.trans xb)).ne,(((ax.trans xb).trans by₀)).ne,((((ax.trans xb).trans by₀).trans yj)).ne]
  have w := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [←w] at hi;simpa using hi

set_option maxHeartbeats 3000000 in
lemma lower5 (h : presents (· ≤ n) false R) (m : Minimal R n U f) (small : U.card ≤ 5)
    {p q r s t : O}
    (ha : a ∈ U) (hx : x ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U)
    (ax : a < x) (xb : x < b) (by₀ : b < y) (yj : y < j)
    (pq : p < q) (qr : q < r) (rs : r < s) (st : s < t)
    (pa : p ≤ f a) (qx : q ≤ f x) (rb : r ≤ f b) (sy : s ≤ f y) (tj : t ≤ f j)
    (lt : p < f a ∨ q < f x)
    (ax' : LocalRows R n a x p q)
    (ab' : LocalRows R n a b p r)
    (ay' : LocalRows R n a y p s)
    (aj' : LocalRows R n a j p t)
    (xb' : LocalRows R n x b q r)
    (xy' : LocalRows R n x y q s)
    (xj' : LocalRows R n x j q t)
    (by₀' : LocalRows R n b y r s)
    (bj' : LocalRows R n b j r t)
    (yj' : LocalRows R n y j s t) : False := by
  let g := fun i => if i=a then p else if i=x then q else if i=b then r else if i=y then s else t
  have ga : g a = p := if_pos rfl
  have gx : g x = q := by simp only [g,if_neg (ax).ne',if_true]
  have gb : g b = r := by simp only [g,if_neg ((ax.trans xb)).ne',if_neg (xb).ne',if_true]
  have gy : g y = s := by simp only [g,if_neg (((ax.trans xb).trans by₀)).ne',if_neg ((xb.trans by₀)).ne',if_neg (by₀).ne',if_true]
  have gj : g j = t := by simp only [g,if_neg ((((ax.trans xb).trans by₀).trans yj)).ne',if_neg (((xb.trans by₀).trans yj)).ne',if_neg ((by₀.trans yj)).ne',if_neg (yj).ne']
  have pts : ∀ i ∈ U, i=a ∨ i=x ∨ i=b ∨ i=y ∨ i=j := fun _ u => on5 small ha hx hb hy hj ax xb by₀ yj u
  have le : ∀ i ∈ U, g i ≤ f i := by
    intro i ui
    rcases pts _ ui with rfl|rfl|rfl|rfl|rfl
    · rw [ga];exact pa
    · rw [gx];exact qx
    · rw [gb];exact rb
    · rw [gy];exact sy
    · rw [gj];exact tj
  have right : ∀ i ∈ U, ∀ d ∈ U, i < d → g i < g d ∧ LocalRows R n i d (g i) (g d) := by
    intro i ui d ud id
    rcases pts _ ui with e|e|e|e|e <;> subst i <;>
      rcases pts _ ud with e|e|e|e|e <;> subst d <;>
      first | exact (lt_irrefl _ id).elim
            | exact ((ax).not_gt id).elim
            | exact (((ax.trans xb)).not_gt id).elim
            | exact ((((ax.trans xb).trans by₀)).not_gt id).elim
            | exact (((((ax.trans xb).trans by₀).trans yj)).not_gt id).elim
            | exact ((xb).not_gt id).elim
            | exact (((xb.trans by₀)).not_gt id).elim
            | exact ((((xb.trans by₀).trans yj)).not_gt id).elim
            | exact ((by₀).not_gt id).elim
            | exact (((by₀.trans yj)).not_gt id).elim
            | exact ((yj).not_gt id).elim
            | skip
    · rw [ga,gx];exact ⟨(pq),ax'⟩
    · rw [ga,gb];exact ⟨((pq.trans qr)),ab'⟩
    · rw [ga,gy];exact ⟨(((pq.trans qr).trans rs)),ay'⟩
    · rw [ga,gj];exact ⟨((((pq.trans qr).trans rs).trans st)),aj'⟩
    · rw [gx,gb];exact ⟨(qr),xb'⟩
    · rw [gx,gy];exact ⟨((qr.trans rs)),xy'⟩
    · rw [gx,gj];exact ⟨(((qr.trans rs).trans st)),xj'⟩
    · rw [gb,gy];exact ⟨(rs),by₀'⟩
    · rw [gb,gj];exact ⟨((rs.trans st)),bj'⟩
    · rw [gy,gj];exact ⟨(st),yj'⟩
  have cov : IsCoveringN R n U g := by
    refine ⟨fun i ui d ud id => (right i ui d ud id).1,?_⟩
    intro i ui d ud l l1 ln r
    rcases (presented_row_le h ln r).eq_or_lt with eq|ix
    · rw [eq];exact RnHardWall.rows_refl_of_allowed h l1 ln _
    exact (right i ui d ud ix).2 _ l1 ln r
  rcases lt with lt|lt
  · have lo := m.2 g cov le a ha
    rw [ga] at lo
    exact lt.not_ge lo
  have lo := m.2 g cov le x hx
  rw [gx] at lo
  exact lt.not_ge lo

lemma maximum (hn : 4 ≤ n) (h : R 2 a b) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ n ∧ R l a b ∧ ∀ u, u ≤ n → R u a b → u ≤ l := by
  let t := Nat.findGreatest (fun i => R i a b) n
  exact ⟨t,Nat.le_findGreatest (by omega : 2 ≤ n) h,Nat.findGreatest_le _,
    Nat.findGreatest_spec (P:=fun i => R i a b) (by omega : 2 ≤ n) h,
    fun _ v w => Nat.le_findGreatest v w⟩

/-- A row-two continuation of y across the arch lowers b and j. -/
theorem past (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (m : Minimal R n U f)
    (small : U.card ≤ 5) (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U) (hz : z ∈ U)
    (ab : a < b) (by' : b < y) (yj : y < j) (jz : j < z)
    (nab : ¬ R 4 a b) (up : R 4 (f a) (f b)) (ay : R 4 a y)
    (by2 : R 2 b y) (nby : ¬ R 3 b y) (bj : R 3 b j) (nyj : ¬ R 2 y j)
    (yz : R 2 y z) : False := by
  have bj2 := presented_row_down h (by omega : 2 ≤ n) (by omega) (by decide) bj
  obtain ⟨M,m2,mn,bM,mx⟩ := maximum hn bj2
  have m3 := mx _ (by omega) bj
  have fz := m.1.1 _ hj _ hz jz
  obtain ⟨v,t,av,vb,v2,yt,tj,vt⟩ := anchor h hn mn (m.1.1 _ ha _ hb ab)
    (m.1.1 _ hb _ hy by') (m.1.1 _ hy _ hj yj) fz up
    (m.1.2 _ ha _ hy _ (by omega) hn ay) (m.1.2 _ hb _ hy _ (by omega) (by omega) by2)
    (m.1.2 _ hy _ hz _ (by omega) (by omega) yz)
    (m.1.2 _ hb _ hj _ (by omega) (by omega) bj2) (m.1.2 _ hb _ hj _ (by omega) mn bM)
  have av3 := respects h (m:=2) (by omega) av.le vb.le
    (presented_row_down h (by omega) hn (by decide) up) (.inr v2)
  have at3 := presented_row_trans h (by omega) av3 (presented_row_down h (by omega) mn m3 vt)
  have vu := vb.trans (m.1.1 _ hb _ hy by')
  have tj' := tj.trans fz
  refine lower5 h m small ha hb hy hj hz ab by' yj jz av vu yt tj'
    le_rfl vb.le le_rfl tj.le le_rfl (.inr vb) ?_ (m.1.2 _ ha _ hy) ?_ (m.1.2 _ ha _ hz)
    ?_ ?_ ?_ ?_ (m.1.2 _ hy _ hz) ?_
  · intro l _ ln r
    have u : l < 4 := lt_of_not_ge fun q => nab (presented_row_down h hn ln q r)
    exact presented_row_down h ln (by omega) (by omega) av3
  · intro l _ ln r
    have u : l < 4 := lt_of_not_ge fun q => nab
      (respects h hn ab.le (by'.trans yj).le (presented_row_down h hn ln q r) (.inr bj))
    exact presented_row_down h ln (by omega) (by omega) at3
  · intro l l1 ln r
    have u : l < 3 := lt_of_not_ge fun q => nby (presented_row_down h (by omega) ln q r)
    exact presented_row_trans h ln (presented_row_down h ln (by omega) (by omega) v2)
      (m.1.2 _ hb _ hy _ l1 ln r)
  · intro l _ ln r;exact presented_row_down h ln mn (mx l ln r) vt
  · intro l l1 ln r
    have u : l < 3 := lt_of_not_ge fun q => nby
      (respects h (by omega) by'.le (yj.trans jz).le (presented_row_down h (by omega) ln q r)
        (.inr yz))
    exact presented_row_trans h ln (presented_row_down h ln (by omega) (by omega) v2)
      (m.1.2 _ hb _ hz _ l1 ln r)
  · intro l l1 ln r
    have u : l < 2 := lt_of_not_ge fun q => nyj (presented_row_down h (by omega) ln q r)
    obtain rfl : l = 1 := by omega
    exact rowOne_between h ln yt.le tj.le (m.1.2 _ hy _ hj _ l1 ln r)
  intro l l1 ln r
  exact (nyj (respects h (by omega) yj.le jz.le yz
    (.inr (presented_row_down h (by omega) ln l1 r)))).elim

#print axioms past

variable {t u : ℕ}
def Duo (R : Rows) (M t : ℕ) : Stmt (Fin 2) := fun β p =>
  ∀ x : Unit → O, (∀ i, x i < β) → ¬ Top R 2 β (x ()) ∨
    ∃ w : Unit → O, (∀ i, w i < β) ∧
      ((x () < w () ∧ R 2 (x ()) (w ())) ∧ R 4 (p 0) (w ()) ∧ R M (p 1) (w ())) ∧ Top R t β (w ())

lemma duo_sg (hn : 4 ≤ n) (mn : M ≤ n) (ht : t ≤ 1) :
    Sg R n 2 (Fin 2 ⊕ Unit) fun β v =>
      ∃ w : Unit → O, (∀ i, w i < β) ∧
        ((v (.inr ()) < w () ∧ R 2 (v (.inr ())) (w ())) ∧
          R 4 (v (.inl 0)) (w ()) ∧ R M (v (.inl 1)) (w ())) ∧ Top R t β (w ()) := by
  refine Sg.ex_of_pg (κ:=Unit) (ι:=Fin 2 ⊕ Unit)
    (F:=fun β v =>
      ((v (.inl (.inr ())) < v (.inr ()) ∧ R 2 (v (.inl (.inr ()))) (v (.inr ()))) ∧
        R 4 (v (.inl (.inl 0))) (v (.inr ())) ∧ R M (v (.inl (.inl 1))) (v (.inr ()))) ∧
        Top R t β (v (.inr ()))) ?_
  exact Pg.and (Pg.of_sg (((Sg.lt _ _).and (Sg.row (by omega) _ _)).and
    ((Sg.row hn _ _).and (Sg.row mn _ _)))) (pg_mono ht (pg_top (by omega) _))

lemma duo_pg (hn : 4 ≤ n) (mn : M ≤ n) (ht : t ≤ 1) :
    Pg R n 3 (Fin 2) (Duo R M t) := by
  have no : Sg R n 2 (Fin 2 ⊕ Unit) (fun β v => ¬ Top R 2 β (v (.inr ()))) := pg_top (by omega) _
  exact Pg.all_of_sg (no.or (duo_sg hn mn ht))

lemma duo_move (h : presents (· ≤ n) false R) (hn : 4 ≤ n) (mn : M ≤ n) (ht : t ≤ 1)
    (hu : u ≤ 3) {X : O} (ax : A < X) (xb : X < B) (bc : B < C) (ce : C < E)
    (ax4 : R 4 A X) (ab4 : R 4 A B) (ac4 : R 4 A C) (xb' : R u X B) (xc : R M X C)
    (bc2 : R 2 B C) (be : R 3 B E) (ct : Q R t C E) :
    ∃ p q w, p < q ∧ q < A ∧ R 4 p q ∧ R 3 p A ∧ Q R u q A ∧
      B < w ∧ w < C ∧ R 2 B w ∧ R 4 p w ∧ R M q w ∧ Q R t w C := by
  have ab := ax.trans xb
  have e : B < E := bc.trans ce
  have a0 := (strict_row_source_isLimit h (by decide) hn ab ab4).bot_lt
  let P : Fin 2 → O := ![A,X]
  have vp (i) : P i < B := by fin_cases i;exact ab;exact xb
  have io : Duo R M t B P := by
    intro z l
    by_cases a : Top R 2 B (z ())
    · right
      have vlt : ∀ i, (Sum.elim P z) i < B := by rintro (i|i);exacts [vp _,l _]
      have r := (top_iff h (by omega : 2 ≤ n) (fun j hj =>
        (top_ends h (by decide) hn ab ab4 j).2 (by omega)) _ (l ())).mp a
      have be2 := presented_row_down h (by omega : 2 ≤ n) (by omega) (by decide) be
      apply (Sg.transfer h (by decide) (by omega) (duo_sg hn mn ht)
        (bot_le.trans_lt ab) be2 vlt).mpr
      refine ⟨fun _ => C,fun _ => ce,⟨⟨(l ()).trans bc,
        presented_row_trans h (by omega) (r.resolve_left (by decide)) bc2⟩,ac4,xc⟩,?_⟩
      exact (top_iff h (by omega : t ≤ n) (fun j hj =>
        (top_ends h (by decide) (by omega) e be j).2 (by omega)) _ ce).mpr ct
    exact .inl a
  have form : Sg R n 4 Empty fun β _ => ∃ p : Fin 2 → O, (∀ i, p i < β) ∧
      ((p 0 < p 1 ∧ R 4 (p 0) (p 1)) ∧ Top R 3 β (p 0) ∧ Top R u β (p 1)) ∧
      Duo R M t β p := by
    refine Sg.ex_of_pg (κ:=Fin 2) (ι:=Empty)
      (F:=fun β v =>
       ((v (.inr 0) < v (.inr 1) ∧ R 4 (v (.inr 0)) (v (.inr 1))) ∧
       Top R 3 β (v (.inr 0)) ∧ Top R u β (v (.inr 1))) ∧
       Duo R M t β (fun i => v (.inr i))) ?_
    exact Pg.and (Pg.and (pg_mono (Nat.zero_le _) ((Sg.lt _ _).and (Sg.row hn _ _)).zero_not)
      (Pg.and (pg_top (by omega) _) (pg_mono hu (pg_top (by omega) _))))
      (Sg.reindex Sum.inr (duo_pg hn mn ht))
  have a3 : Top R 3 B A := (top_iff h (by omega : 3 ≤ n) (fun j hj =>
    (top_ends h (by decide) hn ab ab4 j).2 (by omega)) _ ab).mpr
      (.inr (presented_row_down h (by omega) hn (by decide) ab4))
  have xu : Top R u B X := (top_iff h (by omega : u ≤ n) (fun j hj =>
    (top_ends h (by decide) hn ab ab4 j).2 (by omega)) _ xb).mpr (.inr xb')
  obtain ⟨p,v,⟨⟨pq,p4⟩,pa,qa⟩,d⟩ := (Sg.transfer h (by decide) hn form
    a0 ab4 (v:=Empty.elim) (fun i => nomatch i)).mpr ⟨P,vp,⟨⟨ax,ax4⟩,a3,xu⟩,io⟩
  have a3' := ((top_iff h (by omega : 3 ≤ n) (fun j hj =>
    (top_ends h (by decide) hn ab ab4 j).1 (by omega)) _ (v 0)).mp pa).resolve_left (by decide)
  have a' := (top_iff h (by omega : u ≤ n) (fun j hj =>
    (top_ends h (by decide) hn ab ab4 j).1 (by omega)) _ (v 1)).mp qa
  have ac3 := presented_row_down h (by omega : 3 ≤ n) hn (by decide) ac4
  have r := (Pg.transfer h (by decide) (by omega) (duo_pg hn mn ht) a0 ac3 v).mp d
  have bt : Top R 2 C B := (top_iff h (by omega : 2 ≤ n) (fun i hi =>
    (top_ends h (by decide) hn (ab.trans bc) ac4 i).2 (by omega)) _ bc).mpr (.inr bc2)
  obtain ⟨w,wc,⟨⟨bw,b2⟩,pw,qw⟩,top⟩ :=
    (r (fun _ => B) (fun _ => bc)).resolve_left (not_not.mpr bt)
  exact ⟨_,_,_,pq,v 1,p4,a3',a',bw,wc (),b2,pw,qw,(top_iff h (by omega : t ≤ n)
    (fun j hj => (top_ends h (by decide) hn (ab.trans bc) ac4 j).2 (by omega)) _ (wc ())).mp top⟩

theorem prefix5 (h : presents (· ≤ 4) false R) (m : Minimal R 4 U f)
    (small : U.card ≤ 5) (ha : a ∈ U) (hx : x ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U)
    (ax : a < x) (xb : x < b) (by' : b < y) (yj : y < j)
    (nab : ¬ R 4 a b) (up : R 4 (f a) (f b)) (ay : R 4 a y)
    (by2 : R 2 b y) (nby : ¬ R 3 b y) (bj : R 3 b j) (nyj : ¬ R 2 y j)
    (ax4 : R 4 a x) (xb2 : R 2 x b) : False := by
  have bj2 := presented_row_down h (by decide : 2 ≤ 4) (by decide) (by decide) bj
  have aj4 : ¬ R 4 a j := fun r => nab (respects h le_rfl (ax.trans xb).le
    (by'.trans yj).le r (.inr bj))
  obtain ⟨u,u2,un,ub,mx⟩ := maximum le_rfl xb2
  have u3 : u ≤ 3 := by
    by_contra! gt
    exact nab (presented_row_trans h le_rfl ax4 (presented_row_down h le_rfl un gt ub))
  have xy2 := presented_row_trans h (by decide) xb2 by2
  obtain ⟨M,m2,mn,xc,ml⟩ := maximum le_rfl xy2
  let t := if R 1 y j then 1 else 0
  have t1 : t ≤ 1 := by unfold t;split <;> decide
  have ct : Q R t (f y) (f j) := by
    unfold t
    split
    · exact .inr (m.1.2 _ hy _ hj _ le_rfl (by decide) ‹_›)
    exact .inl rfl
  have fab := m.1.1 _ ha _ hb (ax.trans xb)
  have fyj := m.1.1 _ hy _ hj yj
  obtain ⟨p,q,w,pq,qa,p4,p3,qu,bw,wy,b2,pw,qw,wt⟩ :=
    duo_move h le_rfl mn t1 u3 (m.1.1 _ ha _ hx ax) (m.1.1 _ hx _ hb xb)
      (m.1.1 _ hb _ hy by') fyj (m.1.2 _ ha _ hx _ (by decide) le_rfl ax4) up
      (m.1.2 _ ha _ hy _ (by decide) le_rfl ay) (m.1.2 _ hx _ hb _ (by omega) un ub)
      (m.1.2 _ hx _ hy _ (by omega) mn xc) (m.1.2 _ hb _ hy _ (by decide) (by decide) by2)
      (m.1.2 _ hb _ hj _ (by decide) (by decide) bj) ct
  have pb := presented_row_trans h (by decide) p3
    (presented_row_down h (by decide) le_rfl (by decide) up)
  have pj := presented_row_trans h (by decide) pb (m.1.2 _ hb _ hj _ (by decide) (by decide) bj)
  have qb := presented_row_trans h un (qu.resolve_left (by omega))
    (presented_row_down h un le_rfl un up)
  have qj := presented_row_trans h un qb (presented_row_down h un (by decide) u3
    (m.1.2 _ hb _ hj _ (by decide) (by decide) bj))
  refine lower5 h m small ha hx hb hy hj ax xb by' yj pq (qa.trans fab) bw (wy.trans fyj)
    (pq.trans qa).le (qa.trans (m.1.1 _ ha _ hx ax)).le le_rfl wy.le le_rfl
    (.inl (pq.trans qa)) (fun _ _ ln _ => presented_row_down h ln le_rfl ln p4) ?_
    (fun _ _ ln _ => presented_row_down h ln le_rfl ln pw) ?_
    (fun l _ ln r => presented_row_down h ln un (mx l ln r) qb)
    (fun l _ ln r => presented_row_down h ln mn (ml l ln r) qw) ?_ ?_ (m.1.2 _ hb _ hj) ?_
  · intro l _ ln r
    have : l < 4 := lt_of_not_ge fun v => nab (presented_row_down h le_rfl ln v r)
    exact presented_row_down h ln (by decide) (by omega) pb
  · intro l _ ln r
    have : l < 4 := lt_of_not_ge fun v => aj4 (presented_row_down h le_rfl ln v r)
    exact presented_row_down h ln (by decide) (by omega) pj
  · intro l l1 ln r
    have l3 : l ≤ 3 := by
      by_contra! gt
      exact aj4 (presented_row_trans h le_rfl ax4 (presented_row_down h le_rfl ln gt r))
    have xb' := keep h l1 ln (by decide : 2 ≤ 4) (by omega) xb (by'.trans yj).le r (.inr bj2)
    exact presented_row_down h ln un (mx l ln xb') qj
  · intro l _ ln r
    have : l < 3 := lt_of_not_ge fun v => nby (presented_row_down h (by decide) ln v r)
    exact presented_row_down h ln (by decide) (by omega) b2
  intro l l1 ln r
  have : l < 2 := lt_of_not_ge fun v => nyj (presented_row_down h (by decide) ln v r)
  obtain rfl : l=1 := by omega
  have tt : t = 1 := if_pos r
  rw [tt] at wt
  exact presented_row_trans h ln (wt.resolve_left (by decide)) (m.1.2 _ hy _ hj _ l1 ln r)

#print axioms prefix5

theorem inside (h : presents (· ≤ 4) false R) (m : Minimal R 4 U f)
    (small : U.card ≤ 5) (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hz : z ∈ U) (hj : j ∈ U)
    (ab : a < b) (by' : b < y) (yz : y < z) (zj : z < j)
    (nab : ¬ R 4 a b) (up : R 4 (f a) (f b)) (ay : R 4 a y)
    (by2 : R 2 b y) (nby : ¬ R 3 b y) (bj : R 3 b j) (nyj : ¬ R 2 y j)
    (yz2 : R 2 y z) : False := by
  have pts := fun i hi => on5 small ha hb hy hz hj ab by' yz zj (i:=i) hi
  have yj := yz.trans zj
  have aj4 : ¬ R 4 a j := fun r => nab (respects h le_rfl ab.le
    (by'.trans yj).le r (.inr bj))
  have bj2 := presented_row_down h (by decide : 2 ≤ 4) (by decide) (by decide) bj
  have split : ∀ i ∈ U, b < i → i < j → i=y ∨ i=z := by
    intro i hi bi ij
    rcases pts _ hi with rfl|rfl|rfl|rfl|rfl
    · exact (ab.not_gt bi).elim
    · exact (lt_irrefl _ bi).elim
    · exact .inl rfl
    · exact .inr rfl
    exact (lt_irrefl _ ij).elim
  refine exclude_interval h le_rfl le_rfl m ha hb hy hj ab by' yj up ay by2 bj2 ?_
    (fun _ _ _ _ _ ln _ => ln) ?_ ?_ ?_ ?_
  · intro i hi bi
    rcases pts _ hi with rfl|rfl|rfl|rfl|rfl
    exacts [(ab.not_gt bi).elim,(lt_irrefl _ bi).elim,le_rfl,yz.le,yj.le]
  · intro i hi ai d
    rcases pts _ hi with rfl|rfl|rfl|rfl|rfl
    exacts [(lt_irrefl _ ai).elim,nab,(d ⟨by',yj⟩).elim,(d ⟨by'.trans yz,zj⟩).elim,aj4]
  · intro i hi bi ij
    rcases split _ hi bi ij with rfl|rfl
    · exact nby
    exact fun r => nby (respects h (by decide) by'.le yz.le r (.inr yz2))
  · intro i hi ib ia
    rcases pts _ hi with rfl|rfl|rfl|rfl|rfl
    exacts [(ia rfl).elim,(lt_irrefl _ ib).elim,(by'.not_gt ib).elim,
      ((by'.trans yz).not_gt ib).elim,((by'.trans yj).not_gt ib).elim]
  intro i hi bi ij d hd jd r
  have dj : d=j := by
    have e := pts _ hd
    grind
  subst d
  rcases split _ hi bi ij with rfl|rfl
  · exact ⟨r,nyj⟩
  exact ⟨presented_row_trans h (by decide)
    (presented_row_down h (by decide) (by decide) (by decide) yz2) r,
    fun u => nyj (presented_row_trans h (by decide) yz2 u)⟩

/-- Localization of the necessary chain at the source of the new edge. -/
theorem chain_at_source (h : presents (· ≤ 4) false R) (m : Minimal R 4 U f)
    (ha : a ∈ U) (hb : b ∈ U) (he : e ∈ U)
    (ab : a < b) (be : b < e) (up : R 4 (f a) (f b)) (be2 : R 2 b e) :
    ∃ x ∈ U, ∃ z ∈ U, a < x ∧ x < z ∧ R 4 a x ∧ R 2 x z := by
  by_contra no
  refine exclude h le_rfl (by decide : 1 ≤ 2) le_rfl m ha hb ab up (m.1.1 _ hb _ he be)
    (m.1.2 _ hb _ he _ (by decide) (by decide) be2)
    (fun _ _ _ _ _ ln _ => ln) (fun _ _ _ _ _ ln _ => ln)
    (fun _ _ _ _ _ _ _ _ ln _ => ln) ?_ ?_
  · intro x hx ax i hi ai ix l _ ln r
    by_contra! big
    have ix3 := presented_row_down h (by decide : 3 ≤ 4) ln big r
    have ai4 := respects h le_rfl ai.le ix.le ax.2 (.inr ix3)
    exact no ⟨_,hi,_,hx,ai,ix,ai4,presented_row_down h (by decide) ln (by omega) r⟩
  intro x hx ax i hi xi l _ ln r
  by_contra! big
  exact no ⟨_,hx,_,hi,ax.1,xi,ax.2,presented_row_down h (by decide) ln big r⟩

lemma five_or_less (small : U.card ≤ 5) (ha : a ∈ U) (hb : b ∈ U)
    (hy : y ∈ U) (hj : j ∈ U) (ab : a < b) (by' : b < y) (yj : y < j)
    (large : ¬U.card ≤ 4) :
    ∃ z ∈ U, z ≠ a ∧ z ≠ b ∧ z ≠ y ∧ z ≠ j ∧ ∀ t ∈ U, t=a ∨ t=b ∨ t=y ∨ t=j ∨ t=z := by
  let V : Finset O := {a,b,y,j}
  have card : V.card = 4 := by
    unfold V
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [yj.ne]
    · simp [by'.ne,(by'.trans yj).ne]
    · simp [ab.ne,(ab.trans by').ne,(ab.trans (by'.trans yj)).ne]
  have ex : ∃ z ∈ U, z ∉ V := by
    by_contra! ne
    exact large ((Finset.card_le_card (show U ⊆ V from fun _ u => ne _ u)).trans_eq card)
  obtain ⟨z,hz,nz⟩ := ex
  have sub : insert z V ⊆ U := by
    intro t ht
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl <;> assumption
  have c : (insert z V).card = 5 := by rw [Finset.card_insert_of_notMem nz,card]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  simp [V] at nz
  refine ⟨z,hz,nz.1,nz.2.1,nz.2.2.1,nz.2.2.2,?_⟩
  intro t ht
  rw [←eq] at ht
  simp only [V,Finset.mem_insert,Finset.mem_singleton] at ht
  tauto

set_option maxHeartbeats 3000000 in
theorem no_defect5 (h : presents (· ≤ 4) false R) (m : Minimal R 4 U f)
    (small : U.card ≤ 5)
    (low : ∀ i ∈ U, ∀ j ∈ U, ∀ l, 1 ≤ l → l < 4 → R l (f i) (f j) → R l i j)
    (ha : a ∈ U) (he : e ∈ U) (na : ¬ R 4 a e) (fa : R 4 (f a) (f e)) : False := by
  by_cases c : U.card ≤ 4
  · exact no_defect_four h le_rfl le_rfl m c low ha he na fa
  obtain ⟨b,hb,y,hy,i,hi,j,hj,s,l,ab,bi,iy,yj,_,nab,up,s2,sk,by2,nby,ay,first,_,bj2,
      l2,ls,lc,ij,_,neg⟩ := crossing_min_arch h le_rfl le_rfl m low ha he na fa
  obtain rfl : s=2 := by omega
  change R 2 b y at by2
  change ¬ R 3 b y at nby
  change R 4 a y at ay
  have by' := bi.trans_lt iy
  have bj := by'.trans yj
  have nyj : ¬ R 2 y j := fun u => neg (presented_row_down h (by omega) (by decide) (by omega) u)
  obtain ⟨z,hz,za,zb,zy,zj,pts⟩ := five_or_less small ha hb hy hj ab by' yj c
  have pi := pts i hi
  have arch (outside : ¬(b < z ∧ z < y)) : R 3 b j := by
    have eq : i=b := by grind
    subst i
    have l3 : l=3 := by
      by_contra n
      exact (lt_irrefl _) (lc (by omega))
    subst l
    exact ij
  obtain ⟨x,hx,t,ht,ax,xt,ax4,xt2⟩ := chain_at_source h m ha hb hj ab bj up bj2
  have px := pts x hx
  have pt := pts t ht
  have xb : x ≠ b := fun eq => nab (eq ▸ ax4)
  have xj : x ≠ j := by
    intro eq
    subst x
    have jt : t=z := by grind
    have bj3 := arch (by grind)
    exact nab (respects h le_rfl ab.le bj.le ax4 (.inr bj3))
  have cases : x=y ∨ x=z := by grind
  rcases cases with e'|e'
  · subst y
    have eq : t=z := by
      have tj : t ≠ j := fun w => nyj (w ▸ xt2)
      grind
    subst t
    have bj3 := arch (by grind)
    rcases lt_or_gt_of_ne zj with l|l
    · exact inside h m small ha hb hx hz hj ab by' xt l nab up ay by2 nby bj3 nyj xt2
    exact past h le_rfl m small ha hb hx hj hz ab by' yj l nab up ay by2 nby bj3 nyj xt2
  subst z
  have ts : t=b ∨ t=y ∨ t=j := by grind
  have xy1 := presented_row_down h (by decide : 1 ≤ 4) (by decide) (by decide) xt2
  rcases lt_or_gt_of_ne zb with l|l
  · have xb2 : R 2 x b := by
      rcases ts with eq|eq|eq
      · exact eq ▸ xt2
      · subst t
        exact respects h (by decide) l.le by'.le xt2
          (.inr (presented_row_down h (by decide) (by decide) (by decide) by2))
      subst t
      exact respects h (by decide) l.le bj.le xt2
        (.inr (presented_row_down h (by decide) (by decide) (by decide) bj2))
    exact prefix5 h m small ha hx hb hy hj ax l by' yj nab up ay by2 nby (arch (by grind)) nyj ax4 xb2
  have bx2 : R 2 b x := by
    have bt : R 2 b t := by
      rcases ts with eq|eq|eq
      · exact ((l.trans xt).ne' eq).elim
      · exact eq.symm ▸ by2
      exact eq.symm ▸ bj2
    exact respects h (by decide) l.le xt.le bt (.inr xy1)
  have nbx3 : ¬ R 3 b x := fun r => nab (respects h le_rfl ab.le l.le ax4 (.inr r))
  rcases lt_or_gt_of_ne zy with xy|yx
  · exact first x hx l xy 2 le_rfl le_rfl ⟨bx2,nbx3,ax4⟩
  have tj : t=j := by grind
  subst t
  exact nbx3 (respects h (by decide) l.le xt.le (arch (by grind)) (.inr xt2))

/-- Every minimal covering is exact through all four rows on five points. -/
theorem four_on_five (h : presents (· ≤ 4) false R) (m : Minimal R 4 U f)
    (small : U.card ≤ 5) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l ≤ 4 → (R l (f x) (f y) ↔ R l x y) := by
  haveI : Fact (3 ≤ 4) := ⟨by decide⟩
  have r := minimal_exact_three h m
  intro x hx y hy l l1 ln
  by_cases d : l ≤ 3
  · exact r.2 x hx y hy _ l1 d
  obtain rfl : l=4 := by omega
  refine ⟨fun u => ?_,m.1.2 _ hx _ hy _ l1 ln⟩
  by_contra bad
  exact no_defect5 h m small (fun i hi j hj l a b => (r.2 _ hi _ hj l a (by omega)).mp)
    hx hy bad u

#print axioms duo_move
#print axioms inside
#print axioms chain_at_source
#print axioms no_defect5
#print axioms four_on_five

/-- No bound on the size of the finite diagram. The two lowered
points can be chosen above all their original predecessors. -/
theorem exclude_crossed (h : presents (· ≤ n) false R) (hn : 4 ≤ n)
    (m : Minimal R n U f)
    (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U) (hz : z ∈ U)
    (ab : a < b) (by' : b < y) (yj : y < j) (jz : j < z)
    (up : R 4 (f a) (f b)) (ay : R 4 a y)
    (by2 : R 2 b y) (bj : R 3 b j) (yz : R 2 y z)
    (incoming : ∀ i ∈ U, i < b → ¬ R 4 i b)
    (outgoing : ∀ i ∈ U, b < i → i ≠ j → ¬ R 3 b i)
    (terminal : ∀ i ∈ U, j < i → ¬ R 1 j i)
    (gap : ∀ i ∈ U, b < i → i < j → ¬ R 2 i j) : False := by
  have bj2 := presented_row_down h (by omega : 2 ≤ n) (by omega) (by decide) bj
  obtain ⟨M,m2,mn,bM,mx⟩ := maximum hn bj2
  have m3 := mx _ (by omega) bj
  have fab := m.1.1 _ ha _ hb ab
  have fby := m.1.1 _ hb _ hy by'
  have fyj := m.1.1 _ hy _ hj yj
  have fbj := fby.trans fyj
  have b0 := bot_le.trans_lt fab
  obtain ⟨v,vb,vl⟩ := pred_bound m hb b0
  obtain ⟨u,uj,ul⟩ := pred_bound m hj (b0.trans fbj)
  obtain ⟨x,t,vx,xb,x2,ut,tj,xt⟩ := anchor_above h hn mn fab fby fyj
    (m.1.1 _ hj _ hz jz) up (m.1.2 _ ha _ hy _ (by omega) hn ay)
    (m.1.2 _ hb _ hy _ (by omega) (by omega) by2)
    (m.1.2 _ hy _ hz _ (by omega) (by omega) yz)
    (m.1.2 _ hb _ hj _ (by omega) (by omega) bj2) (m.1.2 _ hb _ hj _ (by omega) mn bM) vb uj
  let G := fun i => if i=b then x else if i=j then t else f i
  have bj' := by'.trans yj
  have gb : G b = x := if_pos rfl
  have gj : G j = t := by simp only [G,if_neg bj'.ne',if_true]
  have gf (i) (p : i ≠ b) (q : i ≠ j) : G i = f i := by simp only [G,if_neg p,if_neg q]
  have le (i) (_ : i ∈ U) : G i ≤ f i := by
    by_cases ib : i=b
    · subst i;rw [gb];exact xb.le
    by_cases ij : i=j
    · subst i;rw [gj];exact tj.le
    rw [gf _ ib ij]
  have mono : ∀ i ∈ U, ∀ d ∈ U, i < d → G i < G d := by
    intro i hi d hd id
    refine (le i hi).trans_lt ?_
    by_cases db : d=b
    · subst d;rw [gb];exact (vl _ hi id).trans_lt vx
    by_cases dj : d=j
    · subst d;rw [gj];exact (ul _ hi id).trans_lt ut
    rw [gf _ db dj]
    exact m.1.1 _ hi _ hd id
  have left (i) (hi : i ∈ U) (ib : i < b) : LocalRows R n i b (G i) x := by
    rw [gf _ ib.ne (ib.trans bj').ne]
    intro l l1 ln r
    have l4 : l < 4 := lt_of_not_ge fun v => incoming _ hi ib (presented_row_down h hn ln v r)
    exact keep h l1 ln (by omega : 2 ≤ n) (by omega) ((vl _ hi ib).trans_lt vx) xb.le
      (m.1.2 _ hi _ hb _ l1 ln r) (.inr x2)
  have cov : IsCoveringN R n U G := by
    refine ⟨mono,?_⟩
    intro i hi d hd l l1 ln r
    rcases (presented_row_le h ln r).eq_or_lt with e|id
    · subst d;exact RnHardWall.rows_refl_of_allowed h l1 ln _
    by_cases db : d=b
    · subst d;rw [gb];exact left _ hi id _ l1 ln r
    by_cases dj : d=j
    · subst d;rw [gj]
      rcases lt_trichotomy i b with ib|ib|bi
      · have l4 : l < 4 := by
          refine lt_of_not_ge fun v => incoming _ hi ib ?_
          exact respects h hn ib.le bj'.le (presented_row_down h hn ln v r) (.inr bj)
        have r' := keep h l1 ln (by omega : 3 ≤ n) (by omega) ib bj'.le r (.inr bj)
        exact presented_row_trans h ln (left _ hi ib _ l1 ln r')
          (presented_row_down h ln mn (by omega) xt)
      · subst i;rw [gb];exact presented_row_down h ln mn (mx _ ln r) xt
      have l2 : l < 2 := lt_of_not_ge fun v =>
        gap _ hi bi id (presented_row_down h (by omega) ln v r)
      obtain rfl : l=1 := by omega
      rw [gf _ bi.ne' id.ne]
      exact rowOne_between h ln ((ul _ hi id).trans_lt ut).le tj.le (m.1.2 _ hi _ hj _ l1 ln r)
    rw [gf _ db dj]
    by_cases ib : i=b
    · subst i;rw [gb]
      have small : l < 3 := lt_of_not_ge fun v =>
        outgoing _ hd id dj (presented_row_down h (by omega) ln v r)
      exact presented_row_trans h ln (presented_row_down h ln (by omega) (by omega) x2)
        (m.1.2 _ hb _ hd _ l1 ln r)
    by_cases ij : i=j
    · subst i;exact (terminal _ hd id (presented_row_down h (by omega) ln l1 r)).elim
    rw [gf _ ib ij]
    exact m.1.2 _ hi _ hd _ l1 ln r
  have bad := m.2 G cov le b hb
  rw [gb] at bad
  exact xb.not_ge bad

#print axioms anchor_above
#print axioms exclude_crossed

end LogicUnity.CrossRepo.CodexCrossRelay
