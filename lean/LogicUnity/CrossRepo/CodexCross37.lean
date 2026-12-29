import LogicUnity.CrossRepo.GeminiWallsAllRowArch

/-!
# Row 37. A cofinal family of replacements for the ends of an arch.

Under the bounds in exclude, the source of a new row-k edge can move with every old
row-k target, even when a retained point reaches across one of them.
The added edge itself supplies the cofinal witnesses. This is a
sufficient obstruction to minimality in arbitrary finite diagrams.

The main results are all_on_four (exactness in every row, on four
points or fewer, all n ≥ 4) and four_no_chain (arbitrary cardinality).
-/
namespace LogicUnity.CrossRepo.CodexCross37
open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RnGeneralCoreHierarchy RoadWallsDef
open Walls3IsominimalCore Walls3IsoCoreDownwardCofinal Walls3CoverRepair RoadWalls3CoverExact
open RoadRowCrossing GeminiWallsAllRowArch
private abbrev O := Ordinal.{0}

variable {R : Rows} {n k t : ℕ} {A B C E : O}

/-- A row-k target of p, cofinally, with a row-(t-1) link to the cut. -/
def Many (R : Rows) (k t : ℕ) : Stmt Unit := fun β v =>
  ∀ q : Unit → O, (∀ i, q i < β) → ∃ w : Unit → O, (∀ i, w i < β) ∧
    (q () < w () ∧ R k (v ()) (w ())) ∧ Top R (t-1) β (w ())

lemma targets_sg (kn : k ≤ n) (t1 : 1 ≤ t) (tn : t ≤ n) :
    Sg R n t (Unit ⊕ Unit) fun β v =>
      ∃ w : Unit → O, (∀ i, w i < β) ∧
        (v (.inr ()) < w () ∧ R k (v (.inl ())) (w ())) ∧ Top R (t-1) β (w ()) := by
  have s := Sg.ex_of_pg (κ:=Unit) (ι:=Unit ⊕ Unit)
    (F:=fun β v =>
      (v (.inl (.inr ())) < v (.inr ()) ∧ R k (v (.inl (.inl ()))) (v (.inr ()))) ∧
        Top R (t-1) β (v (.inr ())))
    (Pg.and (pg_mono (Nat.zero_le (t-1)) ((Sg.lt _ _).and (Sg.row kn _ _)).zero_not)
      (pg_top (by omega) _))
  rwa [show t-1+1=t by omega] at s

lemma many_pg (kn : k ≤ n) (t1 : 1 ≤ t) (tn : t ≤ n) :
    Pg R n (t+1) Unit (Many R k t) :=
  Pg.all_of_sg (targets_sg kn t1 tn)

/-- At B, use B itself in the larger structure E and reflect by B ≤ₜ E. -/
lemma many_at (h : presents (· ≤ n) false R) (kn : k ≤ n) (t1 : 1 ≤ t) (tn : t ≤ n)
    (ab : A < B) (be : B < E) (abk : R k A B) (bet : R t B E) :
    Many R k t B (fun _ => A) := by
  intro q hq
  have vlt : ∀ i, (Sum.elim (fun _ : Unit => A) q) i < B := by
    rintro (i|i); exacts [ab,hq _]
  apply (Sg.transfer h t1 tn (targets_sg kn t1 tn) (bot_le.trans_lt ab) bet vlt).mpr
  refine ⟨fun _ => B, fun _ => be, ⟨hq (),abk⟩,?_⟩
  refine (top_iff h (by omega : t-1 ≤ n) (fun j hj =>
    (top_ends h t1 tn be bet j).2 (by omega)) _ be).mpr ?_
  exact .inr (presented_row_down h (by omega) tn (by omega) bet)

/-- The quantifier count is critical. Many is Π_(t+1), hence the conjunction
with a row-(k-1) link is still Π_(k-1). -/
lemma lower (h : presents (· ≤ n) false R) (kn : k ≤ n) (t1 : 1 ≤ t) (tk : t+2 ≤ k)
    (ab : A < B) (be : B < E) (abk : R k A B) (bet : R t B E) (q : O) (hq : q < A) :
    ∃ p, q < p ∧ p < A ∧ R (k-1) p A ∧ Many R k t A (fun _ => p) := by
  have form : Sg R n k Unit fun β v => ∃ p : Unit → O, (∀ i, p i < β) ∧
      (v () < p () ∧ Top R (k-1) β (p ())) ∧ Many R k t β p := by
    have a : Pg R n (k-1) (Unit ⊕ Unit) fun β v => Many R k t β (fun i => v (.inr i)) :=
      pg_mono (by omega) (Sg.reindex Sum.inr (many_pg kn t1 (by omega)))
    have e := Sg.ex_of_pg (κ:=Unit) (ι:=Unit)
      (F:=fun β v => (v (.inl ()) < v (.inr ()) ∧ Top R (k-1) β (v (.inr ()))) ∧
        Many R k t β (fun i => v (.inr i)))
      (Pg.and (Pg.and (pg_mono (Nat.zero_le _) (Sg.lt _ _).zero_not)
        (pg_top (by omega) _)) a)
    rwa [show k-1+1=k by omega] at e
  have fB : Top R (k-1) B A := by
    apply (top_iff h (by omega : k-1 ≤ n) (fun j hj =>
      (top_ends h (by omega) kn ab abk j).2 (by omega)) _ ab).mpr
    exact .inr (presented_row_down h (by omega) kn (by omega) abk)
  obtain ⟨p,pb,⟨qp,tp⟩,mv⟩ := (Sg.transfer h (by omega) kn form
    (bot_le.trans_lt hq) abk (v:=fun _ => q) (fun _ => hq)).mpr
    ⟨fun _ => A, fun _ => ab, ⟨hq,fB⟩, many_at h kn t1 (by omega) ab be abk bet⟩
  refine ⟨p (),qp,pb (),?_,mv⟩
  exact ((top_iff h (by omega : k-1 ≤ n) (fun j hj =>
    (top_ends h (by omega) kn ab abk j).1 (by omega)) _ (pb ())).mp tp).resolve_left (by omega)

lemma move_target (h : presents (· ≤ n) false R) (kn : k ≤ n) (t1 : 1 ≤ t) (tk : t+2 ≤ k)
    (ac : A < C) (ack : R k A C) {p : O} (pa : p < A)
    (mp : Many R k t A (fun _ => p)) (q : O) (hq : q < C) :
    ∃ w, q < w ∧ w < C ∧ R k p w ∧ Q R (t-1) w C := by
  have ac' := presented_row_down h (by omega : t+1 ≤ n) kn (by omega) ack
  have m := (Pg.transfer h (by omega) (by omega) (many_pg kn t1 (by omega))
    (bot_le.trans_lt pa) ac' (v:=fun _ => p) (fun _ => pa)).mp mp
  obtain ⟨w,wc,⟨qw,r⟩,top⟩ := m (fun _ => q) (fun _ => hq)
  exact ⟨w (),qw,wc (),r, (top_iff h (by omega : t-1 ≤ n) (fun j hj =>
    (top_ends h (by omega) kn ac ack j).2 (by omega)) _ (wc ())).mp top⟩


variable {U : Finset O} {f : O → O} {a b : O}

lemma pred_bound (m : Minimal R n U f) {y : O} (hy : y∈U) (pos : 0 < f y) :
    ∃ q, q < f y ∧ ∀ i ∈ U, i < y → f i ≤ q := by
  by_cases h : (U.filter (fun i => i < y)).Nonempty
  · obtain ⟨i,hi,maxi⟩ := Finset.exists_max_image _ f h
    obtain ⟨ui,iy⟩ := Finset.mem_filter.mp hi
    exact ⟨f i,m.1.1 _ ui _ hy iy,fun j uj jy => maxi j (Finset.mem_filter.mpr ⟨uj,jy⟩)⟩
  refine ⟨0,pos,fun i ui iy => ?_⟩
  exact (h ⟨i, Finset.mem_filter.mpr ⟨ui,iy⟩⟩).elim

lemma keep (h : presents (· ≤ n) false R) {l r : ℕ}
    (l1 : 1 ≤ l) (ln : l ≤ n) (rn : r ≤ n) (lr : l ≤ r+1)
    {x y z : O} (xy : x < y) (yz : y ≤ z) (old : R l x z) (e : Q R r y z) :
    R l x y := by
  obtain ⟨u,rfl⟩ : ∃ u, l=u+1 := ⟨l-1,by omega⟩
  refine respects h ln xy.le yz old ?_
  rcases e with e|e
  · exact .inl (by omega)
  exact .inr (presented_row_down h (by omega) rn (by omega) e)

/-- A proper row-k target of the source. -/
def High (R : Rows) (k : ℕ) (a y : O) := a < y ∧ R k a y

/-- No size restriction on U. Its rows not incident to the source
or one of its old row-k targets can have arbitrary height. -/
theorem exclude (h : presents (· ≤ n) false R) (kn : k ≤ n) (t1 : 1 ≤ t) (tk : t+2 ≤ k)
    (m : Minimal R n U f) (ha : a ∈ U) (hb : b ∈ U) (ab : a < b)
    (up : R k (f a) (f b)) (be : f b < E) (bet : R t (f b) E)
    (before : ∀ i ∈ U, i < a → ∀ l, 1 ≤ l → l ≤ n → R l i a → l ≤ k)
    (after : ∀ j ∈ U, a < j → ∀ l, 1 ≤ l → l ≤ n → R l a j → l ≤ k)
    (far : ∀ y ∈ U, High R k a y → ∀ i ∈ U, i < a →
      ∀ l, 1 ≤ l → l ≤ n → R l i y → l ≤ k)
    (mid : ∀ y ∈ U, High R k a y → ∀ i ∈ U, a < i → i < y →
      ∀ l, 1 ≤ l → l ≤ n → R l i y → l ≤ t)
    (out : ∀ y ∈ U, High R k a y → ∀ j ∈ U, y < j →
      ∀ l, 1 ≤ l → l ≤ n → R l y j → l < t) : False := by
  have fab := m.1.1 _ ha _ hb ab
  have a0 := (strict_row_source_isLimit h (by omega) kn fab up).bot_lt
  obtain ⟨q,qa,qa'⟩ := pred_bound m ha a0
  obtain ⟨p,qp,pa,pt,mp⟩ := lower h kn t1 tk fab be up bet q qa
  have copies : ∀ y ∈ U, High R k a y →
      ∃ w, (∀ i ∈ U, i < y → f i < w) ∧ w < f y ∧ R k p w ∧ Q R (t-1) w (f y) := by
    intro y hy ay
    have fay := m.1.1 _ ha _ hy ay.1
    obtain ⟨d,dy,dy'⟩ := pred_bound m hy (a0.trans fay)
    obtain ⟨w,dw,wy,r,e⟩ := move_target h kn t1 tk fay
      (m.1.2 _ ha _ hy _ (by omega) kn ay.2) pa mp d dy
    exact ⟨w,fun i ui iy => (dy' i ui iy).trans_lt dw,wy,r,e⟩
  choose! W Wgt Wlt Wr Wq using copies
  let G := fun i => if i=a then p else if High R k a i then W i else f i
  have ga : G a=p := if_pos rfl
  have gw : ∀ i, High R k a i → G i=W i := fun i hi => by
    simp only [G,if_neg hi.1.ne',if_pos hi]
  have gf : ∀ i, i ≠ a → ¬ High R k a i → G i=f i :=
    fun i h1 h2 => by simp only [G,if_neg h1,if_neg h2]
  have le : ∀ i ∈ U, G i ≤ f i := by
    intro i ui
    by_cases e : i=a
    · rw [e,ga];exact pa.le
    by_cases e' : High R k a i
    · rw [gw _ e']; exact (Wlt i ui e').le
    rw [gf _ e e']
  have mono : ∀ i ∈ U, ∀ j ∈ U, i < j → G i < G j := by
    intro i ui j uj ij
    refine (le i ui).trans_lt ?_
    by_cases e : j=a
    · subst j;rw [ga];exact (qa' _ ui ij).trans_lt qp
    by_cases e' : High R k a j
    · rw [gw _ e'];exact Wgt _ uj e' _ ui ij
    rw [gf _ e e']
    exact m.1.1 i ui j uj ij
  have old : ∀ i ∈ U, ∀ j ∈ U, i < j → (i = a → ¬ High R k a j) →
      ∀ l, 1 ≤ l → l ≤ n → R l i j → R l (G i) (f j) := by
    intro i ui j uj ij skip l l1 ln r
    have rf := m.1.2 _ ui _ uj l l1 ln r
    by_cases e : i=a
    · subst i; rw [ga]
      have lk := after _ uj ij l l1 ln r
      have hi := skip rfl
      have lt : l<k := lt_of_le_of_ne lk fun eq => hi ⟨ij,eq ▸ r⟩
      exact presented_row_trans h ln (presented_row_down h ln (by omega) (by omega) pt) rf
    by_cases hi : High R k a i
    · have lt := out _ ui hi _ uj ij _ l1 ln r
      rw [gw _ hi]
      exact presented_row_trans h ln
        (presented_row_down h ln (by omega : t-1≤n) (by omega)
          ((Wq i ui hi).resolve_left (by omega))) rf
    rw [gf _ e hi]; exact rf

  have from_left : ∀ i ∈ U, i < a → ∀ l, 1 ≤ l → l ≤ n → R l i a → R l (G i) p := by
    intro i ui ia l l1 ln r
    have il := before i ui ia _ l1 ln r
    have ip := (qa' i ui ia).trans_lt qp
    rw [gf _ ia.ne (fun hi => ia.not_gt hi.1)]
    exact keep h l1 ln (by omega : k-1≤n) (by omega) ip pa.le
      (m.1.2 i ui a ha _ l1 ln r) (.inr pt)
  have cover : IsCoveringN R n U G := by
    refine ⟨mono,?_⟩
    intro i ui j uj l l1 ln r
    rcases (presented_row_le h ln r).eq_or_lt with e|ij
    · rw [e];exact RnHardWall.rows_refl_of_allowed h l1 ln _
    by_cases ja : j = a
    · subst j;rw [ga];exact from_left i ui ij l l1 ln r
    by_cases hj : High R k a j
    · have wj := Wr j uj hj
      rw [gw j hj]
      rcases lt_trichotomy i a with ia|e|ai
      · have lk := far j uj hj i ui ia _ l1 ln r
        have ia' := keep h l1 ln kn (by omega) ia hj.1.le r (.inr hj.2)
        exact presented_row_trans h ln (from_left i ui ia l l1 ln ia')
          (presented_row_down h ln kn lk wj)
      · subst i;rw [ga];exact presented_row_down h ln kn (after j uj ij _ l1 ln r) wj
      have lt := mid _ uj hj _ ui ai ij _ l1 ln r
      exact keep h l1 ln (by omega : t-1≤n) (by omega)
        ((le i ui).trans_lt (Wgt j uj hj i ui ij)) (Wlt j uj hj).le
        (old i ui j uj ij (fun e => (ai.ne' e).elim) _ l1 ln r) (Wq j uj hj)
    rw [gf _ ja hj]
    exact old i ui j uj ij (fun _ => hj) _ l1 ln r
  have la := m.2 G cover le a ha
  rw [ga] at la
  exact pa.not_ge la


lemma on_four {i y j : O} (small : U.card ≤ 4)
    (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U) (ab : a < b)
    (by' : b < y) (yj : y < j) (hi : i ∈ U) : i=a ∨ i=b ∨ i=y ∨ i=j := by
  have sub : ({a,b,y,j} : Finset O) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> assumption
  have card : ({a,b,y,j} : Finset O).card = 4 := by
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem,Finset.card_singleton]
    · simp [yj.ne]
    · simp [by'.ne,(by'.trans yj).ne]
    · simp [ab.ne,(ab.trans by').ne,(ab.trans (by'.trans yj)).ne]
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [←eq] at hi
  simpa using hi

/-- In the four-point arch the new edge cannot have height at least every
old edge out of the same source. No restriction on the other heights. -/
theorem no_four_arch (h : presents (· ≤ n) false R) (kn : k ≤ n)
    (m : Minimal R n U f) (small : U.card ≤ 4)
    {y j : O} {s : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U)
    (ab : a < b) (by' : b < y) (yj : y < j)
    (s2 : 2 ≤ s) (sk : s+2 ≤ k) (nab : ¬ R k a b) (nby : ¬ R (s+1) b y)
    (bj : R (s+1) b j) (nyj : ¬ R s y j)
    {M : ℕ} (km : k ≤ M) (mn : M ≤ n) (up : R M (f a) (f b))
    (cap : ∀ x ∈ U, a < x → ∀ l, 1 ≤ l → l ≤ n → R l a x → l ≤ M) : False := by
  have pts : ∀ i ∈ U, i=a ∨ i=b ∨ i=y ∨ i=j :=
    fun _ u => on_four small ha hb hy hj ab by' yj u
  have first : ∀ i ∈ U, ¬ i<a := by
    intro i ui
    rcases pts i ui with rfl|rfl|rfl|rfl
    exacts [lt_irrefl _,ab.not_gt,(ab.trans by').not_gt,(ab.trans (by'.trans yj)).not_gt]
  have last : ∀ i ∈ U, ¬ j < i := by
    intro i ui
    rcases pts i ui with rfl|rfl|rfl|rfl
    exacts [(ab.trans (by'.trans yj)).not_gt,(by'.trans yj).not_gt,yj.not_gt,lt_irrefl _]
  have high : ∀ x ∈ U, High R M a x → x=y ∨ x=j := by
    intro x ux hx
    rcases pts x ux with rfl|rfl|rfl|rfl
    · exact (lt_irrefl _ hx.1).elim
    · exact (nab (presented_row_down h kn mn km hx.2)).elim
    · exact .inl rfl
    · exact .inr rfl
  let t := Nat.findGreatest (fun l => R l b j) (k-2)
  have bs : R s b j := presented_row_down h (by omega) (by omega) (by omega) bj
  have ts : s ≤ t := Nat.le_findGreatest (by omega : s ≤ k-2) bs
  have tk : t ≤ k-2 := Nat.findGreatest_le _
  have bt : R t b j := Nat.findGreatest_spec (P:=fun l => R l b j) (by omega : s ≤ k-2) bs
  have yjlow : ∀ l, l ≤ n → R l y j → l < s := by
    intro l ln hl
    exact lt_of_not_ge fun sl => nyj (presented_row_down h (by omega) ln sl hl)
  refine exclude h mn (by omega : 1≤t) (by omega) m ha hb ab up
    (m.1.1 b hb j hj (by'.trans yj)) (m.1.2 b hb j hj t (by omega) (by omega) bt)
    (fun i ui ia => (first i ui ia).elim) cap
    (fun _ _ _ i ui ia => (first i ui ia).elim) ?_ ?_
  · intro x ux hx i ui ai ix l l1 ln r
    rcases high x ux hx with ex|ex
    · subst x
      have ib : i=b := by
        rcases pts i ui with e|e|e|e
        · exact (ai.ne' e).elim
        · exact e
        · exact (ix.ne e).elim
        · exact (yj.not_gt (e ▸ ix)).elim
      subst i
      by_contra! gt
      exact nby (presented_row_down h (by omega) ln (by omega) r)
    subst x
    rcases pts i ui with e|e|e|e
    · exact (ai.ne' e).elim
    · subst i
      have lk : l ≤ k-2 := by
        by_contra! gt
        apply nab
        have ax : R k a j := presented_row_down h kn mn km hx.2
        have w : R (k-1) b j := presented_row_down h (by omega) ln (by omega) r
        have eq : k-1+1=k := by omega
        rw [←eq] at ax ⊢
        exact respects h (by omega) ab.le (by'.trans yj).le ax (.inr w)
      exact Nat.le_findGreatest lk r
    · subst i; exact (yjlow _ ln r).le.trans ts
    · exact (ix.ne e).elim
  · intro x ux hx i ui xi l _ ln r
    rcases high x ux hx with ex|ex
    · subst x
      rcases pts i ui with e|e|e|e
      · exact ((ab.trans by').not_gt (e ▸ xi)).elim
      · exact (by'.not_gt (e ▸ xi)).elim
      · exact (xi.ne' e).elim
      · subst i; exact (yjlow _ ln r).trans_le ts
    subst x
    exact (last i ui xi).elim


/-- Any first new row k on four points forces a proper edge of row k+1
out of its source, already present in the original set. -/
theorem higher_needed (h : presents (· ≤ n) false R) (k4 : 4 ≤ k) (kn : k ≤ n)
    (m : Minimal R n U f) (small : U.card ≤ 4)
    (low : ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l < k → R l (f x) (f y) → R l x y)
    (ha : a ∈ U) (hb : b ∈ U) (no : ¬ R k a b) (up : R k (f a) (f b)) :
    k+1 ≤ n ∧ ∃ x ∈ U, a < x ∧ R (k+1) a x := by
  obtain ⟨c,hc,y,hy,i,hi,j,hj,s,l,ac,ci,iy,yj,_,nac,fac,s2,sk,_,ncy,_,_,_,_,_,
    ls,lc,ij,_,nyj⟩ := crossing_min_arch h k4 kn m low ha hb no up
  have cy := ci.trans_lt iy
  have ic : i=c := by
    rcases on_four small ha hc hy hj ac cy yj hi with e|e|e|e
    · exact (ac.not_ge (e ▸ ci)).elim
    · exact e
    · exact (iy.ne e).elim
    · exact (yj.not_gt (e ▸ iy)).elim
  subst i
  have eq : l=s+1 := by
    have nl : ¬ l ≤ s := fun h => (lt_irrefl c) (lc h)
    omega
  subst l
  rw [Nat.add_sub_cancel] at nyj
  by_contra bad
  refine no_four_arch h kn m small ha hc hy hj ac cy yj s2 sk nac ncy ij nyj
    le_rfl kn fac ?_
  intro x ux ax r _ rn ar
  by_contra! gt
  exact bad ⟨by omega,x,ux,ax,presented_row_down h (by omega) rn (by omega) ar⟩

/-- For any pure Rₙ, four points suffice for exactness provided the
original set has no proper relation in row five. -/
theorem exact_four_points (h : presents (· ≤ n) false R) (hn : 4 ≤ n)
    (m : Minimal R n U f) (small : U.card ≤ 4)
    (cap : 5 ≤ n → ∀ i ∈ U, ∀ j ∈ U, i < j → ¬ R 5 i j) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l ≤ n → (R l (f x) (f y) ↔ R l x y) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have three := minimal_exact_three h m
  intro x hx y hy l l1 ln
  induction l using Nat.strong_induction_on generalizing x y with
  | _ l ih =>
    by_cases l3 : l ≤ 3
    · exact three.2 x hx y hy l l1 l3
    refine ⟨fun r => ?_,fun r => m.1.2 x hx y hy l l1 ln r⟩
    by_contra nr
    have low : ∀ u ∈ U, ∀ v ∈ U, ∀ l', 1 ≤ l' → l' < l → R l' (f u) (f v) → R l' u v :=
      fun u hu v hv l' hl1 hlt hr => (ih l' hlt u hu v hv hl1 (by omega)).mp hr
    obtain ⟨h5,z,hz,xz,r'⟩ := higher_needed h (by omega) ln m small low hx hy nr r
    exact cap (by omega) _ hx _ hz xz (presented_row_down h (by omega) h5 (by omega) r')

/-- In pure R₄ every minimal covering of up to four points is exact. -/
theorem four_on_four (h : presents (· ≤ 4) false R)
    (m : Minimal R 4 U f) (small : U.card ≤ 4) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l ≤ 4 → (R l (f x) (f y) ↔ R l x y) :=
  exact_four_points h le_rfl m small (by omega)

/-- An obstruction that works on arbitrary finite sets. If there is no
strict R₄ followed by strict R₂, a first defect needs a proper R₅-edge
from the same source. -/
theorem chain_or_fifth (h : presents (· ≤ n) false R) (k4 : 4 ≤ k) (kn : k ≤ n)
    (m : Minimal R n U f)
    (low : ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l < k → R l (f x) (f y) → R l x y)
    (ha : a ∈ U) (hb : b ∈ U) (no : ¬ R k a b) (up : R k (f a) (f b))
    (no_chain : ∀ i ∈ U, ∀ j ∈ U, i < j → R 4 i j →
      ∀ z ∈ U, j < z → ¬ R 2 j z) :
    5 ≤ n ∧ ∃ x ∈ U, a < x ∧ R 5 a x := by
  obtain ⟨c,hc,y,hy,i,hi,j,hj,s,l,ac,ci,iy,yj,old,_,fac,s2,sk,_,_,ay,_,_,cj,_⟩ :=
    crossing_min_arch h k4 kn m low ha hb no up
  have cy := ci.trans_lt iy
  have c_lt_j := cy.trans yj
  have eq : k=4 := by
    by_contra ne
    exact no_chain _ ha _ hc ac (presented_row_down h (by omega) (by omega) (by omega) old)
      _ hj c_lt_j cj
  subst k
  have say : R 2 a y := presented_row_down h (by omega) (by omega) (by omega) ay
  have left : ∀ v ∈ U, v < a → ∀ r, 1 ≤ r → r ≤ n → R r v a → r ≤ 4 := by
    intro v uv va r _ rn rv
    by_contra! gt
    exact no_chain _ uv _ ha va (presented_row_down h (by omega) rn (by omega) rv)
      _ hy (ac.trans cy) say
  by_contra bad
  refine exclude h kn (by decide : 1 ≤ 2) le_rfl m ha hc ac fac
    (m.1.1 _ hc _ hj c_lt_j) (m.1.2 _ hc _ hj _ (by decide) (by omega) cj)
    left ?_ ?_ ?_ ?_
  · intro z uz az r _ rn rz
    by_contra! gt
    exact bad ⟨by omega,z,uz,az,presented_row_down h (by omega) rn (by omega) rz⟩
  · intro z uz hz v uv va r _ rn rv
    by_contra! gt
    have vz : R 5 v z := presented_row_down h (by omega) rn (by omega) rv
    have va5 : R 5 v a := respects h (m:=4) (by omega) va.le hz.1.le vz (.inr hz.2)
    exact (by decide : ¬ 5 ≤ 4) (left _ uv va 5 (by decide) (by omega) va5)
  · intro z uz hz v uv av vz r _ rn rv
    by_contra! gt
    have vz3 : R 3 v z := presented_row_down h (by omega) rn (by omega) rv
    have av4 : R 4 a v := respects h (m:=3) kn av.le vz.le hz.2 (.inr vz3)
    exact no_chain _ ha _ uv av av4 _ uz vz (presented_row_down h (by omega) rn (by omega) rv)
  · intro z uz hz v uv zv r _ rn rv
    by_contra! gt
    exact no_chain _ ha _ uz hz.1 hz.2 _ uv zv
      (presented_row_down h (by omega) rn (by omega) rv)

/-- Exactness for arbitrary cardinality when no R₄-target has a
proper R₂-successor and there are no proper R₅-edges. -/
theorem exact_no_chain (h : presents (· ≤ n) false R) (hn : 4 ≤ n)
    (m : Minimal R n U f)
    (no_chain : ∀ i ∈ U, ∀ j ∈ U, i < j → R 4 i j →
      ∀ z ∈ U, j < z → ¬ R 2 j z)
    (cap : 5 ≤ n → ∀ i ∈ U, ∀ j ∈ U, i < j → ¬ R 5 i j) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l ≤ n → (R l (f x) (f y) ↔ R l x y) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have three := minimal_exact_three h m
  intro x hx y hy l l1 ln
  induction l using Nat.strong_induction_on generalizing x y with
  | _ l ih =>
    by_cases l3 : l ≤ 3
    · exact three.2 x hx y hy l l1 l3
    refine ⟨fun r => ?_,fun r => m.1.2 x hx y hy l l1 ln r⟩
    by_contra nr
    have low : ∀ u ∈ U, ∀ v ∈ U, ∀ l', 1 ≤ l' → l' < l → R l' (f u) (f v) → R l' u v :=
      fun u hu v hv l' hl1 hlt hr => (ih l' hlt u hu v hv hl1 (by omega)).mp hr
    obtain ⟨h5,z,hz,xz,r'⟩ := chain_or_fifth h (by omega) ln m low hx hy nr r no_chain
    exact cap h5 _ hx _ hz xz r'

theorem four_no_chain (h : presents (· ≤ 4) false R) (m : Minimal R 4 U f)
    (no_chain : ∀ i ∈ U, ∀ j ∈ U, i < j → R 4 i j →
      ∀ z ∈ U, j < z → ¬ R 2 j z) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l ≤ 4 → (R l (f x) (f y) ↔ R l x y) :=
  exact_no_chain h le_rfl m no_chain (by omega)

#print axioms chain_or_fifth
#print axioms exact_no_chain
#print axioms four_no_chain

variable {M s : ℕ}

/-- A stronger reflection allowing the required row M to exceed k.
The retained point x will be instantiated at the second point of the
arch. Its incoming relation to w is requested explicitly. -/
def Relay (R : Rows) (M s t : ℕ) : Stmt Unit := fun β p =>
  ∀ x : Unit → O, (∀ i, x i < β) → ¬ Top R s β (x ()) ∨
    ∃ w : Unit → O, (∀ i, w i < β) ∧
      ((x () < w () ∧ R M (p ()) (w ())) ∧ R s (x ()) (w ())) ∧ Top R t β (w ())

lemma relay_sg (mn : M ≤ n) (sn : s ≤ n) (ts : t < s) :
    Sg R n (t+1) (Unit ⊕ Unit) fun β v =>
      ∃ w : Unit → O, (∀ i, w i < β) ∧
        ((v (.inr ()) < w () ∧ R M (v (.inl ())) (w ())) ∧ R s (v (.inr ())) (w ())) ∧
           Top R t β (w ()) := by
  refine Sg.ex_of_pg (κ:=Unit) (ι:=Unit ⊕ Unit)
    (F:=fun β v =>
      ((v (.inl (.inr ())) < v (.inr ()) ∧ R M (v (.inl (.inl ()))) (v (.inr ()))) ∧
        R s (v (.inl (.inr ()))) (v (.inr ()))) ∧ Top R t β (v (.inr ()))) ?_
  exact Pg.and (pg_mono (Nat.zero_le t)
    (((Sg.lt _ _).and (Sg.row mn _ _)).and (Sg.row sn _ _)).zero_not)
    (pg_top (by omega) _)

lemma relay_pg (mn : M ≤ n) (sn : s ≤ n) (ts : t < s) :
    Pg R n (s+1) Unit (Relay R M s t) := by
  have notTop : Sg R n s (Unit ⊕ Unit) (fun β v => ¬ Top R s β (v (.inr ()))) :=
    pg_top sn _
  exact Pg.all_of_sg (notTop.or (sg_mono (by omega) (relay_sg mn sn ts)))

lemma relay_at (h : presents (· ≤ n) false R) (mn : M ≤ n) (sn : s+1 ≤ n)
    (ts : t < s) (ab : A < B) (bc : B < C) (ce : C < E)
    (acm : R M A C) (bcs : R s B C) (bes : R (s+1) B E) (cet : Q R t C E) :
    Relay R M s t B (fun _ => A) := by
  intro x hx
  by_cases ht : Top R s B (x ())
  · right
    have vlt : ∀ i, (Sum.elim (fun _ : Unit => A) x) i < B := by
      rintro (i|i); exacts [ab,hx _]
    have xs := (top_iff h (by omega : s ≤ n) (fun j hj =>
      (top_ends h (by omega) sn (bc.trans ce) bes j).1 (by omega)) _ (hx ())).mp ht
    have be : R (t+1) B E := presented_row_down h (by omega) sn (by omega) bes
    apply (Sg.transfer h (by omega) (by omega) (relay_sg mn (by omega) ts)
      (bot_le.trans_lt ab) be vlt).mpr
    refine ⟨fun _ => C, fun _ => ce, ⟨⟨(hx ()).trans bc,acm⟩,
      presented_row_trans h (by omega) (xs.resolve_left (by omega)) bcs⟩, ?_⟩
    exact (top_iff h (by omega : t ≤ n) (fun j hj =>
      (top_ends h (by omega) sn (bc.trans ce) bes j).2 (by omega)) _ ce).mpr cet
  exact .inl ht

theorem relay_move (h : presents (· ≤ n) false R) (kn : k ≤ n) (km : k ≤ M) (mn : M ≤ n)
    (ts : t < s) (sk : s+2 ≤ k) (ab : A < B) (bc : B < C) (ce : C < E)
    (abk : R k A B) (acm : R M A C) (bcs : R s B C)
    (bes : R (s+1) B E) (cet : Q R t C E) :
    ∃ p w, p < A ∧ R (k-1) p A ∧ B < w ∧ w < C ∧ R M p w ∧ R s B w ∧ Q R t w C := by
  have form : Sg R n k Empty fun β _ => ∃ p : Unit → O, (∀ i, p i < β) ∧
      Top R (k-1) β (p ()) ∧ Relay R M s t β p := by
    have a : Pg R n (k-1) (Empty ⊕ Unit) fun β v => Relay R M s t β (fun i => v (.inr i)) :=
      pg_mono (by omega) (Sg.reindex Sum.inr (relay_pg mn (by omega) ts))
    have e := Sg.ex_of_pg (κ:=Unit) (ι:=Empty)
      (F:=fun β v => Top R (k-1) β (v (.inr ())) ∧ Relay R M s t β (fun i => v (.inr i)))
      (Pg.and (pg_top (by omega) _) a)
    rwa [show k-1+1=k by omega] at e
  have fB : Top R (k-1) B A := by
    apply (top_iff h (by omega : k-1 ≤ n) (fun j hj =>
      (top_ends h (by omega) kn ab abk j).2 (by omega)) _ ab).mpr
    exact .inr (presented_row_down h (by omega) kn (by omega) abk)
  have a0 := (strict_row_source_isLimit h (by omega) kn ab abk).bot_lt
  obtain ⟨p,pb,tp,mv⟩ := (Sg.transfer h (by omega) kn form
    a0 abk (v:=Empty.elim) (fun i => nomatch i)).mpr
    ⟨fun _ => A, fun _ => ab, fB, relay_at h mn (by omega) ts ab bc ce acm bcs bes cet⟩
  have pa := ((top_iff h (by omega : k-1 ≤ n) (fun j hj =>
    (top_ends h (by omega) kn ab abk j).1 (by omega)) _ (pb ())).mp tp).resolve_left (by omega)
  have ac' := presented_row_down h (by omega : s+1 ≤ n) mn (by omega) acm
  have r := (Pg.transfer h (by omega) (by omega) (relay_pg mn (by omega) ts)
    a0 ac' pb).mp mv
  have bt : Top R s C B := (top_iff h (by omega : s ≤ n) (fun j hj =>
    (top_ends h (by omega) mn (ab.trans bc) acm j).2 (by omega)) _ bc).mpr (.inr bcs)
  obtain ⟨w,wc,⟨⟨bw,pw⟩,sw⟩,top⟩ := (r (fun _ => B) (fun _ => bc)).resolve_left (not_not.mpr bt)
  exact ⟨p (),w (),pb (),pa,bw,wc (),pw,sw, (top_iff h (by omega : t ≤ n) (fun j hj =>
    (top_ends h (by omega) mn (ab.trans bc) acm j).2 (by omega)) _ (wc ())).mp top⟩


private def Pres (R : Rows) (n : ℕ) (x y X Y : O) :=
  ∀ l, 1 ≤ l → l ≤ n → R l x y → R l X Y

private lemma lower_four (h : presents (· ≤ n) false R)
    (m : Minimal R n U f) (small : U.card ≤ 4)
    {y j p q w : O} (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U)
    (ab : a < b) (by' : b < y) (yj : y < j) (pq : p < q) (qw : q < w)
    (pa : p ≤ f a) (qb : q ≤ f b) (wy : w ≤ f y) (lt : p < f a ∨ q < f b)
    (ab' : Pres R n a b p q) (ay' : Pres R n a y p w) (aj' : Pres R n a j p (f j))
    (by'' : Pres R n b y q w) (bj' : Pres R n b j q (f j))
    (yj' : Pres R n y j w (f j)) : False := by
  let g := fun i => if i=a then p else if i=b then q else if i=y then w else f i
  have ga : g a = p := if_pos rfl
  have gb : g b = q := by simp only [g,if_neg ab.ne',if_true]
  have gy : g y = w := by simp only [g,if_neg (ab.trans by').ne',if_neg by'.ne',if_true]
  have gj : g j = f j := by
    simp only [g,if_neg (ab.trans (by'.trans yj)).ne',if_neg (by'.trans yj).ne',if_neg yj.ne']
  have pts : ∀ i ∈ U, i=a ∨ i=b ∨ i=y ∨ i=j :=
    fun _ u => on_four small ha hb hy hj ab by' yj u
  have le : ∀ i ∈ U, g i ≤ f i := by
    intro i ui
    rcases pts _ ui with rfl|rfl|rfl|rfl
    · rw [ga]; exact pa
    · rw [gb]; exact qb
    · rw [gy]; exact wy
    · rw [gj]
  have wj := wy.trans_lt (m.1.1 _ hy _ hj yj)
  have right : ∀ i ∈ U, ∀ x ∈ U, i < x → g i < g x ∧ Pres R n i x (g i) (g x) := by
    intro i ui x ux ix
    rcases pts _ ui with e|e|e|e <;> subst i <;>
      rcases pts _ ux with e|e|e|e <;> subst x <;>
      first | exact (lt_irrefl _ ix).elim
            | exact (ab.not_gt ix).elim
            | exact (by'.not_gt ix).elim
            | exact (yj.not_gt ix).elim
            | exact ((ab.trans by').not_gt ix).elim
            | exact ((by'.trans yj).not_gt ix).elim
            | exact ((ab.trans (by'.trans yj)).not_gt ix).elim
            | skip
    · rw [ga,gb]; exact ⟨pq,ab'⟩
    · rw [ga,gy]; exact ⟨pq.trans qw,ay'⟩
    · rw [ga,gj]; exact ⟨pq.trans (qw.trans wj),aj'⟩
    · rw [gb,gy]; exact ⟨qw,by''⟩
    · rw [gb,gj]; exact ⟨qw.trans wj,bj'⟩
    · rw [gy,gj]; exact ⟨wj,yj'⟩
  have cov : IsCoveringN R n U g := by
    refine ⟨fun i ui x ux ix => (right i ui x ux ix).1,?_⟩
    intro i ui x ux l l1 ln r
    rcases (presented_row_le h ln r).eq_or_lt with eq|ix
    · rw [eq];exact RnHardWall.rows_refl_of_allowed h l1 ln _
    exact (right i ui x ux ix).2 _ l1 ln r
  rcases lt with lt|lt
  · have lo := m.2 g cov le a ha
    rw [ga] at lo
    exact lt.not_ge lo
  have lo := m.2 g cov le b hb
  rw [gb] at lo
  exact lt.not_ge lo

/-- A first failing row on a four-point arch would be forced to have
a row-(k-1) link from its second point to its last. -/
private lemma strong_bj (h : presents (· ≤ n) false R) (kn : k ≤ n)
    (m : Minimal R n U f) (small : U.card ≤ 4)
    {y j : O} (ha : a ∈ U) (hb : b ∈ U) (hy : y ∈ U) (hj : j ∈ U)
    (ab : a < b) (by' : b < y) (yj : y < j)
    (s2 : 2 ≤ s) (sk : s+2 ≤ k) (nab : ¬ R k a b) (nby : ¬ R (s+1) b y)
    (up : R k (f a) (f b)) : R (k-1) b j := by
  have fab := m.1.1 _ ha _ hb ab
  have fby := m.1.1 _ hb _ hy by'
  obtain ⟨q,aq,qb,qt⟩ := (top_ends h (by omega) kn fab up (k-2)).2 (by omega) _ fab
  have qt' := qt.resolve_left (by omega)
  by_contra nbj
  refine lower_four h m small ha hb hy hj ab by' yj aq (qb.trans fby)
    le_rfl qb.le le_rfl (.inr qb) ?_ (m.1.2 _ ha _ hy) (m.1.2 _ ha _ hj) ?_ ?_
    (m.1.2 _ hy _ hj)
  · intro l l1 ln r
    have lk : l < k := lt_of_not_ge fun kl => nab (presented_row_down h kn ln kl r)
    exact keep h l1 ln (by omega) (by omega) aq qb.le (m.1.2 _ ha _ hb _ l1 ln r) qt
  · intro l l1 ln r
    have ls : l < s+1 := lt_of_not_ge fun sl => nby (presented_row_down h (by omega) ln sl r)
    exact presented_row_trans h ln (presented_row_down h ln (by omega) (by omega) qt')
      (m.1.2 _ hb _ hy _ l1 ln r)
  · intro l l1 ln r
    have lk : l < k-1 := lt_of_not_ge fun kl => nbj (presented_row_down h (by omega) ln kl r)
    exact presented_row_trans h ln (presented_row_down h ln (by omega) (by omega) qt')
      (m.1.2 _ hb _ hj _ l1 ln r)


/-- There is no first failing row on four points, even with
unbounded old heights at the first point. -/
theorem no_defect_four (h : presents (· ≤ n) false R) (k4 : 4 ≤ k) (kn : k ≤ n)
    (m : Minimal R n U f) (small : U.card ≤ 4)
    (low : ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l < k → R l (f x) (f y) → R l x y)
    (ha : a ∈ U) (hb : b ∈ U) (no : ¬ R k a b) (up : R k (f a) (f b)) :
    False := by
  obtain ⟨c,hc,y,hy,i,hi,j,hj,s,l,ac,ci,iy,yj,_,nac,fac,s2,sk,rcy,ncy,_,_,_,_,_,
    ls,lc,ij,_,nyj⟩ := crossing_min_arch h k4 kn m low ha hb no up
  have cy := ci.trans_lt iy
  have ic : i=c := by
    rcases on_four small ha hc hy hj ac cy yj hi with e|e|e|e
    · exact (ac.not_ge (e ▸ ci)).elim
    · exact e
    · exact (iy.ne e).elim
    · exact (yj.not_gt (e ▸ iy)).elim
  subst i
  have eq : l=s+1 := by
    have nl : ¬ l ≤ s := fun h => (lt_irrefl c) (lc h)
    omega
  subst l
  rw [Nat.add_sub_cancel] at nyj
  have cj := strong_bj h kn m small ha hc hy hj ac cy yj s2 sk nac ncy fac
  have naj : ¬ R k a j := by
    intro aj
    apply nac
    have eq : k-1+1=k := by omega
    rw [←eq] at aj ⊢
    exact respects h (by omega) ac.le (cy.trans yj).le aj (.inr cj)
  obtain ⟨h5,x,hx,ax,r⟩ := higher_needed h k4 kn m small low ha hb no up
  have xy : x=y := by
    have r' := presented_row_down h kn h5 (by omega) r
    rcases on_four small ha hc hy hj ac cy yj hx with e|e|e|e
    · exact (ax.ne' e).elim
    · exact (nac (e ▸ r')).elim
    · exact e
    · exact (naj (e ▸ r')).elim
  subst x
  let N := Nat.findGreatest (fun l => R l a y) n
  have kn' : k+1 ≤ N := Nat.le_findGreatest h5 r
  have nn : N ≤ n := Nat.findGreatest_le _
  have ay : R N a y := Nat.findGreatest_spec (P:=fun l => R l a y) h5 r
  let d := Nat.findGreatest (fun l => Q R l y j) (s-1)
  have ds : d ≤ s-1 := Nat.findGreatest_le _
  have yd : Q R d y j := Nat.findGreatest_spec (P:=fun l => Q R l y j)
    (Nat.zero_le _) (.inl rfl)
  have yd' : Q R d (f y) (f j) := by
    by_cases e : d=0
    · exact .inl e
    exact .inr (m.1.2 _ hy _ hj _ (by omega) (by omega) (yd.resolve_left e))
  have afc := m.1.1 _ ha _ hc ac
  obtain ⟨p,w,pa,pt,cw,wy,pw,rw,wt⟩ :=
    relay_move h kn (by omega) nn (by omega : d < s) sk afc
      (m.1.1 _ hc _ hy cy) (m.1.1 _ hy _ hj yj) fac
      (m.1.2 _ ha _ hy _ (by omega) nn ay) (m.1.2 _ hc _ hy _ (by omega) (by omega) rcy)
      (m.1.2 _ hc _ hj _ (by omega) (by omega) ij) yd'
  refine lower_four h m small ha hc hy hj ac cy yj (pa.trans afc) cw
    pa.le le_rfl wy.le (.inl pa) ?_ ?_ ?_ ?_ (m.1.2 _ hc _ hj) ?_
  · intro z z1 zn rz
    have zk : z < k := lt_of_not_ge fun kz => nac (presented_row_down h kn zn kz rz)
    exact presented_row_trans h zn (presented_row_down h zn (by omega) (by omega) pt)
      (m.1.2 _ ha _ hc _ z1 zn rz)
  · intro z _ zn rz
    exact presented_row_down h zn nn (Nat.le_findGreatest zn rz) pw
  · intro z z1 zn rz
    have zk : z < k := lt_of_not_ge fun kz => naj (presented_row_down h kn zn kz rz)
    exact presented_row_trans h zn (presented_row_down h zn (by omega) (by omega) pt)
      (m.1.2 _ ha _ hj _ z1 zn rz)
  · intro z _ zn rz
    have zs : z < s+1 := lt_of_not_ge fun sz => ncy (presented_row_down h (by omega) zn sz rz)
    exact presented_row_down h zn (by omega) (by omega) rw
  · intro z z1 zn rz
    have zs : z < s := lt_of_not_ge fun sz => nyj (presented_row_down h (by omega) zn sz rz)
    have zd : z ≤ d := Nat.le_findGreatest (by omega : z ≤ s-1) (.inr rz : Q R z y j)
    exact presented_row_trans h zn
      (presented_row_down h zn (by omega : d ≤ n) zd (wt.resolve_left (by omega)))
      (m.1.2 _ hy _ hj _ z1 zn rz)

/-- For every pure Rₙ of order ≥ 4, every minimal covering of
at most four points is exact in every row. -/
theorem all_on_four (h : presents (· ≤ n) false R) (hn : 4 ≤ n)
    (m : Minimal R n U f) (small : U.card ≤ 4) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ l, 1 ≤ l → l ≤ n → (R l (f x) (f y) ↔ R l x y) := by
  haveI : Fact (3 ≤ n) := ⟨by omega⟩
  have three := minimal_exact_three h m
  intro x hx y hy l l1 ln
  induction l using Nat.strong_induction_on generalizing x y with
  | _ l ih =>
    by_cases l3 : l ≤ 3
    · exact three.2 x hx y hy l l1 l3
    refine ⟨fun r => ?_,fun r => m.1.2 x hx y hy l l1 ln r⟩
    by_contra nr
    have low : ∀ u ∈ U, ∀ v ∈ U, ∀ l', 1 ≤ l' → l' < l → R l' (f u) (f v) → R l' u v :=
      fun u hu v hv l' hl1 hlt hr => (ih l' hlt u hu v hv hl1 (by omega)).mp hr
    exact no_defect_four h (by omega) ln m small low hx hy nr r

#print axioms no_defect_four
#print axioms all_on_four


#print axioms relay_move

#print axioms many_at
#print axioms lower
#print axioms move_target
#print axioms exclude
#print axioms no_four_arch
#print axioms higher_needed
#print axioms exact_four_points
#print axioms four_on_four
end LogicUnity.CrossRepo.CodexCross37

