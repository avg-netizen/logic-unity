import LogicUnity.CrossRepo.RoadmapTriples
import LogicUnity.CrossRepo.ReflectionCleanTwoLeafZFC
import Mathlib.Order.SuccPred.Limit

/-! The four-point table `(T,F,T,F)` occurs, so `T a b c` and `T a c d` do not force `T a b d`.

Call `a` a *limit roof* when triples `T s t a` have `s` cofinal below `a`.  At the least limit
roof `a`, no smaller `u` starts a triple with middle `a` or with middle the next point: such a
triple would reflect the roofs at `a` to `u` and make `u` a smaller limit roof.  With these
obstructions gone, the four consecutive points `a, a+1, a+2, a+3` satisfy `T a (a+1) (a+2)` and
`T a (a+2) (a+3)` by writing the responder down.  The triple `T a (a+1) (a+3)` fails because
nothing lies between `a` and `a+1`. -/
namespace LogicUnity.CrossRepo.TriplesLimitRoof
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.RoadmapTriples

section General
variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

def LimitRoof (a : Ω) : Prop := (∃ z, z < a) ∧ ∀ p < a, ∃ s t, p < s ∧ T s t a

/-- Reflect one triple whose roof is at most the middle point, keeping one parameter fixed. -/
theorem reflect_triple {u m e p s t z : Ω} (h : T u m e) (pu : p < u) (ps : p < s)
    (st : T s t z) (zm : z ≤ m) :
    ∃ s' t' z', p < s' ∧ T s' t' z' ∧ z' ≤ u ∧ (z = m → z' = u) := by
  classical
  obtain ⟨um, me, r⟩ := (unfold_T ..).mp h
  obtain ⟨st1, tz, -⟩ := (unfold_T ..).mp st
  obtain ⟨f, mono, fix, pin, -, keep⟩ := r {p, s, t, z, m} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [(pu.trans um).trans me, (st1.trans tz).trans_le zm |>.trans me,
      tz.trans_le zm |>.trans me, zm.trans_lt me, me])
  refine ⟨f s, f t, f z, ?_, (keep s (by simp) t (by simp) z (by simp) ⟨zm.trans_lt me, st⟩).2,
    ?_, fun e => by rw [e]; exact pin (by simp)⟩
  · have := mono p (by simp) s (by simp) ps
    rwa [fix p (by simp) pu] at this
  · rcases zm.eq_or_lt with e | l
    · rw [e]; exact (pin (by simp)).le
    · exact ((mono z (by simp) m (by simp) l).trans_eq (pin (by simp))).le

theorem below_start {a b c : Ω} (h : T a b c) : ∃ z, z < a := by
  obtain ⟨ab, bc, r⟩ := (unfold_T ..).mp h
  obtain ⟨f, mono, -, pin, -, -⟩ := r {a, b} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [ab.trans bc, bc])
  exact ⟨f a, (mono a (by simp) b (by simp) ab).trans_eq (pin (by simp))⟩

/-- A start `u` of a triple whose middle `m` carries cofinally many roofs is a limit roof. -/
theorem limitRoof_of_mid {u m e : Ω} (h : T u m e)
    (rich : ∀ p < u, ∃ s t, p < s ∧ T s t m) : LimitRoof u := by
  refine ⟨below_start h, fun p pu => ?_⟩
  obtain ⟨s, t, ps, st⟩ := rich p pu
  obtain ⟨s', t', z', hs, ht, -, eq⟩ := reflect_triple h pu ps st le_rfl
  exact ⟨s', t', hs, eq rfl ▸ ht⟩

/-- Any chain starts at a limit roof. -/
theorem limitRoof_of_chain {a b c d : Ω} (h : T a b c) (k : T a c d) : LimitRoof a := by
  classical
  refine limitRoof_of_mid k fun p pa => ?_
  obtain ⟨z, hz⟩ := below_start h
  exact ⟨a, b, pa, h⟩

section Consecutive
variable {a b c d : Ω}

/-- A finite set below `a` is bounded by a chosen limit-roof triple. -/
theorem room (ha : LimitRoof a) (F : Finset Ω) :
    ∃ s t, T s t a ∧ ∀ x ∈ F, x < a → x < s := by
  classical
  rcases (F.filter (· < a)).eq_empty_or_nonempty with e | ne
  · obtain ⟨z, hz⟩ := ha.1
    obtain ⟨s, t, -, h⟩ := ha.2 z hz
    exact ⟨s, t, h, fun x hx l => absurd (e ▸ Finset.mem_filter.mpr ⟨hx, l⟩ : x ∈ (∅ : Finset Ω)) (Finset.notMem_empty x)⟩
  · obtain ⟨s, t, ps, h⟩ := ha.2 _ (Finset.mem_filter.mp (Finset.max'_mem _ ne)).2
    exact ⟨s, t, h, fun x hx l =>
      (Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, l⟩)).trans_lt ps⟩

theorem no_mid (ha : LimitRoof a) (least : ∀ u < a, ¬ LimitRoof u) {u e : Ω} (ua : u < a) :
    ¬ T u a e :=
  fun h => least u ua (limitRoof_of_mid h fun p pu => ha.2 p (pu.trans ua))

theorem first_step (ha : LimitRoof a) (least : ∀ u < a, ¬ LimitRoof u)
    (ab : a ⋖ b) (bc : b ⋖ c) : T a b c := by
  classical
  refine (unfold_T ..).mpr ⟨ab.lt, bc.lt, fun F low => ?_⟩
  obtain ⟨s, t, st, big⟩ := room ha F
  obtain ⟨s1, t1, -⟩ := (unfold_T ..).mp st
  have sa := s1.trans t1
  let h : Ω → Ω := fun x => if x < a then x else if x = a then s else a
  have h0 {x} (l : x < a) : h x = x := if_pos l
  have h1 : h a = s := by simp [h]
  have h2 : h b = a := by simp [h, ab.lt.not_gt, ab.lt.ne']
  have kinds (x) (hx : x ∈ F) : x < a ∨ x = a ∨ x = b := by
    rcases lt_trichotomy x a with l | l | l
    · exact .inl l
    · exact .inr (.inl l)
    · exact .inr (.inr ((ab.ge_of_gt l).antisymm' (bc.le_of_lt (low x hx))))
  refine ⟨h, ?_, fun x _ l => h0 l, fun _ => h2, ?_, ?_⟩
  · intro x hx y hy xy
    rcases kinds x hx with l | rfl | rfl <;> rcases kinds y hy with k | rfl | rfl
    · rwa [h0 l, h0 k]
    · rw [h0 l, h1]; exact big x hx l
    · rwa [h0 l, h2]
    · exact absurd (xy.trans k) (lt_irrefl _)
    · exact absurd xy (lt_irrefl _)
    · rwa [h1, h2]
    · exact absurd (xy.trans k) ab.lt.not_gt
    · exact absurd xy ab.lt.not_gt
    · exact absurd xy (lt_irrefl _)
  · intro x hx
    rcases kinds x hx with l | rfl | rfl
    · rw [h0 l]; exact l.trans ab.lt
    · rw [h1]; exact sa.trans ab.lt
    · rw [h2]; exact ab.lt
  · rintro x hx y hy z hz ⟨-, old⟩
    obtain ⟨xy, yz, -⟩ := (unfold_T ..).mp old
    rcases kinds z hz with l | rfl | rfl
    · rw [h0 l, h0 (yz.trans l), h0 ((xy.trans yz).trans l)]
      exact ⟨l.trans (ab.lt.trans bc.lt), old⟩
    · rw [h1, h0 yz, h0 (xy.trans yz)]
      exact ⟨sa.trans (ab.lt.trans bc.lt), top_down old (big y hy yz) sa⟩
    · rcases kinds y hy with k | rfl | rfl
      · rw [h2, h0 k, h0 (xy.trans k)]
        exact ⟨ab.lt.trans bc.lt, top_down old k ab.lt⟩
      · exact absurd old (no_mid ha least xy)
      · exact absurd yz (lt_irrefl _)

theorem no_next (ha : LimitRoof a) (least : ∀ u < a, ¬ LimitRoof u)
    (ab : a ⋖ b) (bc : b ⋖ c) {u e : Ω} (ua : u < a) : ¬ T u b e := by
  refine fun h => least u ua (limitRoof_of_mid h fun p pu => ?_)
  obtain ⟨s, t, ps, st⟩ := ha.2 p (pu.trans ua)
  exact ⟨s, t, ps, top_down (fixedPair (first_step ha least ab bc) st)
    (((unfold_T ..).mp st).2.1.trans ab.lt) bc.lt⟩

theorem second_step (ha : LimitRoof a) (least : ∀ u < a, ¬ LimitRoof u)
    (ab : a ⋖ b) (bc : b ⋖ c) (cd : c ⋖ d) : T a c d := by
  classical
  have ac := ab.lt.trans bc.lt
  refine (unfold_T ..).mpr ⟨ac, cd.lt, fun F low => ?_⟩
  obtain ⟨s, t, st, big⟩ := room ha F
  obtain ⟨s1, t1, -⟩ := (unfold_T ..).mp st
  have sa := s1.trans t1
  have ad := ac.trans cd.lt
  let h : Ω → Ω := fun x => if x < a then x else if x = a then s else if x = b then t else a
  have h0 {x} (l : x < a) : h x = x := if_pos l
  have h1 : h a = s := by simp [h]
  have h2 : h b = t := by simp [h, ab.lt.not_gt, ab.lt.ne']
  have h3 : h c = a := by simp [h, ac.not_gt, ac.ne', bc.lt.ne']
  have kinds (x) (hx : x ∈ F) : x < a ∨ x = a ∨ x = b ∨ x = c := by
    rcases lt_trichotomy x a with l | l | l
    · exact .inl l
    · exact .inr (.inl l)
    · rcases (ab.ge_of_gt l).eq_or_lt with e | k
      · exact .inr (.inr (.inl e.symm))
      · exact .inr (.inr (.inr ((bc.ge_of_gt k).antisymm' (cd.le_of_lt (low x hx)))))
  refine ⟨h, ?_, fun x _ l => h0 l, fun _ => h3, ?_, ?_⟩
  · intro x hx y hy xy
    rcases kinds x hx with l | rfl | rfl | rfl <;> rcases kinds y hy with k | rfl | rfl | rfl
    · rwa [h0 l, h0 k]
    · rw [h0 l, h1]; exact big x hx l
    · rw [h0 l, h2]; exact (big x hx l).trans s1
    · rwa [h0 l, h3]
    · exact absurd (xy.trans k) (lt_irrefl _)
    · exact absurd xy (lt_irrefl _)
    · rwa [h1, h2]
    · rwa [h1, h3]
    · exact absurd (xy.trans k) ab.lt.not_gt
    · exact absurd xy ab.lt.not_gt
    · exact absurd xy (lt_irrefl _)
    · rwa [h2, h3]
    · exact absurd (xy.trans k) ac.not_gt
    · exact absurd xy ac.not_gt
    · exact absurd xy bc.lt.not_gt
    · exact absurd xy (lt_irrefl _)
  · intro x hx
    rcases kinds x hx with l | rfl | rfl | rfl
    · rw [h0 l]; exact l.trans ac
    · rw [h1]; exact sa.trans ac
    · rw [h2]; exact t1.trans ac
    · rw [h3]; exact ac
  · rintro x hx y hy z hz ⟨-, old⟩
    obtain ⟨xy, yz, -⟩ := (unfold_T ..).mp old
    rcases kinds z hz with l | rfl | rfl | rfl
    · rw [h0 l, h0 (yz.trans l), h0 ((xy.trans yz).trans l)]
      exact ⟨l.trans ad, old⟩
    · rw [h1, h0 yz, h0 (xy.trans yz)]
      exact ⟨sa.trans ad, top_down old (big y hy yz) sa⟩
    · rcases kinds y hy with k | rfl | rfl | rfl
      · rw [h2, h0 k, h0 (xy.trans k)]
        exact ⟨t1.trans ad, top_down (top_down old k ab.lt) ((big y hy k).trans s1) t1⟩
      · exact absurd old (no_mid ha least xy)
      · exact absurd yz (lt_irrefl _)
      · exact absurd yz bc.lt.not_gt
    · rcases kinds y hy with k | rfl | rfl | rfl
      · rw [h3, h0 k, h0 (xy.trans k)]
        exact ⟨ad, top_down old k ac⟩
      · exact absurd old (no_mid ha least xy)
      · rcases kinds x hx with k | rfl | rfl | rfl
        · exact absurd old (no_next ha least ab bc k)
        · rw [h1, h2, h3]; exact ⟨ad, st⟩
        · exact absurd xy (lt_irrefl _)
        · exact absurd xy bc.lt.not_gt
      · exact absurd yz (lt_irrefl _)

/-- Nothing lies between `a` and its successor, so that pair has only the next roof. -/
theorem no_long_roof (ab : a ⋖ b) (bc : b < c) (cd : c < d) : ¬ T a b d := by
  classical
  intro h
  obtain ⟨-, -, r⟩ := (unfold_T ..).mp h
  obtain ⟨f, mono, -, pin, bd, -⟩ := r {b, c} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [bc.trans cd, cd])
  have l := mono b (by simp) c (by simp) bc
  rw [pin (by simp)] at l
  exact ab.2 l (bd c (by simp))

theorem no_succ_start (ab : a ⋖ b) {x y : Ω} : ¬ T b x y := by
  classical
  intro h
  obtain ⟨bx, xy, r⟩ := (unfold_T ..).mp h
  obtain ⟨f, mono, fix, pin, -, -⟩ := r {a, b, x} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [ab.lt.trans (bx.trans xy), bx.trans xy, xy])
  have l := mono a (by simp) b (by simp) ab.lt
  have k := mono b (by simp) x (by simp) bx
  rw [fix a (by simp) ab.lt] at l
  rw [pin (by simp)] at k
  exact ab.2 l k

/-- **The table `(T,F,T,F)`** on the four points from the least limit roof. -/
theorem exact_table (ha : LimitRoof a) (least : ∀ u < a, ¬ LimitRoof u)
    (ab : a ⋖ b) (bc : b ⋖ c) (cd : c ⋖ d) :
    T a b c ∧ ¬ T a b d ∧ T a c d ∧ ¬ T b c d :=
  ⟨first_step ha least ab bc, no_long_roof ab bc.lt cd.lt, second_step ha least ab bc cd,
    no_succ_start ab⟩
end Consecutive

/-- **No fifth law from a chain.**  An unbounded well-order with one limit roof, in particular
one with a chain `T a b c`, `T a c d`, has a chain with `¬ T a b d`. -/
theorem exists_exact [NoMaxOrder Ω] (h : ∃ a : Ω, LimitRoof a) :
    ∃ a b c d : Ω, a < b ∧ b < c ∧ c < d ∧
      T a b c ∧ ¬ T a b d ∧ T a c d ∧ ¬ T b c d := by
  have next (x : Ω) : ∃ y, x ⋖ y := by
    obtain ⟨y, hy, m⟩ := wellFounded_lt.has_min {y | x < y} (exists_gt x)
    exact ⟨y, hy, fun z xz zy => m z xz zy⟩
  obtain ⟨a, ha, m⟩ := wellFounded_lt.has_min {a : Ω | LimitRoof a} h
  obtain ⟨b, ab⟩ := next a
  obtain ⟨c, bc⟩ := next b
  obtain ⟨d, cd⟩ := next c
  exact ⟨a, b, c, d, ab.lt, bc.lt, cd.lt,
    exact_table ha (fun u ua hu => m u hu ua) ab bc cd⟩

theorem chain_does_not_close [NoMaxOrder Ω] (h : ∃ a b c d : Ω, T a b c ∧ T a c d) :
    ∃ a b c d : Ω, T a b c ∧ T a c d ∧ ¬ T a b d := by
  obtain ⟨a, b, c, d, h1, h2⟩ := h
  obtain ⟨a, b, c, d, -, -, -, h1, h2, h3, -⟩ := exists_exact ⟨a, limitRoof_of_chain h1 h2⟩
  exact ⟨a, b, c, d, h1, h3, h2⟩
end General

section ZFC
open Cardinal Ordinal Set

/-- Canonical triples of an ordinal segment are the canonical triples of the ordinals. -/
theorem T_val {κ : Ordinal.{0}} (a b c : Set.Iio κ) : T a b c ↔ T a.1 b.1 c.1 := by
  classical
  refine (unique (fun a b c : Set.Iio κ => T a.1 b.1 c.1) (fun a b c => ?_) a b c).symm
  rw [unfold_T]
  constructor
  · rintro ⟨ab, bc, r⟩
    refine ⟨ab, bc, fun F low => ?_⟩
    obtain ⟨h, mono, fix, pin, bd, keep⟩ := r (F.image Subtype.val) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact low y hy)
    have im (x) (hx : x ∈ F) := Finset.mem_image_of_mem Subtype.val hx
    let g : Set.Iio κ → Set.Iio κ := fun x => if l : h x.1 < κ then ⟨h x.1, l⟩ else x
    have gv (x) (hx : x ∈ F) : (g x).1 = h x.1 := by
      have l : h x.1 < κ := (bd _ (im x hx)).trans b.2
      simp [g, l]
    refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy xy
      change (g x).1 < (g y).1
      rw [gv x hx, gv y hy]; exact mono _ (im x hx) _ (im y hy) xy
    · exact fun x hx l => Subtype.ext ((gv x hx).trans (fix _ (im x hx) l))
    · exact fun hb => Subtype.ext ((gv b hb).trans (pin (im b hb)))
    · intro x hx
      change (g x).1 < b.1
      rw [gv x hx]; exact bd _ (im x hx)
    · intro x hx y hy z hz old
      change (g z).1 < c.1 ∧ T (g x).1 (g y).1 (g z).1
      rw [gv x hx, gv y hy, gv z hz]
      exact keep _ (im x hx) _ (im y hy) _ (im z hz) old
  · rintro ⟨ab, bc, r⟩
    refine ⟨ab, bc, fun F low => ?_⟩
    obtain ⟨h, mono, fix, pin, bd, keep⟩ := r (F.subtype (· < κ)) (by
      intro x hx
      exact low x.1 (Finset.mem_subtype.mp hx))
    have im (x) (hx : x ∈ F) : (⟨x, (low x hx).trans c.2⟩ : Set.Iio κ) ∈ F.subtype (· < κ) :=
      Finset.mem_subtype.mpr hx
    let g : Ordinal.{0} → Ordinal.{0} := fun x => if l : x < κ then (h ⟨x, l⟩).1 else x
    have gv (x) (hx : x ∈ F) : g x = (h ⟨x, (low x hx).trans c.2⟩).1 := by
      have l : x < κ := (low x hx).trans c.2
      simp only [g, l, dite_true]
    refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy xy
      rw [gv x hx, gv y hy]; exact mono _ (im x hx) _ (im y hy) xy
    · intro x hx l
      rw [gv x hx, fix _ (im x hx) l]
    · intro hb
      rw [gv _ hb]
      exact congrArg Subtype.val (pin (im _ hb))
    · intro x hx
      rw [gv x hx]; exact bd _ (im x hx)
    · intro x hx y hy z hz old
      rw [gv x hx, gv y hy, gv z hz]
      exact keep _ (im x hx) _ (im y hy) _ (im z hz) old

/-- Global pairs `(x, d.ord)` at a regular uncountable cardinal, stated in the ordinals. -/
theorem long_pair {d : Cardinal.{0}} (reg : d.IsRegular) (unc : ℵ₀ < d) {q t : Ordinal.{0}}
    (qd : q < d.ord) (dt : d.ord < t) : ∃ x, q < x ∧ x < d.ord ∧ T x d.ord t := by
  let κ := Order.succ t
  have tk : t < κ := Order.lt_succ t
  obtain ⟨x, qx, xd, h⟩ := CleanTwoLeafZFC.long_pairs_at_regular (κ := κ)
    (b := ⟨d.ord, dt.trans tk⟩) (q := ⟨q, (qd.trans dt).trans tk⟩) reg unc rfl qd
  exact ⟨x.1, qx, xd, (T_val ..).mp (h ⟨t, tk⟩ dt)⟩

/-- `ℵ_ω` is a limit roof. -/
theorem limitRoof_aleph_omega : LimitRoof (ℵ_ (ω : Ordinal.{0}) : Cardinal.{0}).ord := by
  refine ⟨⟨0, Cardinal.ord_pos.mpr (aleph_pos _)⟩, fun p hp => ?_⟩
  have hp' := Cardinal.lt_ord.mp hp
  rw [aleph_limit (o := (ω : Ordinal.{0})) isSuccLimit_omega0] at hp'
  obtain ⟨⟨i, hi⟩, hpi⟩ := exists_lt_of_lt_ciSup' hp'
  have lim : i + 1 < (ω : Ordinal.{0}) := isSuccLimit_omega0.succ_lt hi
  have unc : ℵ₀ < ℵ_ (i + 1) := by
    rw [← aleph_zero]
    exact aleph_lt_aleph.mpr (Order.lt_succ_of_le zero_le)
  have big : p < (ℵ_ (i + 1)).ord := Cardinal.lt_ord.mpr
    (hpi.trans_le (aleph_le_aleph.mpr (Order.le_succ i)))
  obtain ⟨x, px, -, h⟩ := long_pair (isRegular_aleph_add_one i)
    unc big (Cardinal.ord_lt_ord.mpr (aleph_lt_aleph.mpr lim))
  exact ⟨x, _, px, h⟩

/-- **In ZFC** the table `(T,F,T,F)` occurs in the ordinals. -/
theorem exists_exact_ordinal : ∃ a b c d : Ordinal.{0}, a < b ∧ b < c ∧ c < d ∧
    T a b c ∧ ¬ T a b d ∧ T a c d ∧ ¬ T b c d :=
  exists_exact ⟨_, limitRoof_aleph_omega⟩

end ZFC
end LogicUnity.CrossRepo.TriplesLimitRoof

#print axioms LogicUnity.CrossRepo.TriplesLimitRoof.exact_table
#print axioms LogicUnity.CrossRepo.TriplesLimitRoof.chain_does_not_close
#print axioms LogicUnity.CrossRepo.TriplesLimitRoof.exists_exact_ordinal
