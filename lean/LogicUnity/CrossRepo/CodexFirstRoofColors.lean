import LogicUnity.CrossRepo.CodexFirstRoofCollapse

/-!
# The old-segment language for a whole interval

Apart from the old triples and the pairs reaching b, only unary
predicates x ↦ T x y t for b ≤ y < t < w occur. In particular a
single such predicate suffices for a test ending at b+3.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Condensation

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c n p r t u v w z : Ω} {F : Finset Ω}

def Retain (n b : Ω) : Set Ω := {x | x < n ∨ b ≤ x}

/-- The only binary label is reaching the old boundary. The ordinary
positive ternary diagram is also carried. No colour uses the last roof. -/
def Colors (n b w : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ x ∈ F, x < b) → ∃ h : Ω → Ω,
    (∀ x ∈ F, h x < n) ∧ (∀ x ∈ F, x < n → h x = x) ∧
    (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
    (∀ x ∈ F, ∀ y ∈ F, ∀ t ∈ F, T x y t → T (h x) (h y) (h t)) ∧
    (∀ x ∈ F, ∀ y ∈ F, T x y b → T (h x) (h y) b) ∧
    ∀ x ∈ F, ∀ y t, b ≤ y → y < t → t < w → T x y t → T (h x) y t

theorem Colors.sample (s : Colors n b r) (nb : n < b)
    (cap : ∀ y < w, y ≤ r) (l : Lasts b r) : BelowSample (Retain n b) w := by
  classical
  intro q aq qw F below
  rcases aq with qn|bq
  · exact ⟨id, below, fun _ hx => .inl ((below _ hx).trans qn), fun _ _ _ => rfl,
      fun _ _ _ _ h => h, fun _ _ _ _ _ _ h => h⟩
  have low (x) (hx : x ∈ F) := (below _ hx).trans_le (cap _ qw)
  let K := F.filter (· < b)
  have mem (x) (hx : x ∈ F) (xb : x < b) : x ∈ K := Finset.mem_filter.mpr ⟨hx,xb⟩
  obtain ⟨h,lo,fix,inc,keep,pair,col⟩ := s K (fun _ hx => (Finset.mem_filter.mp hx).2)
  let g (x : Ω) := if x < b then h x else x
  have old {x} (xb : x < b) : g x = h x := if_pos xb
  have fresh {x} (bx : b ≤ x) : g x = x := if_neg bx.not_gt
  refine ⟨g,?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases lt_or_ge x b with xb|bx
    · rw [old xb]
      exact (lo _ (mem _ hx xb)).trans (nb.trans_le bq)
    · rw [fresh bx]
      exact below _ hx
  · intro x hx
    rcases lt_or_ge x b with xb|bx
    · rw [old xb]
      exact Or.inl (lo _ (mem _ hx xb))
    · rw [fresh bx]
      exact Or.inr bx
  · intro x hx ax
    rcases ax with xn|bx
    · exact (old (xn.trans nb)).trans (fix _ (mem _ hx (xn.trans nb)) xn)
    · exact fresh bx
  · intro x hx y hy xy
    rcases lt_or_ge y b with yb|by'
    · have xb := xy.trans yb
      rw [old xb,old yb]
      exact inc _ (mem _ hx xb) _ (mem _ hy yb) xy
    rw [fresh by']
    rcases lt_or_ge x b with xb|bx
    · rw [old xb]
      exact (lo _ (mem _ hx xb)).trans (nb.trans_le by')
    · rwa [fresh bx]
  · intro x hx y hy t ht e
    obtain ⟨xy,yt,_⟩ := (unfold_T ..).mp e
    rcases lt_or_ge t b with tb|bt
    · have yb := yt.trans tb
      have xb := xy.trans yb
      rw [old xb,old yb,old tb]
      exact keep _ (mem _ hx xb) _ (mem _ hy yb) _ (mem _ ht tb) e
    rw [fresh bt]
    rcases lt_or_ge y b with yb|by'
    · have xb := xy.trans yb
      rw [old xb,old yb]
      have m := mem _ hy yb
      have y' := (lo _ m).trans nb
      have E : T x y b := by
        rcases bt.lt_or_eq with ll|rfl
        · exact top_down e yb ll
        · exact e
      exact l y' (pair _ (mem _ hx xb) _ m E) (y'.trans_le bt) (low _ ht)
    rw [fresh by']
    rcases lt_or_ge x b with xb|bx
    · rw [old xb]
      exact col _ (mem _ hx xb) _ _ by' yt (low _ ht) e
    · rwa [fresh bx]

/-- Finite witnesses use only a bounded set of old entries when the
set of upper triples strictly before w is finite. -/
theorem earlier_finite (fin : (Set.Ico b w).Finite) :
    ∃ H : Finset Ω, (∀ x ∈ H, x < b) ∧
      ∀ n, (∀ x ∈ H, x < n) → EarlierFailures (Retain n b) w := by
  classical
  let I := fin.toFinset
  let W := I ×ˢ (I ×ˢ I)
  have test (r : Ω × Ω × Ω) : ∃ F : Finset Ω,
      r.1 < r.2.1 → r.2.1 < r.2.2 → ¬ T r.1 r.2.1 r.2.2 →
      (∀ x ∈ F, x < r.2.2) ∧ ∀ g, ¬ Response T r.1 r.2.1 r.2.2 F g := by
    by_cases e : r.1 < r.2.1 ∧ r.2.1 < r.2.2 ∧ ¬ T r.1 r.2.1 r.2.2
    · have neg : ¬ ∀ F : Finset Ω, (∀ x ∈ F, x < r.2.2) →
          ∃ g, Response T r.1 r.2.1 r.2.2 F g :=
        fun h => e.2.2 ((unfold_T ..).mpr ⟨e.1,e.2.1,h⟩)
      push Not at neg
      obtain ⟨F,lo,no⟩ := neg
      exact ⟨F,fun _ _ _ => ⟨lo,no⟩⟩
    exact ⟨∅,fun xy yt no => (e ⟨xy,yt,no⟩).elim⟩
  choose D ok using test
  refine ⟨(W.biUnion D).filter (· < b),fun _ hx => (Finset.mem_filter.mp hx).2,?_⟩
  intro n high a u v ha _ _ au uv vw gap bad
  have ba : b ≤ a := by
    rcases ha with an|ba
    · obtain ⟨x,xa,xg⟩ := gap
      exact (xg (.inl (xa.trans an))).elim
    · exact ba
  have put (x) (bx : b ≤ x) (xw : x < w) : x ∈ I :=
    fin.mem_toFinset.mpr ⟨bx,xw⟩
  have m : (a,u,v) ∈ W := Finset.mem_product.mpr ⟨put a ba (au.trans (uv.trans vw)),
    Finset.mem_product.mpr ⟨put u (ba.trans au.le) (uv.trans vw),
      put v (ba.trans (au.trans uv).le) vw⟩⟩
  obtain ⟨low,no⟩ := ok (a,u,v) au uv bad
  refine ⟨D (a,u,v),?_,low,no⟩
  intro x hx
  rcases lt_or_ge x b with xb|bx
  · exact .inl (high _ (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨_,m,hx⟩,xb⟩))
  · exact .inr bx

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
