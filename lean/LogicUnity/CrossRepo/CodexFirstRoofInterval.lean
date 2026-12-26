import LogicUnity.CrossRepo.CodexFirstRoofColors

/-!
# Moving a whole finite interval into the old part

All earlier negative witnesses that need to be protected are finite
in number. The sampling language is independent of the test F.
-/

namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c n r u v w z : Ω} {F : Finset Ω}

omit [WellFoundedLT Ω] in
theorem compress_of_strict {A : Set Ω} (f : Ω → Ω) (m : StrictMonoOn f A) :
    ∃ d : Compression A (f '' A), d.f = f := by
  classical
  let g (x : Ω) := if h : x ∈ f '' A then h.choose else x
  have eq (x) (h : x ∈ f '' A) : g x ∈ A ∧ f (g x) = x := by
    rw [show g x = h.choose from dif_pos h]
    exact h.choose_spec
  have mem (x) (hx : x ∈ A) : f x ∈ f '' A := ⟨x,hx,rfl⟩
  refine ⟨⟨f,g,fun {_} h => mem _ h,fun {_} h => (eq _ h).1,?_,
    fun {_} h => (eq _ h).2,fun {_ _} hx hy => m hx hy,?_⟩,rfl⟩
  · intro x hx
    have h := eq _ (mem _ hx)
    exact m.injOn h.1 hx h.2
  · intro x y hx hy xy
    apply (m.lt_iff_lt (eq _ hx).1 (eq _ hy).1).mp
    rwa [(eq _ hx).2,(eq _ hy).2]

variable [SuccOrder Ω] [NoMaxOrder Ω]

omit [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω] in
theorem shift_start (nb : n < b) :
    ∃ f : Ω → Ω, StrictMonoOn f (Retain n b) ∧ (∀ x < n, f x = x) ∧
      (∀ x, b < x → f x = x) ∧ f b < b ∧ (∀ t < f b, t ∈ f '' Retain n b) := by
  classical
  let f (x : Ω) := if x = b then n else x
  have hit : f b = n := if_pos rfl
  have low (x) (xn : x < n) : f x = x := if_neg (xn.trans nb).ne
  refine ⟨f,?_,low,fun x bx => if_neg bx.ne',hit.trans_lt nb,?_⟩
  · intro x hx y hy xy
    by_cases yb : y = b
    · subst y
      have xl := Or.resolve_right hx xy.not_ge
      rw [hit,low _ xl]
      exact xl
    rw [show f y = y from if_neg yb]
    by_cases xb : x = b
    · subst x
      rw [hit]
      exact nb.trans xy
    rwa [show f x = x from if_neg xb]
  · intro t tb
    have tn := tb.trans_eq hit
    exact ⟨_,.inl tn,low _ tn⟩

omit [WellFoundedLT Ω] in
theorem shift_next (nb : n < b) (lim : ∀ x < b, succ x < b) (bu : b ≤ u)
    (f : Ω → Ω) (m : StrictMonoOn f (Retain n b)) (fix : ∀ x < n, f x = x)
    (tail : ∀ x, u < x → f x = x) (room : f u < b) (full : ∀ t < f u, t ∈ f '' Retain n b) :
    ∃ g : Ω → Ω, StrictMonoOn g (Retain n b) ∧ (∀ x < n, g x = x) ∧
      (∀ x, succ u < x → g x = x) ∧ g (succ u) < b ∧
      (∀ t < g (succ u), t ∈ g '' Retain n b) := by
  classical
  let g (x : Ω) := if x = succ u then succ (f u) else f x
  have atU : u ∈ Retain n b := .inr bu
  have hit : g (succ u) = succ (f u) := if_pos rfl
  have old {x} (lt : x < succ u) : g x = f x := if_neg lt.ne
  have after (x) (lt : succ u < x) : g x = x :=
    (show g x = f x from if_neg lt.ne').trans (tail _ ((lt_succ _).trans lt))
  refine ⟨g,?_,?_,after,hit.trans_lt (lim _ room),?_⟩
  · intro x hx y hy xy
    rcases lt_trichotomy y (succ u) with l|rfl|r
    · rw [old (xy.trans l),old l]
      exact m hx hy xy
    · rw [old xy,hit]
      exact lt_succ_iff.mpr (m.monotoneOn hx atU (le_of_lt_succ xy))
    rw [after _ r]
    by_cases h : x = succ u
    · subst x
      rw [hit]
      exact (lim _ room).trans (bu.trans_lt ((lt_succ _).trans r))
    rw [show g x = f x from if_neg h]
    exact (m hx hy xy).trans_eq (tail _ ((lt_succ _).trans r))
  · intro x xn
    have x_u := (xn.trans nb).trans_le bu
    exact (old (x_u.trans (lt_succ _))).trans (fix _ xn)
  · intro t ht
    have le := le_of_lt_succ (ht.trans_eq hit)
    obtain ⟨x,hx,eq⟩ : t ∈ f '' Retain n b := by
      rcases le.lt_or_eq with l|rfl
      · exact full _ l
      · exact ⟨_,atU,rfl⟩
    have xu : x ≤ u := (m.le_iff_le hx atU).mp (eq.trans_le le)
    exact ⟨x,hx,(old (lt_succ_iff.mpr xu)).trans eq⟩

theorem interval_shift (lim : ∀ x < b, succ x < b) (nb : n < b)
    (bw : b ≤ w) (fin : (Set.Ico b w).Finite) :
    ∃ f : Ω → Ω, StrictMonoOn f (Retain n b) ∧ (∀ x < n, f x = x) ∧
      (∀ x, w < x → f x = x) ∧ f w < b ∧ (∀ t < f w, t ∈ f '' Retain n b) := by
  classical
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    rcases bw.eq_or_lt with rfl|l
    · exact shift_start nb
    let H := fin.toFinset
    have mem : b ∈ H := fin.mem_toFinset.mpr ⟨le_rfl,l⟩
    let u := H.max' ⟨b,mem⟩
    have h : u ∈ Set.Ico b w := fin.mem_toFinset.mp (H.max'_mem _)
    have sw : succ u = w := by
      apply (succ_le_iff.mpr h.2).eq_of_not_lt
      intro e
      exact (lt_succ u).not_ge (H.le_max' _ (fin.mem_toFinset.mpr
        ⟨h.1.trans (le_succ _),e⟩))
    obtain ⟨f,m,fix,tail,room,full⟩ := ih u h.2 h.1
      (fin.subset (fun _ t => ⟨t.1,t.2.trans h.2⟩))
    rw [←sw]
    exact shift_next nb lim h.1 f m fix tail room full

/-- Every sufficiently high finite set of old parameters may be kept
while sampling the named predicates on *old points only*. -/
def ManyColors (b w : Ω) : Prop :=
  ∀ G : Finset Ω, (∀ x ∈ G, x < b) →
    ∃ n < b, (∀ x ∈ G, x < n) ∧ Colors n b w

theorem copy_interval (lim : ∀ x < b, succ x < b)
    (l : Lasts b r) (cap : ∀ y < w, y ≤ r) (bw : b ≤ w) (fin : (Set.Ico b w).Finite)
    (s : ManyColors b r) (bd : ∀ x ∈ F, x ≤ w) : Copies b F := by
  classical
  obtain ⟨H,lo,ok⟩ := earlier_finite fin
  obtain ⟨n,nb,high,col⟩ := s (H ∪ F.filter (· < b)) (by
    intro x hx
    rcases Finset.mem_union.mp hx with m|m
    · exact lo _ m
    · exact (Finset.mem_filter.mp m).2)
  have old (x) (hx : x ∈ F) (xb : x < b) :=
    high x (Finset.mem_union_right H (Finset.mem_filter.mpr ⟨hx,xb⟩))
  obtain ⟨f,m,fix,_,room,full⟩ := interval_shift lim nb bw fin
  obtain ⟨d,e⟩ := compress_of_strict f m
  apply d.copy (.inr bw) (by rw [e]; exact full) (col.sample nb cap l)
    (ok n (fun _ hx => high _ (Finset.mem_union_left _ hx))) (by rwa [e]) _ bd
  · rw [e]
    exact fun _ hx xb => fix _ (old _ hx xb)
  · intro x hx
    exact (lt_or_ge x b).imp_left (old _ hx)

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
