import LogicUnity.CrossRepo.CodexFirstRoofObstruction

/-! # The three-point remainder of A-R1417 -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω]
variable {a b k p n u v w z : Ω} {F : Finset Ω}

/-- The separated choice works even if the second new position is
simultaneously targeted by every old mark and by the first new point. -/
theorem copy_first_empty (s : Frequent b) (l : Lasts b z)
    (bu : b ≤ u) (uv : u < v) (vw : v < w) (wz : w < z)
    (slots : ∀ x ∈ F, b ≤ x → x = u ∨ x = v ∨ x = w)
    (none : ∀ x ∈ F, x < b → ¬ T x u v) : Copies b F := by
  obtain ⟨i,g,r⟩ := s.room F
  obtain ⟨j,jb,ij,c⟩ := s.often.above g.below
  have hi (x) (hx : x ∈ F) (xb : x < b) : x < i :=
    (lt_succ _).trans (r _ hx xb)
  refine copy_slots uv vw slots ij (lt_succ j) (s.often.succ_lt jb) hi
    (fun _ hx xb t => (none _ hx xb t).elim)
    (fun _ hx xb t => (none _ hx xb (top_down t uv vw)).elim)
    (fun _ hx xb t => mark_of_clear ((hi _ hx xb).trans ij) jb.le c
      (l.mark xb (bu.trans uv.le) (vw.trans wz) t))
    (fun _ => mark_of_clear ij jb.le c g.marked)

/-- If no atom ends at the last point with middle v, a lift only up
to the immediate successor of u suffices, regardless of the actual gap. -/
theorem copy_last_empty (s : Frequent b) (l : Lasts b z) (bu : b ≤ u)
    (uv : u < v) (vw : v < w) (wz : w < z)
    (slots : ∀ x ∈ F, b ≤ x → x = u ∨ x = v ∨ x = w)
    (cover : ∀ x < b, Mark x b → Mark x u)
    (none : ∀ x ∈ F, x < b → ¬ T x v w) (inert : ¬ T u v w) : Copies b F := by
  obtain ⟨n,g,r⟩ := s.room F
  have lim := (succ_le_iff.mpr uv).trans_lt vw
  have L := lift_of_marks l g.below g.clear bu (lt_succ u) (lim.trans wz)
    (fun _ xn p => cover _ (xn.trans g.below) ((g.same xn).mp p))
  have xn (x) (hx : x ∈ F) (xb : x < b) := (lt_succ x).trans (r x hx xb)
  refine copy_slots uv vw slots (lt_succ n) (lt_succ _) (s.often.succ_lt (s.often.succ_lt g.below))
    xn ?_ (fun _ hx xb p => L.first_wide (r _ hx xb) p lim)
    (fun _ hx xb p => (none _ hx xb p).elim) (fun p => (inert p).elim)
  exact fun x hx xb p => mark_of_clear (xn _ hx xb) g.below.le g.clear
    (l.mark xb bu (uv.trans (vw.trans wz)) p)

/-- Any surviving first-middle demand with a separated second point
forces arbitrarily late earlier marks at its old source. In the adjacent
case the marks at *both* new middles are bounded and the second takes
at most one incoming source. -/
theorem three_obstruction (s : Frequent b) (l : Lasts b z) (bu : b ≤ u)
    (uv : u < v) (vw : v < w) (wz : w < z)
    (slots : ∀ x ∈ F, b ≤ x → x = u ∨ x = v ∨ x = w)
    (bad : ¬ Copies b F) :
    (∃ k ∈ F, k < b ∧ T k u v) ∧
    (∃ p < b, Mark p b ∧ ¬ T p u v) ∧
    (Bounded b v ∨ T u v w) ∧
    (Bounded b u ∨ T u v w ∨ ∃ p ∈ F, p < b ∧ T p v w) ∧
    ((v = succ u ∧ b < u ∧ Bounded b u ∧ Bounded b v ∧
        ∃ a, First a b ∧ ∀ p t, T p v t → p = a) ∨
      (succ u < v ∧ ∀ k < b, T k u v → ∀ p < k, ∃ r < k, p < r ∧ Mark r b)) := by
  classical
  have first : ∃ k ∈ F, k < b ∧ T k u v := by
    by_contra! h
    exact bad (copy_first_empty s l bu uv vw wz slots h)
  obtain ⟨k,hk,kb,e⟩ := first
  have missing : ∃ p < b, Mark p b ∧ ¬ T p u v := by
    by_contra! h
    exact bad (copy_all_marks s l bu uv vw wz slots h)
  have ends : Ends F v w := by
    refine ⟨vw,fun x hx => ?_⟩
    rcases lt_or_ge x b with xb|bx
    · exact .inl ((xb.trans_le bu).trans uv).le
    rcases slots x hx bx with h|h|h
    · exact .inl (h.trans_lt uv).le
    · exact .inl h.le
    · exact .inr h
  have terminal : Bounded b v ∨ T u v w := by
    apply or_iff_not_imp_right.mpr
    intro no
    apply terminal_bounded s l ends (bu.trans uv.le) (vw.trans wz) _ bad
    intro x hx t
    by_contra! bx
    have xv := ((unfold_T ..).mp t).1
    rcases slots _ hx bx with f|f|f
    · exact no (f ▸ t)
    · exact xv.ne f
    · exact vw.asymm (f.symm.trans_lt xv)
  refine ⟨⟨k,hk,kb,e⟩,missing,terminal,?_,?_⟩
  · by_cases n : T u v w
    · exact .inr (.inl n)
    by_cases q : ∃ p ∈ F, p < b ∧ T p v w
    · exact .inr (.inr q)
    push Not at q
    left
    by_contra h
    exact bad (copy_last_empty s l bu uv vw wz slots
      (fun x xb m => Classical.byContradiction (fun p => h (bounded_of_missing s.often l bu
        (uv.trans (vw.trans wz)) xb m p))) q n)
  · rcases (succ_le_iff.mpr uv).eq_or_lt with eq|lt
    · subst v
      obtain ⟨p,pb,mp,np⟩ := missing
      obtain ⟨a,m⟩ := s.first
      have only : ∀ x t, T x (succ u) t → x = a :=
        fun _ _ t => next_only_first s.often l bu (vw.trans wz) kb e m t
      have au := (((unfold_T ..).mp m.1).1).trans_le bu
      have ub := bounded_of_missing s.often l bu (uv.trans (vw.trans wz)) pb mp np
      exact .inl ⟨rfl,lt_of_le_of_ne bu (by rintro rfl; exact np mp),ub,
        terminal.resolve_right (fun t => au.ne' (only _ _ t)),a,m,only⟩
    · exact .inr ⟨lt,fun _ h r => l.accumulates h bu (uv.trans (vw.trans wz)) r lt⟩

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
