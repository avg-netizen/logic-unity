import LogicUnity.CrossRepo.CodexFirstRoofTail

/-!
# Which marks can remain at a first obstruction?

For a new middle, old sources are an initial segment of the marks at
the boundary. The least of these marks imposes a further restriction
on adjacent positions. None of the statements uses a cardinal hypothesis.
-/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
open Order

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω] [SuccOrder Ω] [NoMaxOrder Ω]
variable {a b k p n u v w z : Ω} {F : Finset Ω}

theorem asMark (e : T k v w) : Mark k v :=
  mark_of_clear ((unfold_T ..).mp e).1 le_rfl (fun _ _ _ t => t) e

/-- The old sources at a new middle form an initial segment of the marks at b. -/
theorem downward (o : Often b) (l : Lasts b z) (bv : b ≤ v) (vz : v < z)
    (ak : a ≤ k) (kb : k < b) (h : Mark a b) (e : T k v w) : Mark a v := by
  rcases ak.lt_or_eq with ak|rfl
  · exact mark_comp (chain o ak h (l.mark kb bv vz e)) (asMark e)
  · exact asMark e

def Bounded (b v : Ω) : Prop :=
  ∃ p < b, Mark p b ∧ ∀ k, p ≤ k → k < b → ∀ w, ¬ T k v w

theorem bounded_of_missing (o : Often b) (l : Lasts b z) (bv : b ≤ v) (vz : v < z)
    (pb : p < b) (h : Mark p b) (missing : ¬ Mark p v) : Bounded b v :=
  ⟨p,pb,h,fun _ pk kb _ e => missing (downward o l bv vz pk kb h e)⟩

/-- For a terminal whose incoming starts are all old, even cofinally many
old predecessors are impossible in a missing copy of any size. -/
theorem terminal_bounded (s : Frequent b) (l : Lasts b z)
    (E : Ends F v w) (bv : b ≤ v) (vz : v < z)
    (old : ∀ x ∈ F, T x v w → x < b) (bad : ¬ Copies b F) : Bounded b v := by
  obtain ⟨n,g,ab⟩ := s.room F
  have hi : AboveOld b F n := fun x hx xb => (lt_succ _).trans (ab _ hx xb)
  exact bounded_of_missing s.often l bv vz g.below g.marked
    (fun e => bad (copy_clear_terminal s.often l E bv vz g.below.le hi g.clear e old))

/-- A new middle v strictly above b has all the old marks of b just if
it admits the boundary itself. -/
theorem all_iff (s : Frequent b) (l : Lasts b z) (bv : b < v) (vz : v < z) :
    ¬ Bounded b v ↔ Mark b v := by
  constructor
  · intro un
    apply (mark_iff bv).mpr
    intro F low
    obtain ⟨n,g,r⟩ := s.room F
    have nv : Mark n v := by
      by_contra no
      exact un (bounded_of_missing s.often l bv.le vz g.below g.marked no)
    obtain ⟨h,bd,fix,inc,keep,pair⟩ := toCut nv F low
    exact ⟨h,fun _ hx => (bd _ hx).trans g.below,
      fun _ hx xb => fix _ hx ((lt_succ _).trans (r _ hx xb)),inc,keep,
      fun _ hx _ hy p => g.clear (bd _ hy) (pair _ hx _ hy p)⟩
  · rintro m ⟨p,pb,hp,n⟩
    exact n p le_rfl pb _ (mark_comp hp m)

omit [SuccOrder Ω] [NoMaxOrder Ω] in
theorem source_limit (e : T k v w) (pk : p < k) : ∃ r, p < r ∧ r < k := by
  classical
  obtain ⟨kv,vw,R⟩ := (unfold_T ..).mp e
  obtain ⟨f,inc,fix,pin,_,_⟩ := R {p,k,v} (by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    exacts [(pk.trans kv).trans vw,kv.trans vw,vw])
  exact ⟨f k,(fix p (by simp) pk).symm.trans_lt (inc _ (by simp) _ (by simp) pk),
    (inc _ (by simp) _ (by simp) kv).trans_eq (pin (by simp))⟩

/-- A mark at a protected source which reaches an active middle with
later source has to accumulate earlier marks. This holds even when
there is just one position between it and its roof. -/
theorem accumulates_at_later_start (ab : Mark a b) (ak : a < k)
    (e : T a u v) (f : T k v w) : ∀ p < a, ∃ r < a, p < r ∧ Mark r b := by
  classical
  intro p pa
  obtain ⟨au,uv,_⟩ := (unfold_T ..).mp e
  obtain ⟨g,bd,fix,_,_,pair⟩ := toCut f {a,u} (by
    intro x hx
    rcases Finset.mem_insert.mp hx with eq|h
    · exact eq.trans_lt (au.trans uv)
    · exact (Finset.mem_singleton.mp h).trans_lt uv)
  have h := pair a (by simp) u (by simp) e
  rw [fix a (by simp) ak] at h
  obtain ⟨t,lt,tk⟩ := source_limit f (bd u (by simp))
  obtain ⟨as',sk,R⟩ := (unfold_T ..).mp h
  obtain ⟨j,inc,fx,pin,_,keep⟩ := R {p,a,g u,t} (by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|eq|rfl
    · exact (pa.trans as').trans sk
    · exact as'.trans sk
    · exact eq.trans_lt sk
    · exact tk)
  have m := (keep a (by simp) (g u) (by simp) t (by simp) ⟨tk,top_down h lt tk⟩).2
  have s := pin (by simp)
  rw [s] at m
  exact ⟨j a,(inc a (by simp) (g u) (by simp) as').trans_eq s,
    (fx _ (by simp) pa).symm.trans_lt (inc p (by simp) a (by simp) pa),
    mark_comp (asMark m) ab⟩

def First (a b : Ω) : Prop := Mark a b ∧ ∀ p < a, ¬ Mark p b

omit [NoMaxOrder Ω] in
theorem Frequent.first (s : Frequent b) : ∃ a, First a b := by
  obtain ⟨n,g,_⟩ := s ∅ (by simp)
  obtain ⟨a,m,h⟩ := wellFounded_lt.has_min {p | Mark p b} ⟨n,g.marked⟩
  exact ⟨a,m,fun _ pa e => h _ e pa⟩

theorem First.blocks (m : First a b) (e : T a u v) (ak : a < k) : ¬ T k v w := by
  intro f
  classical
  obtain ⟨g,bd,_⟩ := toCut e {a} (by simpa using ((unfold_T ..).mp e).1)
  have pa := bd a (by simp)
  obtain ⟨r,ra,_,mr⟩ := accumulates_at_later_start m.1 ak e f _ pa
  exact m.2 r ra mr

/-- If there is any old mark at u then the next position can receive
no old mark except the very first. It cannot receive one from u. -/
theorem next_only_first (o : Often b) (l : Lasts b z) (bu : b ≤ u)
    (uz : succ u < z) (kb : k < b) (e : T k u v) (m : First a b)
    (f : T p (succ u) w) : p = a := by
  have mk := l.mark kb bu ((lt_succ _).trans uz) e
  have ak : a ≤ k := le_of_not_gt (fun t => m.2 k t mk)
  have ma := downward o l bu ((lt_succ _).trans uz) ak kb m.1 e
  have ab := ((unfold_T ..).mp m.1).1
  rcases lt_trichotomy p a with pa|eq|ap
  · exact (m.2 p pa (l.mark (pa.trans ab) (bu.trans (le_succ _)) uz f)).elim
  · exact eq
  · exact (m.blocks ma ap f).elim

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.FirstRoof
