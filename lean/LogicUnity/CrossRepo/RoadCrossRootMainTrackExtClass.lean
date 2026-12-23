import LogicUnity.CrossRepo.RoadCrossRootMainTrackExt

/-!
# Families whose names are well-ordered, with `Least` and `Clean`

Let the names of F be the ordinals below L (`Reads`), with marks m₀ < m₁ < … . Every ordinal is below m₀, or mₙ + ρ with
ρ below the gap mₙ₊₁ − mₙ, or above all marks.

* `go m h`: mₙ + ρ goes to m_h(n) + ρ, all other ordinals stay.
* `Clean F`: a name that an arrow sends to a mark is a mark. This is an extra law; whether it follows from the others is not
  examined. Without it the arrows are still given by `go` (`go_room` in `RoadCrossRootMainTrackPair`); it is used only for
  the condition on the gaps.
* `classify`: **F has the weaker laws, `Least` and `Clean` iff all arrows are given by `go` and no arrow sends a mark to
  a mark with a smaller gap behind it** (and supports and fresh products are the ones that the laws prescribe).
* `rail_laws`: each such sequence of marks gives a family; `Rail.of_mono`: so does every sequence with gaps that do not
  decrease.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Ordinal

universe u v

/-! ### Marks among the ordinals -/

noncomputable def gap (m : ℕ → Ordinal.{v}) (n : ℕ) : Ordinal.{v} := m (n+1) - m n

open Classical in
/-- mₙ + ρ goes to m_h(n) + ρ, all other ordinals stay. -/
noncomputable def go (m : ℕ → Ordinal.{v}) (h : ℕ → ℕ) (x : Ordinal.{v}) : Ordinal.{v} :=
  if e : ∃ p : ℕ × Ordinal.{v}, p.2 < gap m p.1 ∧ x = m p.1 + p.2 then m (h e.choose.1) + e.choose.2 else x

section
variable {m : ℕ → Ordinal.{v}} (M : StrictMono m)
include M

theorem gap_next (n : ℕ) : m n + gap m n = m (n+1) := Ordinal.add_sub_cancel_of_le (M (Nat.lt_succ_self n)).le

theorem gap_pos (n : ℕ) : 0 < gap m n := by
  have := M (Nat.lt_succ_self n)
  rw [← gap_next M n] at this
  exact (lt_add_iff_pos_right _).mp this

theorem gap_lt {n : ℕ} {ρ : Ordinal.{v}} (l : ρ < gap m n) : m n + ρ < m (n+1) := by
  rw [← gap_next M n]; exact (add_lt_add_iff_left _).mpr l

theorem cell_inj {i j : ℕ} {ρ σ : Ordinal.{v}} (hρ : ρ < gap m i) (hσ : σ < gap m j) (e : m i + ρ = m j + σ) :
    i = j ∧ ρ = σ := by
  have le {i j : ℕ} {ρ σ : Ordinal.{v}} (hσ : σ < gap m j) (e : m i + ρ = m j + σ) : i ≤ j := by
    by_contra t
    have := M.monotone (show j + 1 ≤ i by omega)
    exact absurd (e ▸ this.trans le_self_add) (not_le.mpr (gap_lt M hσ))
  have k : i = j := le_antisymm (le hσ e) (le hρ e.symm)
  subst k
  exact ⟨rfl,add_right_injective _ e⟩

theorem cells (x : Ordinal.{v}) : x < m 0 ∨ (∃ n : ℕ, ∃ ρ < gap m n, x = m n + ρ) ∨ ∀ n, m n ≤ x := by
  classical
  by_cases h : ∃ n, x < m n
  · rcases Nat.eq_zero_or_pos (Nat.find h) with z|z
    · have := Nat.find_spec h; rw [z] at this; exact Or.inl this
    · obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero z.ne'
      have a := Nat.find_spec h
      rw [e] at a
      have b : m n ≤ x := not_lt.mp (Nat.find_min h (by omega))
      have s : m n + (x - m n) = x := Ordinal.add_sub_cancel_of_le b
      refine Or.inr (Or.inl ⟨n,x - m n,?_,s.symm⟩)
      rw [← s,Nat.succ_eq_add_one,← gap_next M n] at a
      exact (add_lt_add_iff_left _).mp a
  · push Not at h; exact Or.inr (Or.inr h)

variable {h : ℕ → ℕ}

theorem go_at {n : ℕ} {ρ : Ordinal.{v}} (l : ρ < gap m n) : go m h (m n + ρ) = m (h n) + ρ := by
  have e : ∃ p : ℕ × Ordinal.{v}, p.2 < gap m p.1 ∧ m n + ρ = m p.1 + p.2 := ⟨(n,ρ),l,rfl⟩
  have k := cell_inj M l e.choose_spec.1 e.choose_spec.2
  rw [go,dif_pos e,← k.1,← k.2]

theorem go_mark (n : ℕ) : go m h (m n) = m (h n) := by
  have := go_at M (h := h) (gap_pos M n)
  rwa [add_zero,add_zero] at this

theorem go_low {x : Ordinal.{v}} (l : x < m 0) : go m h x = x :=
  dif_neg fun ⟨p,_,e⟩ => absurd l (not_lt.mpr (e ▸ (M.monotone (Nat.zero_le p.1)).trans le_self_add))

theorem go_high {x : Ordinal.{v}} (l : ∀ n, m n ≤ x) : go m h x = x :=
  dif_neg fun ⟨p,k,e⟩ => absurd (l (p.1+1)) (not_le.mpr (e ▸ gap_lt M k))

/-- The blocks have room in the image. -/
def Room (m : ℕ → Ordinal.{v}) (h : ℕ → ℕ) : Prop := ∀ n, m (h n) + gap m n ≤ m (h (n+1))

/-- No mark goes to a mark with a smaller gap. -/
def Fit (m : ℕ → Ordinal.{v}) (h : ℕ → ℕ) : Prop := ∀ n, gap m n ≤ gap m (h n)

theorem Fit.room (f : Fit m h) (s : StrictMono h) : Room m h := fun n =>
  ((add_le_add_iff_left _).mpr (f n)).trans ((gap_next M _).le.trans (M.monotone (s (Nat.lt_succ_self n))))

theorem go_mono (r : Room m h) (s : StrictMono h) : StrictMono (go m h) := by
  intro a b l
  rcases cells M a with ka|⟨i,ρ,ka,rfl⟩|ka <;> rcases cells M b with kb|⟨j,σ,kb,rfl⟩|kb
  · rwa [go_low M ka,go_low M kb]
  · rw [go_low M ka,go_at M kb]; exact ka.trans_le ((M.monotone (Nat.zero_le _)).trans le_self_add)
  · rwa [go_low M ka,go_high M kb]
  · exact absurd (l.trans kb) (not_lt.mpr ((M.monotone (Nat.zero_le _)).trans le_self_add))
  · rw [go_at M ka,go_at M kb]
    have ij : i ≤ j := by
      by_contra t
      exact absurd (((M.monotone (show j + 1 ≤ i by omega)).trans le_self_add).trans_lt l) (not_lt.mpr (gap_lt M kb).le)
    rcases ij.lt_or_eq with q|rfl
    · refine (((add_lt_add_iff_left _).mpr ka).trans_le (r i)).trans_le ?_
      exact (M.monotone (s.monotone (Nat.succ_le_of_lt q))).trans le_self_add
    · exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mp l)
  · rw [go_at M ka,go_high M kb]
    exact (((add_lt_add_iff_left _).mpr ka).trans_le (r i)).trans_le (kb _)
  · exact absurd (l.trans kb) (not_lt.mpr (ka 0))
  · exact absurd (l.trans (gap_lt M kb)) (not_lt.mpr (ka _))
  · rwa [go_high M ka,go_high M kb]

theorem go_comp {k : ℕ → ℕ} (f : Fit m k) (x : Ordinal.{v}) : go m h (go m k x) = go m (h ∘ k) x := by
  rcases cells M x with l|⟨n,ρ,l,rfl⟩|l
  · rw [go_low M l,go_low M l,go_low M l]
  · rw [go_at M l,go_at M (l.trans_le (f n)),go_at M l]; rfl
  · rw [go_high M l,go_high M l,go_high M l]

/-- `go` is nowhere above a strictly increasing map with its values on the marks. -/
theorem go_least {L : Ordinal.{v}} (hL : ∀ n, m n < L) {g : Ordinal.{v} → Ordinal.{v}}
    (r : ∀ a < L, ∀ b < L, a < b → g a < g b) (e : ∀ n, g (m n) = m (h n)) {x : Ordinal.{v}} (l : x < L) :
    go m h x ≤ g x := by
  have up : ∀ x < L, x ≤ g x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro l
      refine le_of_forall_lt fun c hc => (ih c hc (hc.trans l)).trans_lt (r c (hc.trans l) x l hc)
  rcases cells M x with k|⟨n,ρ,k,rfl⟩|k
  · rw [go_low M k]; exact up x l
  · rw [go_at M k]
    clear k
    induction ρ using WellFoundedLT.induction with
    | ind ρ ih =>
      refine le_of_forall_lt fun c hc => ?_
      rcases lt_or_ge c (m (h n)) with q|q
      · refine (q.trans_le (e n).symm.le).trans_le ?_
        rcases (le_self_add : m n ≤ m n + ρ).lt_or_eq with t|t
        · exact (r _ (hL n) _ l t).le
        · rw [← t]
      · have s : m (h n) + (c - m (h n)) = c := Ordinal.add_sub_cancel_of_le q
        rw [← s] at hc ⊢
        have q' := (add_lt_add_iff_left _).mp hc
        have t : m n + (c - m (h n)) < m n + ρ := (add_lt_add_iff_left _).mpr q'
        exact (ih _ q' (t.trans l)).trans_lt (r _ (t.trans l) _ l t)
  · rw [go_high M k]; exact up x l

end

/-! ### The classification -/

variable {H : Leveled} {F : Family.{u}} {val : F.Name → Ordinal.{v}} {L : Ordinal.{v}}

/-- The names of F are the ordinals below L. -/
structure Reads (F : Family.{u}) (L : Ordinal.{v}) (val : F.Name → Ordinal.{v}) : Prop where
  same : ∀ x y, F.same x y ↔ val x = val y
  below : ∀ x y, F.below x y ↔ val x < val y
  lt : ∀ x, val x < L
  onto : ∀ a < L, ∃ x, val x = a

/-- A name that an arrow sends to a mark is a mark. -/
def Clean (F : Family.{u}) : Prop := ∀ f, F.Arrow f → ∀ x, F.Marked (f x) → F.Marked x

/-- Marks below L such that no arrow sends a mark to a mark with a smaller gap. -/
structure Rail (H : Leveled) (L : Ordinal.{v}) (m : ℕ → Ordinal.{v}) : Prop where
  mono : StrictMono m
  lt : ∀ n, m n < L
  act : ∀ c, Fit m (point H c)
  skip : ∀ i, Fit m (slot H i)

/-- Gaps that do not decrease are enough. -/
theorem Rail.of_mono {m : ℕ → Ordinal.{v}} (M : StrictMono m) (l : ∀ n, m n < L) (g : Monotone (gap m)) : Rail H L m :=
  ⟨M,l,fun c _ => g (point_mono c).le_apply,fun i _ => g (slot_mono H i).le_apply⟩

/-- The arrow f moves the marks as h does. -/
def Drives (F : Family.{u}) (f : F.Name → F.Name) (h : ℕ → ℕ) : Prop := ∀ n, F.same (f (F.mark n)) (F.mark (h n))

theorem go_core (R : Reads F L val) (T : Frame H F) {f : F.Name → F.Name} (a : F.Arrow f) {h : ℕ → ℕ} (s : StrictMono h)
    (e : Drives F f h) (l : F.LeastOn F.Marked f) (cl : ∀ x, F.Marked (f x) → F.Marked x) :
    (∀ x, val (f x) = go (fun n => val (F.mark n)) h (val x)) ∧ Fit (fun n => val (F.mark n)) h := by
  set m : ℕ → Ordinal.{v} := fun n => val (F.mark n) with hm
  have M : StrictMono m := fun a b l => (R.below _ _).mp ((T.mark_below a b).mpr l)
  choose nm hnm using R.onto
  let g : Ordinal.{v} → Ordinal.{v} := fun a => if q : a < L then val (f (nm a q)) else 0
  have gv (x : F.Name) : g (val x) = val (f x) := by
    have q := R.lt x
    change (if q : val x < L then val (f (nm (val x) q)) else 0) = _
    rw [dif_pos q]
    exact (R.same _ _).mp (T.arrow_same a ((R.same _ _).mpr (hnm _ q)))
  have gm : ∀ a < L, ∀ b < L, a < b → g a < g b := by
    intro x hx y hy q
    rw [← hnm x hx,← hnm y hy,gv,gv]
    refine (R.below _ _).mp (T.rises a _ _ ((R.below _ _).mpr ?_))
    rwa [hnm,hnm]
  have ge (n : ℕ) : g (m n) = m (h n) := (gv _).trans ((R.same _ _).mp (e n))
  have low (x : F.Name) : go m h (val x) ≤ val (f x) := by
    rw [← gv]; exact go_least M (fun n => R.lt _) gm ge (R.lt x)
  have room : Room m h := by
    intro n
    by_contra t
    rw [not_le] at t
    have k := (M (s (Nat.lt_succ_self n))).le
    have q : m (h n) + (m (h (n+1)) - m (h n)) = m (h (n+1)) := Ordinal.add_sub_cancel_of_le k
    rw [← q] at t
    have t' := (add_lt_add_iff_left _).mp t
    have b := gap_lt M t'
    obtain ⟨x,hx⟩ := R.onto _ (b.trans (R.lt (F.mark (n+1))))
    have c := low x
    rw [hx,go_at M t',q,← ge (n+1),← gv,hx] at c
    exact absurd (gm _ (b.trans (R.lt _)) _ (R.lt (F.mark (n+1))) b) (not_lt.mpr c)
  have gs := go_mono M room s
  have eq (x : F.Name) : val (f x) = go m h (val x) := by
    refine le_antisymm ?_ (low x)
    let k : F.Name → F.Name := fun x => nm (go m h (val x)) ((low x).trans_lt (R.lt _))
    have kv (x) : val (k x) = go m h (val x) := hnm _ _
    have := l k (fun x y q => (R.below _ _).mpr (by rw [kv,kv]; exact gs ((R.below _ _).mp q))) (by
      rintro x ⟨n,q⟩
      refine (R.same _ _).mpr ?_
      rw [kv,(R.same _ _).mp q,(R.same _ _).mp (T.arrow_same a q)]
      exact (go_mark M n).trans ((R.same _ _).mp (e n)).symm) x
    rw [R.below,kv] at this
    exact not_lt.mp this
  refine ⟨eq,fun n => ?_⟩
  by_contra t
  rw [not_le] at t
  have b := gap_lt M t
  obtain ⟨x,hx⟩ := R.onto _ (b.trans (R.lt (F.mark (n+1))))
  obtain ⟨j,q⟩ := cl x ⟨h n + 1,(R.same _ _).mpr (by rw [eq,hx,go_at M t]; exact gap_next M _)⟩
  have q' := (R.same _ _).mp q
  rw [hx] at q'
  have p : m n < m j := by
    rw [← show m n + gap m (h n) = m j from q']; exact lt_add_of_pos_right _ (gap_pos M _)
  have p' : m j < m (n+1) := by rw [← show m n + gap m (h n) = m j from q']; exact b
  have := M.lt_iff_lt.mp p
  have := M.lt_iff_lt.mp p'
  omega

/-- The arrows given by `go` are least. -/
theorem go_leastOn (R : Reads F L val) (T : Frame H F) {f : F.Name → F.Name} {h : ℕ → ℕ} (s : StrictMono h)
    (ft : Fit (fun n => val (F.mark n)) h) (e : ∀ x, val (f x) = go (fun n => val (F.mark n)) h (val x)) :
    F.LeastOn F.Marked f := by
  set m : ℕ → Ordinal.{v} := fun n => val (F.mark n) with hm
  have M : StrictMono m := fun a b l => (R.below _ _).mp ((T.mark_below a b).mpr l)
  have gs := go_mono M (Fit.room M ft s) s
  refine least_of_cover T (InvImage.wf val wellFounded_lt) fun x p y l => ?_
  rw [R.below,e] at l
  rcases cells M (val x) with k|⟨n,ρ,k,q⟩|k
  · rw [go_low M k] at l
    exact ⟨y,(R.below _ _).mpr l,Or.inr l,by rw [R.below,e]; exact not_lt.mpr gs.le_apply⟩
  · rw [q,go_at M k] at l
    have pos : 0 < ρ := by
      rcases eq_or_ne ρ 0 with rfl|z
      · exact (p ⟨n,(R.same _ _).mpr (by rw [q,add_zero])⟩).elim
      · exact pos_iff_ne_zero.mpr z
    rcases lt_or_ge (val y) (m (h n)) with t|t
    · refine ⟨F.mark n,(R.below _ _).mpr ?_,Or.inl ⟨n,T.equiv.refl _⟩,?_⟩
      · rw [q]; exact lt_add_of_pos_right _ pos
      · rw [R.below,e,show val (F.mark n) = m n from rfl,go_mark M]; exact not_lt.mpr t.le
    · have w : m (h n) + (val y - m (h n)) = val y := Ordinal.add_sub_cancel_of_le t
      rw [← w] at l
      have l' := (add_lt_add_iff_left _).mp l
      have b : m n + (val y - m (h n)) < val x := by rw [q]; exact (add_lt_add_iff_left _).mpr l'
      obtain ⟨z,hz⟩ := R.onto _ (b.trans (R.lt x))
      refine ⟨z,(R.below _ _).mpr (hz ▸ b),Or.inr (show val z < val x from hz ▸ b),?_⟩
      rw [R.below,e,hz,go_at M (l'.trans k),w]
      exact lt_irrefl _
  · rw [go_high M k] at l
    exact ⟨y,(R.below _ _).mpr l,Or.inr l,by rw [R.below,e]; exact not_lt.mpr gs.le_apply⟩

theorem go_clean (R : Reads F L val) (T : Frame H F) {f : F.Name → F.Name} {h : ℕ → ℕ}
    (ft : Fit (fun n => val (F.mark n)) h) (e : ∀ x, val (f x) = go (fun n => val (F.mark n)) h (val x)) (x : F.Name)
    (hx : F.Marked (f x)) : F.Marked x := by
  set m : ℕ → Ordinal.{v} := fun n => val (F.mark n) with hm
  have M : StrictMono m := fun a b l => (R.below _ _).mp ((T.mark_below a b).mpr l)
  obtain ⟨j,q⟩ := hx
  have q' : go m h (val x) = m j := (e x).symm.trans ((R.same _ _).mp q)
  rcases cells M (val x) with k|⟨n,ρ,k,w⟩|k
  · rw [go_low M k] at q'
    exact absurd (q' ▸ k) (not_lt.mpr (M.monotone (Nat.zero_le j)))
  · rw [w,go_at M k,← add_zero (m j)] at q'
    have z := (cell_inj M (k.trans_le (ft n)) (gap_pos M j) q').2
    exact ⟨n,(R.same _ _).mpr (by rw [w,z,add_zero])⟩
  · rw [go_high M k] at q'
    exact absurd (q' ▸ k (j+1)) (not_le.mpr (M (Nat.lt_succ_self j)))

/-- **The classification.** Let the names of F be the ordinals below L. Then F has the weaker laws, `Least` and `Clean` iff
the marks form a `Rail`, all arrows are given by `go`, and supports and fresh products are as the laws prescribe. -/
theorem classify (R : Reads F L val) : (Frame H F ∧ Least F ∧ Clean F) ↔
    Rail H L (fun n => val (F.mark n)) ∧
    (∀ c x, val (F.act c x) = go (fun n => val (F.mark n)) (point H c) (val x)) ∧
    (∀ i x, val (F.skip i x) = go (fun n => val (F.mark n)) (slot H i) (val x)) ∧
    (∀ x i, i ∈ F.supp x ↔ ¬ F.same (F.skip i x) (F.skip (i+1) x)) ∧
    ∀ x y z, F.fresh x y z ↔ (¬ F.below y x ∧ F.same z x) ∨ (F.below y x ∧ F.same z y) := by
  constructor
  · rintro ⟨T,l,cl⟩
    have a (c : Code) := go_core R T (Or.inl ⟨c,rfl⟩) (point_mono c) (T.mark_act c) (l _ (Or.inl ⟨c,rfl⟩))
      (cl _ (Or.inl ⟨c,rfl⟩))
    have b (i : ℕ) := go_core R T (Or.inr ⟨i,rfl⟩) (slot_mono H i) (T.mark_skip i) (l _ (Or.inr ⟨i,rfl⟩))
      (cl _ (Or.inr ⟨i,rfl⟩))
    exact ⟨⟨fun a b l => (R.below _ _).mp ((T.mark_below a b).mpr l),fun n => R.lt _,fun c => (a c).2,fun i => (b i).2⟩,
      fun c => (a c).1,fun i => (b i).1,T.supp_iff,T.fresh_iff⟩
  · rintro ⟨K,a,b,su,fr⟩
    set m : ℕ → Ordinal.{v} := fun n => val (F.mark n) with hm
    have M := K.mono
    have ga (c : Code) := go_mono M (Fit.room M (K.act c) (point_mono c)) (point_mono c)
    have gb (i : ℕ) := go_mono M (Fit.room M (K.skip i) (slot_mono H i)) (slot_mono H i)
    have T : Frame H F := {
      equiv := ⟨fun x => (R.same x x).mpr rfl,fun h => (R.same _ _).mpr ((R.same _ _).mp h).symm,
        fun h k => (R.same _ _).mpr (((R.same _ _).mp h).trans ((R.same _ _).mp k))⟩
      act_same := fun c x y h => (R.same _ _).mpr (by rw [a,a,(R.same _ _).mp h])
      skip_same := fun i x y h => (R.same _ _).mpr (by rw [b,b,(R.same _ _).mp h])
      below_same := fun h k l => (R.below _ _).mpr (by
        rw [← (R.same _ _).mp h,← (R.same _ _).mp k]; exact (R.below _ _).mp l)
      apart := fun h l => ((R.below _ _).mp l).ne ((R.same _ _).mp h)
      linear := fun x y => by rw [R.below,R.same,R.below]; exact lt_trichotomy _ _
      below_trans := fun h k => (R.below _ _).mpr (((R.below _ _).mp h).trans ((R.below _ _).mp k))
      mark_below := fun i j => (R.below _ _).trans M.lt_iff_lt
      mark_act := fun c n => (R.same _ _).mpr ((a c _).trans (go_mark M n))
      mark_skip := fun i n => (R.same _ _).mpr ((b i _).trans (go_mark M n))
      act_below := fun c x y => by rw [R.below,R.below,a,a]; exact (ga c).lt_iff_lt
      skip_below := fun i x y => by rw [R.below,R.below,b,b]; exact (gb i).lt_iff_lt
      faces := fun {i j} l x => (R.same _ _).mpr (by
        rw [b,b,b,b,go_comp M (K.skip _),go_comp M (K.skip _)]
        congr 1
        exact funext fun n => (points_laws H).faces l n)
      reuse := fun i c x => (R.same _ _).mpr (by
        rw [b,a,a,b,go_comp M (K.act _),go_comp M (K.skip _)]
        congr 1
        exact funext fun n => (points_laws H).reuse i c n)
      supp_iff := su
      fresh_iff := fr }
    refine ⟨T,?_,?_⟩
    · rintro f (⟨c,rfl⟩|⟨i,rfl⟩)
      · exact go_leastOn R T (point_mono c) (K.act c) (a c)
      · exact go_leastOn R T (slot_mono H i) (K.skip i) (b i)
    · rintro f (⟨c,rfl⟩|⟨i,rfl⟩)
      · exact go_clean R T (K.act c) (a c)
      · exact go_clean R T (K.skip i) (b i)

/-- The family of a rail. -/
noncomputable def rail {m : ℕ → Ordinal.{v}} (K : Rail H L m) : Family.{v+1} where
  Name := {x : Ordinal.{v} // x < L}
  same := Eq
  below x y := x.val < y.val
  act c x := ⟨go m (point H c) x.val,by
    have M := K.mono
    rcases cells M x.val with l|⟨n,ρ,l,e⟩|l
    · rw [go_low M l]; exact x.property
    · rw [e,go_at M l]; exact (gap_lt M (l.trans_le (K.act c n))).trans (K.lt _)
    · rw [go_high M l]; exact x.property⟩
  skip i x := ⟨go m (slot H i) x.val,by
    have M := K.mono
    rcases cells M x.val with l|⟨n,ρ,l,e⟩|l
    · rw [go_low M l]; exact x.property
    · rw [e,go_at M l]; exact (gap_lt M (l.trans_le (K.skip i n))).trans (K.lt _)
    · rw [go_high M l]; exact x.property⟩
  mark n := ⟨m n,K.lt n⟩
  supp x := {i | go m (slot H i) x.val ≠ go m (slot H (i+1)) x.val}
  fresh x y z := (¬ y.val < x.val ∧ z = x) ∨ (y.val < x.val ∧ z = y)

/-- **Each rail gives a family with the new laws.** -/
theorem rail_laws {m : ℕ → Ordinal.{v}} (K : Rail H L m) : Reads (rail K) L Subtype.val ∧
    Frame H (rail K) ∧ Least (rail K) ∧ Clean (rail K) := by
  have R : Reads (rail K) L Subtype.val :=
    ⟨fun _ _ => Subtype.ext_iff,fun _ _ => Iff.rfl,fun x => x.property,fun a l => ⟨⟨a,l⟩,rfl⟩⟩
  exact ⟨R,(classify R).mpr ⟨K,fun _ _ => rfl,fun _ _ => rfl,fun x i => not_congr
    (Subtype.ext_iff (a1 := (rail K).skip i x) (a2 := (rail K).skip (i+1) x)).symm,fun _ _ _ => Iff.rfl⟩⟩

end LogicUnity.CrossRepo.MainTrack
