import LogicUnity.CrossRepo.RoadFootRankUp
import LogicUnity.CrossRepo.RoadFootSwallow
import LogicUnity.CrossRepo.RoadFootRankTable

/-!
# Several kinds with bounds from 2 on, and bounds 0 and 1 directly below the greatest kind

Kinds 1, …, t. The kinds 1, …, l have bounds of at least 2 or none, the kinds l + 1, …, t − 1 the bounds 0 or 1 in any order, kind `t` a bound of
at least 2 or none. Theorem `start_eq`: the word 0 (t + 2) has the size of F nested l + 1 times more. So the bounds 0 and 1 do not count
(`same`). The two smallest cases are `none_zero_none` and `two_one_none`: the word 0 5, F nested three times in all. From above (`start_le`)
the kinds 1, …, l and `t` may have any bounds; from below this is `RoadFootRankTable.below`.

The target is lane D's: all levels of the nested collapse seen from the top (`RoadFootRankUp.Fl`). There the order is one of terms.
* `Ph W Y`: the row `W` is dominated by the term `Y`. For `W = P j(X)`, `j > l`: `Y` is at least M ⊕ ω^E, where the same `M` dominates `P` and `X`.
* `Ex k X E`: `E` dominates `X` as contents of a point of kind `k`. For `k ≤ l`: `E` dominates the row, or `E` holds the collapse, to a level
  between k and l, of a term that does (`Lw`). The second is for leaves that a bound stops early.
* `Le q`: no greater, and the points that occur are covered; from level `q` on it is enough that they lie below the collapse.
* `Fa q z`: smaller, and the points that occur are covered by the old ones and by those of `z`.
-/

namespace LogicUnity.CrossRepo.RoadFootMix
open RoadFootReachMono RoadFootReachMono.F RoadFootReachEnds RoadFootReachCount Relation Ordinal LogicUnity.FoothillSystems
open RoadFootTwoAll (start start_step)
open RoadFootRankUp (Fl ex_fl)

section terms
variable {l : ℕ} {E T : Type} [LinearOrder E] [LinearOrder T] {K : Col (Fn (l + 1)).D (Fin 2) E} (N : Fl K T)
abbrev o : T := N.ι 0
abbrev o1 : T := N.ι 1
theorem oo : o N < o1 N := N.ι_lt (by decide)
/-- Values: terms with a first argument above the least point. -/
def B : Type := {q : T // ∃ y w h, o N < y ∧ q = N.c y w h}
/-- Entries. -/
def G : Type := {s : T // o N < s ∧ ∀ x h, s ≠ N.c (o N) x h}
variable {N}
theorem B.pt (b : B N) (x) : N.ι x < b.1 := by
  obtain ⟨_, y, w, h, _, rfl⟩ := b; have := N.B4 (y := x) h le_rfl; rwa [N.dm] at this
theorem B.ds {j k} (b : B N) (q) (hj : j < k) (hk : k ≤ l + 1) : N.d j q < N.d k b.1 := by
  obtain ⟨_, y, w, h, _, rfl⟩ := b; exact N.A3 h hj hk
theorem B.dpt {k} (b : B N) (x) (hk : k ≤ l + 1) : N.ι x < N.d k b.1 := by
  obtain ⟨_, y, w, h, _, rfl⟩ := b; exact N.B4 h hk
theorem cne {x y w} (h : o N < x) (h' : y < w) (g : o N < y) : N.c y w h' ≠ N.c (o N) x h := fun e =>
  (N.c_lt h h' (.inl g) (e ▸ N.lt_c h)).ne e.symm
def B.g (b : B N) : G N := ⟨b.1, b.pt 0, fun x h => by obtain ⟨_, y, w, h', g, rfl⟩ := b; exact cne h h' g⟩
/-- The entry of a child of kind `j` with contents `b`. -/
def dG (j : ℕ) (b : B N) : G N := ⟨N.d (min j (l + 1)) b.1, b.dpt 0 (min_le_right _ _), fun x h => by
  rcases Nat.lt_or_ge j (l + 1) with q | q
  · have := N.A3 (j := min j (l + 1)) (q := b.1) h (by omega) (le_refl (l + 1))
    rw [N.dm] at this; exact this.ne
  · rw [min_eq_right q, N.dm]; exact b.g.2.2 x h⟩
theorem dG_lo {j} (b : B N) (h : j ≤ l) : (dG j b).1 = N.d j b.1 := congrArg (N.d · b.1) (min_eq_left (by omega))
theorem dG_hi {j} (b : B N) (h : l < j) : dG j b = b.g := Subtype.ext ((congrArg (N.d · b.1) (min_eq_right (by omega))).trans (N.dm _))
def oG : G N := ⟨o1 N, oo N, fun x h => by have := N.B4 (y := 1) h le_rfl; rw [N.dm] at this; exact this.ne⟩

def up (x : B N) : T := N.c (o N) x.1 (x.pt 0)
theorem up_mono {x y : B N} (h : x.1 < y.1) : up x < up y := N.c_lt _ _ (.inr ⟨rfl, h⟩) (h.trans (N.lt_c _))
def aq (x : B N) (s : G N) : T := if h : up x < s.1 then N.c (up x) s.1 h else N.c s.1 (up x) (lt_of_le_of_ne (not_lt.1 h) (s.2.2 _ _))
theorem aq_gt (x : B N) (s : G N) : s.1 < aq x s ∧ x.1 < aq x s := by
  have hx : x.1 < up x := N.lt_c _
  unfold aq; split_ifs with h
  · exact ⟨N.lt_c h, hx.trans (h.trans (N.lt_c h))⟩
  · exact ⟨(lt_of_le_of_ne (not_lt.1 h) (s.2.2 _ _)).trans (N.lt_c _), hx.trans (N.lt_c _)⟩
/-- `x` and an entry behind it: like x + ω^s, but all parts are kept. -/
def A (x : B N) (s : G N) : B N := ⟨N.c s.1 (aq x s) (aq_gt x s).1, _, _, _, s.2.1, rfl⟩
theorem lt_A (x : B N) (s : G N) : x.1 < (A x s).1 := (aq_gt x s).2.trans (N.lt_c _)
theorem s_lt_A (x : B N) (s : G N) : s.1 < (A x s).1 := (aq_gt x s).1.trans (N.lt_c _)
theorem A_lt {x x' : B N} {s s' : G N} (h : s.1 < s'.1) (k : x.1 < (A x' s').1) : (A x s).1 < (A x' s').1 := by
  have hs : s.1 < (A x' s').1 := h.trans (s_lt_A _ _)
  refine N.c_lt _ _ (.inl h) ?_
  change aq x s < (A x' s').1
  unfold aq; split_ifs with q
  · exact N.c_lt _ _ (.inl (q.trans h)) hs
  · exact N.c_lt _ _ (.inl h) (N.c_lt _ _ (.inl s'.2.1) k)
theorem A_lt' {x x' : B N} (s : G N) (h : x.1 < x'.1) : (A x s).1 < (A x' s).1 := by
  have u := up_mono h
  have : aq x s < aq x' s := by
    have k : up x' < aq x' s := by unfold aq; split_ifs with q; exacts [q.trans (N.lt_c _), N.lt_c _]
    have k' : s.1 < aq x' s := (aq_gt x' s).1
    unfold aq at k k' ⊢
    split_ifs at k k' ⊢ with q q'
    · exact N.c_lt _ _ (.inl u) k'
    · exact N.c_lt _ _ (.inl q) k'
    · exact absurd (u.trans ‹_›) q
    · exact N.c_lt _ _ (.inr ⟨rfl, u⟩) (u.trans k)
  exact N.c_lt _ _ (.inr ⟨rfl, this⟩) (this.trans (N.lt_c _))
theorem A_le {x x' : B N} {s s' : G N} (h : x.1 ≤ x'.1) (k : s.1 ≤ s'.1) : (A x s).1 ≤ (A x' s').1 := by
  rcases k.lt_or_eq with k | k
  · exact (A_lt k (h.trans_lt (lt_A _ _))).le
  · obtain rfl := Subtype.ext k
    rcases h.lt_or_eq with h | h
    · exact (A_lt' _ h).le
    · obtain rfl := Subtype.ext h; exact le_rfl

/-! ### The points that occur -/
variable (N) in
/-- `e` lies below a point of level `j` that occurs in `q`. -/
def Cv (q : T) (j : ℕ) (e : T) : Prop := (∃ e', N.P j e' q ∧ e ≤ e') ∨ e ≤ o1 N
theorem Cv.of {q j e} (h : N.P j e q) : Cv N q j e := .inl ⟨e, h, le_rfl⟩
theorem Cv.dn {q j e e'} (h : Cv N q j e') (l : e ≤ e') : Cv N q j e := h.imp (fun ⟨x, a, b⟩ => ⟨x, a, l.trans b⟩) l.trans
theorem Cv.lt {b : B N} {j e} (h : Cv N b.1 j e) (hj : j < l + 1) : e < N.d j b.1 := by
  rcases h with ⟨e', a, b⟩ | h
  · exact b.trans_lt (N.A1 hj a)
  · exact h.trans_lt (b.dpt 1 hj.le)
theorem par_A {x : B N} {s : G N} {j e} (hj : j < l + 1) (h : N.P j e (A x s).1) : N.P j e x.1 ∨ N.P j e s.1 ∨ e ≤ o1 N := by
  have ho : N.P j e (o N) → e ≤ o1 N := fun h => ((N.B5 hj).1 h).le.trans (oo N).le
  have hu : N.P j e (up x) → N.P j e x.1 ∨ e ≤ o1 N := fun h => ((N.A5 _ hj).1 h).symm.imp_right ho
  rcases (N.A5 _ hj).1 h with h | h
  · exact .inr (.inl h)
  · unfold aq at h; split_ifs at h
    · rcases (N.A5 _ hj).1 h with h | h
      · exact (hu h).imp_right .inr
      · exact .inr (.inl h)
    · rcases (N.A5 _ hj).1 h with h | h
      · exact .inr (.inl h)
      · exact (hu h).imp_right .inr
theorem par_A' {x : B N} {s : G N} {j e} (hj : j < l + 1) (h : N.P j e x.1 ∨ N.P j e s.1) : N.P j e (A x s).1 := by
  refine (N.A5 _ hj).2 (h.symm.imp_right fun h => ?_)
  have hu : N.P j e (up x) := (N.A5 _ hj).2 (.inr h)
  unfold aq; split_ifs
  · exact (N.A5 _ hj).2 (.inl hu)
  · exact (N.A5 _ hj).2 (.inr hu)
theorem Cv.lf {x : B N} {s : G N} {j e} (hj : j < l + 1) (h : Cv N x.1 j e) : Cv N (A x s).1 j e :=
  h.imp_left fun ⟨e', a, b⟩ => ⟨e', par_A' hj (.inl a), b⟩
theorem Cv.rt {x : B N} {s : G N} {j e} (hj : j < l + 1) (h : Cv N s.1 j e) : Cv N (A x s).1 j e :=
  h.imp_left fun ⟨e', a, b⟩ => ⟨e', par_A' hj (.inr a), b⟩
theorem cv_o {j e} (hj : j < l + 1) (h : Cv N (oG (N := N)).1 j e) : e ≤ o1 N := by
  rcases h with ⟨e', a, b⟩ | h
  · exact b.trans ((N.B5 hj).1 a).le
  · exact h
/-- Points of an entry `dG j b`, `j ≤ l`. -/
theorem cv_d {j k e} {b : B N} (hk : k ≤ l) (hj : j < l + 1) (h : Cv N (dG k b).1 j e) : (k ≤ j ∧ e ≤ N.d k b.1) ∨ (j < k ∧ Cv N b.1 j e) ∨ e ≤ o1 N := by
  rw [dG_lo b hk] at h
  rcases h with ⟨e', a, b⟩ | h
  · rcases le_or_gt k j with q | q
    · exact .inl ⟨q, b.trans ((N.A4 q hj).1 a).le⟩
    · exact .inr (.inl ⟨q, .inl ⟨e', (N.A4' q (by omega)).1 a, b⟩⟩)
  · exact .inr (.inr h)
theorem cv_d1 {j k e} {b : B N} (hk : k ≤ l) (hj : j < l + 1) (q : k ≤ j) (h : e ≤ N.d k b.1) : Cv N (dG k b).1 j e :=
  .inl ⟨_, by rw [dG_lo b hk]; exact (N.A4 q hj).2 rfl, h⟩
theorem cv_d2 {j k e} {b : B N} (hk : k ≤ l) (q : j < k) (h : Cv N b.1 j e) : Cv N (dG k b).1 j e :=
  h.imp_left fun ⟨e', a, b⟩ => ⟨e', by rw [dG_lo _ hk]; exact (N.A4' q (by omega)).2 a, b⟩

def Le (q : ℕ) (x y : B N) : Prop := x.1 ≤ y.1 ∧ ∀ j < l + 1, ∀ e, N.P j e x.1 → Cv N y.1 j e ∨ q ≤ j ∧ e < N.d j y.1
def Fa (q : ℕ) (z : G N) (x y : B N) : Prop :=
  x.1 < y.1 ∧ ∀ j < l + 1, ∀ e, N.P j e x.1 → Cv N y.1 j e ∨ Cv N z.1 j e ∨ q ≤ j ∧ e < N.d j y.1
theorem Le.refl {q} (x : B N) : Le q x x := ⟨le_rfl, fun _ _ _ h => .inl (.of h)⟩
theorem Le.dm {q j} {x y : B N} (h : Le q x y) (hj : q ≤ j) (hj' : j ≤ l + 1) : N.d j x.1 ≤ N.d j y.1 := by
  rcases h.1.lt_or_eq with g | g
  · refine (N.A2 hj' g fun j' a b e he => ?_).le
    rcases h.2 j' b e he with h | h
    · exact h.lt b
    · exact h.2
  · rw [g]
theorem Le.cv {q} {x y : B N} (h : Le q x y) {j e} (hj : j < l + 1) (c : Cv N x.1 j e) : Cv N y.1 j e ∨ q ≤ j ∧ e < N.d j y.1 := by
  rcases c with ⟨e', a, b⟩ | c
  · exact (h.2 j hj e' a).imp (fun h => h.dn b) fun h => ⟨h.1, b.trans_lt h.2⟩
  · exact .inl (.inr c)
theorem Le.trans {q} {x y w : B N} (h : Le q x y) (h' : Le q y w) : Le q x w := ⟨h.1.trans h'.1, fun j hj e he => by
  rcases h.2 j hj e he with a | a
  · exact h'.cv hj a
  · exact .inr ⟨a.1, a.2.trans_le (h'.dm a.1 hj.le)⟩⟩
theorem Le.wk {q q'} {x y : B N} (h : Le q x y) (l : q' ≤ q) : Le q' x y := ⟨h.1, fun j hj e he => (h.2 j hj e he).imp_right fun h => ⟨l.trans h.1, h.2⟩⟩
theorem le_A {q} (x : B N) (s) : Le q x (A x s) := ⟨(lt_A x s).le, fun _ hj _ h => .inl ((Cv.of h).lf hj)⟩
theorem le_g {q} (x b : B N) : Le q b (A x b.g) := ⟨(s_lt_A x b.g).le, fun _ hj _ h => .inl ((Cv.of h).rt hj)⟩
theorem Fa.le {q z} {x y w : B N} (h : Fa q z x y) (h' : Le q y w) : Fa q z x w := ⟨h.1.trans_le h'.1, fun j hj e he => by
  rcases h.2 j hj e he with a | a | a
  · exact (h'.cv hj a).imp_right .inr
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨a.1, a.2.trans_le (h'.dm a.1 hj.le)⟩)⟩
theorem Fa.wk {q q' z} {x y : B N} (h : Fa q z x y) (l : q' ≤ q) : Fa q' z x y :=
  ⟨h.1, fun j hj e he => (h.2 j hj e he).imp_right (Or.imp_right fun h => ⟨l.trans h.1, h.2⟩)⟩
theorem Fa.o {q z} {x y : B N} (h : Fa q oG x y) : Fa q z x y :=
  ⟨h.1, fun j hj e he => (h.2 j hj e he).elim .inl (Or.elim · (fun h => .inl (.inr (cv_o hj h))) fun h => .inr (.inr h))⟩
/-- What `z` holds is bounded by `y`. -/
def Gq (q : ℕ) (z : G N) (y : B N) : Prop := ∀ j < l + 1, ∀ e, Cv N z.1 j e → Cv N y.1 j e ∨ q ≤ j ∧ e < N.d j y.1
theorem Fa.shut {q q' z} {x y : B N} (h : Fa q z x y) (g : Gq q' z y) (l : q' ≤ q) : Fa q' oG x y := ⟨h.1, fun j hj e he => by
  rcases h.2 j hj e he with a | a | a
  · exact .inl a
  · exact (g j hj e a).imp_right .inr
  · exact .inr (.inr ⟨l.trans a.1, a.2⟩)⟩
theorem Fa.toLe {q} {x y : B N} (h : Fa q oG x y) : Le q x y :=
  ⟨h.1.le, fun j hj e he => (h.2 j hj e he).elim .inl (Or.elim · (fun h => .inl (.inr (cv_o hj h))) .inr)⟩
theorem Fa.join {q z} {x y : B N} (h : Fa q z x y) : Le q x (A y z) := ⟨(h.1.trans (lt_A _ _)).le, fun j hj e he => by
  rcases h.2 j hj e he with a | a | a
  · exact .inl (a.lf hj)
  · exact .inl (a.rt hj)
  · exact .inr ⟨a.1, a.2.trans_le ((le_A (q := q) y z).dm a.1 hj.le)⟩⟩
theorem Gq.le {q q' z} {x y : B N} (h : Gq q z x) (h' : Le q' x y) (l : q ≤ q') : Gq q z y := fun j hj e he => by
  rcases h j hj e he with a | a
  · exact (h'.cv hj a).imp_right fun h => ⟨l.trans h.1, h.2⟩
  · exact .inr ⟨a.1, a.2.trans_le ((h'.wk l).dm a.1 hj.le)⟩
theorem Fa.mk' {q z} {x y : B N} {s s' : G N} (h : s'.1 < s.1) (k : x.1 < (A y s).1)
    (hx : ∀ j < l + 1, ∀ e, N.P j e x.1 → Cv N (A y s).1 j e ∨ Cv N z.1 j e ∨ q ≤ j ∧ e < N.d j (A y s).1)
    (hs : ∀ j < l + 1, ∀ e, N.P j e s'.1 → Cv N (A y s).1 j e ∨ Cv N z.1 j e ∨ q ≤ j ∧ e < N.d j (A y s).1) : Fa q z (A x s') (A y s) :=
  ⟨A_lt h k, fun j hj e he => (par_A hj he).elim (hx j hj e) (Or.elim · (hs j hj e) fun h => .inl (.inr h))⟩
/-- A smaller entry whose points are old or in `z`. -/
def Sf (z s' s : G N) : Prop := s'.1 < s.1 ∧ ∀ j < l + 1, ∀ e, N.P j e s'.1 → Cv N s.1 j e ∨ Cv N z.1 j e
theorem Sf.fa {q z s' s} (h : Sf z s' s) (y : B N) : Fa q z (A y s') (A y s) :=
  .mk' h.1 (lt_A _ _) (fun j hj e he => .inl ((Cv.of he).lf hj)) fun j hj e he => (h.2 j hj e he).elim (fun h => .inl (h.rt hj)) fun h => .inr (.inl h)
theorem Sf.fa2 {q z s' s} (h : Sf z s' s) {x y : B N} (hx : Fa q z x (A y s)) : Fa q z (A x s') (A y s) :=
  .mk' h.1 hx.1 hx.2 fun j hj e he => (h.2 j hj e he).elim (fun h => .inl (h.rt hj)) fun h => .inr (.inl h)
theorem z_fa {q z} {y : B N} {s : G N} (h : z.1 < s.1) : Fa q z (A y z) (A y s) :=
  Sf.fa ⟨h, fun _ _ _ he => .inr (.of he)⟩ y
/-- **The collapse falls.** -/
theorem Fa.d {q z j} {x y : B N} (h : Fa q z x y) (hj : j ≤ q) (hq : j ≤ l) (hz : ∀ j', j ≤ j' → j' < l + 1 → ∀ e, Cv N z.1 j' e → e < N.d j' y.1) :
    Sf z (dG j x) (dG j y) := by
  have f : N.d j x.1 < N.d j y.1 := N.A2 (by omega) h.1 fun j' a b e he => by
    rcases h.2 j' b e he with h | h | h
    · exact h.lt b
    · exact hz j' a b e h
    · exact h.2
  refine ⟨by rw [dG_lo _ hq, dG_lo _ hq]; exact f, fun j' hj' e he => ?_⟩
  rcases cv_d hq hj' (.of he) with ⟨a, b⟩ | ⟨a, b⟩ | a
  · exact .inl (cv_d1 hq hj' a (b.trans f.le))
  · rcases b with ⟨e', b1, b2⟩ | b
    · rcases h.2 j' hj' e' b1 with h | h | h
      · exact .inl (cv_d2 hq a (h.dn b2))
      · exact .inr (h.dn b2)
      · omega
    · exact .inl (.inr b)
  · exact .inl (.inr a)
theorem Fa.dl0 {x y : B N} (h : Fa 0 oG x y) : N.d 0 x.1 < N.d 0 y.1 := by
  have := (h.d le_rfl (Nat.zero_le l) fun j' _ c e he => (cv_o c he).trans_lt (y.dpt 1 c.le)).1
  rwa [dG_lo _ (Nat.zero_le l), dG_lo _ (Nat.zero_le l)] at this
theorem Fa.g {z} {x y : B N} (h : Fa (l + 1) z x y) : Sf z x.g y.g := ⟨h.1, fun j hj e he => by
  rcases h.2 j hj e he with h | h | h
  · exact .inl h
  · exact .inr h
  · omega⟩

/-! ### The least values and the grades -/
def bs : B N := ⟨N.c (o1 N) (N.c (o N) (o1 N) (oo N)) (N.lt_c _), _, _, _, oo N, rfl⟩
theorem par_bs {j e} (hj : j < l + 1) (h : N.P j e (bs (N := N)).1) : e ≤ o1 N := by
  have h0 : N.P j e (o N) → e ≤ o1 N := fun h => ((N.B5 hj).1 h).le.trans (oo N).le
  have h1 : N.P j e (o1 N) → e ≤ o1 N := fun h => ((N.B5 hj).1 h).le
  rcases (N.A5 _ hj).1 h with h | h
  · exact h1 h
  · exact ((N.A5 _ hj).1 h).elim h0 h1
def nu : ℕ → B N | 0 => bs | a + 1 => A (nu a) bs.g
theorem nu_lt {a b} (h : a < b) : (nu (N := N) a).1 < (nu (N := N) b).1 := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a b with q | q
    · exact (ih q).trans (lt_A _ _)
    · rw [show a = b by omega]; exact lt_A _ _
theorem par_nu {j e} (hj : j < l + 1) (a) (h : N.P j e (nu (N := N) a).1) : e ≤ o1 N := by
  induction a with
  | zero => exact par_bs hj h
  | succ a ih => rcases par_A hj h with h | h | h; exacts [ih h, par_bs hj h, h]
/-- The part of a child that counts by its row: a grade and the collapse of the row. -/
def gc (a : ℕ) (v : G N) : B N := A (A bs v) (nu a).g
def pk (a : ℕ) : B N := A bs (nu a).g
def eb (k : ℕ) : B N := A bs (pk k).g
def Pt (v : G N) : Prop := ∀ b : B N, v.1 < b.1
theorem pt_d {j} (h : j ≤ l) (b : B N) : Pt (dG j b) := fun b' => by
  rw [dG_lo b h]; have := b'.ds b.1 (show j < l + 1 by omega) le_rfl; rwa [N.dm] at this
theorem abs_lt {v : G N} (hv : Pt v) (x : B N) (s : B N) : (A bs v).1 < (A x s.g).1 :=
  A_lt (hv s) ((bs (N := N)).2.elim fun y ⟨w, h, g, e⟩ => by
    refine N.c_lt _ _ (.inl (s.pt 1)) (N.c_lt _ _ (.inl (s.pt 0)) (B.pt (A x s.g) 1)))
theorem gc_pk {a a'} {v : G N} (hv : Pt v) (h : a < a') : (gc a v).1 < (pk (N := N) a').1 := A_lt (nu_lt h) (abs_lt hv _ _)
theorem gc_gc {a a'} {v v' : G N} (hv : Pt v) (h : a < a') : (gc a v).1 < (gc a' v').1 := A_lt (nu_lt h) (abs_lt hv _ _)
theorem par_gc {a j e} {v : G N} (hj : j < l + 1) (h : N.P j e (gc a v).1) : N.P j e v.1 ∨ e ≤ o1 N := by
  rcases par_A hj h with h | h | h
  · rcases par_A hj h with h | h | h
    exacts [.inr (par_bs hj h), .inl h, .inr h]
  · exact .inr (par_nu hj a h)
  · exact .inr h
theorem Sf.gc {z v' v : G N} (h : Sf z v' v) (a) : Sf z (gc a v').g (gc a v).g :=
  ⟨A_lt' _ (A_lt h.1 (lt_A _ _)), fun j hj e he => by
    rcases par_gc hj he with he | he
    · refine (h.2 j hj e he).imp_left fun h => ?_
      exact Cv.lf (s := (nu a).g) hj (Cv.rt (x := bs) hj h)
    · exact .inl (.inr he)⟩
theorem ex_join (x y : B N) : ∃ M : B N, Le (l + 1) x M ∧ Le (l + 1) y M := ⟨A (A bs x.g) y.g, (le_g _ _).trans (le_A _ _), le_g _ _⟩
end terms

/-! ## Domination -/
section dom
variable {l : ℕ} {E T : Type} [LinearOrder E] [LinearOrder T] {K : Col (Fn (l + 1)).D (Fin 2) E} {N : Fl K T} (t : ℕ)
/-- Contents of a point of kind `k ≤ l`: a value of the row itself, or a term that holds its collapse to a level between. The second is for
leaves that stop early. -/
inductive Lw (p : B N → Prop) : ℕ → B N → Prop
  | of {k Y Y'} (h : p Y) (g : Le l Y Y') : Lw p k Y'
  | dn {k j x Y Y'} (a : k < j) (b : j ≤ l) (h : Lw p j Y) (g : Le l (A x (dG j Y)) Y') : Lw p k Y'
variable (N) in
/-- `Ph`, its version without the smaller children at the end, and `Ex`. -/
def DE : F → (B N → Prop) × (B N → Prop) × (ℕ → B N → Prop)
  | nil => (fun _ => True, fun _ => True, fun k E => l < k → Le (l + 1) (eb k) E)
  | pt S j X =>
    let Q : B N → Prop := fun Y => ∃ M E, (DE S).1 M ∧ (l < j → (DE X).2.1 M) ∧ (DE X).2.2 j E ∧ Le l (A M (dG j E)) Y
    (Q, fun Y => if j ≤ l then (DE S).2.1 Y else Q Y, fun k E => if k ≤ l then Lw Q k E else ∃ E0, (DE S).2.2 k E0 ∧
      (((j = t ∧ k = t) ∧ ∃ G, (DE X).2.2 j G ∧ Le (l + 1) (A E0 (dG j G)) E) ∨
       (¬ (j = t ∧ k = t) ∧ ∃ V, Q V ∧ Le (l + 1) (A E0 (gc (min j k) (dG l V)).g) E)))
variable (N) in
def Ph (W : F) (Y : B N) : Prop := (DE N t W).1 Y
variable (N) in
def Dm (W : F) (Y : B N) : Prop := (DE N t W).2.1 Y
variable (N) in
def Ex (k : ℕ) (W : F) (Y : B N) : Prop := (DE N t W).2.2 k Y
variable {t}
theorem ph_pt {S j X Y} : Ph N t (pt S j X) Y ↔ ∃ M E, Ph N t S M ∧ (l < j → Dm N t X M) ∧ Ex N t j X E ∧ Le l (A M (dG j E)) Y := Iff.rfl
theorem dm_lo {S j X Y} (h : j ≤ l) : Dm N t (pt S j X) Y ↔ Dm N t S Y := iff_of_eq (if_pos h)
theorem dm_hi {S j X Y} (h : l < j) : Dm N t (pt S j X) Y ↔ Ph N t (pt S j X) Y := iff_of_eq (if_neg (by omega))
theorem ex_lo {k W Y} (h : k ≤ l) : Ex N t k W Y ↔ Lw (Ph N t W) k Y := by
  cases W with
  | nil => exact iff_of_true (fun q => by omega) (.of (Y := Y) trivial (.refl _))
  | pt S j X => exact iff_of_eq (if_pos h)
theorem ex_nil {k Y} (h : l < k) : Ex N t k nil Y ↔ Le (l + 1) (eb k) Y := ⟨fun q => q h, fun q _ => q⟩
theorem ex_hi {k S j X Y} (h : l < k) : Ex N t k (pt S j X) Y ↔ ∃ E0, Ex N t k S E0 ∧
    (((j = t ∧ k = t) ∧ ∃ G, Ex N t j X G ∧ Le (l + 1) (A E0 (dG j G)) Y) ∨
     (¬ (j = t ∧ k = t) ∧ ∃ V, Ph N t (pt S j X) V ∧ Le (l + 1) (A E0 (gc (min j k) (dG l V)).g) Y)) := iff_of_eq (if_neg (by omega))
theorem Ph.up {W Y Y'} (h : Ph N t W Y) (g : Le l Y Y') : Ph N t W Y' := by
  cases W with
  | nil => trivial
  | pt S j X => obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 h; exact ph_pt.2 ⟨M, E, a, b, c, d.trans g⟩
theorem Dm.up {W Y Y'} (h : Dm N t W Y) (g : Le l Y Y') : Dm N t W Y' := by
  induction W with
  | nil => trivial
  | pt S j X ih _ =>
    rcases Nat.lt_or_ge l j with q | q
    · exact (dm_hi q).2 (((dm_hi q).1 h).up g)
    · exact (dm_lo q).2 (ih ((dm_lo q).1 h))
/-- The measure of coverage for contents of a point of kind `k`. -/
def kp (l k : ℕ) : ℕ := if k ≤ l then l else l + 1
theorem kp_ge (k) : l ≤ kp l k := by unfold kp; split_ifs <;> omega
theorem Ph.left {S j X Y} (h : Ph N t (pt S j X) Y) : Ph N t S Y := by
  obtain ⟨M, E, a, _, _, d⟩ := ph_pt.1 h; exact a.up ((le_A _ _).trans d)
theorem Ph.dm {W Y} (h : Ph N t W Y) : Dm N t W Y := by
  induction W with
  | nil => trivial
  | pt S j X ih _ =>
    rcases Nat.lt_or_ge l j with q | q
    · exact (dm_hi q).2 h
    · exact (dm_lo q).2 (ih h.left)

/-- `z` is small for frames of kind `j`. -/
def Sz (z : G N) (j : ℕ) : Prop := (∀ b : B N, z.1 < (dG j b).1) ∧ ∀ j', min j l ≤ j' → j' < l + 1 → ∀ e, Cv N z.1 j' e → ∀ b : B N, e < N.d j' b.1
theorem sz_o (j) : Sz (oG (N := N)) j := ⟨fun b => b.dpt 1 (min_le_right _ _), fun j' _ hj e he b => (cv_o hj he).trans_lt (b.dpt 1 hj.le)⟩
theorem Sz.mono {z : G N} {j j'} (h : Sz z j) (a : j < j') (b : j' ≤ l) : Sz z j' :=
  ⟨fun x => (h.1 x).trans (by rw [dG_lo x (by omega)]; exact x.ds _ (by omega) (min_le_right _ _)), fun k q => h.2 k (by omega)⟩
theorem sz_d {i j} (h : i < j) (hi : i < l) (b : B N) : Sz (dG i b) j := by
  refine ⟨fun b' => by rw [dG_lo b hi.le]; exact b'.ds _ (by omega) (min_le_right _ _), fun j' h1 h2 e he b' => ?_⟩
  rcases cv_d hi.le h2 he with ⟨_, h⟩ | ⟨h, _⟩ | h
  · exact h.trans_lt (b'.ds _ (by omega) h2.le)
  · omega
  · exact h.trans_lt (b'.dpt 1 h2.le)
theorem ent {z : G N} {j} (hz : Sz z j) {x y : B N} (h : Fa (kp l j) z x y) : Sf z (dG j x) (dG j y) := by
  rcases Nat.lt_or_ge l j with q | q
  · rw [dG_hi _ q, dG_hi _ q]; rw [kp, if_neg (by omega)] at h; exact h.g
  · exact h.d (q.trans (kp_ge j)) q fun j' a b e he => hz.2 j' (by omega) b e he _
theorem Fa.dl {z : G N} (hz : Sz z l) {x y : B N} (f : Fa l z x y) : Sf z (dG l x) (dG l y) := ent hz (by rw [kp, if_pos le_rfl]; exact f)
theorem fa_A {q} (M : B N) (s : G N) : Fa q oG M (A M s) := ⟨lt_A _ _, fun _ hj _ he => .inl ((Cv.of he).lf hj)⟩
theorem Lw.im {p p' : B N → Prop} {z : G N} (H : ∀ Y, p Y → ∃ Y', p' Y' ∧ Fa l z Y' Y) {k Y} (h : Lw p k Y) :
    (∀ j, k < j → j ≤ l → Sz z j) → ∃ Y', Lw p' k Y' ∧ Fa l z Y' Y := by
  induction h with
  | of h g => intro _; obtain ⟨Y', a, f⟩ := H _ h; exact ⟨Y', .of a (.refl _), f.le g⟩
  | @dn k j x Y Y1 a b h g ih =>
    intro hz
    obtain ⟨Y', c, f⟩ := ih fun j' q => hz j' (by omega)
    exact ⟨A x (dG j Y'), .dn a b c (.refl _), ((ent (hz j a b) (by rw [kp, if_pos b]; exact f)).fa x).le g⟩
/-- Without the last child. -/
theorem Ex.left {k S j X Y} (h : Ex N t k (pt S j X) Y) : ∃ Y', Ex N t k S Y' ∧ Fa (kp l k) oG Y' Y := by
  rcases Nat.lt_or_ge l k with q | q
  · rw [kp, if_neg (by omega)]
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi q).1 h
    · exact ⟨E0, a, (fa_A _ _).le d⟩
    · exact ⟨E0, a, (fa_A _ _).le d⟩
  · rw [kp, if_pos q]
    obtain ⟨Y', a, b⟩ := Lw.im (p' := Ph N t S) (z := oG) (fun Y hY => by
      obtain ⟨M, E, a, _, _, d⟩ := ph_pt.1 hY; exact ⟨M, a, (fa_A _ _).le d⟩) ((ex_lo q).1 h) fun j _ _ => sz_o j
    exact ⟨Y', (ex_lo q).2 a, b⟩
theorem Ex.eb {k W Y} (hk : l < k) (h : Ex N t k W Y) : Le (l + 1) (eb k) Y := by
  induction W generalizing Y with
  | nil => exact (ex_nil hk).1 h
  | pt S j X ih _ =>
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi hk).1 h
    · exact (ih a).trans ((le_A _ _).trans d)
    · exact (ih a).trans ((le_A _ _).trans d)

/-! ## Frames -/
variable (t) in
/-- What a call gives inside the frames that it passes: everything falls, up to the points of `z`. -/
structure Im (z : G N) (R' R : F) : Prop where
  c : ∀ Y, Ph N t R Y → ∃ Y', Ph N t R' Y' ∧ Fa l z Y' Y
  b : ∀ k, l < k → ∀ E, Ex N t k R E → ∃ E', Ex N t k R' E' ∧ Fa (l + 1) z E' E
  d : ∀ M, Dm N t R M → Dm N t R' (A M z)
theorem Im.ex {z R' R} (h : Im t (N := N) z R' R) {j} (hz : Sz z j) : ∀ E, Ex N t j R E → ∃ E', Ex N t j R' E' ∧ Fa (kp l j) z E' E := by
  intro E hE
  rcases Nat.lt_or_ge l j with q | q
  · rw [kp, if_neg (by omega)]; exact h.b j q E hE
  · rw [kp, if_pos q]
    obtain ⟨E', a, b⟩ := Lw.im h.c ((ex_lo q).1 hE) fun j' a b => hz.mono a b
    exact ⟨E', (ex_lo q).2 a, b⟩
theorem Im.up {z R' R} (h : Im t (N := N) z R' R) (hz' : Sz z l) (P) {j} (hz : Sz z j) : Im t z (pt P j R') (pt P j R) := by
  have ha : ∀ Y, Ph N t (pt P j R) Y → ∃ Y', Ph N t (pt P j R') Y' ∧ Fa l z Y' Y := by
    intro Y hY
    obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 hY
    obtain ⟨E', c', f⟩ := h.ex hz E c
    refine ⟨A (A M z) (dG j E'), ph_pt.2 ⟨A M z, E', a.up (le_A _ _), fun q => h.d M (b q), c', .refl _⟩, ?_⟩
    exact ((ent hz f).fa2 (z_fa (hz.1 E))).le d
  refine ⟨ha, fun k q E hE => ?_, fun M hM => ?_⟩
  · obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi q).1 hE
    · obtain ⟨G', c', f⟩ := h.ex hz G c
      exact ⟨_, (ex_hi q).2 ⟨E0, a, .inl ⟨b, G', c', .refl _⟩⟩, ((ent hz f).fa E0).le d⟩
    · obtain ⟨V', c', f⟩ := ha V c
      exact ⟨_, (ex_hi q).2 ⟨E0, a, .inr ⟨b, V', c', .refl _⟩⟩, (((f.dl hz').gc _).fa E0).le d⟩
  · rcases Nat.lt_or_ge l j with q | q
    · obtain ⟨M', a, b⟩ := ha M ((dm_hi q).1 hM)
      exact (dm_hi q).2 (a.up b.join)
    · exact (dm_lo q).2 (((dm_lo q).1 hM).up (le_A _ _))
theorem Im.plug {z} (hz' : Sz z l) (A' : Ctx) : ∀ {R' R}, Im t (N := N) z R' R → (∀ f ∈ A', Sz z f.2) → Im t z (plug A' R') (plug A' R) := by
  induction A' with
  | nil => exact fun h _ => h
  | cons f A' ih => exact fun h hz => ih (h.up hz' f.1 (hz f (by simp))) fun g hg => hz g (by simp [hg])
/-- A call that closes at level `i`. -/
def Cl (t : ℕ) (N : Fl K T) (i : ℕ) (R' R : F) : Prop := ∀ k ≤ i, ∀ Y, Ex N t k R Y → ∃ Y', Ex N t k R' Y' ∧ Fa i oG Y' Y
theorem Im.cl {R' R} (h : Im t (N := N) oG R' R) : Cl t N 0 R' R := fun k hk Y hY => by
  obtain ⟨Y', a, b⟩ := h.ex (sz_o k) Y hY; exact ⟨Y', a, b.wk (Nat.zero_le _)⟩
theorem Cl.up {i R' R} (h : Cl t N i R' R) (hi : i ≤ l) (hl : l < t) (P) {j} (hj : j ≤ i) : Im t (N := N) oG (pt P j R') (pt P j R) := by
  have hj' : j ≤ l := hj.trans hi
  have ha : ∀ Y, Ph N t (pt P j R) Y → ∃ Y', Ph N t (pt P j R') Y' ∧ Fa l oG Y' Y := by
    intro Y hY
    obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 hY
    obtain ⟨E', c', f⟩ := h j hj E c
    have f : Sf oG (dG j E') (dG j E) := f.d hj hj' fun j' _ c e he => (cv_o c he).trans_lt (E.dpt 1 c.le)
    exact ⟨_, ph_pt.2 ⟨M, E', a, fun q => by omega, c', .refl _⟩, (f.fa M).le d⟩
  refine ⟨ha, fun k q E hE => ?_, fun M hM => (dm_lo hj').2 (((dm_lo hj').1 hM).up (le_A _ _))⟩
  obtain ⟨E0, a, ⟨b, _⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi q).1 hE
  · omega
  · obtain ⟨V', c', f⟩ := ha V c
    exact ⟨_, (ex_hi q).2 ⟨E0, a, .inr ⟨b, V', c', .refl _⟩⟩, (((f.dl (sz_o l)).gc _).fa E0).le d⟩

/-! ## A leaf of kind 0 -/
theorem left_im (S X) {j} (hj : j ≤ l) : Im t (N := N) oG S (pt S j X) :=
  ⟨fun Y hY => by obtain ⟨M, E, a, _, _, d⟩ := ph_pt.1 hY; exact ⟨M, a, (fa_A _ _).le d⟩,
    fun k q E hE => by obtain ⟨E', a, b⟩ := hE.left; rw [kp, if_neg (by omega)] at b; exact ⟨E', a, b⟩,
    fun M hM => ((dm_lo hj).1 hM).up (le_A _ _)⟩
theorem zero_im (P j S n) : Im t (N := N) oG (rep P j S n) (pt P j (pt S 0 nil)) := by
  have en : ∀ E, Ex N t j (pt S 0 nil) E → ∃ E', Ex N t j S E' ∧ Sf oG (dG j E') (dG j E) := fun E hE => by
    obtain ⟨E', a, b⟩ := hE.left; exact ⟨E', a, ent (sz_o j) b⟩
  have ha : ∀ Y, Ph N t (pt P j (pt S 0 nil)) Y → ∃ Y', Ph N t (rep P j S n) Y' ∧ Fa l oG Y' Y := by
    intro Y hY
    obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 hY
    obtain ⟨E', c', f⟩ := en E c
    have b' : l < j → Dm N t S M := fun q => (dm_lo (Nat.zero_le l)).1 (b q)
    have : ∃ Y', Ph N t (rep P j S n) Y' ∧ Fa l oG Y' (A M (dG j E)) ∧ Le l M Y' := by
      clear hY d
      induction n with
      | zero => exact ⟨_, ph_pt.2 ⟨M, E', a, b', c', .refl _⟩, f.fa M, le_A _ _⟩
      | succ n ih =>
        obtain ⟨Y', h1, h2, h3⟩ := ih
        exact ⟨_, ph_pt.2 ⟨Y', E', h1, fun q => (b' q).up h3, c', .refl _⟩, f.fa2 h2, h3.trans (le_A _ _)⟩
    obtain ⟨Y', h1, h2, _⟩ := this
    exact ⟨Y', h1, h2.le d⟩
  refine ⟨ha, fun k q E hE => ?_, fun M hM => ?_⟩
  · obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi q).1 hE
    · obtain ⟨G', c', f⟩ := en G c
      have : ∃ Y', Ex N t k (rep P j S n) Y' ∧ Fa (l + 1) oG Y' (A E0 (dG j G)) := by
        clear hE d ha
        induction n with
        | zero => exact ⟨_, (ex_hi q).2 ⟨E0, a, .inl ⟨b, G', c', .refl _⟩⟩, f.fa E0⟩
        | succ n ih => obtain ⟨Y', h1, h2⟩ := ih; exact ⟨_, (ex_hi q).2 ⟨Y', h1, .inl ⟨b, G', c', .refl _⟩⟩, f.fa2 h2⟩
      obtain ⟨Y', h1, h2⟩ := this
      exact ⟨Y', h1, h2.le d⟩
    · obtain ⟨V', c', f⟩ := ha V c
      have f : Sf oG (dG l V') (dG l V) := f.dl (sz_o l)
      have : ∃ Y', Ex N t k (rep P j S n) Y' ∧ Fa (l + 1) oG Y' (A E0 (gc (min j k) (dG l V)).g) := by
        clear hE d ha c
        induction n with
        | zero => exact ⟨_, (ex_hi q).2 ⟨E0, a, .inr ⟨b, V', c', .refl _⟩⟩, (f.gc _).fa E0⟩
        | succ n ih => obtain ⟨Y', h1, h2⟩ := ih c'.left; exact ⟨_, (ex_hi q).2 ⟨Y', h1, .inr ⟨b, V', c', .refl _⟩⟩, (f.gc _).fa2 h2⟩
      obtain ⟨Y', h1, h2⟩ := this
      exact ⟨Y', h1, h2.le d⟩
  · rcases Nat.lt_or_ge l j with q | q
    · obtain ⟨M', a, b⟩ := ha M ((dm_hi q).1 hM)
      exact a.dm.up b.join
    · have hM := (dm_lo q).1 hM
      refine Dm.up ?_ (le_A _ _)
      clear ha
      induction n with
      | zero => exact (dm_lo q).2 hM
      | succ n ih => exact (dm_lo q).2 ih

/-! ## A leaf of a kind up to `l`, stopping anywhere -/
/-- The collapse to level `k` is no greater, and the points below are covered. -/
def Ld (k : ℕ) (x y : B N) : Prop := N.d k x.1 ≤ N.d k y.1 ∧ ∀ j < k, ∀ e, N.P j e x.1 → Cv N y.1 j e
theorem Ld.refl {k} (x : B N) : Ld k x x := ⟨le_rfl, fun _ _ _ => .of⟩
theorem Ld.trans {k} {x y w : B N} (h : Ld k x y) (h' : Ld k y w) : Ld k x w := ⟨h.1.trans h'.1, fun j hj e he => by
  rcases h.2 j hj e he with ⟨e', a, b⟩ | a
  · exact (h'.2 j hj e' a).dn b
  · exact .inr a⟩
theorem Le.ld {k} {x y : B N} (h : Le k x y) (hk : k ≤ l) : Ld k x y := ⟨h.dm le_rfl (by omega), fun j hj e he =>
  (h.2 j (by omega) e he).resolve_right (by omega)⟩
theorem le_in {k} (hk : k ≤ l) {x W : B N} {s' s : G N} (g : Le l (A x s) W) (hs : s'.1 ≤ s.1)
    (hp : ∀ j < l + 1, ∀ e, N.P j e s'.1 → Cv N s.1 j e ∨ k ≤ j ∧ e < N.d j W.1) : Le k (A x s') W :=
  ⟨(A_le le_rfl hs).trans g.1, fun j hj e he => by
    rcases par_A hj he with he | he | he
    · exact (g.cv hj ((Cv.of he).lf hj)).imp_right fun h => ⟨hk.trans h.1, h.2⟩
    · rcases hp j hj e he with h | h
      · exact (g.cv hj (h.rt hj)).imp_right fun h => ⟨hk.trans h.1, h.2⟩
      · exact .inr h
    · exact .inl (.inr he)⟩
theorem inner {P j X k E} (h : Lw (Ph N t (pt P j X)) k E) : j ≤ k → k ≤ l → ∃ E', Ex N t j X E' ∧
    ∀ j' ≤ j, ∀ e, N.P j' e (dG j E').1 → Cv N E.1 j' e ∨ l ≤ j' ∧ e < N.d j' E.1 := by
  induction h with
  | of h g =>
    intro hj hk
    obtain ⟨M, E', _, _, c, d⟩ := ph_pt.1 h
    exact ⟨E', c, fun j' q e he => (d.trans g).cv (by omega) ((Cv.of he).rt (by omega))⟩
  | dn a b h g ih =>
    intro hj hk
    obtain ⟨E', c, d⟩ := ih (by omega) b
    refine ⟨E', c, fun j' q e he => ?_⟩
    rcases d j' q e he with h | h
    · exact g.cv (by omega) ((cv_d2 b (by omega) h).rt (by omega))
    · omega
theorem out1 {P j X k E} (h : Lw (Ph N t (pt P j X)) k E) : k < j → k ≤ l → ∃ V, Ex N t k X V ∧ Ld k V E := by
  induction h with
  | @of k Y Y' h g =>
    intro hj hk
    obtain ⟨M, E1, a, b, c, d⟩ := ph_pt.1 h
    have d := d.trans g
    rcases Nat.lt_or_ge l j with q | q
    · have b := b q
      cases X with
      | nil => exact ⟨Y', (ex_lo hk).2 (.of (Y := Y') trivial (.refl _)), .refl _⟩
      | pt S' j' X' =>
        rcases Nat.lt_or_ge l j' with r | r
        · exact ⟨Y', (ex_lo hk).2 (.of ((dm_hi r).1 b) ((le_A _ _).trans d)), .refl _⟩
        · obtain ⟨E0, _, ⟨r', _⟩ | ⟨_, V1, c1, d1⟩⟩ := (ex_hi q).1 c
          · omega
          rw [dG_hi _ q] at d
          have pts : ∀ i < l + 1, ∀ e, N.P i e (dG l V1).1 → Cv N E1.1 i e := fun i hi e he =>
            (d1.cv hi (Cv.rt (s := (gc (min j' j) (dG l V1)).g) hi (Cv.lf (s := (nu (min j' j)).g) hi (Cv.rt (x := bs) hi (.of he))))).resolve_right (by omega)
          rcases hk.lt_or_eq with r' | rfl
          · refine ⟨A M (dG l V1), (ex_lo hk).2 (.dn r' le_rfl (.of c1 (.refl _)) (.refl _)), Le.ld ?_ hk⟩
            exact le_in hk d (pt_d le_rfl V1 E1).le fun i hi e he => .inl (pts i hi e he)
          · have pts' : ∀ i < k + 1, ∀ e, N.P i e (dG k V1).1 → Cv N Y'.1 i e ∨ k ≤ i ∧ e < N.d i Y'.1 := fun i hi e he =>
              d.cv hi (Cv.rt (s := E1.g) hi (pts i hi e he))
            refine ⟨V1, (ex_lo le_rfl).2 (.of c1 (.refl _)), ?_, fun i hi e he => ?_⟩
            · have := pts' k (Nat.lt_succ_self k) (N.d k V1.1) (by rw [dG_lo _ le_rfl]; exact (N.A4 le_rfl (Nat.lt_succ_self k)).2 rfl)
              exact (this.elim (fun h => h.lt (Nat.lt_succ_self k)) fun h => h.2).le
            · exact (pts' i (by omega) e (by rw [dG_lo _ le_rfl]; exact (N.A4' hi (by omega)).2 he)).resolve_right (by omega)
    · exact ⟨Y', (ex_lo hk).2 (.dn hj q ((ex_lo q).1 c) d), .refl _⟩
  | @dn k j2 x E1 Y' a b h g ih =>
    intro hj hk
    rcases Nat.lt_or_ge j2 j with q | q
    · obtain ⟨V1, c, d⟩ := ih q b
      refine ⟨A x (dG j2 V1), (ex_lo hk).2 (.dn a b ((ex_lo b).1 c) (.refl _)), Le.ld (le_in hk g ?_ fun i hi e he => ?_) hk⟩
      · rw [dG_lo _ b, dG_lo _ b]; exact d.1
      · rcases cv_d b hi (.of he) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
        · exact .inl (cv_d1 b hi h1 (h2.trans d.1))
        · refine .inl (cv_d2 b h1 ?_)
          rcases h2 with ⟨e', u, v⟩ | h2
          · exact (d.2 i h1 e' u).dn v
          · exact .inr h2
        · exact .inl (.inr h)
    · obtain ⟨E', c, H⟩ := inner h q b
      have jl : j ≤ l := q.trans b
      have pj : N.P j (N.d j E'.1) (dG j E').1 := by rw [dG_lo _ jl]; exact (N.A4 le_rfl (by omega)).2 rfl
      have H1 := H j le_rfl _ pj
      have H2 : N.d j E'.1 < N.d j E1.1 := H1.elim (fun h => h.lt (by omega)) fun h => h.2
      have H3 : N.d j E'.1 < N.d j Y'.1 := by
        have : Cv N (dG j2 E1).1 j (N.d j E'.1) := by
          rcases q.lt_or_eq with r | rfl
          · exact cv_d2 b r (H1.resolve_right (by omega))
          · exact cv_d1 b (by omega) le_rfl H2.le
        exact (g.cv (by omega) (this.rt (by omega))).elim (fun h => h.lt (by omega)) fun h => h.2
      refine ⟨A x (dG j E'), (ex_lo hk).2 (.dn hj jl ((ex_lo jl).1 c) (.refl _)), Le.ld (le_in hk g ?_ fun i hi e he => ?_) hk⟩
      · rw [dG_lo _ jl, dG_lo _ b]
        rcases q.lt_or_eq with r | rfl
        · exact (E1.ds _ r (by omega)).le
        · exact H2.le
      · rcases Nat.lt_or_ge i j with r | r
        · exact .inl (cv_d2 b (by omega) ((H i r.le e he).resolve_right (by omega)))
        · rw [dG_lo _ jl] at he
          rw [(N.A4 r hi).1 he]
          refine .inr ⟨by omega, ?_⟩
          rcases r.lt_or_eq with r | rfl
          · exact Y'.ds _ r hi.le
          · exact H3
/-- **From the value of a word to the values of the contents of its last points**, as far as the collapse to level `k` sees them. -/
theorem out {k X} (hk : k ≤ l) (A2 : Ctx) (hA : ∀ f ∈ A2, k < f.2) : ∀ {E}, Ex N t k (plug A2 X) E → ∃ V, Ex N t k X V ∧ Ld k V E := by
  induction A2 generalizing X with
  | nil => exact fun h => ⟨_, h, .refl _⟩
  | cons f A2 ih =>
    intro E h
    obtain ⟨V1, a, b⟩ := ih (X := pt f.1 f.2 X) (fun g hg => hA g (by simp [hg])) h
    obtain ⟨V, c, d⟩ := out1 ((ex_lo hk).1 a) (hA f (by simp)) hk
    exact ⟨V, c, d.trans b⟩
theorem gq_d' {i} (hi : i ≤ l) {x w y : B N} (g : Ld i x w) (h : Fa i oG w y) : Gq i (dG i x) y := fun j hj e he => by
  have u : N.d i w.1 < N.d i y.1 := N.A2 (by omega) h.1 fun j' a b e he => by
    rcases h.toLe.2 j' b e he with h | h
    exacts [h.lt b, h.2]
  rcases cv_d hi hj he with ⟨a, b⟩ | ⟨a, b⟩ | a
  · exact .inr ⟨a, (b.trans g.1).trans_lt (u.trans_le (by
      rcases a.lt_or_eq with a | a
      · exact (y.ds _ a hj.le).le
      · rw [a]))⟩
  · have : Cv N w.1 j e := by
      rcases b with ⟨e', u, v⟩ | b
      · exact (g.2 j a e' u).dn v
      · exact .inr b
    exact (h.toLe.cv hj this).imp_right fun h => by omega
  · exact .inl (.inr a)
theorem gq_d {i} (hi : i ≤ l) {x y : B N} (h : Fa i oG x y) : Gq i (dG i x) y := gq_d' hi (.refl _) h
theorem low_go {S i} (hi : i < l) (hl : l < t) {A' A2 : Ctx} (hA : ∀ f ∈ A' ++ A2, i < f.2) (n) : ∀ E, Ex N t i (plug (A' ++ A2) (pt S (i + 1) nil)) E →
    ∃ E', Ex N t i (plug (A' ++ A2) (it S i A' n)) E' ∧ Fa i oG E' E := by
  induction n with
  | zero =>
    intro E hE
    obtain ⟨E', a, b⟩ := (((left_im S nil hi).plug (sz_o l) (A' ++ A2) fun f _ => sz_o f.2).ex (sz_o i)) E hE
    exact ⟨E', a, b.wk (hi.le.trans (kp_ge i))⟩
  | succ n ih =>
    intro E hE
    obtain ⟨E1, a, b⟩ := ih E hE
    rw [plug_app] at a
    obtain ⟨V, c, d⟩ := out hi.le A2 (fun f hf => hA f (List.mem_append_right _ hf)) a
    have hz : ∀ j, i < j → Sz (dG i V) j := fun j hj => sz_d hj hi V
    have hc : ∀ Y, Ph N t (pt S (i + 1) nil) Y → ∃ Y', Ph N t (it S i A' (n + 1)) Y' ∧ Fa l (dG i V) Y' Y := by
      intro Y hY
      obtain ⟨M, E1, a', _, _, d⟩ := ph_pt.1 hY
      exact ⟨_, ph_pt.2 ⟨M, V, a', fun q => by omega, c, .refl _⟩, (Sf.fa ⟨(hz _ (Nat.lt_succ_self i)).1 E1, fun _ _ _ he => .inr (.of he)⟩ M).le d⟩
    have : Im t (dG i V) (it S i A' (n + 1)) (pt S (i + 1) nil) := by
      refine ⟨hc, fun k q E hE => ?_, fun M hM => (dm_lo hi.le).2 (((dm_lo hi).1 hM).up (le_A _ _))⟩
      obtain ⟨E0, a', ⟨b, _⟩ | ⟨b, V2, c, d⟩⟩ := (ex_hi q).1 hE
      · omega
      · obtain ⟨V', c', f⟩ := hc V2 c
        have f := f.dl (hz l hi)
        refine ⟨_, (ex_hi q).2 ⟨E0, a', .inr ⟨by omega, V', c', .refl _⟩⟩, Fa.le (Sf.fa ⟨gc_gc (pt_d le_rfl V') (by omega), fun j hj e he => ?_⟩ _) d⟩
        rcases par_gc hj he with he | he
        · exact (f.2 j hj e he).imp_left fun h => Cv.lf (s := (nu _).g) hj (Cv.rt (x := bs) hj h)
        · exact .inl (.inr he)
    obtain ⟨E', a', b'⟩ := Lw.im (this.plug (hz l hi) (A' ++ A2) fun f hf => hz _ (hA f hf)).c ((ex_lo hi.le).1 hE) fun j q _ => hz j q
    exact ⟨E', (ex_lo hi.le).2 a', b'.shut (gq_d' hi.le d b) hi.le⟩
theorem Lw.low {p p' : B N → Prop} {i} (hi : i ≤ l) (H : ∀ E, Lw p i E → ∃ E', Lw p' i E' ∧ Fa i oG E' E) {k E} (h : Lw p k E) :
    k ≤ i → ∃ E', Lw p' k E' ∧ Fa i oG E' E := by
  have wk : ∀ {k E}, k ≤ i → Lw p' i E → Lw p' k E := fun hk h => by
    cases h with
    | of h g => exact .of h g
    | dn a b h g => exact .dn (by omega) b h g
  induction h with
  | of h g => intro hk; obtain ⟨E', a, b⟩ := H _ (.of h g); exact ⟨E', wk hk a, b⟩
  | @dn k j x Y Y' a b h g ih =>
    intro hk
    rcases Nat.lt_or_ge i j with q | q
    · obtain ⟨E', a, b⟩ := H _ (.dn q b h g); exact ⟨E', wk hk a, b⟩
    · obtain ⟨Y1, c, f⟩ := ih q
      have f : Sf oG (dG j Y1) (dG j Y) := f.d q b fun j' _ c e he => (cv_o c he).trans_lt (Y.dpt 1 c.le)
      exact ⟨_, .dn a b c (.refl _), (f.fa x).le (g.wk hi)⟩
theorem low_cl {S i} (hi : i < l) (hl : l < t) {A' A2 : Ctx} (hA : ∀ f ∈ A' ++ A2, i < f.2) (n) :
    Cl t N i (plug (A' ++ A2) (it S i A' n)) (plug (A' ++ A2) (pt S (i + 1) nil)) := by
  intro k hk E hE
  have hk' : k ≤ l := by omega
  obtain ⟨E', a, b⟩ := Lw.low (p' := Ph N t (plug (A' ++ A2) (it S i A' n))) hi.le (fun E hE => by
    obtain ⟨E', a, b⟩ := low_go hi hl hA n E ((ex_lo hi.le).2 hE); exact ⟨E', (ex_lo hi.le).1 a, b⟩) ((ex_lo hk').1 hE) hk
  exact ⟨E', (ex_lo hk').2 a, b⟩

/-! ## A leaf of a kind above `l` -/
theorem cvz {M : B N} {j e} (hj : j < l + 1) (h : Cv N M.1 j e ∨ l ≤ j ∧ e < N.d j M.1) : Cv N (dG l M).1 j e := by
  rcases Nat.lt_or_ge j l with q | q
  · rcases h with h | h
    · exact cv_d2 le_rfl q h
    · omega
  · obtain rfl : j = l := by omega
    exact cv_d1 le_rfl hj le_rfl (h.elim (fun h => (h.lt hj).le) fun h => h.2.le)
theorem bs_lt (x s : B N) : (bs (N := N)).1 < (A x s.g).1 := (lt_A bs (dG 0 s)).trans (abs_lt (pt_d (Nat.zero_le l) s) x s)
theorem par_pk {a j e} (hj : j < l + 1) (h : N.P j e (pk (N := N) a).1) : e ≤ o1 N := by
  rcases par_A hj h with h | h | h; exacts [par_bs hj h, par_nu hj a h, h]
/-- `s` is above all grades up to `i`. -/
def Big (i : ℕ) (s : B N) : Prop := (∀ a ≤ i, ∀ v : G N, Pt v → (gc a v).1 < s.1) ∧ (pk (N := N) i).1 < s.1
theorem big_pk (i) : Big i (pk (N := N) (i + 1)) := ⟨fun a h v hv => gc_pk hv (by omega), A_lt (nu_lt (Nat.lt_succ_self i)) (lt_A _ _)⟩
theorem big_eb {i k} (h : i < k) {G : B N} (g : Le (l + 1) (eb k) G) : Big i G := by
  have u : (pk (N := N) k).1 < G.1 := (s_lt_A bs (pk k).g).trans_le g.1
  exact ⟨fun a h' v hv => (gc_pk hv (by omega)).trans u, (A_lt (s := (nu i).g) (s' := (nu k).g) (nu_lt h) (lt_A _ _)).trans u⟩
theorem big_gc (i) {v : G N} : Big i (gc (i + 1) v) := ⟨fun a h _ hv => gc_gc hv (by omega), A_lt (nu_lt (Nat.lt_succ_self i)) ((lt_A _ _).trans (lt_A _ _))⟩
/-- Contents of a kind `i` between `l` and `t`: exponents stay below everything of a higher grade. -/
theorem entr {W M} (h : Ph N t W M) {i} (hi : l < i) (hit : i < t) {x s : B N} (hs : Big i s) :
    ∃ E0, Ex N t i W E0 ∧ Fa (l + 1) (dG l M) E0 (A x s.g) := by
  induction W with
  | nil => exact ⟨eb i, (ex_nil hi).2 (.refl _), .mk' hs.2 (bs_lt _ _) (fun j hj e he => .inl (.inr (par_bs hj he))) fun j hj e he => .inl (.inr (par_pk hj he))⟩
  | pt S j X ih _ =>
    obtain ⟨E0, a, f⟩ := ih h.left
    refine ⟨_, (ex_hi hi).2 ⟨E0, a, .inr ⟨by omega, M, h, .refl _⟩⟩, .mk' (hs.1 _ (min_le_right _ _) _ (pt_d le_rfl M)) f.1 f.2 fun j' hj e he => ?_⟩
    exact (par_gc hj he).elim (fun h => .inr (.inl (.of h))) fun h => .inl (.inr h)
section high
variable {S : F} {i : ℕ} (hi : l ≤ i) (hit : i < t)
include hi hit
theorem leaf_big {k E} (hk : i < k) (h : Ex N t k (pt S (i + 1) nil) E) : ∃ E0 s, Ex N t k S E0 ∧ Le (l + 1) (A E0 s.g) E ∧ Big i s := by
  obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi (by omega)).1 h
  · rw [dG_hi _ (by omega)] at d
    exact ⟨E0, G, a, d, big_eb (Nat.lt_succ_self i) ((ex_nil (by omega)).1 c)⟩
  · rw [min_eq_left (by omega)] at d
    exact ⟨E0, _, a, d, big_gc i⟩
/-- What stands in place of the leaf, in the exponent. -/
theorem base {A' n D} (hD : Ph N t (it S i A' n) D) {k E} (hk : i < k) (h : Ex N t k (pt S (i + 1) nil) E) :
    ∃ E', Ex N t k (it S i A' n) E' ∧ Fa (l + 1) (dG l D) E' E := by
  obtain ⟨E0, s, a, d, hs⟩ := leaf_big hi hit hk h
  cases n with
  | zero => exact ⟨E0, a, Fa.le ⟨lt_A _ _, fun j hj e he => .inl ((Cv.of he).lf hj)⟩ d⟩
  | succ n =>
    refine ⟨_, (ex_hi (by omega)).2 ⟨E0, a, .inr ⟨by omega, D, hD, .refl _⟩⟩, Fa.le (Sf.fa ⟨hs.1 _ (min_le_left _ _) _ (pt_d le_rfl D), fun j hj e he => ?_⟩ _) d⟩
    exact (par_gc hj he).elim (fun h => .inr (.of h)) fun h => .inl (.inr h)
theorem in_ex {A' n D} (hD : Ph N t (it S i A' n) D) {k} (hk : i < k) (A0 : Ctx) (hA : A0 = [] ∨ k = t ∧ ∀ f ∈ A0, f.2 = t) :
    ∀ E, Ex N t k (plug A0 (pt S (i + 1) nil)) E → ∃ E', Ex N t k (plug A0 (it S i A' n)) E' ∧ Fa (l + 1) (dG l D) E' E := by
  induction A0 using List.reverseRecOn with
  | nil => exact fun E hE => base hi hit hD hk hE
  | append_singleton B0 f ih =>
    intro E hE
    obtain ⟨rfl, hA⟩ := hA.resolve_left (by simp)
    obtain ⟨P, j⟩ := f
    obtain rfl : j = k := hA (P, j) (by simp)
    rw [plug_app] at hE ⊢
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, _⟩⟩ := (ex_hi (by omega)).1 hE
    · obtain ⟨G', c', f⟩ := ih (.inr ⟨rfl, fun f hf => hA f (by simp [hf])⟩) G c
      refine ⟨_, (ex_hi (by omega)).2 ⟨E0, a, .inl ⟨b, G', c', .refl _⟩⟩, Fa.le ?_ d⟩
      rw [dG_hi G' (by omega), dG_hi G (by omega)]; exact f.g.fa _
    · exact absurd ⟨rfl, rfl⟩ b
theorem in_big {k} (hk : i < k) (A0 : Ctx) (hA : A0 = [] ∨ k = t ∧ ∀ f ∈ A0, f.2 = t) {E} (hE : Ex N t k (plug A0 (pt S (i + 1) nil)) E) :
    ∃ x s, Le (l + 1) (A x s.g) E ∧ Big i s := by
  rcases List.eq_nil_or_concat A0 with rfl | ⟨B0, ⟨P, j⟩, rfl⟩
  · obtain ⟨E0, s, _, d, hs⟩ := leaf_big hi hit hk hE; exact ⟨E0, s, d, hs⟩
  · rw [List.concat_eq_append] at *
    obtain ⟨rfl, hA⟩ := hA.resolve_left (by simp)
    obtain rfl : j = k := hA (P, j) (by simp)
    rw [plug_app] at hE
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, _⟩⟩ := (ex_hi (by omega)).1 hE
    · rw [dG_hi _ (by omega)] at d; exact ⟨E0, G, d, big_eb hk (c.eb (by omega))⟩
    · exact absurd ⟨rfl, rfl⟩ b
theorem in_S (A0 : Ctx) (hA : ∀ f ∈ A0, l < f.2) : ∀ M, Dm N t (plug A0 (pt S (i + 1) nil)) M → Ph N t S M := by
  induction A0 using List.reverseRecOn with
  | nil => exact fun M h => ((dm_hi (by omega)).1 h).left
  | append_singleton B0 f ih =>
    intro M h
    obtain ⟨P, j⟩ := f
    have hj : l < j := hA (P, j) (by simp)
    rw [plug_app] at h
    obtain ⟨M1, E, _, b, _, d⟩ := ph_pt.1 ((dm_hi hj).1 h)
    exact (ih (fun f hf => hA f (by simp [hf])) M1 (b hj)).up ((le_A _ _).trans d)
theorem in_dm {A' n D} (hD : Ph N t (it S i A' n) D) {k} (hk : i < k) {U Eo : B N} (hU : Fa l (dG l D) D (A U Eo.g)) (A0 : Ctx)
    (hA : A0 = [] ∨ k = t ∧ ∀ f ∈ A0, f.2 = t) : ∀ M E, Dm N t (plug A0 (pt S (i + 1) nil)) M → Le l M D →
      Ex N t k (plug A0 (pt S (i + 1) nil)) E → Le (l + 1) E Eo →
      ∃ D', Dm N t (plug A0 (it S i A' n)) D' ∧ Le l D D' ∧ Fa l (dG l D) D' (A U Eo.g) := by
  induction A0 using List.reverseRecOn with
  | nil => exact fun M E _ _ _ _ => ⟨D, hD.dm, .refl _, hU⟩
  | append_singleton B0 f ih =>
    intro M E hM hMD hE hEo
    obtain ⟨rfl, hA⟩ := hA.resolve_left (by simp)
    obtain ⟨P, j⟩ := f
    obtain rfl : j = k := hA (P, j) (by simp)
    have hA' : B0 = [] ∨ j = j ∧ ∀ f ∈ B0, f.2 = j := .inr ⟨rfl, fun f hf => hA f (by simp [hf])⟩
    rw [plug_app] at hE hM ⊢
    obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, _⟩⟩ := (ex_hi (by omega)).1 hE
    · obtain ⟨M1, _, p, b1, _, d1⟩ := ph_pt.1 ((dm_hi (by omega)).1 hM)
      have m1 : Le l M1 D := ((le_A _ _).trans d1).trans hMD
      rw [dG_hi _ (by omega)] at d
      have gE : Le (l + 1) G Eo := ((le_g _ _).trans d).trans hEo
      obtain ⟨D', h1, h2, h3⟩ := ih hA' M1 G (b1 (by omega)) m1 c gE
      obtain ⟨G', c', f⟩ := in_ex hi hit hD hk B0 hA' G c
      refine ⟨A D' (dG j G'), (dm_hi (by omega)).2 (ph_pt.2 ⟨D', G', p.up (m1.trans h2), fun _ => h1, c', .refl _⟩), h2.trans (le_A _ _), ?_⟩
      rw [dG_hi G' (by omega)]
      exact (f.le gE).g.fa2 h3
    · exact absurd ⟨rfl, rfl⟩ b
theorem chain {A' : Ctx} {M E x s : B N} (hS : Ph N t S M) (hE : Le (l + 1) (A x s.g) E) (hs : Big i s)
    (out : ∀ n D, Ph N t (it S i A' n) D → Le l M D → Fa l oG D (A M E.g) → ∃ Y', Ph N t (plug A' (it S i A' n)) Y' ∧ Le l M Y' ∧ Fa l oG Y' (A M E.g)) :
    ∀ n, ∃ D, Ph N t (it S i A' n) D ∧ Le l M D ∧ Fa l oG D (A M E.g) := by
  intro n
  induction n with
  | zero => exact ⟨M, hS, .refl _, lt_A _ _, fun j hj e he => .inl ((Cv.of he).lf hj)⟩
  | succ n ih =>
    obtain ⟨D, a, b, c⟩ := ih
    obtain ⟨Y', h1, h2, h3⟩ := out n D a b c
    have : ∃ Ei, Ex N t i (plug A' (it S i A' n)) Ei ∧ Sf (dG l Y') (dG i Ei) E.g := by
      rcases hi.lt_or_eq with q | rfl
      · obtain ⟨Ei, e1, e2⟩ := entr h1 q hit (x := x) hs
        exact ⟨Ei, e1, by rw [dG_hi _ q]; exact (e2.le hE).g⟩
      · exact ⟨Y', (ex_lo le_rfl).2 (.of h1 (.refl _)), pt_d le_rfl Y' E, fun j hj e he => .inr (.of he)⟩
    obtain ⟨Ei, e1, e2⟩ := this
    refine ⟨A Y' (dG i Ei), ph_pt.2 ⟨Y', Ei, hS.up h2, fun _ => h1.dm, e1, .refl _⟩, h2.trans (le_A _ _), ?_⟩
    exact (e2.fa2 h3.o).shut (gq_d le_rfl h3) le_rfl
/-- The frames that such a leaf may pass: at most one, or all of kind `t`. -/
def Fr (t i : ℕ) (A' : Ctx) : Prop := A' = [] ∨ ∃ A0 P e, A' = A0 ++ [(P, e)] ∧ i < e ∧ (A0 = [] ∨ e = t ∧ ∀ f ∈ A0, f.2 = t)
theorem core {A'} (hA : Fr t i A') (n) {Y} (hY : Ph N t (plug A' (pt S (i + 1) nil)) Y) :
    ∃ Y' D, Ph N t (plug A' (it S i A' n)) Y' ∧ Fa l oG Y' Y ∧ Ph N t (it S i A' n) D ∧ Fa l oG D Y := by
  rcases hA with rfl | ⟨A0, P, e, rfl, he, hA⟩
  · obtain ⟨M, E, a, _, c, d⟩ := ph_pt.1 hY
    rw [dG_hi _ (by omega)] at d
    obtain ⟨D, h1, _, h3⟩ := chain hi hit (A' := []) a ((ex_nil (by omega)).1 c) (big_pk i) (fun n D h1 h2 h3 => ⟨D, h1, h2, h3⟩) n
    exact ⟨D, D, h1, h3.le d, h1, h3.le d⟩
  · rw [plug_app] at hY
    obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 hY
    rw [dG_hi _ (by omega)] at d
    have b := b (by omega)
    obtain ⟨x, s, hE, hs⟩ := in_big hi hit he A0 hA c
    have out : ∀ n D, Ph N t (it S i (A0 ++ [(P, e)]) n) D → Le l M D → Fa l oG D (A M E.g) →
        ∃ Y', Ph N t (plug (A0 ++ [(P, e)]) (it S i (A0 ++ [(P, e)]) n)) Y' ∧ Le l M Y' ∧ Fa l oG Y' (A M E.g) := by
      intro n D h1 h2 h3
      obtain ⟨E', c', f⟩ := in_ex hi hit h1 he A0 hA E c
      obtain ⟨D', g1, g2, g3⟩ := in_dm hi hit h1 he h3.o A0 hA M E b h2 c (.refl _)
      rw [plug_app]
      refine ⟨A D' (dG e E'), ph_pt.2 ⟨D', E', a.up (h2.trans g2), fun _ => g1, c', .refl _⟩, (h2.trans g2).trans (le_A _ _), ?_⟩
      rw [dG_hi E' (by omega)]
      exact (f.g.fa2 g3).shut (gq_d le_rfl h3) le_rfl
    have hS : Ph N t S M := in_S hi hit A0 (fun f hf => by
      rcases hA with rfl | ⟨_, hA⟩
      · cases hf
      · rw [hA f hf]; omega) M b
    obtain ⟨D, h1, h2, h3⟩ := chain hi hit hS hE hs out n
    obtain ⟨Y', g1, _, g3⟩ := out n D h1 h2 h3
    exact ⟨Y', D, g1, g3.le d, h1, h3.le d⟩
end high

variable (t N) in
/-- The same as `Im`, for the frames of kinds above `l` that a call has below it. -/
structure Ih (Z R' R : F) : Prop where
  h : ∀ M, Dm N t R M → Ph N t R M
  a : ∀ M, Ph N t R M → ∃ D, Ph N t Z D ∧ Fa l oG D M
  b : ∀ D, Ph N t Z D → ∀ k, l < k → ∀ E, Ex N t k R E → ∃ E', Ex N t k R' E' ∧ Fa (l + 1) (dG l D) E' E
  c : ∀ Y, Ph N t R Y → ∃ Y', Ph N t R' Y' ∧ Fa l oG Y' Y
theorem Ih.up {Z R' R} (h : Ih N t Z R' R) (P) {j} (hj : l < j) : Ih N t Z (pt P j R') (pt P j R) := by
  have ha : ∀ Y, Ph N t (pt P j R) Y → ∃ Y', Ph N t (pt P j R') Y' ∧ Fa l oG Y' Y := by
    intro Y hY
    obtain ⟨M, E, a, b, c, d⟩ := ph_pt.1 hY
    have hM := h.h M (b hj)
    obtain ⟨D, d1, d2⟩ := h.a M hM
    obtain ⟨E', c', f⟩ := h.b D d1 j hj E c
    obtain ⟨Y2, y1, y2⟩ := h.c M hM
    refine ⟨A (A M oG) (dG j E'), ph_pt.2 ⟨A M oG, E', a.up (le_A _ _), fun _ => y1.dm.up y2.join, c', .refl _⟩, ?_⟩
    rw [dG_hi _ hj] at d ⊢
    exact ((f.g.fa2 (z_fa (q := l) (E.pt 1)).o).shut (gq_d le_rfl (d2.le (le_A _ _))) le_rfl).le d
  refine ⟨fun M => (dm_hi hj).1, fun Y hY => ?_, fun D hD k hk E hE => ?_, ha⟩
  · obtain ⟨M, E, _, b, _, d⟩ := ph_pt.1 hY
    obtain ⟨D, d1, d2⟩ := h.a M (h.h M (b hj))
    exact ⟨D, d1, (d2.le (le_A _ _)).le d⟩
  · obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi hk).1 hE
    · obtain ⟨G', c', f⟩ := h.b D hD j hj G c
      refine ⟨_, (ex_hi hk).2 ⟨E0, a, .inl ⟨b, G', c', .refl _⟩⟩, Fa.le ?_ d⟩
      rw [dG_hi G' hj, dG_hi G hj]; exact f.g.fa _
    · obtain ⟨V', c', f⟩ := ha V c
      exact ⟨_, (ex_hi hk).2 ⟨E0, a, .inr ⟨b, V', c', .refl _⟩⟩, (((f.dl (sz_o l)).gc _).fa E0).o.le d⟩
theorem Ih.cl {Z R' R} (h : Ih N t Z R' R) : Cl t N l R' R := fun k hk Y hY => by
  obtain ⟨Y', a, b⟩ := Lw.im h.c ((ex_lo hk).1 hY) fun j _ _ => sz_o j
  exact ⟨Y', (ex_lo hk).2 a, b⟩
theorem Ih.fin {Z} (hl : l < t) (B' : Ctx) : ∀ {R' R}, Ih N t Z R' R → Cl t N 0 (plug B' R') (plug B' R) := by
  induction B' with
  | nil => exact fun h k hk Y hY => by obtain ⟨Y', a, b⟩ := h.cl k (by omega) Y hY; exact ⟨Y', a, b.wk (Nat.zero_le _)⟩
  | cons f B' ih =>
    intro R' R h
    obtain ⟨P, j⟩ := f
    rcases Nat.lt_or_ge l j with q | q
    · exact ih (h.up P q)
    · exact ((h.cl.up le_rfl hl P q).plug (sz_o l) B' fun f _ => sz_o f.2).cl
theorem high_go {S i} (hi : l ≤ i) (hit : i < t) {A' : Ctx} (hA : Fr t i A') (n) :
    Ih N t (it S i A' n) (plug A' (it S i A' n)) (plug A' (pt S (i + 1) nil)) := by
  have hc : ∀ Y, Ph N t (plug A' (pt S (i + 1) nil)) Y → ∃ Y', Ph N t (plug A' (it S i A' n)) Y' ∧ Fa l oG Y' Y := fun Y hY => by
    obtain ⟨Y', _, a, b, _⟩ := core hi hit hA n hY; exact ⟨Y', a, b⟩
  refine ⟨fun M hM => ?_, fun M hM => ?_, fun D hD k hk E hE => ?_, hc⟩
  · rcases hA with rfl | ⟨A0, P, e, rfl, he, hA⟩
    · exact (dm_hi (by omega)).1 hM
    · rw [plug_app] at hM ⊢; exact (dm_hi (by omega)).1 hM
  · obtain ⟨_, D, _, _, a, b⟩ := core hi hit hA n hM; exact ⟨D, a, b⟩
  · rcases hA with rfl | ⟨A0, P, e, rfl, he, hA⟩
    · rcases Nat.lt_or_ge i k with q | q
      · exact base hi hit hD q hE
      · obtain ⟨E0, a, ⟨b, _⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi hk).1 hE
        · omega
        · obtain ⟨V', c', f⟩ := hc V c
          rw [min_eq_right (by omega)] at d
          cases n with
          | zero => exact ⟨E0, a, Fa.le ⟨lt_A _ _, fun j hj e he => .inl ((Cv.of he).lf hj)⟩ d⟩
          | succ n =>
            refine ⟨_, (ex_hi hk).2 ⟨E0, a, .inr ⟨by omega, V', c', .refl _⟩⟩, ?_⟩
            rw [min_eq_right q]
            exact (((f.dl (sz_o l)).gc _).fa E0).o.le d
    · rw [plug_app] at hE ⊢
      obtain ⟨E0, a, ⟨b, G, c, d⟩ | ⟨b, V, c, d⟩⟩ := (ex_hi hk).1 hE
      · obtain ⟨rfl, rfl⟩ := b
        obtain ⟨G', c', f⟩ := in_ex hi hit hD he A0 hA G c
        refine ⟨_, (ex_hi hk).2 ⟨E0, a, .inl ⟨⟨rfl, rfl⟩, G', c', .refl _⟩⟩, Fa.le ?_ d⟩
        rw [dG_hi G' (by omega), dG_hi G (by omega)]; exact f.g.fa _
      · obtain ⟨V', c', f⟩ := hc V (by rw [plug_app]; exact c)
        rw [plug_app] at c'
        exact ⟨_, (ex_hi hk).2 ⟨E0, a, .inr ⟨b, V', c', .refl _⟩⟩, (((f.dl (sz_o l)).gc _).fa E0).o.le d⟩

/-! ## The ranks -/
theorem exists_ph (W) : (∃ Y, Ph N t W Y) ∧ ∀ k, ∃ E, Ex N t k W E := by
  induction W with
  | nil => exact ⟨⟨bs, trivial⟩, fun k => ⟨eb k, fun _ => .refl _⟩⟩
  | pt S j X i1 i2 =>
    obtain ⟨⟨Y1, a1⟩, b1⟩ := i1
    obtain ⟨⟨Y2, a2⟩, b2⟩ := i2
    obtain ⟨M, m1, m2⟩ := ex_join Y1 Y2
    obtain ⟨E, e⟩ := b2 j
    have hY : Ph N t (pt S j X) (A M (dG j E)) :=
      ph_pt.2 ⟨M, E, a1.up (m1.wk (Nat.le_succ l)), fun _ => a2.dm.up (m2.wk (Nat.le_succ l)), e, .refl _⟩
    refine ⟨⟨_, hY⟩, fun k => ?_⟩
    rcases Nat.lt_or_ge l k with q | q
    · obtain ⟨E0, e0⟩ := b1 k
      by_cases c : j = t ∧ k = t
      · exact ⟨_, (ex_hi q).2 ⟨E0, e0, .inl ⟨c, E, e, .refl _⟩⟩⟩
      · exact ⟨_, (ex_hi q).2 ⟨E0, e0, .inr ⟨c, _, hY, .refl _⟩⟩⟩
    · exact ⟨_, (ex_lo q).2 (.of hY (.refl _))⟩
variable {m : ℕ → ℕ∞}
/-- **Every call falls.** -/
theorem call (hl : l < t) (h2 : ∀ i, l < i → i < t → m i ≤ 1) {w v} (hw : Kd t w)
    (s : Step (Bd m) w v) : Cl t N 0 v w := by
  cases s with
  | top => exact (left_im v nil (Nat.zero_le l)).cl
  | zero P j B' S n => exact ((zero_im P j S n).plug (sz_o l) B' fun f _ => sz_o f.2).cl
  | go A' B' S i n g =>
    obtain ⟨c, k⟩ := RoadFootSwallow.kd_plug.1 hw
    rcases Nat.lt_or_ge i l with q | q
    · -- all frames down to the first one of kind ≤ i
      have cut : ∀ C : Ctx, (∀ f ∈ C, i < f.2) ∨ ∃ C1 P j C2, C = C1 ++ (P, j) :: C2 ∧ (∀ f ∈ C1, i < f.2) ∧ j ≤ i := by
        intro C
        induction C with
        | nil => exact .inl (by simp)
        | cons f C ih =>
          rcases Nat.lt_or_ge i f.2 with r | r
          · rcases ih with h | ⟨C1, P, j, C2, rfl, h, hj⟩
            · exact .inl (List.forall_mem_cons.2 ⟨r, h⟩)
            · exact .inr ⟨f :: C1, P, j, C2, rfl, List.forall_mem_cons.2 ⟨r, h⟩, hj⟩
          · exact .inr ⟨[], f.1, f.2, C, rfl, by simp, r⟩
      have ap : ∀ {A2 : Ctx}, (∀ f ∈ A2, i < f.2) → ∀ f ∈ A' ++ A2, i < f.2 := fun h f hf =>
        (List.mem_append.1 hf).elim (fun h => g.1 f h) (h f)
      rcases cut B' with h | ⟨C1, P, j, C2, rfl, h, hj⟩
      · intro k hk Y hY
        obtain ⟨Y', a, b⟩ := low_cl q hl (ap h) n k (by omega) Y hY
        exact ⟨Y', a, b.wk (Nat.zero_le _)⟩
      · have e : ∀ X, plug (A' ++ (C1 ++ (P, j) :: C2)) X = plug C2 (pt P j (plug (A' ++ C1) X)) := fun X => by
          rw [← List.append_assoc, plug_app]; rfl
        rw [e, e]
        exact (((low_cl q hl (ap h) n).up q.le hl P hj).plug (sz_o l) C2 fun f _ => sz_o f.2).cl
    · rw [plug_app, plug_app]
      refine (high_go q k.2.1 ?_ n).fin hl B'
      rcases List.eq_nil_or_concat A' with rfl | ⟨A0, ⟨P, e⟩, rfl⟩
      · exact .inl rfl
      · rw [List.concat_eq_append] at *
        refine .inr ⟨A0, P, e, rfl, g.1 (P, e) (by simp), ?_⟩
        rcases Nat.lt_or_ge (i + 1) t with r | r
        · have := g.2.1.trans (h2 _ (by omega) r)
          left
          have : (A0 ++ [(P, e)]).length ≤ 1 := by exact_mod_cast this
          simpa using this
        · right
          have al : ∀ f ∈ A0 ++ [(P, e)], f.2 = t := fun f hf => by
            have a := g.1 f hf
            have b := (c f (List.mem_append_left _ hf)).2
            omega
          exact ⟨al (P, e) (by simp), fun f hf => al f (by simp [hf])⟩
theorem rank_le [WellFoundedLT E] (hl : l < t) (h2 : ∀ i, l < i → i < t → m i ≤ 1) {w}
    (a : Acc (Dn (Bd m)) w) (hw : Kd t w) : ∀ Y, Ex N t 0 w Y → a.rank ≤ typein (α := E) (· < ·) (N.D Y.1) := by
  induction a with
  | intro w a ih =>
    intro Y hY
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ?_
    obtain ⟨Y', a, b⟩ := call hl h2 hw s 0 le_rfl Y hY
    refine (ih v s (RoadFootSwallow.kd_step hw s) Y' a).trans_lt ?_
    have := b.dl0
    rw [N.d0, N.d0] at this
    exact (typein_lt_typein _).2 (N.em_lt.lt_iff_lt.1 this)
end dom

/-- **From above.** Kinds l + 1, …, t − 1 with bounds 0 or 1, all others with any bounds: the word 0 (t + 2) has at most the size of F nested
l + 1 times more, over two points. -/
theorem start_le {l t : ℕ} {m : ℕ → ℕ∞} (hl : l < t) (h2 : ∀ i, l < i → i < t → m i ≤ 1)
    {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn (l + 1)).D (Fin 2) E) : (ends_bd m (start t)).rank ≤ typeLT E := by
  obtain ⟨T, _, ⟨N⟩⟩ := ex_fl (l + 1) (Fin 2) E K
  refine RoadFootOne.rank_up _ fun v s => ?_
  obtain ⟨k, rfl⟩ := RoadFootOne.first s rfl
  obtain ⟨Y, hY⟩ := (exists_ph (N := N) (t := t) (pt nil 0 (it nil t [] k))).2 0
  exact (rank_le (N := N) hl h2 (w := pt nil 0 (it nil t [] k)) _ ⟨trivial, Nat.zero_le _, RoadFootSwallow.kd_it k⟩ Y hY).trans_lt (typein_lt_type _ _)
/-- **Exactly.** Kinds 1, …, l with bounds of at least 2 or none, kinds l + 1, …, t − 1 with bounds 0 or 1 in any order, kind `t` with a bound
of at least 2 or none: the word 0 (t + 2) has the size of F nested l + 1 times more. The bounds 0 and 1 do not count. -/
theorem start_eq {l t : ℕ} {m : ℕ → ℕ∞} (hl : l < t) (h1 : ∀ i, 0 < i → i ≤ l → 2 ≤ m i) (h2 : ∀ i, l < i → i < t → m i ≤ 1) (h3 : 2 ≤ m t)
    {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn (l + 1)).D (Fin 2) E) : (ends_bd m (start t)).rank = typeLT E := by
  refine le_antisymm (start_le hl h2 K) ?_
  let I : Set ℕ := {i | 0 < i ∧ i ≤ l ∨ i = t}
  have low : ∀ k ≤ l, lv I k = k := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun h => by rw [lv_in (I := I) (.inl ⟨Nat.succ_pos k, h⟩), ih (by omega)]
  have mid : ∀ k, l ≤ k → k < t → lv I k = l := fun k h => by
    induction k, h using Nat.le_induction with
    | base => exact fun _ => low l le_rfl
    | succ k h ih => exact fun q => by rw [lv_out I (fun r => by rcases r with r | r <;> omega), ih (by omega)]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  refine RoadFootRankTable.below (I := I) (fun i hi => ?_) (by rw [lv_in (I := I) (.inr rfl), mid s (by omega) (by omega)]) K
  rcases hi with hi | rfl
  · exact h1 i hi.1 hi.2
  · exact h3
/-- Such lists have the same rank as l + 1 kinds without bounds. -/
theorem same {l t : ℕ} {m : ℕ → ℕ∞} (hl : l < t) (h1 : ∀ i, 0 < i → i ≤ l → 2 ≤ m i) (h2 : ∀ i, l < i → i < t → m i ≤ 1) (h3 : 2 ≤ m t) :
    (ends_bd m (start t)).rank = (ends (start (l + 1))).rank := by
  obtain ⟨E, _, _, ⟨K⟩⟩ := ex_fn (l + 1) (Fin 2)
  rw [start_eq hl h1 h2 h3 K, RoadFootRankAll.start_eq _ K]
/-- The two smallest cases: bounds (none, 0, none) and (2, 1, none), the word 0 5; F nested three times in all. -/
theorem none_zero_none {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn 2).D (Fin 2) E) :
    (ends_bd (fun i => if i = 2 then 0 else ⊤) (start 3)).rank = typeLT E :=
  start_eq (l := 1) (by omega) (fun i h0 h => by rw [if_neg (by omega)]; exact le_top) (fun i h h' => by rw [if_pos (by omega)]; exact bot_le)
    (by rw [if_neg (by omega)]; exact le_top) K
theorem two_one_none {E : Type} [LinearOrder E] [WellFoundedLT E] (K : Col (Fn 2).D (Fin 2) E) :
    (ends_bd (fun i => if i = 1 then 2 else if i = 2 then 1 else ⊤) (start 3)).rank = typeLT E :=
  start_eq (l := 1) (by omega) (fun i h0 h => by rw [if_pos (by omega)]) (fun i h h' => by rw [if_neg (by omega), if_pos (by omega)])
    (by rw [if_neg (by omega), if_neg (by omega)]; exact le_top) K
end LogicUnity.CrossRepo.RoadFootMix
