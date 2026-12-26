import LogicUnity.CrossRepo.RoadFootTermRank
import LogicUnity.CrossRepo.RoadCrossRootFoothillLabels

/-!
# A leaf with the label ω

`FoothillLabels.St`: one row, points with labels from a well-order; a leaf takes any smaller label, and passes over any points with greater labels than the new
one. No distinction between successors and limits is made, no fundamental sequence is chosen. All runs end (`hydra_wf`). Here its ranks `rk`.

* `rk_eq`: for finite labels the ranks are those of the words without bounds (`RoadFootReachEnds.ends`).
* `rk_omega`: **the leaf with the first infinite label, in a point 0, has as rank the order type of all normal sums of terms `D_0 a`** with all `D_n`, the
  supremum of the ranks of the words 0 2, 0 3, 0 4, …; `rk_omega_psi`: the same for the abstract description of the notation.
* `rk_beyond`: one more point with this label, and the rank is greater; `rk_next`: so it is for the leaf with any greater label.
-/

namespace LogicUnity.CrossRepo.RoadFootLabel
open Relation RoadFootReachMono RoadFootReachEnds
open RoadFootTwoAll (start)
open RoadFootTermRank (Terms sup_eq)
open FoothillLabels (St hydra_wf)
open Ordinal

variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι]
/-- The rank of a forest with labels. -/
noncomputable def rk (X : FoothillLabels.G ι) : Ordinal := (hydra_wf.apply X).rank
theorem rk_lt {X Y : FoothillLabels.G ι} (h : St X Y) : rk Y < rk X := Acc.rank_lt_of_rel (hydra_wf.apply X) h
theorem rk_le {X : FoothillLabels.G ι} {o} (h : ∀ Y, St X Y → rk Y < o) : rk X ≤ o := by
  unfold rk; rw [Acc.rank_eq]; exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt (h v s)

/-- The first infinite label `o`: below it there are just the labels `e 0 < e 1 < …`. -/
structure Om (e : ℕ → ι) (o : ι) : Prop where
  mono : StrictMono e
  lt : ∀ n, e n < o
  ex : ∀ i < o, ∃ n, i = e n

section emb
variable (e : ℕ → ι)
def em : F → FoothillLabels.G ι | F.nil => .nil | F.pt S k X => .pt (em S) (e k) (em X)
def ec (C : Ctx) : FoothillLabels.Cx ι := C.map fun f => (em e f.1, e f.2)
omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem em_plug (C) : ∀ X, em e (plug C X) = FoothillLabels.plug (ec e C) (em e X) := by
  induction C with
  | nil => exact fun _ => rfl
  | cons f C ih => exact fun X => ih _
omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem em_it (S i A n) : em e (it S i A n) = FoothillLabels.it (em e S) (e i) (ec e A) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [it, FoothillLabels.it, em, em_plug, ih]
omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem em_rep (P j S n) : em e (rep P j S n) = FoothillLabels.rep (em e P) (e j) (em e S) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep, FoothillLabels.rep, em, ih]
omit [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι] in
theorem ec_app (A B) : ec e (A ++ B) = ec e A ++ ec e B := List.map_append
variable {e}
omit [WellFoundedLT ι] [OrderBot ι] in
theorem fwd (he : StrictMono e) {w v} (h : Step (Free Set.univ) w v) : St (em e w) (em e v) := by
  cases h with
  | top => exact .off [] _ _
  | zero P j B S k => rw [em_plug, em_plug, em_rep]; exact .side _ _ _ _ _ k
  | go A B S i k h =>
    rw [em_plug, em_plug, em_it, ec_app]
    refine .go _ _ _ _ _ k (he (Nat.lt_succ_self i)) fun f hf => ?_
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    rcases h with rfl | ⟨_, h⟩
    · cases hg
    · exact he (h g hg)
theorem ex_free (i C) : ∃ A B, C = A ++ B ∧ Free Set.univ i A B := by
  obtain ⟨A, B, h, h'⟩ := ex_max Set.univ i C; exact ⟨A, B, h, max_free h'⟩
omit [WellFoundedLT ι] [OrderBot ι] in
theorem leaf {w C S κ} (h : em e w = FoothillLabels.plug C (.pt S κ .nil)) :
    ∃ C' S' k, w = plug C' (F.pt S' k F.nil) ∧ C = ec e C' ∧ S = em e S' ∧ κ = e k := by
  rcases RoadFootWords.last w with rfl | ⟨C', S', k, rfl⟩
  · exact absurd h.symm (FoothillLabels.plug_ne C (by simp))
  · rw [em_plug] at h
    obtain ⟨a, b, c⟩ := FoothillLabels.plug_inj h
    exact ⟨C', S', k, rfl, a.symm, b.symm, c.symm⟩
omit [WellFoundedLT ι] [OrderBot ι] in
theorem back (he : StrictMono e) (hi : ∀ n, ∀ i < e n, ∃ m, i = e m) {w Y} (h : St (em e w) Y) :
    ∃ v, Y = em e v ∧ TransGen (Step (Free Set.univ)) w v := by
  generalize q : em e w = X at h
  cases h with
  | off C S κ =>
    obtain ⟨C, S, k, rfl, rfl, rfl, rfl⟩ := leaf q
    exact ⟨plug C S, (em_plug _ _ _).symm, .single (rem' ex_free C S k)⟩
  | side P j B S κ n =>
    obtain ⟨C, S, k, rfl, a, rfl, rfl⟩ := leaf q
    obtain ⟨⟨P', j'⟩, C, rfl, b, rfl⟩ := List.map_eq_cons_iff.1 a.symm
    cases b
    exact ⟨plug C (rep P' j' S n), by rw [em_plug, em_rep]; rfl, .tail' (lower ex_free _ _ (Nat.zero_le k)) (.zero ..)⟩
  | go A B S κ i n a b =>
    obtain ⟨C, S, k, rfl, c, rfl, rfl⟩ := leaf q
    obtain ⟨A, B, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 c.symm
    obtain ⟨i, rfl⟩ := hi _ _ a
    refine ⟨plug (A ++ B) (it S i A n), by rw [em_plug, em_it, ec_app]; rfl, .tail' (lower ex_free _ _ (he.lt_iff_lt.1 a)) (.go A B S i n (.inr ⟨trivial, fun f hf => ?_⟩))⟩
    exact he.lt_iff_lt.1 (b _ (List.mem_map.2 ⟨f, hf, rfl⟩))
/-- **Finite labels: the ranks of the words without bounds.** -/
theorem rk_eq (he : StrictMono e) (hi : ∀ n, ∀ i < e n, ∃ m, i = e m) (w : F) : rk (em e w) = (ends w).rank := by
  obtain ⟨a, ha⟩ := rank_free (ends w)
  rw [← ha]
  refine le_antisymm ?_ ?_
  · clear ha
    induction o : a.rank using WellFoundedLT.induction generalizing w with
    | _ o ih =>
      subst o
      refine rk_le fun Y s => ?_
      obtain ⟨v, rfl, t⟩ := back he hi s
      obtain ⟨b, l⟩ := rank_trans a t
      exact (ih _ l v b rfl).trans_lt l
  · clear ha
    induction a with
    | intro w a ih =>
      rw [Acc.rank_eq]
      exact Ordinal.iSup_le fun ⟨v, s⟩ => Order.succ_le_of_lt ((ih v s).trans_lt (rk_lt (fwd he s)))
end emb

/-- A point with the least label, and in it a leaf with the label `o`. -/
def st (o : ι) : FoothillLabels.G ι := .pt .nil ⊥ (.pt .nil o .nil)
variable {e : ℕ → ι} {o : ι}
omit [WellFoundedLT ι] in
theorem Om.bot (h : Om e o) : e 0 = ⊥ := by
  by_contra c
  obtain ⟨n, hn⟩ := h.ex ⊥ (bot_le.trans_lt (h.lt 0))
  exact absurd (h.mono.monotone (Nat.zero_le n)) (not_le.2 (hn ▸ bot_lt_iff_ne_bot.2 c))
omit [WellFoundedLT ι] [OrderBot ι] in
theorem Om.low (h : Om e o) (n) (i) (l : i < e n) : ∃ m, i = e m := h.ex i (l.trans (h.lt n))
/-- **The leaf ω: all of Buchholz's terms `D_0 a` with finite indices.** -/
theorem rk_omega (h : Om e o) : rk (st o) = typeLT Terms := by
  have eq := rk_eq h.mono h.low
  have he0 := h.bot
  have r0 : ∀ n, rk (em e (start n)) < rk (st o) := fun n => rk_lt <| by
    have := St.go (ι := ι) [] [(.nil, ⊥)] .nil o (e (n + 1)) 1 (h.lt _) (by simp)
    simpa [start, em, he0, st, FoothillLabels.plug, FoothillLabels.it] using this
  rw [← sup_eq]
  refine le_antisymm (rk_le fun Y s => ?_) (Ordinal.iSup_le fun n => by rw [← eq]; exact (r0 n).le)
  have top : ∀ {n v}, TransGen (Step (Max Set.univ)) (start n) v → rk (em e v) < ⨆ n, (ends (start n)).rank := fun {n v} t => by
    obtain ⟨b, l⟩ := rank_trans (ends (start n)) t
    rw [eq]; exact l.trans_le (Ordinal.le_iSup (fun n => (ends (start n)).rank) n)
  have go : ∀ i n, Step (Max Set.univ) (start i) (F.pt F.nil 0 (it F.nil i [] n)) := fun i n =>
    .go [] [(F.nil, 0)] F.nil i n ⟨fun _ => rfl, fun _ => ⟨by simp, fun f B' e => by cases e; exact Nat.succ_pos i⟩⟩
  generalize q : st o = X at s
  cases s with
  | off C S κ =>
    obtain ⟨rfl, rfl, rfl⟩ := FoothillLabels.plug_inj (C := [(.nil, ⊥)]) q
    simpa [em, he0, it, FoothillLabels.plug] using top (.single (go 0 0))
  | side P j B S κ n =>
    obtain ⟨a, rfl, rfl⟩ := FoothillLabels.plug_inj (C := [(.nil, ⊥)]) q
    cases a
    have := top (v := rep F.nil 0 F.nil n) (.tail (.single (go 0 1)) (.zero F.nil 0 [] F.nil n))
    rw [em_rep, he0] at this; exact this
  | go A B S κ i n a b =>
    obtain ⟨c, rfl, rfl⟩ := FoothillLabels.plug_inj (C := [(.nil, ⊥)]) q
    obtain ⟨i, rfl⟩ := h.ex i a
    have hA : A = [] := by
      cases A with
      | nil => rfl
      | cons f A =>
        have c := (List.cons.inj c).1
        exact absurd (c ▸ b _ List.mem_cons_self) not_lt_bot
    subst hA; cases c
    have := top (.single (go i n))
    simpa [em, em_it, he0, ec, FoothillLabels.plug] using this
/-- The same size in the abstract description of the notation. -/
theorem rk_omega_psi (h : Om e o) : haveI := RnDilatorIteratedCollapse.psi_wellFounded ℕ RnDilatorIteratedCollapse.omegaDilator
    rk (st o) = typeLT {x : RnDilatorIteratedCollapse.Psi ℕ RnDilatorIteratedCollapse.omegaDilator.toPredilator //
      (RnDilatorIteratedCollapse.thm_2_9 _ _).piFst x = 0} := (rk_omega h).trans RoadFootTermRank.type_psi
/-- **One more point with the label ω goes beyond.** -/
theorem rk_beyond (h : Om e o) : typeLT Terms < rk (.pt .nil ⊥ (.pt .nil o (.pt .nil o .nil)) : FoothillLabels.G ι) := by
  rw [← rk_omega h]; exact rk_lt (.off [(.nil, o), (.nil, ⊥)] .nil o)
theorem rk_next (h : Om e o) {p} (l : o < p) : typeLT Terms < rk (st p) := by
  rw [← rk_omega h]; exact rk_lt (St.go (ι := ι) [] [(.nil, ⊥)] .nil p o 1 l (by simp))
/-- The labels 0, 1, 2, …, ω. -/
theorem om_top : Om (fun n : ℕ => (n : WithTop ℕ)) ⊤ :=
  ⟨fun _ _ h => by exact_mod_cast h, fun n => WithTop.coe_lt_top n, fun i h => by
    obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.1 h.ne; exact ⟨n, rfl⟩⟩
end LogicUnity.CrossRepo.RoadFootLabel
