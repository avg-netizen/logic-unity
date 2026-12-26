import LogicUnity.CrossRepo.RoadFootTermSelf
import LogicUnity.CrossRepo.RoadFootBuchholzLow

/-!
# Words without bounds and Buchholz's notation: each word is a term

One row, no bound on the reach, words that begin with 0. `term w` is a sum of terms `D_0 a`, normal in Buchholz's sense (`Ot`; the terms are written out, with
the literal set `G_k`, `RoadFootTermMap.Gb`), all `D_k` with finite `k` allowed inside.

* `rank_le_iff`: the ranks of two words are ordered as their terms.
* `term_word`: each normal term `t`, read as a word (`D_k a` = a point with jump `k + 1` and contents `a`), has the term `t`. So up to equal rank the words are
  exactly the normal terms, and `w` has the rank of the word `term w` (`rank_term`).
* `rank_eq`: **the rank of a word is the order type of the normal terms below its term**; `word_rank_eq`: the same for `RoadFootWords.call`.
* `rank_word`, `start_term`: the word written like the normal term `t` has the order type below `t`; 0 (n + 2) is `D_0 D_(n+1) 0`.
* `sup_eq`: the words 0 2, 0 3, 0 4, … reach the order type of all normal terms; `type_psi`: this is the order type of the terms `D_0 τ` in the abstract
  description of the notation by Freund and Rathjen (`NuCollapse` for ω and X ↦ ω^X).
-/

namespace LogicUnity.CrossRepo.RoadFootTermRank
open RoadFootRowOrder (T ch Mem nil_le not_lt_nil add add_lt add_ge put put_le lt_add z_step cn mem_add)
open RoadFootRowOrder.T RoadFootTermMap RoadFootTermSelf Ordinal
open RoadFootRowAll (key good m m_lt e_le v_pt v)
open RoadFootReachMono RoadFootReachEnds
open RoadFootWords (Z Same Called)
open RoadFootRankAll (below_start)
open RoadFootTwoAll (start)
open RnDilatorIteratedCollapse (NuCollapse omegaDilator Psi)

/-- All children have kind 0. -/
def Kz (t : T) : Prop := ∀ k X, Mem (ch k X) t → k = 0
/-- The normal sums of terms `D_0 a`. -/
def Ot (t : T) : Prop := Nb t ∧ Kz t
theorem ot_b {t} (h : Ot t) : B 1 t := ⟨h.1, fun y g => by
  exfalso
  have : ∀ {t}, Kz t → ¬ Gb 1 y t := fun {t} => by
    induction t with
    | nil => exact fun _ h => h
    | cons k X R _ ih =>
      intro h g
      rcases g with g | g
      · have := h k X (.inl rfl); omega
      · exact ih (fun k X m => h k X (.inr m)) g
  exact this h.2 g⟩
/-- The term of a word. -/
noncomputable def term (w : F) : T := ph 1 (key w)
theorem kz_key : ∀ {w}, Z w → Kz (key w)
  | F.nil, _ => fun _ _ h => h.elim
  | F.pt S k X, h => by
    obtain ⟨rfl, h⟩ := h
    intro k' Y g
    rw [key, v_pt, e_le (by omega), m_lt (by omega), put_le (nil_le _)] at g
    rcases mem_add g with g | g
    · exact kz_key h k' Y g
    · exact (Prod.mk.injEq .. ▸ toLex_inj.1 g).1
theorem term_mp {w} (h : Z w) : term w = mp (key w) := by
  have := kz_key h
  unfold term ph
  revert this
  cases key w with
  | nil => exact fun _ => rfl
  | cons k X R => exact fun h => fx_ne (by have := h k X (.inl rfl); omega)
theorem term_ot {w} (h : Z w) : Ot (term w) := by
  refine ⟨(ph_b _ 1 _ le_rfl (c_v 1 w)).1, ?_⟩
  rw [term_mp h]
  intro k y g
  obtain ⟨Y, a, _⟩ := mem_mp.1 g
  exact kz_key h k Y a
/-- **The order of the ranks is the order of the terms.** -/
theorem rank_le_iff {w w'} (h : Z w) (h' : Z w') : (ends w).rank ≤ (ends w').rank ↔ term w ≤ term w' := by
  rw [RoadFootRowAll.rank_le_iff h h', ← not_lt, ← not_lt]
  exact not_congr (ph_iff (c_v 1 w') (c_v 1 w)).symm
theorem rank_eq_iff {w w'} (h : Z w) (h' : Z w') : (ends w).rank = (ends w').rank ↔ term w = term w' := by
  rw [le_antisymm_iff, le_antisymm_iff, rank_le_iff h h', rank_le_iff h' h]
/-- The term as a word. -/
def word (t : T) : F := fo t F.nil
theorem z_word {t} (h : Kz t) : Z (word t) := by
  have : ∀ {t S}, Kz t → Z S → Z (fo t S) := fun {t} => by
    induction t with
    | nil => exact fun _ h => h
    | cons k X R _ ih => exact fun h h' => ih (fun k X m => h k X (.inr m)) ⟨h k X (.inl rfl), h'⟩
  exact this h trivial
/-- **A normal term, read as a word, has itself as its term.** -/
theorem term_word {t} (h : Ot t) : term (word t) = t := (self _ 1 t le_rfl (ot_b h)).1
/-- Each word has the rank of exactly one normal term. -/
theorem rank_term {w} (h : Z w) : (ends (word (term w))).rank = (ends w).rank :=
  (rank_eq_iff (z_word (term_ot h).2) h).2 (term_word (term_ot h))
theorem word_lt {t t'} (h : Ot t) (h' : Ot t') : (ends (word t)).rank < (ends (word t')).rank ↔ t < t' := by
  rw [← not_le, rank_le_iff (z_word h'.2) (z_word h.2), term_word h, term_word h', not_le]

/-! ## The size -/
abbrev Terms := {t : T // Ot t}
noncomputable def rkt (t : Terms) : Ordinal.{0} := (ends (word t.1)).rank
theorem rkt_lt {t t' : Terms} : rkt t < rkt t' ↔ t < t' := word_lt t.2 t'.2
instance : WellFoundedLT Terms := ⟨Subrelation.wf (fun h => rkt_lt.2 h) (InvImage.wf rkt Ordinal.lt_wf)⟩
/-- Below a rank there are only ranks. -/
theorem down {w} (hz : Z w) : ∀ {β}, β < (ends w).rank → ∃ u, Z u ∧ (ends u).rank = β := by
  generalize ha : ends w = a
  clear ha
  induction a with
  | intro w a ih =>
    intro β h
    rw [Acc.rank_eq, Ordinal.lt_iSup_iff] at h
    obtain ⟨⟨u, s⟩, h⟩ := h
    rcases (Order.lt_succ_iff.1 h).eq_or_lt with e | l
    · exact ⟨u, z_step s hz, e.symm⟩
    · exact ih u s (z_step s hz) l
theorem rkt_eq (t : Terms) : rkt t = typein (α := Terms) (· < ·) t := by
  induction t using WellFoundedLT.induction with
  | _ t ih =>
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · obtain ⟨u, hu, e⟩ := down (z_word t.2.2) h
      have e' : rkt ⟨term u, term_ot hu⟩ = _ := (rank_term hu).trans e
      have l : (⟨term u, term_ot hu⟩ : Terms) < t := rkt_lt.1 (e'.trans_lt h)
      exact absurd ((ih _ l).symm.trans e') ((typein_lt_typein _).2 l).ne
    · obtain ⟨u, e⟩ := typein_surj (α := Terms) (· < ·) (h.trans (typein_lt_type _ t))
      have l : u < t := (typein_lt_typein (α := Terms) (· < ·)).1 (e.trans_lt h)
      exact absurd ((ih u l).trans e) (rkt_lt.2 l).ne
/-- **The rank of a word is the order type of the normal terms below its term.** -/
theorem rank_eq {w} (h : Z w) : (ends w).rank = typeLT {t : Terms // t.1 < term w} := by
  rw [← rank_term h]
  exact rkt_eq ⟨term w, term_ot h⟩
/-- The word written like a normal term has the order type of the normal terms below this term. -/
theorem rank_word {t} (h : Ot t) : (ends (word t)).rank = typeLT {t' : Terms // t'.1 < t} := by
  rw [rank_eq (z_word h.2), term_word h]
/-- The word 0 (n + 2) is the term D_0 D_(n+1) 0. -/
theorem start_term (n : ℕ) : (ends (start n)).rank = typeLT {t : Terms // t.1 < cons 0 (cons (n + 1) nil nil) nil} := by
  refine rank_word (t := cons 0 (cons (n + 1) nil nil) nil) ⟨⟨⟨⟨⟨trivial, fun _ h => h.elim⟩, fun _ _ h => h.elim, trivial⟩, ?_⟩, fun _ _ h => h.elim, trivial⟩, ?_⟩
  · rintro x (⟨_, rfl | h⟩ | h)
    exacts [nil_lt' _ _ _, h.elim, h.elim]
  · intro k X h
    exact (mem_cons'.1 h).elim And.left False.elim
/-- The same for words as lists of numbers, `RoadFootWords.call` without limits; `X` is the forest of `w` (`RoadFootRowOrder.ex_forest`). -/
theorem word_rank_eq {w X} (h : Same w X) (a : Acc (Called fun _ => none) w) : a.rank = typeLT {t : Terms // t.1 < term X} := by
  rw [RoadFootRowOrder.word_rank h a, rank_eq h.2.2]
theorem ex_kd : ∀ w : F, ∃ n, RoadFootReachCount.Kd n w
  | F.nil => ⟨0, trivial⟩
  | F.pt S k X => by
    have mono : ∀ {a b : ℕ}, a ≤ b → ∀ {w}, RoadFootReachCount.Kd a w → RoadFootReachCount.Kd b w := fun {a b} q {w} => by
      induction w with
      | nil => exact fun _ => trivial
      | pt S k X i j => exact fun h => ⟨i h.1, h.2.1.trans q, j h.2.2⟩
    obtain ⟨a, ha⟩ := ex_kd S
    obtain ⟨b, hb⟩ := ex_kd X
    exact ⟨a + b + k, mono (by omega) ha, by omega, mono (by omega) hb⟩
/-- **All words together have the size of the notation.** -/
theorem sup_eq : ⨆ n, (ends (start n)).rank = typeLT Terms := by
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) (le_of_not_gt fun h => ?_)
  · have hz : Z (start n) := ⟨rfl, trivial⟩
    rw [← rank_term hz]
    exact ((rkt_eq ⟨term _, term_ot hz⟩).trans_lt (typein_lt_type _ _)).le
  · obtain ⟨t, e⟩ := typein_surj (α := Terms) (· < ·) h
    obtain ⟨n, hn⟩ := ex_kd (word t.1)
    have l : rkt t < (ends (start n)).rank := below_start hn
    rw [rkt_eq, e] at l
    exact absurd (Ordinal.le_iSup (fun n => (ends (start n)).rank) n) l.not_ge
/-- The written terms and the abstract description of the notation have the same size. -/
theorem type_nu {X : Type} [LinearOrder X] [WellFoundedLT X] (C : NuCollapse ℕ omegaDilator.toPredilator X) :
    typeLT Terms = typeLT {x : X // C.piFst x = 0} := sup_eq.symm.trans (RoadFootBuchholz.sup_nu C)
theorem type_psi : haveI := RnDilatorIteratedCollapse.psi_wellFounded ℕ omegaDilator
    typeLT Terms = typeLT {x : Psi ℕ omegaDilator.toPredilator // (RnDilatorIteratedCollapse.thm_2_9 _ _).piFst x = 0} :=
  sup_eq.symm.trans RoadFootBuchholz.sup_psi
end LogicUnity.CrossRepo.RoadFootTermRank
