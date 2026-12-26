import LogicUnity.CrossRepo.RoadFootIndexRank

/-!
# The height of the whole hydra with labels below κ

`Lb κ X`: all labels of the hydra `X` are below `κ`; `X` need not be normal, and the points at the ground may have any labels.

* `below`: each such hydra has a smaller rank than the leaf κ in a point 0.
* `height`: **the hydra with labels below κ has as height exactly the order type of the normal sums of terms `D_0 a` with indices below κ**, for every
  `κ > ⊥` in any well-order. `height_all`: the same for all labels of a well-order without a greatest element.
-/

namespace LogicUnity.CrossRepo.RoadFootIndexRank
open RoadFootIndex Ordinal
open FoothillLabels (St hydra_wf G)
open RoadFootIndexReach (Mx Emb)
universe u
variable {ι : Type u}
/-- `m` points `i(S)` side by side. -/
def cr (i : ι) (S : G ι) : ℕ → G ι | 0 => .nil | m + 1 => .pt (cr i S m) i S
/-- Bushy hydras with one label. -/
def U (i : ι) : ℕ → T ι | 0 => .nil | n + 1 => cp i (U i n) (n + 1)
theorem w_cp (i : ι) (S m) : w (cp i S m) = cr i (w S) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← cp_one, w_one, ih]; rfl
section
variable [LinearOrder ι]
theorem gb_cp {k i : ι} {S g} : ∀ m, g ∈ Gb k (cp i S m) → g = S ∨ g ∈ Gb k S
  | 0, h => h.elim
  | _ + 1, .inl h => h.2
  | m + 1, .inr h => gb_cp m h
theorem U_lt (i : ι) : ∀ n, U i n < U i (n + 1)
  | 0 => nil_lt
  | n + 1 => cons_lt.2 (.inr ⟨rfl, .inl (U_lt i n)⟩)
theorem U_ok (i k : ι) : ∀ n, ∀ g ∈ Gb k (U i n), g < U i n
  | 0, _, h => h.elim
  | n + 1, g, h => by
    rcases gb_cp _ h with rfl | h
    · exact U_lt i n
    · exact (U_ok i k n g h).trans (U_lt i n)
theorem U_nrm (i : ι) : ∀ n, Nrm (U i n)
  | 0 => trivial
  | n + 1 => by
    have : ∀ m, Nrm (cp i (U i n) m) := by
      intro m
      induction m with
      | zero => trivial
      | succ m ih =>
        refine ⟨U_nrm i n, U_ok i i n, ?_, ih⟩
        cases m with
        | zero => trivial
        | succ m => exact .inr ⟨rfl, le_rfl⟩
    exact this _
theorem U_low {i κ : ι} (h : i < κ) : ∀ n, U i n < one κ .nil
  | 0 => nil_lt
  | _ + 1 => cons_lt.2 (.inl h)
/-- All labels are below `κ`. -/
def Lb (κ : ι) : G ι → Prop | .nil => True | .pt S k X => Lb κ S ∧ k < κ ∧ Lb κ X
/-- All labels are at most `i`. -/
def Le' (i : ι) : G ι → Prop | .nil => True | .pt S k X => Le' i S ∧ k ≤ i ∧ Le' i X
theorem le'_mono {i j : ι} (h : i ≤ j) : ∀ {X : G ι}, Le' i X → Le' j X
  | .nil, _ => trivial
  | .pt _ _ _, a => ⟨le'_mono h a.1, a.2.1.trans h, le'_mono h a.2.2⟩
theorem ex_top {κ i₀ : ι} (h₀ : i₀ < κ) : ∀ X : G ι, Lb κ X → ∃ i < κ, Le' i X
  | .nil, _ => ⟨i₀, h₀, trivial⟩
  | .pt S k X, h => by
    obtain ⟨a, ha, h1⟩ := ex_top h₀ S h.1
    obtain ⟨b, hb, h2⟩ := ex_top h₀ X h.2.2
    exact ⟨max (max a k) b, max_lt (max_lt ha h.2.1) hb, le'_mono (le_max_left _ _ |>.trans (le_max_left _ _)) h1,
      le_max_right _ _ |>.trans (le_max_left _ _), le'_mono (le_max_right _ _) h2⟩
theorem emb_cr {i : ι} : ∀ X : G ι, Le' i X → ∃ N, ∀ n m, N ≤ n → N ≤ m → Emb none X (cr i (w (U i n)) m)
  | .nil, _ => ⟨0, fun n m _ _ => by
      induction m with
      | zero => exact .nil
      | succ m ih => exact .ins _ _ (ih (Nat.zero_le _))⟩
  | .pt S k X, h => by
    obtain ⟨N, h1⟩ := emb_cr S h.1
    obtain ⟨M, h2⟩ := emb_cr X h.2.2
    refine ⟨N + M + 1, fun n m hn hm => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine .pt (h1 _ _ (by omega) (by omega)) h.2.1 (.of _ ?_)
    rw [U, w_cp]
    exact h2 _ _ (by omega) (by omega)
theorem lb_w {κ : ι} : ∀ {t : T ι}, Lab κ t → Lb κ (w t) := by
  have ha : ∀ {S X : G ι}, Lb κ S → Lb κ X → Lb κ (FoothillLabels.app S X) := by
    intro S X hS hX
    induction X with
    | nil => exact hS
    | pt T k X ih _ => exact ⟨ih hX.1, hX.2.1, hX.2.2⟩
  intro t
  induction t with
  | nil => exact fun _ => trivial
  | cons k X R i j => exact fun h => ha ⟨trivial, h.1, i h.2.1⟩ (j h.2.2)
end

variable [LinearOrder ι] [WellFoundedLT ι] [OrderBot ι]
theorem R_emb {X Y : G ι} (e : Emb (some ⊥) X Y) : R X ≤ R Y := by
  obtain ⟨_, l⟩ := RoadFootIndexReach.rank_mono (mx_acc Y) e
  refine l.trans ?_
  have : ∀ x (a : Acc (fun v w : G ι => Mx w v) x), a.rank ≤ R x := by
    intro x a
    induction a with
    | intro x a ih =>
      rw [Acc.rank_eq]
      exact Ordinal.iSup_le fun ⟨y, s⟩ => Order.succ_le_of_lt ((ih y s).trans_lt (R_lt s.st))
  exact this _ _
/-- **Each hydra with labels below κ, normal or not, has a smaller rank than the leaf κ in a point 0.** -/
theorem below {κ : ι} (hκ : ⊥ < κ) {X : G ι} (h : Lb κ X) : R X < R (.pt .nil ⊥ (.pt .nil κ .nil) : G ι) := by
  obtain ⟨i, hi, hX⟩ := ex_top hκ X h
  obtain ⟨N, hN⟩ := emb_cr X hX
  have e : Emb (some ⊥) X (w (one ⊥ (U i (N + 1)))) := by
    refine .wrap .nil le_rfl (.of _ ?_)
    rw [U, w_cp]; exact hN _ _ le_rfl (by omega)
  let t : Sums ι := ⟨one ⊥ (U i (N + 1)), ⟨U_nrm i _, U_ok i ⊥ _, trivial, trivial⟩, rfl, trivial⟩
  let l : Sums ι := ⟨lf κ, lf_sum⟩
  have : R (w t.1) < R (w l.1) := by
    rw [(R_le t).antisymm (le_R t), (R_le l).antisymm (le_R l), pos_lt]
    exact cons_lt.2 (.inr ⟨rfl, .inl (U_low hi _)⟩)
  exact (R_emb e).trans_lt this
/-- **The height of the hydra with labels below κ is the order type of the normal sums of terms `D_0 a` with indices below κ.** -/
theorem height {κ : ι} (hκ : ⊥ < κ) : ⨆ X : {X : G ι // Lb κ X}, Order.succ (R X.1) = typeLT {s : Sums ι // Lab κ s.1} := by
  rw [← rank_leaf hκ]
  refine le_antisymm (Ordinal.iSup_le fun X => Order.succ_le_of_lt (below hκ X.2)) (le_of_forall_lt fun o ho => ?_)
  let l : Sums ι := ⟨lf κ, lf_sum⟩
  have ho' : o < pos l := ho.trans_le (R_le l)
  obtain ⟨s, rfl⟩ := pos_surj ho'
  have hs : Lab κ s.1 := (lt_leaf hκ s.2.1 s.2.2).1 (pos_lt.1 ho')
  refine (Order.lt_succ_of_le (le_R s)).trans_le ?_
  exact Ordinal.le_iSup (fun X : {X : G ι // Lb κ X} => Order.succ (R X.1)) ⟨w s.1, lb_w hs⟩
/-- The same for all labels, if there is no greatest one. -/
theorem height_all [NoMaxOrder ι] : ⨆ X : G ι, Order.succ (R X) = typeLT (Sums ι) := by
  have ex : ∀ X : G ι, ∃ κ, Lb κ X := by
    have up : ∀ {a b : ι}, a ≤ b → ∀ {X : G ι}, Lb a X → Lb b X := by
      intro a b h X
      induction X with
      | nil => exact fun _ => trivial
      | pt S k X i j => exact fun g => ⟨i g.1, g.2.1.trans_le h, j g.2.2⟩
    intro X
    induction X with
    | nil => exact ⟨⊥, trivial⟩
    | pt S k X i j =>
      obtain ⟨a, ha⟩ := i
      obtain ⟨b, hb⟩ := j
      obtain ⟨c, hc⟩ := exists_gt (max (max a k) b)
      have hc' := max_lt_iff.1 hc
      have hc'' := max_lt_iff.1 hc'.1
      exact ⟨c, up hc''.1.le ha, hc''.2, up hc'.2.le hb⟩
  refine le_antisymm (Ordinal.iSup_le fun X => Order.succ_le_of_lt ?_) (le_of_forall_lt fun o ho => ?_)
  · obtain ⟨κ, h⟩ := ex X
    obtain ⟨μ, hμ⟩ := exists_gt κ
    have up : Lb μ X := by
      have : ∀ {X : G ι}, Lb κ X → Lb μ X := by
        intro X
        induction X with
        | nil => exact fun _ => trivial
        | pt S k X i j => exact fun g => ⟨i g.1, g.2.1.trans hμ, j g.2.2⟩
      exact this h
    have := below (bot_le.trans_lt hμ) up
    exact this.trans_le ((R_le (⟨lf μ, lf_sum⟩ : Sums ι)).trans (@typein_lt_type (Sums ι) (· < ·) sums_wo _).le)
  · obtain ⟨s, rfl⟩ := @typein_surj (Sums ι) (· < ·) sums_wo o ho
    exact (Order.lt_succ_of_le (le_R s)).trans_le (Ordinal.le_iSup (fun X : G ι => Order.succ (R X)) (w s.1))
end LogicUnity.CrossRepo.RoadFootIndexRank
