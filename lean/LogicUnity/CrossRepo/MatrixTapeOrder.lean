import LogicUnity.CrossRepo.MatrixTapeTotal

/-! The size of the ranks: the ranks of the tapes `rankWitness K` have the same supremum as the ranks of the seeds
under expansion. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.TrackA LogicUnity.CrossRepo.ParentMatrix LogicUnity.CrossRepo.RoadMatrixCovers Relation
open LogicUnity.TrackA.Raw hiding sh
open LogicUnity.CrossRepo.RawMacroLeaves

theorem Rank.inv {P : Mat} {a : Ordinal.{0}} (h : Rank P a) : ∀ {S : Mat} {L : Col}, P = S ++ [L] →
    (L = [] ∧ ∃ b, a = b + 1 ∧ Rank S b) ∨
    (∃ (c : ℕ) (f : ℕ → Ordinal.{0}), L = [c] ∧ a = ⨆ m, f m ∧ ∀ m, Rank (expandAt S [c] c (2 ^ (m + 1) - 1)) (f m)) ∨
    (∃ c, 2 ≤ L.length ∧ L.getLast? = some c ∧ Rank (expandAt S L c 1) a) := by
  intro S L e
  cases h with
  | nil => simp at e
  | zero h =>
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    have e3 := (List.cons.inj e2).1
    subst e1 e3
    exact .inl ⟨rfl, _, rfl, h⟩
  | one f h =>
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    have e3 := (List.cons.inj e2).1
    subst e1 e3
    exact .inr (.inl ⟨_, f, rfl, rfl, h⟩)
  | high l2 g h =>
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    have e3 := (List.cons.inj e2).1
    subst e1 e3
    exact .inr (.inr ⟨_, l2, g, h⟩)

theorem Rank.call {P Q : Mat} {a : Ordinal.{0}} (h : Rank P a) (k : Call Q P) : ∃ b ≤ a, Rank Q b := by
  cases k with
  | zero =>
    rcases h.inv rfl with ⟨_, b, rfl, r⟩ | ⟨c, f, e, _⟩ | ⟨c, e, _⟩
    · exact ⟨b, (lt_add_one b).le, r⟩
    · simp at e
    · simp at e
  | one S c m =>
    rcases h.inv rfl with ⟨e, _⟩ | ⟨c', f, e, rfl, r⟩ | ⟨c', e, _⟩
    · simp at e
    · cases e; exact ⟨f m, Ordinal.le_iSup f m, r m⟩
    · simp at e
  | high S L c l2 g =>
    rcases h.inv rfl with ⟨rfl, _⟩ | ⟨c', f, rfl, _⟩ | ⟨c', _, g', r⟩
    · simp at l2
    · simp at l2
    · rw [g] at g'; cases g'; exact ⟨a, le_rfl, r⟩

theorem Rank.calls {P Q : Mat} {a : Ordinal.{0}} (h : Rank P a) (k : ReflTransGen Call Q P) : ∃ b ≤ a, Rank Q b := by
  induction k using ReflTransGen.head_induction_on with
  | refl => exact ⟨a, le_rfl, h⟩
  | head e _ ih =>
    obtain ⟨b, hb, r⟩ := ih
    obtain ⟨c, hc, r⟩ := r.call e
    exact ⟨c, hc.trans hb, r⟩

theorem control_lt {S : Mat} {l : Col} {c : ℕ} (g : Good (S ++ [l ++ [c]])) : c < S.length := by
  have := (rounds_step g 0).2; have := this.cN; have := (rounds_step g 0).2.d0; omega

/-- A proper prefix has a smaller rank. -/
theorem Rank.lt_prefix {P : Mat} (acc : Acc Call P) : Good P → ∀ {a : Ordinal.{0}}, Rank P a →
    ∀ Q, Q <+: P → Q ≠ P → ∃ b < a, Rank Q b := by
  induction acc with
  | intro P _ ih =>
    intro g a h Q p n
    rcases List.eq_nil_or_concat P with rfl | ⟨S, L, rfl⟩
    · exact absurd (List.prefix_nil.1 p) n
    rw [List.concat_eq_append] at *
    have q : Q <+: S := (List.prefix_concat_iff.1 (by simpa using p)).resolve_left (by simpa using n)
    have big : ∀ (l : Col) (c N : ℕ) (b : Ordinal.{0}), L = l ++ [c] → 0 < N → Call (expandAt S L c N) (S ++ [L]) →
        Rank (expandAt S L c N) b → ∃ d < b, Rank Q d := by
      rintro l c N b rfl N0 k r
      have cS := control_lt g
      refine ih _ k (good_expandAt g N) r Q (q.trans (List.prefix_append _ _)) fun e => ?_
      have l1 := q.length_le
      rw [e, expandAt_length cS] at l1
      have := Nat.mul_pos N0 (Nat.sub_pos_of_lt cS); omega
    rcases h.inv rfl with ⟨rfl, b, rfl, r⟩ | ⟨c, f, rfl, rfl, r⟩ | ⟨c, l2, e, r⟩
    · by_cases e : Q = S
      · exact ⟨b, lt_add_one b, e ▸ r⟩
      · obtain ⟨d, hd, r⟩ := ih _ (.zero S) (good_left g) r Q q e
        exact ⟨d, hd.trans (lt_add_one b), r⟩
    · obtain ⟨d, hd, r'⟩ := big [] c (2 ^ (0 + 1) - 1) _ rfl (by norm_num) (.one S c 0) (r 0)
      exact ⟨d, hd.trans_le (Ordinal.le_iSup f 0), r'⟩
    · exact big L.dropLast c 1 _ (List.dropLast_append_getLast? c e).symm one_pos (.high S L c l2 e) r

theorem Rank.le_prefix {P Q : Mat} (acc : Acc Call P) (g : Good P) {a : Ordinal.{0}} (h : Rank P a) (p : Q <+: P) :
    ∃ b ≤ a, Rank Q b := by
  by_cases e : Q = P
  · exact ⟨a, le_rfl, e ▸ h⟩
  · obtain ⟨b, hb, r⟩ := Rank.lt_prefix acc g h Q p e; exact ⟨b, hb.le, r⟩

/-- A covered matrix has at most the rank of the covering one. -/
theorem Rank.cover {t : Mat} (acc : Acc (TransGen Call) t) : Good t → ∀ {a : Ordinal.{0}}, Rank t a →
    ∀ s f, Good s → Cover f s t → ∃ b ≤ a, Rank s b := by
  induction acc with
  | intro t acc ih =>
    intro gt a h s f gs C
    have at' : Acc Call t := acc_transGen_iff.1 ⟨t, acc⟩
    rcases List.eq_nil_or_concat s with rfl | ⟨S, x, rfl⟩
    · exact ⟨0, zero_le, .nil⟩
    rw [List.concat_eq_append] at *
    rcases List.eq_nil_or_concat x with rfl | ⟨l, c, rfl⟩
    · rcases List.eq_nil_or_concat t with rfl | ⟨U, L, rfl⟩
      · have := C.lt 0 (by simp); simp at this
      rw [List.concat_eq_append] at *
      obtain ⟨Q, pre, D⟩ := C.dropLast gt.left
      have pre' : Q <+: U ++ [L] := pre.trans (List.prefix_append _ _)
      have ne : Q ≠ U ++ [L] := fun e => by have := pre.length_le; rw [e] at this; simp at this
      obtain ⟨b, hb, r⟩ := Rank.lt_prefix at' gt h Q pre' ne
      obtain ⟨d, hd, r⟩ := ih Q (prefix_below at' Q pre' ne) (good_prefix pre' gt) r S f (good_left gs) D
      exact ⟨d + 1, Order.add_one_le_of_lt (hd.trans_lt hb), .zero r⟩
    rw [List.concat_eq_append] at *
    obtain ⟨S', l', f1, r1, g', ll, C1⟩ := align at'.transGen gt f C
    obtain ⟨a1, ha1, h1⟩ := h.calls r1
    -- the expansions with the same index
    have down : ∀ n b, Call (expandAt S' (l' ++ [f1 c]) (f1 c) n) (S' ++ [l' ++ [f1 c]]) →
        Rank (expandAt S' (l' ++ [f1 c]) (f1 c) n) b → ∃ d ≤ b, Rank (expandAt S (l ++ [c]) c n) d := by
      intro n b k r
      obtain ⟨f2, C2, _⟩ := C1.rounds gs g' ll n
      obtain ⟨Q, pre, D⟩ := C2.dropLast (rounds_step g' n).1.left
      have low : TransGen Call (expandAt S' (l' ++ [f1 c]) (f1 c) n) t := TransGen.head' k r1
      have ax := acc_transGen_iff.1 (at'.transGen.inv low)
      have gx := good_expandAt g' n
      obtain ⟨b1, hb1, r2⟩ := Rank.le_prefix ax gx r pre
      have lowQ : TransGen Call Q t := by
        by_cases e : Q = expandAt S' (l' ++ [f1 c]) (f1 c) n
        · rw [e]; exact low
        · exact (prefix_below ax Q pre e).trans low
      obtain ⟨d, hd, r3⟩ := ih Q lowQ (good_prefix pre gx) r2 _ f2 (good_expandAt gs n) D
      exact ⟨d, hd.trans hb1, r3⟩
    rcases Nat.eq_zero_or_pos l.length with l0 | l0
    · obtain rfl := List.length_eq_zero_iff.1 l0
      obtain rfl := List.length_eq_zero_iff.1 (ll.symm.trans l0)
      rcases h1.inv rfl with ⟨e, _⟩ | ⟨c', k, e, rfl, r⟩ | ⟨c', e, _⟩
      · simp at e
      · obtain rfl : f1 c = c' := by simpa using e
        choose d hd rd using fun m => down (2 ^ (m + 1) - 1) (k m) (.one _ _ m) (r m)
        exact ⟨⨆ m, d m, (Ordinal.iSup_le fun m => (hd m).trans (Ordinal.le_iSup k m)).trans ha1, .one d rd⟩
      · simp at e
    · rcases h1.inv rfl with ⟨e, _⟩ | ⟨c', k, e, _, _⟩ | ⟨c', l2, e, r⟩
      · simp at e
      · have z : l'.length + 1 = 1 := by simpa using congrArg List.length e
        omega
      · obtain rfl : f1 c = c' := by simpa using e
        obtain ⟨d, hd, rd⟩ := down 1 a1 (.high _ _ _ l2 e) r
        exact ⟨d, hd.trans ha1, .high (by simp; omega) (by simp) rd⟩

/-- **Every expansion of `s` lowers the rank of `sigma (s ++ [0])`.** -/
theorem Rank.sigma_lt {s s' t : Mat} {f : ℕ → ℕ} (gs : Good s) (acc : Acc Call t) (gt : Good t)
    (C : Cover f (sigma (s ++ [[]])) t) {a : Ordinal.{0}} (h : Rank t a) (e : Expands s' s) :
    ∃ b < a, Rank (sigma (s' ++ [[]])) b := by
  obtain ⟨ne, n, rfl⟩ := e
  have gz := good_sigma (good_zero gs)
  have az := acc_of_cover acc.transGen gt _ f gz C
  obtain ⟨S, L, rfl⟩ : ∃ S L, s = S ++ [L] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
  rcases List.eq_nil_or_concat L with rfl | ⟨l, c, rfl⟩
  · obtain ⟨a', ha', r⟩ := Rank.cover acc.transGen gt h _ f gz C
    rw [expand_zero]
    have pre : sigma (S ++ [[]]) <+: sigma (S ++ [[]] ++ [[]]) := by rw [sigma_zero (S ++ [[]])]; exact List.prefix_append _ _
    obtain ⟨b, hb, r⟩ := Rank.lt_prefix az gz r _ pre fun e => by have := congrArg List.length e; simp at this
    exact ⟨b, hb.trans_le ha', r⟩
  rw [List.concat_eq_append] at *
  have cS := control_lt gs
  obtain ⟨t', f', low, g', D⟩ := follow gs acc gt C ⟨ne, n + 1, rfl⟩
  obtain ⟨a', ha', r⟩ := h.calls low.to_reflTransGen
  have at' := acc_transGen_iff.1 (acc.transGen.inv low)
  have g1 : Good (expand (S ++ [l ++ [c]]) (n + 1)) := good_expand gs _
  have gz1 := good_sigma (good_zero g1)
  obtain ⟨a1, ha1, r1⟩ := Rank.cover at'.transGen g' r _ f' gz1 D
  have az1 := acc_of_cover at'.transGen g' _ f' gz1 D
  have ex : ∀ k, expand (S ++ [l ++ [c]]) k = expandAt S (l ++ [c]) c k := expand_append (by simp)
  obtain ⟨y, Y, hy⟩ : ∃ y Y, copyBlock S (l ++ [c]) c n = y :: Y := ⟨_, _, rfl⟩
  have e1 : expand (S ++ [l ++ [c]]) (n + 1) = expand (S ++ [l ++ [c]]) n ++ [y] ++ Y := by
    rw [ex, ex, expandAt_succ, hy]; simp
  set X := expand (S ++ [l ++ [c]]) n with hX
  have pre : sigma (X ++ [y]) <+: sigma (expand (S ++ [l ++ [c]]) (n + 1) ++ [[]]) := by
    rw [e1, List.append_assoc (X ++ [y]), sigma_append (X ++ [y])]; exact List.prefix_append _ _
  obtain ⟨b, hb, r2⟩ := Rank.lt_prefix az1 gz1 r1 _ pre fun e => by
    have := congrArg List.length e; rw [e1] at this; simp at this
  have gx : Good (sigma (X ++ [y])) := good_prefix pre gz1
  have ax : Acc Call (sigma (X ++ [y])) := by
    refine acc_transGen_iff.1 (az1.transGen.inv (prefix_below az1 _ pre fun e => ?_))
    have := congrArg List.length e; rw [e1] at this; simp at this
  have cov : Cover id (sigma (X ++ [[]])) (sigma (X ++ [y])) := by
    refine ⟨fun _ _ h _ => h, by simp, by simp, fun k j p h => .single ?_⟩
    change par (sigma (X ++ [y])) k j = some p
    rw [sigma_append] at h ⊢
    have jl := lt_of_par h
    simp only [List.length_append, lift_length, List.length_singleton] at jl
    rcases Nat.lt_or_ge j (sigma X).length with hj | hj
    · rw [par_left _ hj] at h ⊢; exact h
    · obtain rfl : j = (sigma X).length + 0 := by omega
      rw [par_right] at h ⊢
      cases k with
      | zero => simpa [par, lift] using h
      | succ k => simp [par, lift] at h
  obtain ⟨d, hd, r3⟩ := Rank.cover ax.transGen gx r2 _ id (good_sigma (good_zero (good_expand gs n))) cov
  exact ⟨d, (hd.trans_lt hb).trans_le (ha1.trans ha'), r3⟩

/-- The rank of `s` under expansion is at most the rank (in Qi's sense) of a matrix that covers `sigma (s ++ [0])`. -/
theorem Rank.expands_le {s : Mat} (a : Acc Expands s) : ∀ {t : Mat} {f : ℕ → ℕ} {b : Ordinal.{0}}, Good s → Acc Call t → Good t →
    Cover f (sigma (s ++ [[]])) t → Rank t b → a.rank ≤ b := by
  induction a with
  | intro s h ih =>
    intro t f b gs acc gt C r
    rw [Acc.rank_eq]
    refine Ordinal.iSup_le fun s' => Order.succ_le_of_lt ?_
    obtain ⟨d, hd, r'⟩ := Rank.sigma_lt gs acc gt C r s'.2
    have g' : Good s'.1 := by obtain ⟨_, n, e⟩ := s'.2; rw [e]; exact good_expand gs n
    refine lt_of_le_of_lt (ih s'.1 s'.2 g' ?_ (good_sigma (good_zero g')) (Cover.refl _) r') hd
    obtain ⟨t', f', _, gt', D⟩ := follow gs acc gt C s'.2
    exact acc_of_cover (acc.transGen.inv ‹TransGen Call t' t›) gt' _ f' (good_sigma (good_zero g')) D

/-- Qi's rank is at most the rank under expansion. -/
theorem Rank.le_expands {P : Mat} {a : Ordinal.{0}} (r : Rank P a) : ∀ h : Acc Expands P, a ≤ h.rank := by
  induction r with
  | nil => intro h; exact zero_le
  | zero _ ih => intro h; exact Order.add_one_le_of_lt ((ih _).trans_lt (h.rank_lt_of_rel (Call.zero _).expands))
  | one f _ ih => intro h; exact Ordinal.iSup_le fun m => ((ih m _).trans_lt (h.rank_lt_of_rel (Call.one _ _ m).expands)).le
  | high l2 e _ ih => intro h; exact ((ih _).trans_lt (h.rank_lt_of_rel (Call.high _ _ _ l2 e).expands)).le

/-- **The size of the ranks.** If all standard matrices have only finite paths of expansions, each tape `rankWitness (K+1)` has
a rank `r K`; it lies between the rank of the seed `K` and that of the seed `K+2` under expansion. So the ranks of these
tapes and the ranks of the seeds have the same supremum. -/
theorem rankWitness_size (h : ∀ P, Standard P → Acc Expands P) : ∃ r : ℕ → Ordinal.{0},
    (∀ K, HasRankRaw (rankWitness (K + 1)) (r K)) ∧
    (∀ K, (h _ ⟨K, .refl⟩ : Acc Expands (seed K)).rank ≤ r K ∧ r K < (h _ ⟨K + 2, .refl⟩ : Acc Expands (seed (K + 2))).rank) ∧
    ⨆ K, r K = ⨆ K, (h _ ⟨K, .refl⟩ : Acc Expands (seed K)).rank := by
  choose r hr using fun K => standard_end_iff_ranked.mp h (K + 1) (by omega)
  have rk : ∀ K, Rank (four (K + 1)) (r K) := fun K =>
    rank_of_hasRank (hr K) (Or.inl ⟨_, ok_four (by omega), rfl, cols_lay _ _⟩)
  have size : ∀ K, (h _ ⟨K, .refl⟩ : Acc Expands (seed K)).rank ≤ r K ∧ r K < (h _ ⟨K + 2, .refl⟩ : Acc Expands (seed (K + 2))).rank := by
    intro K
    have s4 : Expands (four (K + 1)) (seed (K + 2)) := ⟨by simp [seed], 3, four_expands⟩
    exact ⟨Rank.expands_le _ (good_seed K) (acc_call_of_expands (h _ (four_standard _))) (four_good _) (cover_four K) (rk K),
      ((rk K).le_expands (h _ (four_standard _))).trans_lt (Acc.rank_lt_of_rel (h _ ⟨K + 2, .refl⟩) s4)⟩
  refine ⟨r, hr, size, le_antisymm ?_ ?_⟩
  · exact Ordinal.iSup_le fun K => (size K).2.le.trans (Ordinal.le_iSup (fun K => (h _ ⟨K, .refl⟩ : Acc Expands (seed K)).rank) (K + 2))
  · exact Ordinal.iSup_le fun K => (size K).1.trans (Ordinal.le_iSup r K)

end LogicUnity.CrossRepo.MatrixTape

#print axioms LogicUnity.CrossRepo.MatrixTape.rankWitness_size
