import LogicUnity.CrossRepo.MatrixTapeEnd

/-! Qi's f on the tapes of matrices: if f is total on the valid tapes, the repeated expansion with index 1 ends for every
good matrix. `align_one` is the single step of `RoadMatrixCovers.align`, stated for itself. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.TrackA LogicUnity.CrossRepo.ParentMatrix LogicUnity.CrossRepo.RoadMatrixCovers Relation
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.QiEvaluator

theorem last_high_cover {S U : Mat} {l L : Col} {c : ℕ} {f : ℕ → ℕ} (C : Cover f (S ++ [l ++ [c]]) (U ++ [L])) :
    f S.length = U.length ∧ l.length < L.length := by
  have top := C.last S.length (by simp)
  have fU : f S.length = U.length := by simpa using top
  have lastS : par (S ++ [l ++ [c]]) l.length S.length = some c := by
    have := par_right S [l ++ [c]] l.length 0; simpa [par] using this
  have lastU : par (U ++ [L]) l.length U.length = L[l.length]? := by
    have := par_right U [L] l.length 0; simpa [par] using this
  have anc := fU ▸ C.edge l.length S.length c lastS
  refine ⟨fU, ?_⟩
  obtain ⟨q, e⟩ : ∃ q, L[l.length]? = some q := by
    cases anc with
    | single e => exact ⟨_, lastU.symm.trans e⟩
    | tail _ e => exact ⟨_, lastU.symm.trans e⟩
  exact (List.getElem?_eq_some_iff.1 e).1

theorem align_one {S U : Mat} {l l' : Col} {c b : ℕ} {f : ℕ → ℕ} (g : Good (U ++ [l' ++ [b]]))
    (C : Cover f (S ++ [l ++ [c]]) (U ++ [l' ++ [b]])) (fU : f S.length = U.length) (ll : l.length ≤ l'.length)
    (al : ¬(l.length = l'.length ∧ b = f c)) :
    Cover f (S ++ [l ++ [c]]) ((expandAt U (l' ++ [b]) b 1).take (U.length + 1)) := by
  have sl : (S ++ [l ++ [c]]).length = S.length + 1 := by simp
  have lastS : ∀ k, par (S ++ [l ++ [c]]) k S.length = (l ++ [c])[k]? := fun k => by
    have := par_right S [l ++ [c]] k 0; simpa [par] using this
  have lastU : ∀ k, par (U ++ [l' ++ [b]]) k U.length = (l' ++ [b])[k]? := fun k => by
    have := par_right U [l' ++ [b]] k 0; simpa [par] using this
  obtain ⟨_, K⟩ := rounds_step g 0
  have g1 := (rounds_step g 1).1
  have ge := good_expandAt g 1
  rw [rounds_zero, Nat.zero_mul, Nat.add_zero, Nat.add_zero] at K
  set W := expandAt U (l' ++ [b]) b 1 with hW
  have Wl : W.length = U.length + (U.length - b) := by
    rw [hW, expandAt_length (by have := K.cN; have := K.d0; omega)]; omega
  have Ql : (W.take (U.length + 1)).length = U.length + 1 := by rw [List.length_take]; have := K.d0; omega
  have parQ : ∀ k i, i ≤ U.length → par (W.take (U.length + 1)) k i = par (RoadMatrixCovers.rounds U l' b 1) k i := fun k i hi => by
    rw [RoadMatrixCovers.rounds, ← hW, par_left _ (by rw [Wl]; have := K.d0; omega)]
    conv_rhs => rw [← List.take_append_drop (U.length + 1) W]
    rw [par_left _ (by omega)]
  have C' : Cover f (S ++ [l ++ [c]]) (W.take (U.length + 1)) := by
    refine ⟨C.mono, fun i hi => ?_, fun i hi => ?_, fun k j p e => ?_⟩
    · have := C.lt i hi; rw [Ql]; simpa using this
    · have := C.last i hi; rw [Ql]; simpa using this
    · have a := C.edge k j p e
      have hj := lt_of_par e
      have hjU : f j ≤ U.length := by have := C.lt j hj; simp at this; omega
      suffices h : Anc (RoadMatrixCovers.rounds U l' b 1) k (f p) (f j) from
        anc_agree g1.left h fun i hi => parQ k i (hi.trans hjU)
      rcases Nat.eq_or_lt_of_le (show j ≤ S.length by omega) with rfl | hj'
      · rw [fU] at a ⊢
        rcases lt_or_ge k l'.length with kr | kr
        · exact K.anc_low g.left kr a
        · rw [lastS] at e
          have hk := (List.getElem?_eq_some_iff.1 e).1
          have hk : k ≤ l.length := by simp at hk; omega
          obtain rfl : k = l.length := by omega
          have pc : p = c := by simpa using e.symm
          subst pc
          have same : l.length = l'.length := by omega
          refine K.anc_high g.left kr ?_
          have cb : par (U ++ [l' ++ [b]]) l.length U.length = some b := by rw [lastU, same]; simp
          cases a with
          | single e => rw [cb] at e; exact absurd ⟨same, Option.some.inj e⟩ al
          | tail a e => rw [cb] at e; exact Option.some.inj e ▸ a
      · refine K.anc_old g.left a ?_
        have := C.mono j S.length hj' (by omega); omega
  exact C'

/-- Repeated expansion with index 1. -/
def One (Q P : Mat) : Prop := P ≠ [] ∧ Q = expand P 1

/-- Some path of expansions with positive indices ends at the empty matrix. -/
inductive Ends : Mat → Prop
  | nil : Ends []
  | step {t n} : t ≠ [] → 1 ≤ n → Ends (expand t n) → Ends t

theorem expandAt_prefix {S : Mat} {L : Col} {c m n : ℕ} (h : m ≤ n) : expandAt S L c m <+: expandAt S L c n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with k | k
    · rw [expandAt_succ]; exact (ih (by omega)).trans (List.prefix_append _ _)
    · rw [show m = n + 1 by omega]

theorem dropLast_expand (U : Mat) (L : Col) (n : ℕ) : U <+: expand (U ++ [L]) n := by
  cases e : L.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at e; subst e; simp
  | some c => rw [expand_append e]; exact List.prefix_append _ _

theorem one_nil : Acc One [] := ⟨_, fun _ h => absurd rfl h.1⟩

theorem one_of_cover {t : Mat} (h : Ends t) : Good t → ∀ Q, Q <+: t → ∀ s f, Good s → Cover f s Q → Acc One s := by
  have empty : ∀ s f, Cover f s [] → s = [] := fun s f C => by
    rcases s with _ | ⟨x, s⟩
    · rfl
    · have := C.lt 0 (by simp); simp at this
  induction h with
  | nil =>
    intro _ Q pre s f _ C
    rw [List.prefix_nil.1 pre] at C
    rw [empty s f C]; exact one_nil
  | @step t n ne n1 _ ih =>
    intro g Q pre s f gs C
    have ih := ih (good_expand g n)
    obtain ⟨U, L, rfl⟩ : ∃ U L, t = U ++ [L] := ⟨_, _, (List.dropLast_append_getLast ne).symm⟩
    have UE := dropLast_expand U L n
    rcases List.prefix_concat_iff.1 (by simpa using pre) with e | e
    swap
    · exact ih Q (e.trans UE) s f gs C
    subst e
    rcases List.eq_nil_or_concat s with rfl | ⟨S, x, rfl⟩
    · exact one_nil
    rw [List.concat_eq_append] at *
    rcases List.eq_nil_or_concat x with rfl | ⟨l, c, rfl⟩
    · refine ⟨_, fun s' h => ?_⟩
      obtain ⟨_, rfl⟩ := h
      rw [expand_zero]
      obtain ⟨Q', pre', D⟩ := C.dropLast g.left
      exact ih Q' (pre'.trans UE) S f (good_left gs) D
    rw [List.concat_eq_append] at *
    obtain ⟨fU, high⟩ := last_high_cover C
    rcases List.eq_nil_or_concat L with rfl | ⟨l', b, rfl⟩
    · simp at high
    rw [List.concat_eq_append] at *
    have ll : l.length ≤ l'.length := by simp at high; omega
    have WE : expandAt U (l' ++ [b]) b 1 <+: expand (U ++ [l' ++ [b]]) n := by
      rw [expand_append (c := b) (by simp)]; exact expandAt_prefix n1
    by_cases al : l.length = l'.length ∧ b = f c
    · obtain ⟨al, rfl⟩ := al
      refine ⟨_, fun s' h => ?_⟩
      obtain ⟨_, rfl⟩ := h
      rw [expand_append (c := c) (by simp)]
      obtain ⟨f2, C2, _⟩ := C.rounds gs g al 1
      obtain ⟨Q', pre', D⟩ := C2.dropLast (rounds_step g 1).1.left
      exact ih Q' (pre'.trans WE) _ f2 (good_expandAt gs 1) D
    · exact ih _ ((List.take_prefix _ _).trans WE) _ f gs (align_one g C fU ll al)

theorem Value.pos {P : Mat} {m v : ℕ} (h : Value P m v) : 0 < m := by
  induction h with
  | nil h => exact h
  | zero g e _ _ ih => exact e ▸ ih 0 (by positivity)
  | one _ ih => exact ih
  | high _ _ _ ih => exact ih

theorem Value.ends {P : Mat} {m v : ℕ} (h : Value P m v) : Ends P := by
  induction h with
  | nil => exact .nil
  | zero g e _ _ ih => exact .step (n := 1) (by simp) le_rfl (by rw [expand_zero]; exact ih 0 (by positivity))
  | @one S c m v h ih =>
    have := Nat.one_lt_two_pow (n := m) (Nat.pos_iff_ne_zero.mp h.pos)
    exact .step (n := 2 ^ m - 1) (by simp) (by omega) (by rw [expand_append (c := c) rfl]; exact ih)
  | high _ e _ ih => exact .step (n := 1) (by simp) le_rfl (by rw [expand_append e]; exact ih)

/-- One value of Qi's f on the tape of a good matrix is enough: the repeated expansion with index 1 ends. -/
theorem one_ends_of_computes {P : Mat} (g : Good P) {m v : ℕ} (r : Computes (tape (lay (height P) P)) m v) : Acc One P :=
  one_of_cover (value_matrix g.left r).ends g P (List.prefix_refl P) P id g (Cover.refl P)

/-- If Qi's f is total on the valid tapes, the repeated expansion with index 1 ends for every good matrix. -/
theorem one_ends_of_total (all : ∀ T, Valid T → ∀ m, 0 < m → ∃ v, Computes T m v) : ∀ P, Good P → Acc One P := fun _ g =>
  (all _ (valid_tape (ok_matrix g.left)) 1 one_pos).elim fun _ r => one_ends_of_computes g r

end LogicUnity.CrossRepo.MatrixTape

#print axioms LogicUnity.CrossRepo.MatrixTape.one_ends_of_total
