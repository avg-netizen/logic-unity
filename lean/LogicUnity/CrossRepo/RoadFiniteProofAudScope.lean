import LogicUnity.CrossRepo.GeminiFiniteProofWired

/-!
# FINITE PROOF: the chain in Lean without tape ranks

`GeminiFiniteProofWired.wo_of_tree_wqo_uncond` reaches the ordinal ranks of tapes (`HasRankRaw`, the well-founded call order) through one lemma, `Normal.digit_scope`.
Here `digit_scope` has a proof from the letters of the printed word alone (`allowed_powerWord`), and the lemmas above it are repeated with it. The three lemmas between
the marks are copies from `GeminiFiniteProofS2` in which only the scope lemma is exchanged.

What stays: the notations below ε₀ of mathlib. Their normal forms, their order and twenty-odd identities are stated in mathlib through `ONote.repr`.
Proofs of these identities without ordinals are in `RoadFiniteProofAudNota`.
-/

namespace LogicUnity.CrossRepo.RoadFiniteProof.Aud

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawFrozenSuffixCopy
open LogicUnity.CrossRepo.BOPath.Above.Words
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Script
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.GeminiFiniteProofS2
open LogicUnity.CrossRepo.RoadFiniteProof.Reduce LogicUnity.CrossRepo.RoadFiniteProof.Up

/-- **The printed word of one term is scoped**, from its letters. -/
theorem digit_scope_free {d i : ℕ} (h : i < d) (f : NONote) : Scoped d (digit d i f) := term_scope h (allowed_powerWord f)

theorem digits_scope_free {d i : ℕ} {s : Cnf} (l : i + s.length ≤ d) : Scoped d (digits d i s) := by
  induction s generalizing i with
  | nil => intro k h; exact (Nat.not_lt_zero _ h).elim
  | cons hd s a =>
    obtain ⟨z, f⟩ := hd
    rw [List.length_cons] at l
    exact plus_scope (digit_scope_free (by omega) _) (a (by omega))

/-! ### Copies from `GeminiFiniteProofS2` -/

private theorem scriptToCnf_app_read_digits_free {d : ℕ} {kids : Fin d → Expr} :
    ∀ (i : ℕ) (s : Cnf) (x : Script) (hlen : i + s.length ≤ d),
      (∀ k (hk : k < s.length), s[k].1 = some (kids ⟨i + k, by omega⟩)) →
      scriptToCnf d kids (app x (Script.read d (digits d i s))) =
        s.foldl (fun acc t => cnfAdd acc [t]) (scriptToCnf d kids x)
  | _, [], x, _, _ => rfl
  | i, (o, f) :: s, x, hlen, hkids => by
    simp only [List.length_cons] at hlen
    have ho : o = some (kids ⟨i, by omega⟩) := by
      have := hkids 0 (by simp)
      simpa using this
    subst ho
    have hkids' : ∀ k (hk : k < s.length), s[k].1 = some (kids ⟨i + 1 + k, by omega⟩) := by
      intro k hk
      have h1 := hkids (k + 1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h1
      have hfin : (⟨i + (k + 1), by omega⟩ : Fin d) = ⟨i + 1 + k, by omega⟩ :=
        Fin.ext (show i + (k + 1) = i + 1 + k by omega)
      rw [← hfin]
      exact h1
    have hwnil : digit d i f ≠ [] := by simp [digit, term]
    have hzsc : Scoped d (digits d (i + 1) s) := digits_scope_free (by omega)
    have hbd : ∀ q, occurs q (Script.read (d + (digit d i f).length)
        ((digits d (i + 1) s).map (sh d (digit d i f).length))) → q < d := by
      intro q hq
      rw [← sk_occurs, sk_read_shift_scoped d (digit d i f).length _ hzsc, sk_occurs] at hq
      exact bl_scoped hzsc hq
    rw [digits, plus, read_append_of_bound d (digit d i f) _ hwnil hbd, app_assoc]
    have hsk : sk (app (app x (Script.read d (digit d i f)))
        (Script.read (d + (digit d i f).length)
          ((digits d (i + 1) s).map (sh d (digit d i f).length)))) =
        sk (app (app x (Script.read d (digit d i f))) (Script.read d (digits d (i + 1) s))) := by
      simp only [sk_app, sk_read_shift_scoped d (digit d i f).length _ hzsc]
    rw [← sk_toCnf, hsk, sk_toCnf]
    rw [scriptToCnf_app_read_digits_free (i + 1) s (app x (Script.read d (digit d i f))) (by omega) hkids']
    rw [scriptToCnf_app_read_digit d i (by omega) kids x f]
    rfl

theorem scriptToCnf_read_digits_free {d i : ℕ} {kids : Fin d → Expr} {s : Cnf}
    (hlen : i + s.length ≤ d)
    (hkids : ∀ k (hk : k < s.length), s[k].1 = some (kids ⟨i + k, by omega⟩)) :
    scriptToCnf d kids (Script.read d (digits d i s)) =
      s.foldl (fun acc t => cnfAdd acc [t]) [] := by
  cases s with
  | nil => rfl
  | cons hd s =>
    rcases hd with ⟨o, f⟩
    simp only [List.length_cons] at hlen
    have ho : o = some (kids ⟨i, by omega⟩) := by
      have := hkids 0 (by simp)
      simpa using this
    subst ho
    have hkids' : ∀ k (hk : k < s.length), s[k].1 = some (kids ⟨i + 1 + k, by omega⟩) := by
      intro k hk
      have h1 := hkids (k + 1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h1
      have hfin : (⟨i + (k + 1), by omega⟩ : Fin d) = ⟨i + 1 + k, by omega⟩ :=
        Fin.ext (show i + (k + 1) = i + 1 + k by omega)
      rw [← hfin]
      exact h1
    have hwnil : digit d i f ≠ [] := by simp [digit, term]
    have hzsc : Scoped d (digits d (i + 1) s) := digits_scope_free (by omega)
    have hbd : ∀ q, occurs q (Script.read (d + (digit d i f).length)
        ((digits d (i + 1) s).map (sh d (digit d i f).length))) → q < d := by
      intro q hq
      rw [← sk_occurs, sk_read_shift_scoped d (digit d i f).length _ hzsc, sk_occurs] at hq
      exact bl_scoped hzsc hq
    rw [digits, plus, read_append_of_bound d (digit d i f) _ hwnil hbd]
    have hsk : sk (app (Script.read d (digit d i f))
        (Script.read (d + (digit d i f).length)
          ((digits d (i + 1) s).map (sh d (digit d i f).length)))) =
        sk (app (Script.read d (digit d i f)) (Script.read d (digits d (i + 1) s))) := by
      simp only [sk_app, sk_read_shift_scoped d (digit d i f).length _ hzsc]
    rw [← sk_toCnf, hsk, sk_toCnf]
    rw [scriptToCnf_app_read_digits_free (i + 1) s (Script.read d (digit d i f)) (by omega) hkids']
    rw [scriptToCnf_read_digit d i (by omega) kids f]
    rfl

private theorem realize_toExpr_pair_free (n : ℕ) :
    (∀ i u, Expr.wt u < n → Printable i u → HeredPairwise u →
      (realize i u).toExpr i = u) ∧
    (∀ i s, cnfWt s < n → PrintableSum i s → HeredPairwiseSum s →
      ∀ k (hk : k < s.length), s[k].1 = some ((realizeKid i s k).toExpr i)) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
           fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨ihE, ihS⟩ := ih
    constructor
    · intro i u hwt hpr hpw
      cases u with
      | seed => rfl
      | move j a b s =>
        rw [Expr.wt] at hwt
        obtain ⟨hij, hpra, hprb, hprs⟩ := hpr
        obtain ⟨hpwa, hpwb, hsort, hpws⟩ := hpw
        rw [realize, raises_toExpr, Nat.add_sub_of_le hij, Mixed.toExpr]
        rw [ihE j a (by omega) hpra hpwa, ihE j b (by omega) hprb hpwb]
        congr 1
        rw [scriptToCnf_read_digits_free (by simp) (fun k hk => by
          simpa only [Nat.zero_add] using ihS j s (by omega) hprs hpws k hk)]
        exact foldl_cnfAdd_singleton_eq hsort
    · intro i s hwt hpr hpw k hk
      cases s with
      | nil => exact absurd hk (Nat.not_lt_zero _)
      | cons hd t =>
        rcases hd with ⟨o, f⟩
        cases o with
        | none => exact False.elim hpr
        | some u =>
          rw [cnfWt] at hwt
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, realizeKid]
            exact congrArg some (ihE i u (by omega) hpr.1 hpw.1).symm
          | succ k =>
            simp only [List.getElem_cons_succ, realizeKid]
            exact ihS i t (by omega) hpr.2 hpw.2 k (by simpa using hk)

/-- (8b), print then compile, without tape ranks: for any printable, hereditarily
pairwise-sorted expression `e`, compiling `realize i e` back to an `Expr` recovers `e`. -/
theorem realize_toExpr_free {i : ℕ} {e : Expr} (hp : Printable i e) (hs : HeredPairwise e) :
    (realize i e).toExpr i = e :=
  (realize_toExpr_pair_free (e.wt + 1)).1 i e (Nat.lt_succ_self _) hp hs

/-! ### The chain -/

/-- Print, then compile, at stage 0. -/
theorem realizeRoundtrip_free : GeminiFiniteProofL2.RealizeRoundtrip :=
  GeminiFiniteProofL2.realizeRoundtrip_of_eq GeminiFiniteProofWired.cmpPreorder fun _ hp hs =>
    realize_toExpr_free hp (GeminiFiniteProofWired.hsorted_to_heredPairwise hs)

/-- **Legality of the parse from the soundness of the parser alone.** `Reduce.source_legal` passes through `decode_spec`, that is through
completeness and through the printed rows; neither is needed. -/
theorem source_legal_free {U : Pat} (h : Recognized U) : (Mixed.Parse.source (epsStep 5) U).legal := by
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.mp h
  have : Mixed.Parse.source (epsStep 5) U = p := by rw [Mixed.Parse.source, e]; rfl
  rw [this]
  unfold Mixed.Parse.decode at e
  split at e
  · exact (Mixed.Parse.readRows_sound _ e).1
  · cases e

/-- The canonical form of a legal source is equivalent to it. -/
theorem canonical_eq_free {p : Mixed} (h : p.legal) : cmpExpr ((canonical p).toExpr 0) (p.toExpr 0) = .eq :=
  GeminiFiniteProofL2.canonical_cmp_eq GeminiFiniteProofWired.cmpPreorder realizeRoundtrip_free h

theorem unpack_eq (u : QiCode) : cmpExpr ((unpack u).toExpr 0) ((Mixed.Parse.source (epsStep 5) u.val).toExpr 0) = .eq :=
  canonical_eq_free (source_legal_free (code_recognized u))

/-- **L2 without ranks and without completeness of the parser.** -/
theorem covers_clash_free (u v : QiCode) (h : Covers u.val v.val) : ¬ before v u := by
  have L1 := GeminiFiniteProofWired.cmpPreorder
  intro k
  have c : Mixed.Cover (Mixed.Parse.source (epsStep 5) u.val) (Mixed.Parse.source (epsStep 5) v.val) := (Mixed.Parse.covers_iff.mp h).2.2
  have l := GeminiFiniteProofL2.cover_mono_rankfree L1 c 0
  have k : cmpExpr ((unpack v).toExpr 0) ((unpack u).toExpr 0) = .lt := k
  rw [L1.congr_left (unpack_eq v), L1.congr_right (unpack_eq u), L1.skew] at k
  exact l (by cases e : cmpExpr ((Mixed.Parse.source (epsStep 5) u.val).toExpr 0) ((Mixed.Parse.source (epsStep 5) v.val).toExpr 0) <;> rw [e] at k <;> first | rfl | cases k)

/-- L1. -/
theorem before_trans_free (u v w : QiCode) (h : before u v) (k : before v w) : before u w :=
  GeminiFiniteProofL2.before_trans_rankfree GeminiFiniteProofWired.cmpPreorder u v w h k

theorem compatible_free : Compatible (before : QiCode → QiCode → Prop) (fun u v => Covers u.val v.val) := ⟨before_trans_free, covers_clash_free⟩

/-- **The chain without tape ranks.** S is any set of sequences of tapes and H any set of sequences of trees that contains the tree sequence of each member of S. If each
member of H has a good pair, then no member of S is a descending sequence of canonical codes. -/
theorem wo_of_tree_wqo_free (S : Set (ℕ → Pat)) (H : Set (ℕ → Four)) (closed : ∀ f ∈ S, (fun n => tree (f n)) ∈ H)
    (w : ∀ h ∈ H, ∃ i j, i < j ∧ Four.Emb (h i) (h j)) :
    ¬ ∃ a : ℕ → QiCode, (fun n => (a n).val) ∈ S ∧ ∀ n, before (a (n + 1)) (a n) := by
  rintro ⟨a, m, desc⟩
  obtain ⟨i, j, l, c⟩ := tape_wqo_of_tree_wqo S H closed w _ m fun n => code_recognized (a n)
  exact bad_of_descending compatible_free a desc i j l c

/-- **The chain for a single sequence, as a finite statement.** A good pair i < j in the trees of a sequence of canonical codes bounds a place where the sequence does not
descend. There is no hypothesis on classes of sequences, and only a_i, …, a_j matter. -/
theorem break_of_tree_pair (a : ℕ → QiCode) {i j : ℕ} (l : i < j) (g : Four.Emb (tree (a i).val) (tree (a j).val)) :
    ∃ n, i ≤ n ∧ n < j ∧ ¬ before (a (n + 1)) (a n) :=
  break_of_good compatible_free a l ((covers_iff_emb _ _).mpr ⟨code_recognized _, code_recognized _, g⟩)

end LogicUnity.CrossRepo.RoadFiniteProof.Aud
