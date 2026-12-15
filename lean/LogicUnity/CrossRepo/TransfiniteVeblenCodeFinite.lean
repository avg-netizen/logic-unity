import LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj
import LogicUnity.CrossRepo.FiniteArityVeblenSurj
import LogicUnity.CrossRepo.DepthOmega

/-! The transfinite notation extends the finitary one.

* `fin_sec_eq`: at a finite position `m`, the section of `FiniteArityVeblen` (built from
  `finiteVeblen` / `rangeHierarchy`) is the section `Sec m` of `TransfiniteVeblenCodeSem`;
  `sec_zero_eq`: position `0` is Mathlib's `veblenWith`, so `Diag 0 = diagonal = D 0`
  (`diag_zero_eq_D_zero`);
* `fin_V_eq`: the finitary value `V f [a_k,…,a_1] x` is the transfinite value of the
  Klammersymbol `[(k-1,a_k),…,(0,a_1)]`;
* `ofFin`: a computable translation of finitary codes into transfinite codes preserving
  values and normal forms (`ofFin_spec`), hence the order (`ofFin_less`);
* `sec_omega_svo`: the first value at position `ω` is the small Veblen ordinal, which is
  also `D ω (ω^·) 0` (`D_omega_eq_sec_omega`): the two hierarchies agree at depth ω. -/
namespace LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite

open Ordinal Order LogicUnity.CrossRepo.TransfiniteVeblenCodeSem
  LogicUnity.CrossRepo.TransfiniteVeblenCode LogicUnity.CrossRepo.TransfiniteVeblenCodeSurj
open scoped Ordinal

variable {f : O → O}

/-- A common fixed point of the diagonals up to and including `p`. -/
theorem fixAll_succ_iff (p : O) (hn : IsNormal f) (hp : 0 < f 0) (z : O) :
    FixAll (p+1) f z ↔ Diag p f z = z := by
  constructor
  · intro h; exact h.2 p (lt_add_one p)
  · intro h
    have zpos : 0 < z := by
      by_contra c
      rw [not_lt, nonpos_iff_eq_zero] at c
      subst c
      have : Diag p f 0 = f 0 := by rw [Diag, sec_zero_coef]
      exact hp.ne' (this.symm.trans h)
    have fa := sec_fix p hn hp zpos ((diag_eq_self_iff p hn hp zpos).1 h)
    rw [sec_zero_coef] at fa
    refine ⟨fa.1, fun q hq => ?_⟩
    rcases (Order.lt_add_one_iff.1 hq).lt_or_eq with lt | rfl
    · exact fa.2 q lt
    · exact h

/-- Position `0` is Mathlib's binary Veblen function. -/
theorem sec_zero_eq (hn : IsNormal f) (hp : 0 < f 0) (a : O) : Sec 0 f a = veblenWith f a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  rcases eq_or_ne a 0 with rfl | ha
  · rw [sec_zero_coef, veblenWith_zero]
  apply ((sec_normal 0 hn hp a).strictMono.range_inj (isNormal_veblenWith hn a).strictMono).1
  ext z
  rw [mem_range_sec 0 hn hp ha, mem_range_veblenWith hn ha]
  refine forall₂_congr fun b hb => ?_
  rw [← ih b hb]
  exact ⟨fun h => h.1, fun h => ⟨h, fun q hq => absurd hq (not_lt_zero)⟩⟩

theorem diag_zero_eq (hn : IsNormal f) (hp : 0 < f 0) :
    Diag 0 f = LogicUnity.Lanes.AstraA.diagonal f := by
  funext a
  change Sec 0 f a 0 = veblenWith f a 0
  rw [sec_zero_eq hn hp]

/-- Depth `0` of the repository's hierarchy is the diagonal at position `0`. -/
theorem diag_zero_eq_D_zero (hn : IsNormal f) (hp : 0 < f 0) :
    Diag 0 f = LogicUnity.CrossRepo.DepthHierarchy.D 0 f := by
  rw [LogicUnity.CrossRepo.DepthHierarchy.D_zero, diag_zero_eq hn hp]

/-- At a finite position the finitary sections are the transfinite ones. -/
theorem fin_sec_eq : ∀ (m : ℕ) {f : O → O}, IsNormal f → 0 < f 0 → ∀ a,
    FiniteArityVeblen.Sec m f a = Sec (m : O) f a := by
  intro m
  induction m with
  | zero =>
    intro f hn hp a
    rw [Nat.cast_zero, sec_zero_eq hn hp]
    rfl
  | succ k ihk =>
    intro f hn hp a
    induction a using WellFoundedLT.induction with
    | _ a ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · rw [sec_zero_coef, LogicUnity.CrossRepo.FiniteArityVeblen.sec_zero (k+1) hn hp]
    have sf := LogicUnity.CrossRepo.FiniteArityVeblen.sec_props (k+1) hn hp a
    apply (sf.1.strictMono.range_inj (sec_normal _ hn hp a).strictMono).1
    ext z
    have L : z ∈ Set.range (FiniteArityVeblen.Sec (k+1) f a) ↔
        ∀ b < a, FiniteArityVeblen.Sec k (FiniteArityVeblen.Sec (k+1) f b) z 0 = z := by
      change z ∈ Set.range (LogicUnity.Lanes.AstraA6.finiteVeblen (k+1) f
        (LogicUnity.Lanes.AstraA6.leadingCoordinates (k+1) a)) ↔ _
      rw [LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading k hn hp ha]
      refine forall₂_congr fun b _ => ?_
      rw [LogicUnity.Lanes.AstraA6.finiteVeblen_block]
      rfl
    rw [L, mem_range_sec _ hn hp ha]
    refine forall₂_congr fun b hb => ?_
    have sb := LogicUnity.CrossRepo.FiniteArityVeblen.sec_props (k+1) hn hp b
    rw [ihk sb.1 sb.2.1, ih b hb, Nat.cast_succ,
      fixAll_succ_iff (k : O) (sec_normal _ hn hp b) (sec_pos _ hn hp b)]
    rfl

/-- Finitary coordinate lists as Klammersymbole. -/
def toE : List O → List Entry
  | [] => []
  | a :: l => ((l.length : O), a) :: toE l

theorem fin_V_eq : ∀ (l : List O) {f : O → O}, IsNormal f → 0 < f 0 →
    FiniteArityVeblen.V f l = V f (toE l)
  | [], _, _, _ => rfl
  | a :: l, f, hn, hp => by
    have sf := LogicUnity.CrossRepo.FiniteArityVeblen.sec_props l.length hn hp a
    change FiniteArityVeblen.V (FiniteArityVeblen.Sec l.length f a) l = V (Sec (l.length : O) f a) (toE l)
    rw [fin_V_eq l sf.1 sf.2.1, fin_sec_eq l.length hn hp a]

/-- Deleting entries with zero coefficient does not change the value. -/
theorem V_filter (f : O → O) : ∀ (K : List Entry),
    V f (K.filter fun e => decide (e.2 ≠ 0)) = V f K
  | [] => rfl
  | e :: K => by
    by_cases h : e.2 = 0
    · rw [List.filter_cons_of_neg (by simpa using h), V_filter f K]
      obtain ⟨p, c⟩ := e
      simp only at h
      rw [h, V_zero_head]
    · rw [List.filter_cons_of_pos (by simpa using h), V_cons, V_cons, V_filter]

/-! ### Translating finitary codes -/

private abbrev FC := LogicUnity.CrossRepo.FiniteArityVeblenCode.Code

/-- The natural number `n` as a code. -/
def natCode : ℕ → Code
  | 0 => .zero
  | n+1 => .node .zero (n+1) .zero

theorem natCode_spec (n : ℕ) : (natCode n).Good ∧ eval (natCode n) = n := by
  cases n with
  | zero => exact ⟨good_zero, by simp [natCode, eval_zero]⟩
  | succ n =>
    refine ⟨good_node.2 ⟨good_zero, good_zero, Nat.succ_pos n, ?_, ?_⟩, ?_⟩
    · simp [eval_zero]
    · rintro ⟨h, -⟩; exact h
    · simp [natCode, eval_node, eval_zero]

mutual
/-- The translation of finitary codes. -/
def ofFin : FC → Code
  | .zero => .zero
  | .node e n r => .node (ofFin e) n (ofFin r)
  | .atom l x => .atom (entriesOf l) (ofFin x)
/-- Entries of a coordinate list, positions counted from the right, zeros dropped. -/
def entriesOf : List FC → List (Code × Code)
  | [] => []
  | a :: l => if a = .zero then entriesOf l else (natCode l.length, ofFin a) :: entriesOf l
end

local notation "feval" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

theorem ofFin_zero : ofFin .zero = .zero := by rw [ofFin]

theorem ofFin_node (e : FC) (n : ℕ) (r : FC) : ofFin (.node e n r) = .node (ofFin e) n (ofFin r) := by
  rw [ofFin]

theorem ofFin_atom (l : List FC) (x : FC) : ofFin (.atom l x) = .atom (entriesOf l) (ofFin x) := by
  rw [ofFin]

theorem entriesOf_nil : entriesOf [] = [] := by rw [entriesOf]

theorem entriesOf_cons (a : FC) (l : List FC) : entriesOf (a :: l) =
    if a = .zero then entriesOf l else (natCode l.length, ofFin a) :: entriesOf l := by
  rw [entriesOf]

theorem ofFin_eq_zero {t : FC} : ofFin t = .zero ↔ t = .zero := by
  cases t <;> simp [ofFin_zero, ofFin_node, ofFin_atom]

theorem ofFin_isAtom {t : FC} : (ofFin t).IsAtom ↔ t.IsAtom := by
  cases t <;> simp [ofFin_zero, ofFin_node, ofFin_atom, Code.IsAtom,
    LogicUnity.CrossRepo.FiniteArityVeblenCode.Code.IsAtom]

theorem toE_dec : ∀ (l : List O), Dec (toE l)
  | [] => List.Pairwise.nil
  | a :: l => by
    refine List.pairwise_cons.2 ⟨fun t ht => ?_, toE_dec l⟩
    have : ∀ (l : List O), ∀ t ∈ toE l, t.1 < (l.length : O) := by
      intro l
      induction l with
      | nil => simp [toE]
      | cons b l ih =>
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · simp
        · exact (ih t ht).trans (by simp)
    exact this l t ht

/-- The entries of a coordinate list, given the translation on its members. -/
theorem entriesOf_spec : ∀ (l : List FC),
    (∀ c ∈ l, LogicUnity.CrossRepo.FiniteArityVeblenCode.Code.Good c →
      (ofFin c).Good ∧ eval (ofFin c) = feval c) →
    (∀ c ∈ l, LogicUnity.CrossRepo.FiniteArityVeblenCode.Code.Good c) →
    (∀ e ∈ entriesOf l, e.1.Good ∧ e.2.Good) ∧ (∀ e ∈ entriesOf l, e.2 ≠ .zero) ∧
      (∀ e ∈ entriesOf l, ∃ c ∈ l, e.2 = ofFin c) ∧
      (entriesOf l).map ev = (toE (l.map feval)).filter fun e => decide (e.2 ≠ 0)
  | [], _, _ => by simp [entriesOf_nil, toE]
  | a :: l, ih, g => by
    obtain ⟨h1, h2, h3, h4⟩ := entriesOf_spec l (fun c hc => ih c (by simp [hc]))
      (fun c hc => g c (by simp [hc]))
    have ga := g a (by simp)
    obtain ⟨oa, ea⟩ := ih a (by simp) ga
    rw [entriesOf_cons]
    by_cases ha : a = .zero
    · rw [if_pos ha]
      refine ⟨h1, h2, fun e he => ?_, ?_⟩
      · obtain ⟨c, hc, h⟩ := h3 e he; exact ⟨c, by simp [hc], h⟩
      · rw [h4, List.map_cons, toE, List.filter_cons_of_neg]
        subst ha
        simp [LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_zero]
    · rw [if_neg ha]
      have a0 : feval a ≠ 0 := fun e => ha
        ((LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_eq_zero_iff
          (LogicUnity.CrossRepo.FiniteArityVeblenCode.pre_of_good ga)).1 e)
      refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_⟩
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨(natCode_spec _).1, oa⟩
        · exact h1 e he
      · rcases List.mem_cons.1 he with rfl | he
        · exact fun h => ha (ofFin_eq_zero.1 h)
        · exact h2 e he
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨a, by simp, rfl⟩
        · obtain ⟨c, hc, h⟩ := h3 e he; exact ⟨c, by simp [hc], h⟩
      · rw [List.map_cons, h4, List.map_cons, toE, List.filter_cons_of_pos (by simpa using a0)]
        simp [ev, (natCode_spec _).2, ea]

/-- The translation preserves normal forms and values. -/
theorem ofFin_spec : ∀ (t : FC), LogicUnity.CrossRepo.FiniteArityVeblenCode.Code.Good t →
    (ofFin t).Good ∧ eval (ofFin t) = feval t
  | .zero, _ => by
    rw [ofFin_zero, eval_zero, LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_zero]
    exact ⟨good_zero, rfl⟩
  | .node e n r, h => by
    obtain ⟨ge, gr, n0, lo, no⟩ := LogicUnity.CrossRepo.FiniteArityVeblenCode.good_node.1 h
    obtain ⟨oe, ee⟩ := ofFin_spec e ge
    obtain ⟨or, er⟩ := ofFin_spec r gr
    rw [ofFin_node, eval_node, LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_node, ee, er]
    refine ⟨good_node.2 ⟨oe, or, n0, by rw [ee, er]; exact lo, ?_⟩, rfl⟩
    rintro ⟨a, b, c⟩
    exact no ⟨ofFin_isAtom.1 a, b, ofFin_eq_zero.1 c⟩
  | .atom l x, h => by
    obtain ⟨gl, gx, hd, cl, xl⟩ := LogicUnity.CrossRepo.FiniteArityVeblenCode.good_atom.1 h
    have ih : ∀ c ∈ l, LogicUnity.CrossRepo.FiniteArityVeblenCode.Code.Good c →
        (ofFin c).Good ∧ eval (ofFin c) = feval c := fun c hc gc => by
      have := List.sizeOf_lt_of_mem hc
      exact ofFin_spec c gc
    obtain ⟨h1, h2, h3, h4⟩ := entriesOf_spec l ih gl
    obtain ⟨ox, ex⟩ := ofFin_spec x gx
    have val : eval (ofFin (.atom l x)) = feval (.atom l x) := by
      rw [ofFin_atom, eval_atom, h4, V_filter, ex,
        LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_atom,
        fin_V_eq _ LogicUnity.CrossRepo.FiniteArityVeblenCode.F_normal
          LogicUnity.CrossRepo.FiniteArityVeblenCode.F_pos]
      rfl
    refine ⟨?_, val⟩
    rw [ofFin_atom] at val ⊢
    refine good_atom.2 ⟨h1, ox, ?_, h2, ?_, fun e he => ?_, ?_⟩
    · cases l with
      | nil => exact hd.elim
      | cons a l =>
        rw [entriesOf_cons, if_neg hd]
        simp
    · rw [h4]
      exact List.Pairwise.sublist List.filter_sublist (toE_dec _)
    · obtain ⟨c, hc, hce⟩ := h3 e he
      rw [hce, val, (ih c hc (gl c hc)).2]
      exact cl c hc
    · rw [val, ex]; exact xl
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- On normal forms the translation preserves the executable order. -/
theorem ofFin_less {a b : FC} (ha : LogicUnity.CrossRepo.FiniteArityVeblenCode.Code.Good a)
    (hb : LogicUnity.CrossRepo.FiniteArityVeblenCode.Code.Good b) :
    less (ofFin a) (ofFin b) = LogicUnity.CrossRepo.FiniteArityVeblenCode.less a b := by
  obtain ⟨oa, ea⟩ := ofFin_spec a ha
  obtain ⟨ob, eb⟩ := ofFin_spec b hb
  apply Bool.eq_iff_iff.2
  rw [less_spec oa ob, LogicUnity.CrossRepo.FiniteArityVeblenCode.less_spec ha hb, ea, eb]

/-! ### Depth ω -/

/-- First values increase with the position. -/
theorem sec_one_mono (hn : IsNormal f) (hp : 0 < f 0) {q p : O} (hqp : q < p) :
    Sec q f 1 0 ≤ Sec p f 1 0 := by
  set w := Sec p f 1 0
  have mem : w ∈ Set.range (Sec p f 1) := ⟨0, rfl⟩
  have fa := sec_fix p hn hp zero_lt_one mem
  rw [sec_zero_coef] at fa
  have hw : w ∈ Set.range (Sec q f w) := ⟨0, fa.2 q hqp⟩
  have one_le : (1 : O) ≤ w := Order.one_le_iff_pos.2 (sec_pos p hn hp 1)
  obtain ⟨y, hy⟩ := range_sec_mono q hn hp one_le hw
  rw [← hy]
  exact (sec_normal q hn hp 1).monotone zero_le

/-- At position `ω` the first value is the supremum over the finite positions. -/
theorem sec_omega_eq_iSup (hn : IsNormal f) (hp : 0 < f 0) :
    Sec ω f 1 0 = ⨆ d : ℕ, Sec (d : O) f 1 0 := by
  set s : ℕ → O := fun d => Sec (d : O) f 1 0
  set u := ⨆ d, s d
  have smono : Monotone s := fun d e hde => by
    rcases hde.lt_or_eq with lt | rfl
    · exact sec_one_mono hn hp (by exact_mod_cast lt)
    · exact le_rfl
  have fixes : ∀ d : ℕ, FixAll (d : O) f (s d) := fun d => by
    have := sec_fix (d : O) hn hp zero_lt_one (⟨0, rfl⟩ : s d ∈ Set.range (Sec (d : O) f 1))
    rwa [sec_zero_coef] at this
  have closeUnder : ∀ (h : O → O), IsNormal h → (∀ k : ℕ, ∃ d, ∀ e, d ≤ e → h (s e) = s e) →
      h u = u := by
    intro h hh ev
    apply le_antisymm _ hh.strictMono.le_apply
    rw [hh.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro e
    obtain ⟨d, hd⟩ := ev 0
    exact (hh.monotone (smono (le_max_left e d))).trans
      ((hd _ (le_max_right e d)).le.trans (Ordinal.le_iSup s _))
  have mem : u ∈ Set.range (Sec ω f 1) := by
    refine (mem_range_sec ω hn hp one_ne_zero).2 fun b hb => ?_
    rw [Order.lt_one_iff.1 hb, sec_zero_coef]
    refine ⟨closeUnder f hn fun _ => ⟨0, fun e _ => (fixes e).1⟩, fun q hq => ?_⟩
    obtain ⟨k, rfl⟩ := lt_omega0.1 hq
    exact closeUnder _ (diag_normal _ hn hp) fun _ =>
      ⟨k+1, fun e he => (fixes e).2 k (by exact_mod_cast (Nat.lt_of_succ_le he))⟩
  apply le_antisymm
  · obtain ⟨y, hy⟩ := mem
    rw [← hy]
    exact (sec_normal ω hn hp 1).monotone zero_le
  · exact Ordinal.iSup_le fun d => sec_one_mono hn hp (natCast_lt_omega0 d)

/-- The first value at position `ω` over `ω^·` is the small Veblen ordinal. -/
theorem sec_omega_svo : Sec ω F 1 0 = LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
  rw [sec_omega_eq_iSup F_normal F_pos, LogicUnity.CrossRepo.FiniteArityVeblen.svo_eq_iSup]
  congr 1
  funext d
  rw [LogicUnity.CrossRepo.FiniteArityVeblenSurj.svoStep_eq,
    fin_sec_eq d LogicUnity.CrossRepo.FiniteArityVeblenCode.F_normal
      LogicUnity.CrossRepo.FiniteArityVeblenCode.F_pos]
  rfl

/-- The two hierarchies agree at depth `ω`: `D ω (ω^·) 0 = Sec ω (ω^·) 1 0`. -/
theorem D_omega_eq_sec_omega :
    LogicUnity.CrossRepo.DepthHierarchy.D ω (LogicUnity.Lanes.AstraA.scale 0) 0 = Sec ω F 1 0 := by
  rw [sec_omega_svo, LogicUnity.CrossRepo.DepthHierarchy.depth_omega_zero]

end LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite

#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.fin_sec_eq
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.fin_V_eq
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.ofFin_spec
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.ofFin_less
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.diag_zero_eq_D_zero
#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCodeFinite.D_omega_eq_sec_omega
