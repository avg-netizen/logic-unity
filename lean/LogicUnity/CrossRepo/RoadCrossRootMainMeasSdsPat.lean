import LogicUnity.CrossRepo.RoadCrossRootMainMeasSdsRel

/-!
# Patterns with "same seed", their copies and their least copies

* `typS v`: all facts of the eight relations between the points with the names v. `CopS`: copies. `fp D`: the facts without "same seed"; a copy of D is a copy of `fp D`
  in the sense of `MainMeasFrl` (`copS_fp`).
* `New D a`: the letter at a has not the same seed as an earlier letter. `cls D a`: the number of the class of the letter a; ω has the number 0. `nS D`: **the number of
  classes with a seed.**
* `tS D a`: the letter at the place a in the least copy: the seed is given by the number of the class, the exponent by the choice from left to right inside the class.
  `nmS D a`: the name of the place a. `CPs D`: **the patterns.**
* `read_copy`: a copy is a choice of letters with the facts of D (`LS`). `least_ls`: the letters `tS`, with the first seeds, have the facts of D and are not above the copy.
-/

namespace LogicUnity.CrossRepo.MainMeasSds
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (codes mem_codes)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasPcl (px px_eq Tru Fu bs cr op cr_op G Mono G_nlt)
open LogicUnity.CrossRepo.MainMeasFrl

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-! ### Lists of facts -/

/-- **All facts of the names v.** -/
def typS {I : Type v} [LinearOrder I] (v : List (Tx I)) : Dat :=
  (v.length, (codes 3 v.length).map fun c => (c, decide (tss c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2))))

theorem mem_typS {I : Type v} [LinearOrder I] {v : List (Tx I)} {f : Cd × Bool} :
    f ∈ (typS v).2 ↔ (f.1.1 < 8 ∧ In v.length f.1) ∧ (f.2 = true ↔ tss f.1.1 (E v f.1.2.1) (E v f.1.2.2.1) (E v f.1.2.2.2)) := by
  obtain ⟨c, s⟩ := f
  simp only [typS, List.mem_map, mem_codes, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc, rfl, rfl⟩
    exact ⟨hc, decide_eq_true_iff⟩
  · rintro ⟨hc, e⟩
    refine ⟨c, hc, rfl, ?_⟩
    cases s
    · exact decide_eq_false fun t => Bool.false_ne_true (e.mpr t)
    · exact decide_eq_true (e.mp rfl)

theorem typS_eq {I : Type v} {I' : Type w} [LinearOrder I] [LinearOrder I'] {v : List (Tx I)} {v' : List (Tx I')} (l : v.length = v'.length)
    (H : ∀ c : Cd, c.1 < 8 → In v.length c → (tss c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2) ↔ tss c.1 (E v' c.2.1) (E v' c.2.2.1) (E v' c.2.2.2))) :
    typS v = typS v' := by
  unfold typS
  rw [← l]
  refine Prod.ext rfl (List.map_congr_left fun c hc => Prod.ext rfl ?_)
  obtain ⟨k, hc⟩ := mem_codes.mp hc
  exact decide_eq_decide.mpr (H c k hc)

/-- The list is full. -/
def FuS (D : Dat) : Prop := ∀ c : Cd, c.1 < 8 → In D.1 c → ∃ s, (c, s) ∈ D.2

/-- All facts of D have codes of relations and places of D. -/
def WfS (D : Dat) : Prop := ∀ f ∈ D.2, f.1.1 < 8 ∧ In D.1 f.1

theorem typS_full {I : Type v} [LinearOrder I] (v : List (Tx I)) : FuS (typS v) := fun c k hc => by
  by_cases t : tss c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2)
  · exact ⟨true, mem_typS.mpr ⟨⟨k, hc⟩, iff_of_true rfl t⟩⟩
  · exact ⟨false, mem_typS.mpr ⟨⟨k, hc⟩, iff_of_false Bool.false_ne_true t⟩⟩

theorem typS_wf {I : Type v} [LinearOrder I] (v : List (Tx I)) : WfS (typS v) := fun _ hf => (mem_typS.mp hf).1

theorem tru_typS {I : Type v} [LinearOrder I] {v : List (Tx I)} {c : Cd} (k : c.1 < 8) (hc : In v.length c) :
    Tru (typS v) c ↔ tss c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2) := by
  rw [Tru, mem_typS]; simp only [true_iff]; exact and_iff_right ⟨k, hc⟩

/-- **The facts without "same seed".** -/
def fp (D : Dat) : Dat := (D.1, D.2.filter fun f => f.1.1 ≠ 7)

theorem tru_fp {D : Dat} {c : Cd} (k : c.1 ≠ 7) : Tru (fp D) c ↔ Tru D c := by
  rw [Tru, Tru, fp, List.mem_filter]; simp [k]

theorem fp_full {D : Dat} (F : FuS D) : Fu (fp D) := fun c k hc => by
  obtain ⟨s, hs⟩ := F c (by omega) hc
  exact ⟨s, List.mem_filter.mpr ⟨hs, by simp; omega⟩⟩

theorem fp_wf {D : Dat} (H : WfS D) : Wf (fp D) := fun f hf => by
  obtain ⟨hf, k⟩ := List.mem_filter.mp hf
  obtain ⟨a, b⟩ := H f hf
  exact ⟨by simp at k; omega, b⟩

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- **The tuple is a copy of D.** -/
def CopS (D : Dat) (x : Fin D.1 → (times r h).Iter J) : Prop :=
  ∀ f ∈ D.2, ∀ hc : In D.1 f.1, rels r h f.1.1 (x ⟨_, hc.1⟩) (x ⟨_, hc.2.1⟩) (x ⟨_, hc.2.2⟩) ↔ f.2 = true

theorem copS_tru {D : Dat} (F : FuS D) {x : Fin D.1 → (times r h).Iter J} (H : CopS r h D x) (c : Cd) (k : c.1 < 8) (hc : In D.1 c) :
    Tru D c ↔ rels r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) := by
  rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2]
  constructor
  · intro t; exact (H _ t hc).mpr rfl
  · intro t
    obtain ⟨s, hs⟩ := F c k hc
    have e : s = true := (H _ hs hc).mp t
    subst e; exact hs

/-- **A copy of D is a copy of the pattern with free letters.** -/
theorem copS_fp {D : Dat} {x : Fin D.1 → (times r h).Iter J} (H : CopS r h D x) : CopF r h (fp D) x := fun f hf hc => by
  obtain ⟨hf, k⟩ := List.mem_filter.mp hf
  have k : f.1.1 ≠ 7 := by simpa using k
  exact (rels_relf r h k _ _ _).symm.trans (H f hf hc)

/-- A tuple with the facts of the names v is a copy. -/
theorem copS_typS {I : Type w} [LinearOrder I] (v : List (Tx I)) (x : Fin v.length → (times r h).Iter J) : CopS r h (typS v) x ↔ ∀ c : Cd, c.1 < 8 → In v.length c →
    (rels r h c.1 (px r h x c.2.1) (px r h x c.2.2.1) (px r h x c.2.2.2) ↔ tss c.1 (E v c.2.1) (E v c.2.2.1) (E v c.2.2.2)) := by
  constructor
  · intro H c k hc
    exact (copS_tru r h (typS_full v) H c k hc).symm.trans (tru_typS k hc)
  · intro H f hf hc
    obtain ⟨⟨k, -⟩, e⟩ := mem_typS.mp hf
    have := H f.1 k hc
    rw [px_eq r h x hc.1, px_eq r h x hc.2.1, px_eq r h x hc.2.2] at this
    exact this.trans e.symm

end

/-! ### Choices of letters -/

/-- The places of the letters. -/
abbrev LpS (D : Dat) (a : ℕ) : Prop := Lp (fp D) a

/-- **The terms t have the facts of D on letters**, seeds included. -/
structure LS {J : Type v} [LinearOrder J] (D : Dat) (t : ℕ → Nm J) : Prop extends LF (fp D) t where
  sd : ∀ a b, LpS D a → LpS D b → ((t a).1 = (t b).1 ↔ Tru D (7, a, b, b))

theorem LS.alike8 {J : Type v} {J' : Type w} [LinearOrder J] [LinearOrder J'] {D : Dat} {t : ℕ → Nm J} {t' : ℕ → Nm J'} (H : LS D t) (H' : LS D t') : Alike8 t t' (LpS D) :=
  ⟨H.toLF.alike H'.toLF, fun a b ha hb => (H.sd a b ha hb).trans (H'.sd a b ha hb).symm⟩

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- **Reading a copy.** -/
theorem read_copy {D : Dat} (F : FuS D) (S : ShF (fp D)) {z : Fin D.1 → (times r h).Iter J} (H : CopS r h D z) :
    ∃ t : ℕ → Nm J, LS D t ∧ ∀ a < D.1, px r h z a = ptx r h (sub t (wd (fp D) a)) ∧ Wi (LpS D) (wd (fp D) a) := by
  obtain ⟨t, L, K⟩ := readF r h (fp_full F) S (copS_fp r h H)
  have TF (c : Cd) (k : c.1 < 7) (hc : In D.1 c) := copF_tru r h (fp_full F) (copS_fp r h H) c k hc
  have le (a : ℕ) (ha : LpS D a) : px r h z a = ptx r h [[t a]] := by
    have hn : a < D.1 := ha.1
    have i : IndA r h (px r h z a) := (TF (3, a, a, a) (by norm_num) ⟨hn, hn, hn⟩).mp ha.2.1
    have i' : IndM r h (px r h z a) := (TF (4, a, a, a) (by norm_num) ⟨hn, hn, hn⟩).mp ha.2.2
    have n1 : ¬ Tru (fp D) (1, a, a, a) := fun q => by
      have : px r h z a = ptx r h [] := add_self r h ((TF (1, a, a, a) (by norm_num) ⟨hn, hn, hn⟩).mp q)
      rw [this] at i; exact lt_irrefl _ i.1
    have n2 : ¬ (Tru (fp D) (2, a, a, a) ∧ Tru (fp D) (3, a, a, a)) := fun q => by
      have q1 : Mul r h (px r h z a) (px r h z a) (px r h z a) := (TF (2, a, a, a) (by norm_num) ⟨hn, hn, hn⟩).mp q.1
      have e := one_word r h i q1
      obtain ⟨x, nx, e'⟩ := (letter_iff r h _).mp ⟨i, i'⟩
      have := MainMeasPcl.nf_inj r h (MainMeasPcl.Nf.one (L := []) rfl) (MainMeasPcl.Nf.one (L := [x]) (MainMeasClos.nrm_one nx)) (e.symm.trans e')
      simp at this
    have := (K a hn).1
    rwa [wd_eq (fp D) hn, wd1, if_neg n1, if_neg n2, if_pos ha.2] at this
  refine ⟨t, ⟨L, fun a b ha hb => ?_⟩, K⟩
  rw [← sm_let r h (t a) (t b), ← le a ha, ← le b hb]
  exact (copS_tru r h F H (7, a, b, b) (by norm_num) ⟨ha.1, hb.1, hb.1⟩).symm

end

/-! ### Classes of letters with the same seed -/

/-- The letter at b has not the seed of an earlier letter. -/
def New (D : Dat) (b : ℕ) : Prop := Lt (fp D) b ∧ ∀ c < b, ¬ Tru D (7, c, b, b)

instance (D : Dat) (b : ℕ) : Decidable (New D b) := by unfold New; infer_instance

/-- The number of first letters below n. -/
def num (D : Dat) (n : ℕ) : ℕ := ((List.range n).filter fun b => New D b).length

/-- **The number of the class of the letter a**; the class of ω has the number 0. -/
def cls (D : Dat) (a : ℕ) : ℕ := num D (a+1) - 1

/-- **The number of classes with a seed.** -/
def nS (D : Dat) : ℕ := num D D.1 - 1

theorem num_succ (D : Dat) (n : ℕ) : num D (n+1) = num D n + if New D n then 1 else 0 := by
  rw [num, List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases c : New D n <;> simp [c]

theorem num_mono (D : Dat) {n m : ℕ} (l : n ≤ m) : num D n ≤ num D m := by
  induction m, l using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => rw [num_succ]; exact ih.trans (Nat.le_add_right _ _)

theorem num_same (D : Dat) {n m : ℕ} (l : n ≤ m) (H : ∀ c, n ≤ c → c < m → ¬ New D c) : num D m = num D n := by
  induction m, l using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [num_succ, if_neg (H m hm (Nat.lt_succ_self m)), add_zero, ih fun c a b => H c a (b.trans (Nat.lt_succ_self m))]

theorem exists_new (D : Dat) {n k : ℕ} (l : k < num D n) : ∃ b < n, New D b ∧ num D (b+1) = k + 1 := by
  induction n with
  | zero => exact absurd l (Nat.not_lt_zero _)
  | succ n ih =>
    by_cases c : k < num D n
    · obtain ⟨b, hb, H⟩ := ih c; exact ⟨b, hb.trans (Nat.lt_succ_self n), H⟩
    · rw [num_succ] at l
      split_ifs at l with q
      · exact ⟨n, Nat.lt_succ_self n, q, by rw [num_succ, if_pos q]; omega⟩
      · omega

/-- What the facts of a copy say about the places of the facts. -/
structure Pl (D : Dat) (o : ℕ) : Prop where
  ho : LpS D o
  t5 : Tru D (5, o, o, o)
  uo : ∀ a, LpS D a → Tru D (5, a, a, a) → a = o
  fo : ∀ a, LpS D a → a ≠ o → o < a
  p6 : ∀ x m y, Tru D (6, x, m, y) → LpS D x ∧ LpS D m ∧ LpS D y
  p7 : ∀ x y, Tru D (7, x, y, y) → LpS D x ∧ LpS D y

section
variable {J : Type v} [LinearOrder J] {D : Dat} {t : ℕ → Nm J} {o : ℕ}

theorem LS.bs_mono (H : LS D t) {a b : ℕ} (ha : LpS D a) (hb : LpS D b) (l : a ≤ b) : bs (t a) ≤ bs (t b) := by
  rcases Nat.lt_or_eq_of_le l with l | rfl
  · have := H.lt a b ha hb l
    rw [MainMeasPcl.nlt_lex] at this
    exact this.elim le_of_lt fun e => e.1.le
  · exact le_rfl

theorem Pl.new (Q : Pl D o) : New D o := ⟨Q.ho.2, fun c l q => by
  have hc := (Q.p7 c o q).1
  exact absurd (Q.fo c hc (by omega)) (by omega)⟩

theorem Pl.pos (Q : Pl D o) {a : ℕ} (ha : LpS D a) : 0 < num D (a+1) := by
  have : o ≤ a := by
    by_cases c : a = o
    · exact c.ge
    · exact (Q.fo a ha c).le
  refine lt_of_lt_of_le ?_ (num_mono D (Nat.succ_le_succ this))
  rw [num_succ, if_pos Q.new]; omega

theorem LS.cls_eq (H : LS D t) {a b : ℕ} (ha : LpS D a) (hb : LpS D b) (l : a ≤ b) (e : bs (t a) = bs (t b)) : cls D a = cls D b := by
  have : num D (b+1) = num D (a+1) := num_same D (Nat.succ_le_succ l) fun c c1 c2 q => by
    have hc : LpS D c := ⟨lt_of_le_of_lt (Nat.lt_succ_iff.mp c2) hb.1, q.1⟩
    have e' : bs (t a) = bs (t c) := le_antisymm (H.bs_mono ha hc (Nat.le_of_succ_le c1)) ((H.bs_mono hc hb (Nat.lt_succ_iff.mp c2)).trans e.ge)
    exact q.2 a c1 ((H.sd a c ha hc).mp e')
  rw [cls, cls, this]

theorem LS.cls_lt (H : LS D t) (Q : Pl D o) {a b : ℕ} (ha : LpS D a) (hb : LpS D b) (l : bs (t a) < bs (t b)) : cls D a < cls D b := by
  classical
  have ex : ∃ c, LpS D c ∧ bs (t c) = bs (t b) := ⟨b, hb, rfl⟩
  obtain ⟨hc, e⟩ := Nat.find_spec ex
  have cb : Nat.find ex ≤ b := Nat.find_min' ex ⟨hb, rfl⟩
  have ac : a < Nat.find ex := by
    by_contra k
    exact absurd (H.bs_mono hc ha (not_lt.mp k)) (not_le.mpr (by rw [e]; exact l))
  have n : New D (Nat.find ex) := ⟨hc.2, fun d ld q => by
    have hd := (Q.p7 _ _ q).1
    exact Nat.find_min ex ld ⟨hd, ((H.sd d _ hd hc).mpr q).trans e⟩⟩
  have h1 := num_mono D (Nat.succ_le_succ cb)
  have h2 := num_mono D (Nat.succ_le_of_lt ac)
  have h3 := num_succ D (Nat.find ex)
  rw [if_pos n] at h3
  have := Q.pos ha
  simp only [Nat.succ_eq_add_one] at h1 h2
  unfold cls
  omega

theorem LS.cls_iff (H : LS D t) (Q : Pl D o) {a b : ℕ} (ha : LpS D a) (hb : LpS D b) : cls D a = cls D b ↔ bs (t a) = bs (t b) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rcases lt_trichotomy (bs (t a)) (bs (t b)) with c | c | c
    · exact absurd e (H.cls_lt Q ha hb c).ne
    · exact c
    · exact absurd e (H.cls_lt Q hb ha c).ne'
  · rcases le_total a b with c | c
    exacts [H.cls_eq ha hb c e, (H.cls_eq hb ha c e.symm).symm]

theorem Pl.cls_bd (Q : Pl D o) {a : ℕ} (ha : LpS D a) : cls D a < nS D + 1 := by
  have h1 := num_mono D (show a + 1 ≤ D.1 from ha.1)
  have := Q.pos ha
  unfold cls nS
  omega

theorem Pl.cls_o (Q : Pl D o) : cls D o = 0 := by
  have : num D o = 0 := num_same D (Nat.zero_le o) fun c _ l q => by
    have hc : LpS D c := ⟨l.trans Q.ho.1, q.1⟩
    exact absurd (Q.fo c hc (by omega)) (by omega)
  rw [cls, num_succ, this, if_pos Q.new]

/-- **The seeds of a copy**: the class with the number k has the seed g k. -/
theorem LS.seeds (H : LS D t) (Q : Pl D o) : ∃ g : ℕ → WithBot J, g 0 = ⊥ ∧ Mono g (nS D + 1) ∧ ∀ a, LpS D a → bs (t a) = g (cls D a) := by
  classical
  let g (k : ℕ) : WithBot J := if e : ∃ a, LpS D a ∧ cls D a = k then bs (t e.choose) else ⊥
  have hg (a : ℕ) (ha : LpS D a) : bs (t a) = g (cls D a) := by
    have e : ∃ b, LpS D b ∧ cls D b = cls D a := ⟨a, ha, rfl⟩
    simp only [g, dif_pos e]
    exact ((H.cls_iff Q e.choose_spec.1 ha).mp e.choose_spec.2).symm
  have on (k : ℕ) (hk : k < nS D + 1) : ∃ a, LpS D a ∧ cls D a = k := by
    have p := (Q.pos Q.ho).trans_le (num_mono D (show o + 1 ≤ D.1 from Q.ho.1))
    obtain ⟨b, hb, n, e⟩ := exists_new D (n := D.1) (k := k) (by unfold nS at hk; omega)
    exact ⟨b, ⟨hb, n.1⟩, by rw [cls, e]; rfl⟩
  refine ⟨g, ?_, fun k k' l lk => ?_, hg⟩
  · rw [← Q.cls_o, ← hg o Q.ho, (H.om o Q.ho).mpr ((tru_fp (by norm_num)).mpr Q.t5)]; rfl
  · obtain ⟨a, ha, rfl⟩ := on k (l.trans lk)
    obtain ⟨b, hb, rfl⟩ := on k' lk
    rw [← hg a ha, ← hg b hb]
    rcases lt_trichotomy (bs (t a)) (bs (t b)) with c | c | c
    · exact c
    · exact absurd ((H.cls_iff Q ha hb).mpr c) l.ne
    · exact absurd (H.cls_lt Q hb ha c) (not_lt.mpr l.le)

end

/-! ### The letters of the least copy -/

/-- The lower bounds from the earlier letters with the same seed. -/
def loA (D : Dat) (v : List (List ℕ)) (a b : ℕ) : List (List ℕ) := if Tru D (7, b, a, a) then [norm (v.getD b [] ++ [0])] else []

/-- The lower bound from a fact a^m = y, if z^m = y is false for an earlier z with the same seed. -/
def loB (D : Dat) (v : List (List ℕ)) (a : ℕ) (f : Cd × Bool) (z : ℕ) : List (List ℕ) :=
  if (f.2 = true ∧ f.1.1 = 6 ∧ f.1.2.1 = a ∧ f.1.2.2.1 < a) ∧ Tru D (7, z, a, a) ∧ ¬ Tru D (6, z, f.1.2.2.1, f.1.2.2.2) then
    [norm (v.getD z [] ++ [(v.getD f.1.2.2.1 []).length])] else []

/-- The exponent of the letter a above its seed, from the exponents of the earlier letters. -/
def gS1 (D : Dat) (v : List (List ℕ)) (a : ℕ) : List ℕ :=
  if New D a then [] else (D.2.flatMap (frc v a)).head?.getD
    (norm (mx ((List.range a).flatMap (loA D v a) ++ D.2.flatMap fun f => (List.range a).flatMap (loB D v a f)) ++ [0]))

/-- **The exponents of the letters of the least copy, above their seeds.** -/
def gS (D : Dat) (a : ℕ) : List ℕ := (recL (gS1 D) D.1).getD a []

theorem gS_eq (D : Dat) {a : ℕ} (ha : a < D.1) : gS D a = gS1 D (recL (gS1 D) a) a := recL_get _ _ ha

theorem gS_low (D : Dat) {a b : ℕ} (ha : a < D.1) (hb : b < a) : (recL (gS1 D) a).getD b [] = gS D b := by
  rw [gS, recL_get _ _ hb, recL_get _ _ (hb.trans ha)]

/-- The letters of the least copy; the seed is the number of the class. -/
def tS (D : Dat) (a : ℕ) : Nm ℕ := (op (cls D a), gS D a)

/-- **The name of a place in the least copy.** -/
def nmS (D : Dat) (a : ℕ) : Tx ℕ := sub (tS D) (wd (fp D) a)

theorem gS_norm (D : Dat) {a : ℕ} (ha : a < D.1) : norm (gS D a) = gS D a := by
  have nn (l : List ℕ) : norm (norm l) = norm l := norm_of_dec (norm_dec l)
  rw [gS_eq D ha, gS1]
  split_ifs
  · rfl
  · cases e : (D.2.flatMap (frc (recL (gS1 D) a) a)).head? with
    | none => exact nn _
    | some N =>
      obtain ⟨f, -, hN⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? (by rw [e]; rfl))
      unfold frc at hN
      split_ifs at hN with c
      · rw [Option.getD_some, List.mem_singleton.mp hN]; exact nn _
      · exact absurd hN List.not_mem_nil

section
variable {J : Type v} [LinearOrder J] {D : Dat} {t : ℕ → Nm J} {o : ℕ}

/-- The maps of the seeds keep the facts of the letters `tS`. -/
theorem tS_alike (Q : Pl D o) {g : ℕ → WithBot J} (m : Mono g (nS D + 1)) (z : g 0 = ⊥) : Alike8 (fun a => G g (tS D a)) (tS D) (LpS D) := by
  have lo (a : ℕ) (ha : LpS D a) : cr (tS D a).1 < nS D + 1 := by rw [tS, cr_op]; exact Q.cls_bd ha
  have mk (a : ℕ) (ha : LpS D a) (j : ℕ) : nf (G g (tS D a)) = fn j ↔ nf (tS D a) = fn j := by
    have : g (cr (tS D a).1) = ⊥ ↔ (tS D a).1 = none := ?_
    · constructor
      · intro e; exact Prod.ext (this.mp (congrArg (fun p : Nm J => p.1) e)) (congrArg (fun p : Nm J => p.2) e)
      · intro e; exact Prod.ext (this.mpr (congrArg (fun p : Nm ℕ => p.1) e)) (congrArg (fun p : Nm ℕ => p.2) e)
    rw [← z, m.inj (lo a ha) (Nat.succ_pos _)]
    exact ⟨fun e => MainMeasPcl.cr_inj (o' := none) e, fun e => by rw [e]; rfl⟩
  have sd (a b : ℕ) (ha : LpS D a) (hb : LpS D b) : (G g (tS D a)).1 = (G g (tS D b)).1 ↔ (tS D a).1 = (tS D b).1 := by
    change g (cr (tS D a).1) = g (cr (tS D b).1) ↔ _
    rw [m.inj (lo a ha) (lo b hb)]
    exact ⟨MainMeasPcl.cr_inj, fun e => by rw [e]⟩
  refine ⟨⟨⟨fun a b ha hb => G_nlt m (lo a ha) (lo b hb), fun a b c ha hb hc => ?_⟩, fun a ha => mk a ha 0⟩, sd⟩
  rw [pwn_iff, pwn_iff]
  exact exists_congr fun j => and_congr (mk b hb j) (and_congr (sd c a hc ha) Iff.rfl)

/-- **These exponents are chosen from left to right, with a new beginning in each class.** -/
theorem gS_greedy [WellFoundedLT J] (H : LS D t) (Q : Pl D o) {g0 g : ℕ → WithBot J} (z0 : g0 0 = ⊥) (m0 : Mono g0 (nS D + 1)) (low : ∀ k < nS D + 1, g0 k ≤ g k)
    (hg : ∀ a, LpS D a → bs (t a) = g (cls D a)) :
    Greedy' (LpS D) (fun x m y => Tru D (6, x, m, y)) o (fun a => xp (t a)) (fun a => xp (G g0 (tS D a))) fun m => (gS D m).length := by
  have nn (l : List ℕ) : norm (norm l) = norm l := norm_of_dec (norm_dec l)
  have xe (a : ℕ) : xp (G g0 (tS D a)) = base (g0 (cls D a)) + val.{v} (gS D a) := by
    change base (g0 (cr (op (cls D a)))) + _ = _
    rw [cr_op]; rfl
  -- powers stay in one class
  have pc {x m y : ℕ} (q : Tru D (6, x, m, y)) : bs (t y) = bs (t x) := by
    obtain ⟨hx, hm, hy⟩ := Q.p6 _ _ _ q
    obtain ⟨j, -, e, -⟩ := (pwn_iff _ _ _).mp ((H.pw x m y hx hm hy).mpr ((tru_fp (by norm_num)).mpr q))
    exact e
  have cc {a b : ℕ} (ha : LpS D a) (hb : LpS D b) (q : Tru D (7, a, b, b)) : cls D a = cls D b := (H.cls_iff Q ha hb).mpr ((H.sd a b ha hb).mpr q)
  -- a lower class is far below
  have lw {a b : ℕ} (ha : LpS D a) (hb : LpS D b) (l : b < a) (nq : ¬ Tru D (7, b, a, a)) (j : ℕ) (l' : List ℕ) :
      xp (G g0 (tS D b)) + W j < base (g0 (cls D a)) + val.{v} l' := by
    have c : bs (t b) < bs (t a) := lt_of_le_of_ne (H.bs_mono hb ha l.le) fun e => nq ((H.sd b a hb ha).mp e)
    rw [xe, add_assoc, ← val_snoc]
    exact base_lt (base_mono.mpr (m0 _ _ (H.cls_lt Q hb ha c) (Q.cls_bd ha))) _ _
  refine ⟨?_, fun m hm j e => ?_, fun a ha ao => ?_⟩
  · rw [xe, Q.cls_o, z0, gS_eq D Q.ho.1, gS1, if_pos Q.new]
    change (0 : Ordinal.{v}) + 0 = 0
    exact add_zero 0
  · have e : norm (gS D m) = List.replicate j 0 := congrArg (fun p : Nm J => p.2) ((xp_mark _ j).mp e)
    rw [gS_norm D hm.1] at e
    change (gS D m).length = j
    rw [e, List.length_replicate]
  have e0 := gS_eq D ha.1
  rw [gS1] at e0
  by_cases nw : New D a
  · rw [if_pos nw] at e0
    refine .inr (.inr ⟨fun x m hx _ lx _ q => ?_, fun z m y hz _ _ lz q q' => ?_, fun b hb l j => ?_, ?_⟩)
    · exact nw.2 x lx ((H.sd x a hx ha).mp (pc q).symm)
    · exact nw.2 z lz ((H.sd z a hz ha).mp ((pc q').symm.trans (pc q)))
    · have := lw ha hb l (nw.2 b l) j (gS D a)
      rwa [← xe] at this
    · rw [xe, e0]
      change base (g0 (cls D a)) + 0 ≤ _
      rw [add_zero, xp, hg a ha]
      refine le_trans ?_ le_self_add
      rw [← not_lt, base_mono, not_lt]; exact low _ (Q.cls_bd ha)
  rw [if_neg nw] at e0
  cases e : (D.2.flatMap (frc (recL (gS1 D) a) a)).head? with
  | some N =>
    rw [e, Option.getD_some] at e0
    obtain ⟨⟨⟨k, x, m, y⟩, s⟩, hf, hN⟩ := List.mem_flatMap.mp (List.mem_of_mem_head? (by rw [e]; rfl))
    unfold frc at hN
    split_ifs at hN with c
    swap
    · exact absurd hN List.not_mem_nil
    simp only at c
    obtain ⟨rfl, rfl, rfl, lx, lm⟩ := c
    obtain ⟨hx, hm, -⟩ := Q.p6 _ _ _ hf
    refine .inl ⟨x, m, hx, hm, lx, lm, hf, ?_⟩
    rw [xe, xe, e0, List.mem_singleton.mp hN, val_norm, val_snoc, gS_low D ha.1 lx, gS_low D ha.1 lm, add_assoc, (H.cls_iff Q ha hx).mpr (pc hf)]
  | none =>
    rw [e, Option.getD_none] at e0
    have no : D.2.flatMap (frc (recL (gS1 D) a) a) = [] := List.head?_eq_none_iff.mp e
    generalize hc : (List.range a).flatMap (loA D (recL (gS1 D) a) a) ++ D.2.flatMap (fun f => (List.range a).flatMap (loB D (recL (gS1 D) a) a f)) = cand at e0
    have c1 (b : ℕ) (q : Tru D (7, b, a, a)) (l : b < a) : MainMeasCalc.norm (gS D b ++ [0]) ∈ cand := by
      rw [← hc]
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, List.mem_range.mpr l, ?_⟩)
      rw [loA, if_pos q, gS_low D ha.1 l]; exact List.mem_singleton_self _
    have c2 (z m y : ℕ) (q7 : Tru D (7, z, a, a)) (lz : z < a) (lm : m < a) (q : Tru D (6, a, m, y)) (nq : ¬ Tru D (6, z, m, y)) :
        MainMeasCalc.norm (gS D z ++ [(gS D m).length]) ∈ cand := by
      rw [← hc]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, q, List.mem_flatMap.mpr ⟨z, List.mem_range.mpr lz, ?_⟩⟩)
      rw [loB, if_pos ⟨⟨rfl, rfl, rfl, lm⟩, q7, nq⟩, gS_low D ha.1 lz, gS_low D ha.1 lm]; exact List.mem_singleton_self _
    have c3 (N : List ℕ) (hN : N ∈ cand) : (∃ b, Tru D (7, b, a, a) ∧ b < a ∧ N = MainMeasCalc.norm (gS D b ++ [0])) ∨
        ∃ z m y, Tru D (7, z, a, a) ∧ z < a ∧ m < a ∧ Tru D (6, a, m, y) ∧ ¬ Tru D (6, z, m, y) ∧ N = MainMeasCalc.norm (gS D z ++ [(gS D m).length]) := by
      rw [← hc] at hN
      rcases List.mem_append.mp hN with hN | hN
      · obtain ⟨b, hb, hN⟩ := List.mem_flatMap.mp hN
        have hb := List.mem_range.mp hb
        unfold loA at hN
        split_ifs at hN with c
        · exact .inl ⟨b, c, hb, by rw [List.mem_singleton.mp hN, gS_low D ha.1 hb]⟩
        · exact absurd hN List.not_mem_nil
      · obtain ⟨⟨⟨k, x, m, y⟩, s⟩, hf, hN⟩ := List.mem_flatMap.mp hN
        obtain ⟨z, hz, hN⟩ := List.mem_flatMap.mp hN
        have hz := List.mem_range.mp hz
        unfold loB at hN
        split_ifs at hN with c
        · simp only at c
          obtain ⟨⟨rfl, rfl, rfl, lm⟩, q7, nq⟩ := c
          exact .inr ⟨z, m, y, q7, hz, lm, hf, nq, by rw [List.mem_singleton.mp hN, gS_low D ha.1 hz, gS_low D ha.1 lm]⟩
        · exact absurd hN List.not_mem_nil
    obtain ⟨c0, lc, qc⟩ : ∃ c < a, Tru D (7, c, a, a) := by
      by_contra k
      push Not at k
      exact nw ⟨ha.2, k⟩
    obtain ⟨m1, m2⟩ := mx_spec.{v} (List.ne_nil_of_mem (c1 c0 qc lc)) fun N hN => by
      rcases c3 N hN with ⟨b, -, -, rfl⟩ | ⟨z, m, y, -, -, -, -, -, rfl⟩ <;> exact nn _
    refine .inr (.inl ⟨fun x m hx hm lx lm q => ?_, base (g0 (cls D a)) + val (mx cand), ?_, fun b hb l => ?_, fun z m y hz hm hy lz lm q nq => ?_, ?_⟩)
    · have : MainMeasCalc.norm ((recL (gS1 D) a).getD x [] ++ [((recL (gS1 D) a).getD m []).length]) ∈ D.2.flatMap (frc (recL (gS1 D) a) a) := by
        refine List.mem_flatMap.mpr ⟨_, q, ?_⟩
        rw [frc, if_pos ⟨rfl, rfl, rfl, lx, lm⟩]; exact List.mem_singleton_self _
      rw [no] at this; exact absurd this List.not_mem_nil
    · rw [xe, e0, val_norm, val_snoc, W_z, add_assoc]
    · by_cases q : Tru D (7, b, a, a)
      · have := m2 _ (c1 b q l)
        rw [val_norm, val_snoc, W_z] at this
        rw [xe, cc hb ha q, add_assoc]; exact add_le_add le_rfl this
      · have := lw ha hb l q 0 (mx cand)
        rw [W_z] at this; exact this.le
    · by_cases q7 : Tru D (7, z, a, a)
      · have := m2 _ (c2 z m y q7 lz lm q nq)
        rw [val_norm, val_snoc] at this
        rw [xe, cc hz ha q7, add_assoc]; exact add_le_add le_rfl this
      · exact (lw ha hz lz q7 _ (mx cand)).le
    · rcases c3 _ m1 with ⟨b, q, l, e⟩ | ⟨z, m, y, q7, lz, lm, q, nq, e⟩
      · have hb := (Q.p7 _ _ q).1
        exact .inl ⟨b, hb, l, by rw [e, val_norm, val_snoc, W_z, xe, cc hb ha q, add_assoc]⟩
      · have hz := (Q.p7 _ _ q7).1
        obtain ⟨-, hm, hy⟩ := Q.p6 _ _ _ q
        exact .inr ⟨z, m, y, hz, hm, hy, lz, lm, q, nq, by rw [e, val_norm, val_snoc, xe, cc hz ha q7, add_assoc]⟩

/-- **If letters have the facts of D, so have the letters of the least copy, and they are not larger.** -/
theorem least_ls [WellFoundedLT J] (H : LS D t) (Q : Pl D o) {g0 : ℕ → WithBot J} (z0 : g0 0 = ⊥)
    (low : ∀ (g : ℕ → WithBot J) (R : ℕ), Mono g R → Mono g0 R ∧ ∀ k < R, g0 k ≤ g k) :
    Mono g0 (nS D + 1) ∧ LS D (fun a => G g0 (tS D a)) ∧ ∀ a, LpS D a → nlt (t a) (G g0 (tS D a)) = false := by
  obtain ⟨g, -, mg, hg⟩ := H.seeds Q
  obtain ⟨m0, l0⟩ := low g _ mg
  have F : Real (LpS D) (fun x m y => Tru D (6, x, m, y)) o fun a => xp (t a) := by
    refine ⟨?_, fun a b ha hb l => (xp_lt _ _).mpr (H.lt a b ha hb l), fun x m y hx hm hy => ?_⟩
    · rw [(H.om o Q.ho).mpr ((tru_fp (by norm_num)).mpr Q.t5), xp_fn, Nat.cast_zero]
    · exact ((tru_fp (by norm_num)).symm.trans (H.pw x m y hx hm hy).symm).trans (xp_pw _ _ _)
  obtain ⟨R, le⟩ := greedy' F Q.ho (gS_greedy H Q z0 m0 l0 hg)
  refine ⟨m0, ⟨⟨fun a ha => Prod.ext rfl (gS_norm D ha.1), fun a b ha hb l => (xp_lt _ _).mp (R.mono a b ha hb l), fun a ha => ?_, fun x m y hx hm hy => ?_⟩, fun a b ha hb => ?_⟩,
    fun a ha => ?_⟩
  · rw [tru_fp (by norm_num)]
    constructor
    · intro e
      by_contra c
      have ne : a ≠ o := fun e => c (e ▸ Q.t5)
      have := R.mono o a Q.ho ha (Q.fo a ha ne)
      simp only [R.zero] at this
      rw [e, xp_fn, Nat.cast_zero] at this; exact lt_irrefl _ this
    · intro q
      obtain rfl := Q.uo a ha q
      have : nf (G g0 (tS D a)) = fn 0 := (xp_mark _ 0).mp (by rw [Nat.cast_zero]; exact R.zero)
      rw [← this]; exact Prod.ext rfl (gS_norm D ha.1).symm
  · rw [tru_fp (by norm_num)]
    exact (xp_pw _ _ _).trans (R.pw x m y hx hm hy).symm
  · rw [← H.sd a b ha hb]
    refine Iff.trans ?_ (H.cls_iff Q ha hb)
    change g0 (cr (op (cls D a))) = g0 (cr (op (cls D b))) ↔ _
    rw [cr_op, cr_op]; exact m0.inj (Q.cls_bd ha) (Q.cls_bd hb)
  · rw [← Bool.not_eq_true, ← xp_lt, not_lt]; exact le a ha

end

/-! ### The patterns -/

/-- **The patterns**: D is the list of the facts of its own names, and has the right form. -/
def CPs (D : Dat) : Prop := D = typS ((List.range D.1).map (nmS D)) ∧ ShF (fp D)

instance (D : Dat) : Decidable (CPs D) := by unfold CPs; infer_instance

theorem CPs.full {D : Dat} (P : CPs D) : FuS D := by rw [P.1]; exact typS_full _
theorem CPs.wf {D : Dat} (P : CPs D) : WfS D := by rw [P.1]; exact typS_wf _

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {J : Type v} [LinearOrder J]

/-- The places of the facts, from a copy. -/
theorem pl_of {D : Dat} (F : FuS D) (W : WfS D) (S : ShF (fp D)) {z : Fin D.1 → (times r h).Iter J} (H : CopS r h D z) {t : ℕ → Nm J} (L : LS D t) : ∃ o, Pl D o := by
  have T (c : Cd) (k : c.1 < 8) (hc : In D.1 c) := copS_tru r h F H c k hc
  have li {p : (times r h).Iter J} {a : ℕ} (ha : a < D.1) (e : px r h z a = p) (i : IndA r h p ∧ IndM r h p) : LpS D a := by
    refine ⟨ha, (tru_fp (by norm_num)).mpr ((T (3, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_), (tru_fp (by norm_num)).mpr ((T (4, a, a, a) (by norm_num) ⟨ha, ha, ha⟩).mpr ?_)⟩
    · rw [← e] at i; exact i.1
    · rw [← e] at i; exact i.2
  obtain ⟨o, lo, t5⟩ := S.2.2.2.1
  have t5 := (tru_fp (by norm_num)).mp t5
  have ho : LpS D o := by
    have hc := (W _ t5).2
    have e : px r h z o = ptx r h [[fn 0]] := (T (5, o, o, o) (by norm_num) hc).mp t5
    exact li lo e ⟨indA_one r h _, indM_let r h _⟩
  have om := (L.om o ho).mpr ((tru_fp (by norm_num)).mpr t5)
  have ir (x : Nm J) : ¬ nlt x x = true := by rw [nlt_irrefl]; exact Bool.false_ne_true
  refine ⟨o, ho, t5, fun a ha q => ?_, fun a ha ne => ?_, fun x m y q => ?_, fun x y q => ?_⟩
  · have e := (L.om a ha).mpr ((tru_fp (by norm_num)).mpr q)
    rcases lt_trichotomy a o with c | c | c
    · have := L.lt a o ha ho c; rw [e, om] at this; exact absurd this (ir _)
    · exact c
    · have := L.lt o a ho ha c; rw [e, om] at this; exact absurd this (ir _)
  · refine lt_of_le_of_ne (not_lt.mp fun c => ?_) ne.symm
    have := L.lt a o ha ho c
    rw [om] at this
    obtain ⟨i, l, -⟩ := below_fn (L.nf a ha) this
    exact absurd l (Nat.not_lt_zero _)
  · have hc := (W _ q).2
    obtain ⟨t, j, e1, e2, e3⟩ : PwT r h (px r h z x) (px r h z m) (px r h z y) := (T (6, x, m, y) (by norm_num) hc).mp q
    exact ⟨li hc.1 e1 ⟨indA_one r h _, indM_let r h _⟩, li hc.2.1 e2 ⟨indA_one r h _, indM_let r h _⟩, li hc.2.2 e3 ⟨indA_one r h _, indM_let r h _⟩⟩
  · have hc := (W _ q).2
    have q : Sm r h (px r h z x) (px r h z y) := (T (7, x, y, y) (by norm_num) hc).mp q
    obtain ⟨a, b⟩ := sm_is r h q
    exact ⟨li hc.1 rfl a, li hc.2.1 rfl b⟩

/-- **The facts of a copy are the facts of the names, and the names, with the first seeds, are not above the copy.** -/
theorem facts_of_copyS [WellFoundedLT J] {D : Dat} (F : FuS D) (W : WfS D) (S : ShF (fp D)) {z : Fin D.1 → (times r h).Iter J} (H : CopS r h D z) :
    (∀ c : Cd, c.1 < 8 → In D.1 c → (Tru D c ↔ tss c.1 (nmS D c.2.1) (nmS D c.2.2.1) (nmS D c.2.2.2))) ∧ (∃ o, Pl D o) ∧
      (∃ t : ℕ → Nm J, LS D t ∧ ∀ a < D.1, px r h z a = ptx r h (sub t (wd (fp D) a)) ∧ Wi (LpS D) (wd (fp D) a)) ∧
      ∀ {g0 : ℕ → WithBot J}, g0 0 = ⊥ → (∀ (g : ℕ → WithBot J) (R : ℕ), Mono g R → Mono g0 R ∧ ∀ k < R, g0 k ≤ g k) →
        Mono g0 (nS D + 1) ∧ ∀ a < D.1, ptx r h (gx (G g0) (nmS D a)) ≤ px r h z a := by
  have T (c : Cd) (k : c.1 < 8) (hc : In D.1 c) := copS_tru r h F H c k hc
  obtain ⟨t, L, K⟩ := read_copy r h F S H
  obtain ⟨o, Q⟩ := pl_of r h F W S H L
  refine ⟨fun c k hc => ?_, ⟨o, Q⟩, ⟨t, L, K⟩, fun {g0} z0 low => ?_⟩
  · obtain ⟨g0, z0, low⟩ := MainMeasPcl.exists_low J
    obtain ⟨m0, L', -⟩ := least_ls L Q z0 low
    rw [T c k hc, (K _ hc.1).1, (K _ hc.2.1).1, (K _ hc.2.2).1, rels_tss, tss_sub (L.alike8 L') c.1 (K _ hc.1).2 (K _ hc.2.1).2 (K _ hc.2.2).2]
    exact tss_sub (tS_alike Q m0 z0) c.1 (K _ hc.1).2 (K _ hc.2.1).2 (K _ hc.2.2).2
  · obtain ⟨m0, -, le⟩ := least_ls L Q z0 low
    refine ⟨m0, fun a ha => ?_⟩
    rw [(K a ha).1, nmS, MainMeasPcl.gx_sub]
    exact MainMeasPrd.sub_le r h fun M hM b hb => le b ((K a ha).2 M hM b hb)

end

end LogicUnity.CrossRepo.MainMeasSds
