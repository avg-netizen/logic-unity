import ModelChains

/-! Not part of our library: this file needs modules of an outside project (proof-theoretic-ordinal-results, folder bms-bounds), which are only in
the sandbox on the T14, and `ModelChains.lean` (lane D, `../../count-lean/outside/`).

**Piece P2b of `count-lean`: `BetaChains M n` for every model M of `theory n`, n ≥ 1.** The outside project defines `Reflection M h` (a chain of
closed sets that agree with the last one on a fixed list of tests) and `BetaChains M h` (a chain of coded models of ACA₀, each a member of the next
one, that agree with the last one on all Σ¹ₕ formulas with parameters). It proves the first for each M ⊨ `theory h`. Here:

* `Cls`: the Σ¹ₖ and Π¹ₖ formulas, not only in prenex form: closed under "and", "or", "not", "implies" and the quantifiers over sets and numbers that
  need no choice; the prenex formulas of the outside project are among them (`cls_of_prefix`);
* `rep`: over the closed sets, each Σ¹ₖ formula, k = j + 1, has the form "there is a set v with an arithmetical property, such that certain tests of
  levels < j fail"; property and tests depend on the formula only, not on the closed set;
* `same`: so closed sets that agree on the tests agree on the formulas, also on those with connectives and number quantifiers in front (`Mix`);
* `beta_chains`, `beta_reflection`: the result; `chains`: the same for any two members of the chain and all formulas in `Mix`. -/
namespace QiOutside.Chains

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge Z2BM4
open Item1StructuralExample (SortName)
open DiagramColumns (Num Real member column pair below zero succ)
open DiagramFormula (N S NT ST)
open BMSBounds
open Z2BM4.FormalEndpoint (number)
open BMSBounds.ColumnDescent (Bits bits part owns Present Context Matrix FilterTest ArithmeticMatrix ArithmeticFilter)
open BMSBounds.ColumnDescent.Context (Ar Tm V)
open BMSBounds.RelativeChains
open BMSBounds.RealSubmodel (Family model liftEnv lift_push arithmetic)

variable {M : Structure.{0,0,0,0} sig} {m h j : ℕ} {B F : SortContext sig}

/-- The run of a program is arithmetical in its arguments. -/
theorem run_ar (hm : Theory.Models M (theory m)) (a : Program) : ∀ {C : Context M} {X p v : C.D → Bits M} {q y : C.D → Num M},
    C.V X → C.V p → C.V v → C.Tm q → C.Tm y → C.Ar (fun z => a.run (X z) (p z) (v z) (q z) (y z)) := by
  induction a with
  | input => exact fun _ _ _ hq hy => Ar.eq hq hy
  | op g a b ih jh =>
    intro C X p v q y hX hp hv hq hy
    have set : ∀ c : Program, (∀ {C : Context M} {X p v : C.D → Bits M} {q y : C.D → Num M},
        C.V X → C.V p → C.V v → C.Tm q → C.Tm y → C.Ar (fun z => c.run (X z) (p z) (v z) (q z) (y z))) →
        ∃ T : C.D → Bits M, C.V T ∧ ∀ z, graph (T z) = c.run (X z) (p z) (v z) := by
      intro c hc
      refine ⟨fun z i => ∃ q, ∃ y, i = pair q y ∧ c.run (X z) (p z) (v z) q y, ?_, fun z => ?_⟩
      · refine Ar.ex (C := C.more) (u := fun w q => ∃ y, w.2 = pair q y ∧ c.run (X w.1) (p w.1) (v w.1) q y) ?_
        refine Ar.ex (C := C.more.more) (u := fun w y => w.1.2 = pair w.2 y ∧ c.run (X w.1.1) (p w.1.1) (v w.1.1) w.2 y) ?_
        exact (Ar.eq (Tm.last C).wk.wk ((Tm.last C.more).wk.pair (Tm.last _))).and
          (hc hX.wk.wk.wk hp.wk.wk.wk hv.wk.wk.wk (Tm.last C.more).wk (Tm.last _))
      · refine funext fun q => funext fun y => propext ⟨?_, fun r => ⟨q, y, rfl, r⟩⟩
        rintro ⟨q', y', e, r⟩
        obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm e
        exact r
    obtain ⟨T, hT, eT⟩ := set a ih
    obtain ⟨T', hT', eT'⟩ := set b jh
    refine (g.evalAr hX hp hv hT hT' hq hy).congr fun z => ?_
    rw [eT, eT']; rfl

/-- One set for two sets. -/
theorem two (hm : Theory.Models M (theory m)) {A a b : Bits M} (h : Closed A) (ha : owns A a) (hb : owns A b) :
    ∃ z, owns A z ∧ part z (zero M) = a ∧ part z (succ (zero M)) = b := by
  obtain ⟨z, hz, _, e⟩ := h.append ha ha (zero M)
  obtain ⟨w, hw, k, e'⟩ := h.append hz hb (succ (zero M))
  exact ⟨w, hw, (k _ ((FiniteLabels.number_lt hm 0 1).2 (by decide))).trans e, e'⟩

/-- A real for a member of a coded family. -/
theorem real_of (hm : Theory.Models M (theory m)) {A : Real M} {Y : Bits M} (h : owns (bits A) Y) : ∃ R : Real M, bits R = Y :=
  (show Present (bits A) from ⟨A, rfl⟩).project hm h

/-! ### 1. The normal form -/

/-- `ok` d q p v is arithmetical, and so is `ban` d q p v l s i b. -/
def OkAr (ok : Num M → Num M → Bits M → Bits M → Prop) : Prop :=
  ∀ {C : Context M} {d q : C.D → Num M} {f v : C.D → Bits M}, C.Tm d → C.Tm q → C.V f → C.V v → C.Ar fun z => ok (d z) (q z) (f z) (v z)

def BanAr (ban : Num M → Num M → Bits M → Bits M → Num M → Num M → Num M → Num M → Prop) : Prop :=
  ∀ {C : Context M} {d q : C.D → Num M} {f v : C.D → Bits M} {l s i b : C.D → Num M}, C.Tm d → C.Tm q → C.V f → C.V v → C.Tm l → C.Tm s →
    C.Tm i → C.Tm b → C.Ar fun z => ban (d z) (q z) (f z) (v z) (l z) (s z) (i z) (b z)

/-- P, a property of assignments in the coded models, has the form of a question of level j: there is a set v of the model with an arithmetical
property `ok`, such that the tests of levels < j listed by `ban` fail. The constant d, `ok` and `ban` serve all coded models. -/
def Rep (hm : Theory.Models M (theory m)) (X : Real M) (h j : ℕ) (L : Lay B F) (P : ∀ A : Family M, Env (model A) B F → Prop) : Prop :=
  ∃ d ok ban, OkAr (M := M) ok ∧ BanAr (M := M) ban ∧
    ∀ A : Real M, eligible (bits X) (bits A) → ∀ (E : Env (model (fam hm A)) B F) (q : Num M) (p : Bits M), owns (bits A) p →
      Fits L (liftEnv _ E) q p → (P (fam hm A) E ↔ ∃ v, owns (bits A) v ∧ ok d q p v ∧
        ∀ l, below l (number M j) → ∀ s i b, ban d q p v l s i b → ¬tests (bits X) h (owns (bits A)) l b (part (part v s) i))

section
variable {hm : Theory.Models M (theory m)} {X : Real M} {L : Lay B F} {P Q : ∀ A : Family M, Env (model A) B F → Prop}

/-- A question of level j < h is a test. -/
theorem Rep.test (r : Rep hm X h j L P) (hj : j < h) : ∃ d d' : Num M, ∀ A : Real M, eligible (bits X) (bits A) →
      ∀ (E : Env (model (fam hm A)) B F) (q : Num M) (p : Bits M), owns (bits A) p → Fits L (liftEnv _ E) q p →
        (P (fam hm A) E ↔ tests (bits X) h (owns (bits A)) (number M j) (pair d (pair d' q)) p) := by
  obtain ⟨d', ok, ban, a1, a2, H⟩ := r
  obtain ⟨d, hd⟩ := universal hm h (number M j) ((FiniteLabels.number_lt hm _ _).2 hj)
    (fun e p v => ∃ d, ∃ q, e = pair d q ∧ ok d q p v) (fun e p v l s i b => ∃ d, ∃ q, e = pair d q ∧ ban d q p v l s i b) (by
      intro C d f v _ hd hf hv
      refine Ar.ex (u := fun z c => ∃ q, d z = pair c q ∧ ok c q (f z) (v z)) ?_
      refine Ar.ex (C := C.more) (u := fun z q => d z.1 = pair z.2 q ∧ ok z.2 q (f z.1) (v z.1)) ?_
      exact (Ar.eq hd.wk.wk ((Tm.last C).wk.pair (Tm.last _))).and (a1 (Tm.last C).wk (Tm.last _) hf.wk.wk hv.wk.wk)) (by
      intro C d f v l s i b _ hd hf hv hl hs hi hb
      refine Ar.ex (u := fun z c => ∃ q, d z = pair c q ∧ ban c q (f z) (v z) (l z) (s z) (i z) (b z)) ?_
      refine Ar.ex (C := C.more) (u := fun z q => d z.1 = pair z.2 q ∧ ban z.2 q (f z.1) (v z.1) (l z.1) (s z.1) (i z.1) (b z.1)) ?_
      exact (Ar.eq hd.wk.wk ((Tm.last C).wk.pair (Tm.last _))).and
        (a2 (Tm.last C).wk (Tm.last _) hf.wk.wk hv.wk.wk hl.wk.wk hs.wk.wk hi.wk.wk hb.wk.wk))
  refine ⟨d, d', fun A hA E q p hp f => (H A hA E q p hp f).trans (Iff.trans ?_ (hd _ _ _ ⟨A, rfl⟩ hA hp).symm)⟩
  have dc : ∀ {R : Num M → Num M → Prop}, (∃ c, ∃ q', pair d' q = pair c q' ∧ R c q') ↔ R d' q := fun {R} =>
    ⟨fun ⟨c, q', e, r⟩ => by obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm e; exact r, fun r => ⟨_, _, rfl, r⟩⟩
  simp only [dc]

theorem Rep.congr (r : Rep hm X h j L P) (e : ∀ A E, P A E ↔ Q A E) : Rep hm X h j L Q := by
  obtain ⟨G, ok, ban, a1, a2, H⟩ := r
  exact ⟨G, ok, ban, a1, a2, fun A hA E q p hp f => (e _ E).symm.trans (H A hA E q p hp f)⟩

/-- An arithmetical formula. -/
theorem rep_matrix (hm : Theory.Models M (theory m)) (X : Real M) (h j : ℕ) (L : Lay B F) {a : Formula sig B F} (ar : ArithMatrix a) :
    Rep hm X h j L fun _ E => a.satisfies E := by
  obtain ⟨c, hc⟩ := dec hm a ar L
  refine ⟨zero M, fun _ q p v => c.run p p v q q, fun _ _ _ _ _ _ _ _ => False, fun _ hd hf hv => run_ar hm c hf hf hv hd hd,
    fun _ _ _ _ _ _ _ _ => Ar.false _, fun A hA E q p hp f => ?_⟩
  have k := fun v => (hc _ _ _ f p v q).trans (arithmetic (fam hm A) a ar E)
  exact ⟨fun s => ⟨p, hp, (k p).2 s, fun _ _ _ _ _ h => h.elim⟩, fun ⟨v, _, s, _⟩ => (k v).1 s⟩

theorem tl {C : Context M} {f : C.D → Num M} (hf : C.Tm f) : C.Tm fun z => left (f z) := ((Tm.zero _).pair hf).succ
theorem tr {C : Context M} {f : C.D → Num M} (hf : C.Tm f) : C.Tm fun z => right (f z) := ((Tm.zero _).succ.pair hf).succ

theorem stack_right (hm : Theory.Models M (theory m)) {r a b d : Bits M} (h : Stack r a b d) (n : Num M) : part d (right n) = part b n := by
  have nz : ∀ j : Num M, succ j ≠ zero M := hm _ .nonzero
  have inj : ∀ i j : Num M, succ i = succ j → i = j := hm _ .injective
  refine funext fun x => propext ((h _ x).trans ⟨?_, fun q => .inr (.inr ⟨n, rfl, q⟩)⟩)
  rintro (⟨e, _⟩ | ⟨j, e, _⟩ | ⟨j, e, q⟩)
  · exact (nz _ e).elim
  · exact (left_ne_right hm e.symm).elim
  · rw [(FragmentPairing.injective hm (inj _ _ e)).2]; exact q

/-- The two sets in column zero. -/
def one (w : Bits M) : Bits M := part (part w (zero M)) (zero M)
def snd (w : Bits M) : Bits M := part (part w (zero M)) (succ (zero M))

theorem one_v {C : Context M} {w : C.D → Bits M} (hw : C.V w) : C.V fun z => one (w z) := (hw.part (Tm.zero _)).part (Tm.zero _)
theorem snd_v {C : Context M} {w : C.D → Bits M} (hw : C.V w) : C.V fun z => snd (w z) := (hw.part (Tm.zero _)).part (Tm.zero _).succ

/-- Two sets a, b in column zero, and two more in the other columns. -/
theorem four (hm : Theory.Models M (theory m)) {A a b c c' : Bits M} (h : Closed A) (ha : owns A a) (hb : owns A b) (hc : owns A c)
    (hc' : owns A c') : ∃ w, owns A w ∧ one w = a ∧ snd w = b ∧ (∀ n, part w (left n) = part c n) ∧ ∀ n, part w (right n) = part c' n := by
  obtain ⟨r, hr, r0, r1⟩ := two hm h ha hb
  obtain ⟨w, hw, sw⟩ := h.stack hr hc hc'
  exact ⟨w, hw, by unfold one; rw [stack_zero hm sw, r0], by unfold snd; rw [stack_zero hm sw, r1], stack_left hm sw, stack_right hm sw⟩

/-- One more set quantifier of the same block. -/
theorem Rep.ex {P : ∀ A : Family M, Env (model A) (S :: B) F → Prop} (r : Rep hm X h j (setB L) P) :
    Rep hm X h j L fun A E => ∃ V : (model A).Carrier S, P A (E.pushBound (sort := S) V) := by
  obtain ⟨d, ok, ban, a1, a2, H⟩ := r
  refine ⟨d, fun d q p w => (∀ n, part (one w) (left n) = part p n) ∧ (∀ n, part w (left n) = part (snd w) n) ∧ ok d q (one w) (snd w),
    fun d q _ w l s i b => ∃ n, s = left n ∧ ban d q (one w) (snd w) l n i b, ?_, ?_, fun A hA E q p hp f => ?_⟩
  · intro C d q f v hd hq hf hv
    refine Ar.and (Ar.all (u := fun z n => part (one (v z)) (left n) = part (f z) n) ?_)
      (Ar.and (Ar.all (u := fun z n => part (v z) (left n) = part (snd (v z)) n) ?_) (a1 hd hq (one_v hv) (snd_v hv)))
    · exact ((one_v hv).wk.part (tl (Tm.last C))).eq (hf.wk.part (Tm.last C))
    · exact (hv.wk.part (tl (Tm.last C))).eq ((snd_v hv).wk.part (Tm.last C))
  · intro C d q f v l s i b hd hq hf hv hl hs hi hb
    exact Ar.ex (u := fun z n => s z = left n ∧ ban (d z) (q z) (one (v z)) (snd (v z)) (l z) n (i z) (b z))
      ((Ar.eq hs.wk (tl (Tm.last C))).and (a2 hd.wk hq.wk (one_v hv).wk (snd_v hv).wk hl.wk (Tm.last C) hi.wk hb.wk))
  · have cl : Closed (bits A) := hA.1
    constructor
    · rintro ⟨V, hV⟩
      obtain ⟨p', hp', st⟩ := cl.stack V.2 hp hp
      have f' : Fits (setB L) (liftEnv _ (E.pushBound (sort := S) V)) q p' := by
        rw [lift_push]; exact f.setB (stack_left hm st) (stack_zero hm st).symm
      obtain ⟨v, hv, o, no⟩ := (H A hA _ q p' hp' f').1 hV
      obtain ⟨w, hw, e0, e1, e2, _⟩ := four hm cl hp' hv hv hv
      refine ⟨w, hw, ⟨fun n => ?_, fun n => ?_, ?_⟩, ?_⟩
      · rw [e0]; exact stack_left hm st n
      · rw [e1]; exact e2 n
      · rw [e0, e1]; exact o
      · rintro l hl s i b ⟨n, rfl, hb⟩
        rw [e0, e1] at hb
        rw [e2]; exact no l hl n i b hb
    · rintro ⟨w, hw, ⟨g1, g2, o⟩, no⟩
      have hp' : owns (bits A) (one w) := cl.proj (cl.proj hw _) _
      have hv : owns (bits A) (snd w) := cl.proj (cl.proj hw _) _
      obtain ⟨R, hR⟩ := real_of hm (cl.proj hp' (zero M))
      let V : (model (fam hm A)).Carrier S := ⟨R, show owns (bits A) (bits R) by rw [hR]; exact cl.proj hp' _⟩
      have f' : Fits (setB L) (liftEnv _ (E.pushBound (sort := S) V)) q (one w) := by
        rw [lift_push]; exact f.setB g1 hR
      refine ⟨V, (H A hA _ q _ hp' f').2 ⟨snd w, hv, o, fun l hl n i b hb => ?_⟩⟩
      have := no l hl (left n) i b ⟨n, rfl, hb⟩
      rwa [g2] at this

/-- "and" -/
theorem Rep.and (r : Rep hm X h j L P) (r' : Rep hm X h j L Q) : Rep hm X h j L fun A E => P A E ∧ Q A E := by
  obtain ⟨d, ok, ban, a1, a2, H⟩ := r
  obtain ⟨d', ok', ban', a1', a2', H'⟩ := r'
  refine ⟨pair d d', fun e q p w => ∃ d, ∃ d', e = pair d d' ∧ (∀ n, part w (left n) = part (one w) n) ∧ (∀ n, part w (right n) = part (snd w) n) ∧
      ok d q p (one w) ∧ ok' d' q p (snd w),
    fun e q p w l s i b => ∃ d, ∃ d', e = pair d d' ∧ ∃ n, (s = left n ∧ ban d q p (one w) l n i b) ∨ (s = right n ∧ ban' d' q p (snd w) l n i b),
    ?_, ?_, fun A hA E q p hp f => ?_⟩
  · intro C e q f v he hq hf hv
    refine Ar.ex (u := fun z d => ∃ d', e z = pair d d' ∧ (∀ n, part (v z) (left n) = part (one (v z)) n) ∧
      (∀ n, part (v z) (right n) = part (snd (v z)) n) ∧ ok d (q z) (f z) (one (v z)) ∧ ok' d' (q z) (f z) (snd (v z))) ?_
    refine Ar.ex (C := C.more) (u := fun z d' => e z.1 = pair z.2 d' ∧ (∀ n, part (v z.1) (left n) = part (one (v z.1)) n) ∧
      (∀ n, part (v z.1) (right n) = part (snd (v z.1)) n) ∧ ok z.2 (q z.1) (f z.1) (one (v z.1)) ∧ ok' d' (q z.1) (f z.1) (snd (v z.1))) ?_
    refine (Ar.eq he.wk.wk ((Tm.last C).wk.pair (Tm.last _))).and (Ar.and (Ar.wk (C := C.more) (Ar.wk (C := C)
      (Ar.all (u := fun z n => part (v z) (left n) = part (one (v z)) n) ?_))) (Ar.and (Ar.wk (C := C.more) (Ar.wk (C := C)
      (Ar.all (u := fun z n => part (v z) (right n) = part (snd (v z)) n) ?_))) (Ar.and ?_ ?_)))
    · exact (hv.wk.part (tl (Tm.last C))).eq ((one_v hv).wk.part (Tm.last C))
    · exact (hv.wk.part (tr (Tm.last C))).eq ((snd_v hv).wk.part (Tm.last C))
    · exact a1 (Tm.last C).wk hq.wk.wk hf.wk.wk (one_v hv).wk.wk
    · exact a1' (Tm.last _) hq.wk.wk hf.wk.wk (snd_v hv).wk.wk
  · intro C e q f v l s i b he hq hf hv hl hs hi hb
    refine Ar.ex (u := fun z d => ∃ d', e z = pair d d' ∧ ∃ n, (s z = left n ∧ ban d (q z) (f z) (one (v z)) (l z) n (i z) (b z)) ∨
      (s z = right n ∧ ban' d' (q z) (f z) (snd (v z)) (l z) n (i z) (b z))) ?_
    refine Ar.ex (C := C.more) (u := fun z d' => e z.1 = pair z.2 d' ∧ ∃ n,
      (s z.1 = left n ∧ ban z.2 (q z.1) (f z.1) (one (v z.1)) (l z.1) n (i z.1) (b z.1)) ∨
      (s z.1 = right n ∧ ban' d' (q z.1) (f z.1) (snd (v z.1)) (l z.1) n (i z.1) (b z.1))) ?_
    refine (Ar.eq he.wk.wk ((Tm.last C).wk.pair (Tm.last _))).and ?_
    refine Ar.ex (C := C.more.more) (u := fun z n =>
      (s z.1.1 = left n ∧ ban z.1.2 (q z.1.1) (f z.1.1) (one (v z.1.1)) (l z.1.1) n (i z.1.1) (b z.1.1)) ∨
      (s z.1.1 = right n ∧ ban' z.2 (q z.1.1) (f z.1.1) (snd (v z.1.1)) (l z.1.1) n (i z.1.1) (b z.1.1))) ?_
    exact Ar.or
      ((Ar.eq hs.wk.wk.wk (tl (Tm.last _))).and (a2 (Tm.last C).wk.wk hq.wk.wk.wk hf.wk.wk.wk (one_v hv).wk.wk.wk hl.wk.wk.wk (Tm.last _)
        hi.wk.wk.wk hb.wk.wk.wk))
      ((Ar.eq hs.wk.wk.wk (tr (Tm.last _))).and (a2' (Tm.last C.more).wk hq.wk.wk.wk hf.wk.wk.wk (snd_v hv).wk.wk.wk hl.wk.wk.wk (Tm.last _)
        hi.wk.wk.wk hb.wk.wk.wk))
  · have cl : Closed (bits A) := hA.1
    refine (and_congr (H A hA E q p hp f) (H' A hA E q p hp f)).trans ⟨?_, ?_⟩
    · rintro ⟨⟨v, hv, o, no⟩, v', hv', o', no'⟩
      obtain ⟨w, hw, e0, e1, e2, e3⟩ := four hm cl hv hv' hv hv'
      refine ⟨w, hw, ⟨d, d', rfl, by rw [e0]; exact e2, by rw [e1]; exact e3, by rw [e0]; exact o, by rw [e1]; exact o'⟩, ?_⟩
      rintro l hl s i b ⟨c, c', e, n, h⟩
      obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm e
      rw [e0, e1] at h
      rcases h with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · rw [e2]; exact no l hl n i b hb
      · rw [e3]; exact no' l hl n i b hb
    · rintro ⟨w, hw, ⟨c, c', e, g1, g2, o, o'⟩, no⟩
      obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm e
      refine ⟨⟨one w, cl.proj (cl.proj hw _) _, o, fun l hl n i b hb => ?_⟩, snd w, cl.proj (cl.proj hw _) _, o', fun l hl n i b hb => ?_⟩
      · have := no l hl (left n) i b ⟨d, d', rfl, n, .inl ⟨rfl, hb⟩⟩
        rwa [g1] at this
      · have := no l hl (right n) i b ⟨d, d', rfl, n, .inr ⟨rfl, hb⟩⟩
        rwa [g2] at this

/-- "there is a number" in front of the form. -/
theorem rep_num (d : Num M) (ok : Num M → Num M → Num M → Bits M → Bits M → Prop)
    (ban : Num M → Num M → Num M → Bits M → Bits M → Num M → Num M → Num M → Num M → Prop)
    (a1 : ∀ {C : Context M} {n d q : C.D → Num M} {f v : C.D → Bits M}, C.Tm n → C.Tm d → C.Tm q → C.V f → C.V v →
      C.Ar fun z => ok (n z) (d z) (q z) (f z) (v z))
    (a2 : ∀ {C : Context M} {n d q : C.D → Num M} {f v : C.D → Bits M} {l s i b : C.D → Num M}, C.Tm n → C.Tm d → C.Tm q → C.V f → C.V v →
      C.Tm l → C.Tm s → C.Tm i → C.Tm b → C.Ar fun z => ban (n z) (d z) (q z) (f z) (v z) (l z) (s z) (i z) (b z))
    (H : ∀ A : Real M, eligible (bits X) (bits A) → ∀ (E : Env (model (fam hm A)) B F) (q : Num M) (p : Bits M), owns (bits A) p →
      Fits L (liftEnv _ E) q p → (P (fam hm A) E ↔ ∃ n v, owns (bits A) v ∧ ok n d q p v ∧
        ∀ l, below l (number M j) → ∀ s i b, ban n d q p v l s i b → ¬tests (bits X) h (owns (bits A)) l b (part (part v s) i))) :
    Rep hm X h j L P := by
  have sg : ∀ {C : Context M} {w : C.D → Bits M}, C.V w → C.more.Ar fun z => snd (w z.1) = fun x => x = z.2 := by
    intro C w hw
    have k : C.more.V fun z x => x = z.2 := Ar.eq (C := C.more.more) (f := fun z => z.2) (g := fun z => z.1.2) (Tm.last _) (Tm.last C).wk
    exact (snd_v hw).wk.eq k
  have inj : ∀ {a b : Num M}, ((fun x => x = a) = fun x => x = b) → a = b := fun {a b} e => (congrFun e a).mp rfl
  refine ⟨d, fun d q p w => ∃ n, (snd w = fun x => x = n) ∧ (∀ t, part w (left t) = part (one w) t) ∧ ok n d q p (one w),
    fun d q p w l s i b => ∃ n, (snd w = fun x => x = n) ∧ ∃ t, s = left t ∧ ban n d q p (one w) l t i b, ?_, ?_, fun A hA E q p hp f => ?_⟩
  · intro C d q f v hd hq hf hv
    refine Ar.ex (u := fun z n => (snd (v z) = fun x => x = n) ∧ (∀ t, part (v z) (left t) = part (one (v z)) t) ∧
      ok n (d z) (q z) (f z) (one (v z))) ?_
    refine (sg hv).and (Ar.and (Ar.wk (C := C) (Ar.all (u := fun z t => part (v z) (left t) = part (one (v z)) t) ?_)) ?_)
    · exact (hv.wk.part (tl (Tm.last C))).eq ((one_v hv).wk.part (Tm.last C))
    · exact a1 (Tm.last C) hd.wk hq.wk hf.wk (one_v hv).wk
  · intro C d q f v l s i b hd hq hf hv hl hs hi hb
    refine Ar.ex (u := fun z n => (snd (v z) = fun x => x = n) ∧ ∃ t, s z = left t ∧
      ban n (d z) (q z) (f z) (one (v z)) (l z) t (i z) (b z)) ((sg hv).and ?_)
    refine Ar.ex (C := C.more) (u := fun z t => s z.1 = left t ∧
      ban z.2 (d z.1) (q z.1) (f z.1) (one (v z.1)) (l z.1) t (i z.1) (b z.1)) ?_
    exact (Ar.eq hs.wk.wk (tl (Tm.last _))).and
      (a2 (Tm.last C).wk hd.wk.wk hq.wk.wk hf.wk.wk (one_v hv).wk.wk hl.wk.wk (Tm.last _) hi.wk.wk hb.wk.wk)
  · have cl : Closed (bits A) := hA.1
    refine (H A hA E q p hp f).trans ⟨?_, ?_⟩
    · rintro ⟨n, v, hv, o, no⟩
      obtain ⟨z, hz, ez⟩ := cl.single n
      have ez' : z = fun x => x = n := funext fun x => propext (ez x)
      obtain ⟨w, hw, e0, e1, e2, _⟩ := four hm cl hv hz hv hv
      refine ⟨w, hw, ⟨n, e1.trans ez', by rw [e0]; exact e2, by rw [e0]; exact o⟩, ?_⟩
      rintro l hl s i b ⟨n', e, t, rfl, hb⟩
      obtain rfl := inj ((e1.trans ez').symm.trans e)
      rw [e0] at hb
      rw [e2]; exact no l hl t i b hb
    · rintro ⟨w, hw, ⟨n, e, g, o⟩, no⟩
      refine ⟨n, one w, cl.proj (cl.proj hw _) _, o, fun l hl t i b hb => ?_⟩
      have := no l hl (left t) i b ⟨n, e, t, rfl, hb⟩
      rwa [g] at this

theorem Rep.exN {P : ∀ A : Family M, Env (model A) (N :: B) F → Prop} (r : Rep hm X h j (numB L) P) :
    Rep hm X h j L fun A E => ∃ n : (model A).Carrier N, P A (E.pushBound (sort := N) n) := by
  obtain ⟨d, ok, ban, a1, a2, H⟩ := r
  refine rep_num d (fun n d q p v => ok d (pair q n) p v) (fun n d q p v l s i b => ban d (pair q n) p v l s i b)
    (fun hn hd hq hf hv => a1 hd (hq.pair hn) hf hv) (fun hn hd hq hf hv hl hs hi hb => a2 hd (hq.pair hn) hf hv hl hs hi hb)
    fun A hA E q p hp f => exists_congr fun n => H A hA _ (pair q n) p hp ?_
  rw [lift_push]; exact f.numB hm n

/-- "or" -/
theorem Rep.or (r : Rep hm X h j L P) (r' : Rep hm X h j L Q) : Rep hm X h j L fun A E => P A E ∨ Q A E := by
  obtain ⟨d, ok, ban, a1, a2, H⟩ := r
  obtain ⟨d', ok', ban', a1', a2', H'⟩ := r'
  have nz : succ (zero M) ≠ zero M := (hm _ .nonzero : ∀ j : Num M, succ j ≠ zero M) _
  refine rep_num (pair d d')
    (fun n e q p v => ∃ d, ∃ d', e = pair d d' ∧ ((n = zero M ∧ ok d q p v) ∨ (n = succ (zero M) ∧ ok' d' q p v)))
    (fun n e q p v l s i b => ∃ d, ∃ d', e = pair d d' ∧ ((n = zero M ∧ ban d q p v l s i b) ∨ (n = succ (zero M) ∧ ban' d' q p v l s i b)))
    ?_ ?_ fun A hA E q p hp f => ?_
  · intro C n e q f v hn he hq hf hv
    refine Ar.ex (u := fun z d => ∃ d', e z = pair d d' ∧ ((n z = zero M ∧ ok d (q z) (f z) (v z)) ∨
      (n z = succ (zero M) ∧ ok' d' (q z) (f z) (v z)))) ?_
    refine Ar.ex (C := C.more) (u := fun z d' => e z.1 = pair z.2 d' ∧ ((n z.1 = zero M ∧ ok z.2 (q z.1) (f z.1) (v z.1)) ∨
      (n z.1 = succ (zero M) ∧ ok' d' (q z.1) (f z.1) (v z.1)))) ?_
    exact (Ar.eq he.wk.wk ((Tm.last C).wk.pair (Tm.last _))).and (Ar.or
      ((Ar.eq hn.wk.wk (Tm.zero _)).and (a1 (Tm.last C).wk hq.wk.wk hf.wk.wk hv.wk.wk))
      ((Ar.eq hn.wk.wk (Tm.zero _).succ).and (a1' (Tm.last _) hq.wk.wk hf.wk.wk hv.wk.wk)))
  · intro C n e q f v l s i b hn he hq hf hv hl hs hi hb
    refine Ar.ex (u := fun z d => ∃ d', e z = pair d d' ∧ ((n z = zero M ∧ ban d (q z) (f z) (v z) (l z) (s z) (i z) (b z)) ∨
      (n z = succ (zero M) ∧ ban' d' (q z) (f z) (v z) (l z) (s z) (i z) (b z)))) ?_
    refine Ar.ex (C := C.more) (u := fun z d' => e z.1 = pair z.2 d' ∧
      ((n z.1 = zero M ∧ ban z.2 (q z.1) (f z.1) (v z.1) (l z.1) (s z.1) (i z.1) (b z.1)) ∨
      (n z.1 = succ (zero M) ∧ ban' d' (q z.1) (f z.1) (v z.1) (l z.1) (s z.1) (i z.1) (b z.1)))) ?_
    exact (Ar.eq he.wk.wk ((Tm.last C).wk.pair (Tm.last _))).and (Ar.or
      ((Ar.eq hn.wk.wk (Tm.zero _)).and (a2 (Tm.last C).wk hq.wk.wk hf.wk.wk hv.wk.wk hl.wk.wk hs.wk.wk hi.wk.wk hb.wk.wk))
      ((Ar.eq hn.wk.wk (Tm.zero _).succ).and (a2' (Tm.last _) hq.wk.wk hf.wk.wk hv.wk.wk hl.wk.wk hs.wk.wk hi.wk.wk hb.wk.wk)))
  · refine (or_congr (H A hA E q p hp f) (H' A hA E q p hp f)).trans ⟨?_, ?_⟩
    · rintro (⟨v, hv, o, no⟩ | ⟨v, hv, o, no⟩)
      · refine ⟨zero M, v, hv, ⟨d, d', rfl, .inl ⟨rfl, o⟩⟩, ?_⟩
        rintro l hl s i b ⟨c, c', e, ⟨_, hb⟩ | ⟨h, _⟩⟩
        · obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm e
          exact no l hl s i b hb
        · exact (nz h.symm).elim
      · refine ⟨succ (zero M), v, hv, ⟨d, d', rfl, .inr ⟨rfl, o⟩⟩, ?_⟩
        rintro l hl s i b ⟨c, c', e, ⟨h, _⟩ | ⟨_, hb⟩⟩
        · exact (nz h).elim
        · obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm e
          exact no l hl s i b hb
    · rintro ⟨n, v, hv, ⟨c, c', e, h⟩, no⟩
      obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm e
      rcases h with ⟨hn, o⟩ | ⟨hn, o⟩
      · exact .inl ⟨v, hv, o, fun l hl s i b hb => no l hl s i b ⟨_, _, rfl, .inl ⟨hn, hb⟩⟩⟩
      · exact .inr ⟨v, hv, o, fun l hl s i b hb => no l hl s i b ⟨_, _, rfl, .inr ⟨hn, hb⟩⟩⟩

/-- The negation of a question of level j has level j + 1. -/
theorem Rep.not (r : Rep hm X h j L P) (hj : j < h) : Rep hm X h (j + 1) L fun A E => ¬P A E := by
  obtain ⟨d, d', H⟩ := r.test hj
  refine ⟨pair d d', fun _ _ p v => one v = p,
    fun e q _ _ l s i b => l = number M j ∧ s = zero M ∧ i = zero M ∧ ∃ d, ∃ d', e = pair d d' ∧ b = pair d (pair d' q),
    fun _ _ hf hv => (one_v hv).eq hf, ?_, fun A hA E q p hp f => ?_⟩
  · intro C e q f v l s i b he hq _ _ hl hs hi hb
    refine (Ar.eq hl (Tm.number _ j)).and ((Ar.eq hs (Tm.zero _)).and ((Ar.eq hi (Tm.zero _)).and ?_))
    refine Ar.ex (u := fun z d => ∃ d', e z = pair d d' ∧ b z = pair d (pair d' (q z))) ?_
    refine Ar.ex (C := C.more) (u := fun z d' => e z.1 = pair z.2 d' ∧ b z.1 = pair z.2 (pair d' (q z.1))) ?_
    exact (Ar.eq he.wk.wk ((Tm.last C).wk.pair (Tm.last _))).and (Ar.eq hb.wk.wk ((Tm.last C).wk.pair ((Tm.last _).pair hq.wk.wk)))
  refine (not_congr (H A hA E q p hp f)).trans ⟨?_, ?_⟩
  · intro no
    obtain ⟨v, hv, v0, _⟩ := four hm hA.1 hp hp hp hp
    refine ⟨v, hv, v0, ?_⟩
    rintro l _ s i b ⟨rfl, rfl, rfl, c, c', e, rfl⟩
    obtain ⟨rfl, rfl⟩ := FragmentPairing.injective hm e
    rw [show part (part v (zero M)) (zero M) = p from v0]; exact no
  · rintro ⟨v, _, e, no⟩ y
    refine no _ ((FiniteLabels.number_lt hm _ _).2 (Nat.lt_succ_self j)) _ _ _ ⟨rfl, rfl, rfl, d, d', rfl, rfl⟩ ?_
    rw [show part (part v (zero M)) (zero M) = p from e]; exact y

/-- A question of level j is one of level j + 1. -/
theorem Rep.up (r : Rep hm X h j L P) : Rep hm X h (j + 1) L P := by
  obtain ⟨G, ok, ban, a1, a2, H⟩ := r
  refine ⟨G, ok, fun d q p v l s i b => below l (number M j) ∧ ban d q p v l s i b, a1,
    fun hd hq hf hv hl hs hi hb => (Ar.below hl (Tm.number _ j)).and (a2 hd hq hf hv hl hs hi hb), fun A hA E q p hp f => ?_⟩
  refine (H A hA E q p hp f).trans (exists_congr fun v => and_congr_right fun _ => and_congr_right fun _ => ?_)
  exact ⟨fun k l _ s i b hb => k l hb.1 s i b hb.2, fun k l hl s i b hb =>
    k l (FragmentPairing.below_trans hm hl ((FiniteLabels.number_lt hm _ _).2 (Nat.lt_succ_self j))) s i b ⟨hl, hb⟩⟩

end

/-- **The formulas that are Σ¹ₖ (u = false) or Π¹ₖ (u = true), k = j + 1, without any use of choice:** arithmetical formulas, "and", "or", "not" (which
changes u), "implies", quantifiers over sets and numbers of the kind u, and all formulas of lower level. -/
inductive Cls : Bool → ℕ → {B' F' : SortContext sig} → Formula sig B' F' → Prop where
  | arith {u j B' F'} {a : Formula sig B' F'} : ArithMatrix a → Cls u j a
  | neg {u j B' F'} {a : Formula sig B' F'} : Cls (!u) j a → Cls u j (.neg a)
  | conj {u j B' F'} {a b : Formula sig B' F'} : Cls u j a → Cls u j b → Cls u j (.conj a b)
  | disj {u j B' F'} {a b : Formula sig B' F'} : Cls u j a → Cls u j b → Cls u j (.disj a b)
  | imp {u j B' F'} {a b : Formula sig B' F'} : Cls (!u) j a → Cls u j b → Cls u j (.imp a b)
  | exN {j B' F'} {a : Formula sig (N :: B') F'} : Cls false j a → Cls false j (.existsE N a)
  | allN {j B' F'} {a : Formula sig (N :: B') F'} : Cls true j a → Cls true j (.forallE N a)
  | ex {j B' F'} {a : Formula sig (S :: B') F'} : Cls false j a → Cls false j (.existsE S a)
  | all {j B' F'} {a : Formula sig (S :: B') F'} : Cls true j a → Cls true j (.forallE S a)
  | up {u v j B' F'} {a : Formula sig B' F'} : Cls u j a → Cls v (j + 1) a

/-- The formulas in prenex form are among them. -/
theorem cls_of_prefix {u : Bool} {k : ℕ} {a : Formula sig B F} (pf : Prefix u k a) : ∀ j, k = j + 1 → Cls u j a := by
  induction pf with
  | matrix ar => exact fun _ _ => .arith ar
  | all _ ih => exact fun j e => .all (ih j e)
  | ex _ ih => exact fun j e => .ex (ih j e)
  | @next u k _ _ a pf ih =>
    intro j e
    cases k with
    | zero => exact .arith (Ramified.Logic.zero pf)
    | succ i => obtain rfl : j = i + 1 := by omega
                exact .up (ih i rfl)
  | @weaken u k _ _ a pf ih =>
    intro j e
    cases k with
    | zero => exact .arith (Ramified.Logic.zero pf)
    | succ i => obtain rfl : j = i + 1 := by omega
                exact .up (ih i rfl)

/-- P, or its negation if u holds. -/
def Pol (u : Bool) (P : Prop) : Prop := if u then ¬P else P

/-- **The normal form.** A Σ¹ₖ formula, k = j + 1, is a question of level j; the negation of a Π¹ₖ formula is one. -/
theorem rep (hm : Theory.Models M (theory m)) (X : Real M) (h : ℕ) {u : Bool} {j : ℕ} {a : Formula sig B F} (c : Cls u j a) :
    j < h → ∀ L : Lay B F, Rep hm X h j L fun _ E => Pol u (a.satisfies E) := by
  induction c with
  | @arith u j _ _ a ar =>
    intro _ L
    cases u with
    | false => exact (rep_matrix hm X h j L ar).congr fun _ _ => by simp [Pol]
    | true => exact (rep_matrix hm X h j L (a := .neg a) ar).congr fun _ _ => by simp [Pol, Formula.satisfies]
  | @neg u _ _ _ _ _ ih => exact fun hj L => (ih hj L).congr fun _ _ => by cases u <;> simp [Pol, Formula.satisfies]
  | @conj u _ _ _ _ _ _ _ ih jh =>
    intro hj L
    cases u with
    | false => exact ((ih hj L).and (jh hj L)).congr fun _ _ => by simp [Pol, Formula.satisfies]
    | true => exact ((ih hj L).or (jh hj L)).congr fun _ _ => by simp only [Pol, Formula.satisfies, if_true]; tauto
  | @disj u _ _ _ _ _ _ _ ih jh =>
    intro hj L
    cases u with
    | false => exact ((ih hj L).or (jh hj L)).congr fun _ _ => by simp [Pol, Formula.satisfies]
    | true => exact ((ih hj L).and (jh hj L)).congr fun _ _ => by simp only [Pol, Formula.satisfies, if_true]; tauto
  | @imp u _ _ _ _ _ _ _ ih jh =>
    intro hj L
    cases u with
    | false => exact ((ih hj L).or (jh hj L)).congr fun _ _ => by simp only [Pol, Formula.satisfies, Bool.not_false, Bool.false_eq_true, if_true, if_false]; tauto
    | true => exact ((ih hj L).and (jh hj L)).congr fun _ _ => by simp only [Pol, Formula.satisfies, Bool.not_true, Bool.false_eq_true, if_true, if_false]; tauto
  | exN _ ih => exact fun hj L => (ih hj (numB L)).exN.congr fun _ _ => by simp [Pol, Formula.satisfies]
  | allN _ ih => exact fun hj L => (ih hj (numB L)).exN.congr fun _ _ => by simp [Pol, Formula.satisfies]
  | ex _ ih => exact fun hj L => (ih hj (setB L)).ex.congr fun _ _ => by simp [Pol, Formula.satisfies]
  | all _ ih => exact fun hj L => (ih hj (setB L)).ex.congr fun _ _ => by simp [Pol, Formula.satisfies]
  | @up u v j _ _ a _ ih =>
    intro hj L
    have r := ih (by omega) L
    by_cases e : u = v
    · exact e ▸ r.up
    · exact (r.not (by omega)).congr fun _ _ => by cases u <;> cases v <;> simp_all [Pol]

/-! ### 2. Agreement on tests gives agreement on formulas -/

/-- An assignment of bound and free variables, with sets from A, as one number and one set of A. -/
theorem encode_b (hm : Theory.Models M (theory m)) (F : SortContext sig) : ∀ B : SortContext sig, ∃ L : Lay B F, ∀ A : Bits M, Closed A →
    ∀ E : Env M B F, (∀ i : Variable B S, owns A (bits (E.boundVal i))) → (∀ i : Variable F S, owns A (bits (E.freeVal i))) →
      ∃ q p, owns A p ∧ Fits L E q p
  | [] => by
    obtain ⟨L, hL⟩ := encode hm F
    exact ⟨L, fun A h E _ hf => hL A h E hf⟩
  | s :: B => by
    obtain ⟨L, hL⟩ := encode_b hm F B
    have split : ∀ E : Env M (s :: B) F, E = (⟨fun i => E.boundVal (.there i), E.freeVal⟩ : Env M B F).pushBound (E.boundVal .here) := fun E => by
      apply Env.ext
      · intro _ i; cases i <;> rfl
      · intro _ i; rfl
    cases s with
    | num =>
      refine ⟨numB L, fun A h E hb hf => ?_⟩
      obtain ⟨q, p, hp, f⟩ := hL A h ⟨fun i => E.boundVal (.there i), E.freeVal⟩ (fun i => hb (.there i)) hf
      rw [split E]
      exact ⟨_, p, hp, f.numB hm _⟩
    | set =>
      refine ⟨setB L, fun A h E hb hf => ?_⟩
      obtain ⟨q, p, hp, f⟩ := hL A h ⟨fun i => E.boundVal (.there i), E.freeVal⟩ (fun i => hb (.there i)) hf
      obtain ⟨p', hp', st⟩ := h.stack (hb .here) hp hp
      rw [split E]
      exact ⟨q, p', hp', f.setB (stack_left hm st) (stack_zero hm st).symm⟩

/-- The formulas made from Σ¹ₕ and Π¹ₕ formulas (in the sense of `Cls`) by the connectives and quantifiers over numbers. -/
inductive Mix (h : ℕ) : {B' F' : SortContext sig} → Formula sig B' F' → Prop where
  | arith {B' F'} {a : Formula sig B' F'} : ArithMatrix a → Mix h a
  | base {u j B' F'} {a : Formula sig B' F'} : j < h → Cls u j a → Mix h a
  | neg {B' F'} {a : Formula sig B' F'} : Mix h a → Mix h (.neg a)
  | conj {B' F'} {a b : Formula sig B' F'} : Mix h a → Mix h b → Mix h (.conj a b)
  | disj {B' F'} {a b : Formula sig B' F'} : Mix h a → Mix h b → Mix h (.disj a b)
  | imp {B' F'} {a b : Formula sig B' F'} : Mix h a → Mix h b → Mix h (.imp a b)
  | iff {B' F'} {a b : Formula sig B' F'} : Mix h a → Mix h b → Mix h (.iff a b)
  | all {B' F'} {a : Formula sig (N :: B') F'} : Mix h a → Mix h (.forallE N a)
  | ex {B' F'} {a : Formula sig (N :: B') F'} : Mix h a → Mix h (.existsE N a)

/-- Agreement on these formulas, with the same parameters. -/
def Same (h : ℕ) (A U : Family M) : Prop := ∀ ⦃B F : SortContext sig⦄ (a : Formula sig B F), Mix h a →
  ∀ (e : Env (model A) B F) (d : Env (model U) B F), liftEnv A e = liftEnv U d → (a.satisfies e ↔ a.satisfies d)

theorem mix_of_prefix {u : Bool} {a : Formula sig B F} (pf : Prefix u h a) : Mix h a := by
  cases h with
  | zero => exact .arith (Ramified.Logic.zero pf)
  | succ j => exact .base (Nat.lt_succ_self j) (cls_of_prefix pf j rfl)

theorem Same.agrees {A U : Family M} (s : Same h A U) : Agrees h A U := fun a pf => s a (mix_of_prefix pf)

/-- **Two closed sets, the first one a member of the second, that agree on the tests of levels < h agree on all Σ¹ₕ and Π¹ₕ formulas** with
parameters from the first one, and so on all formulas made from them by connectives and quantifiers over numbers. -/
theorem same (hm : Theory.Models M (theory m)) {X A U : Real M} (hA : eligible (bits X) (bits A)) (hU : eligible (bits X) (bits U))
    (mem : owns (bits U) (bits A)) (c : ∀ k, below k (number M h) → ∀ e p, owns (bits A) p →
      (tests (bits X) h (owns (bits A)) k e p ↔ tests (bits X) h (owns (bits U)) k e p)) : Same h (fam hm A) (fam hm U) := by
  intro B F a mx
  induction mx with
  | arith ar => exact fun e d eq => by rw [← arithmetic (fam hm A) _ ar, ← arithmetic (fam hm U) _ ar, eq]
  | @base u j B F a hj pf =>
    intro e d eq
    obtain ⟨L, hL⟩ := encode_b hm F B
    obtain ⟨c1, c2, H⟩ := (rep hm X h pf hj L).test hj
    obtain ⟨q, p, hp, f⟩ := hL (bits A) hA.1 (liftEnv _ e) (fun i => (e.boundVal i).2) fun i => (e.freeVal i).2
    have hp' : owns (bits U) p := by obtain ⟨i, rfl⟩ := hp; exact hU.1.proj mem i
    have k := ((H A hA e q p hp f).trans (c _ ((FiniteLabels.number_lt hm _ _).2 hj) _ _ hp)).trans (H U hU d q p hp' (eq ▸ f)).symm
    cases u with
    | false => simpa only [Pol, Bool.false_eq_true, if_false] using k
    | true => simpa only [Pol, if_true, not_iff_not] using k
  | neg _ ih => exact fun e d q => not_congr (ih e d q)
  | conj _ _ ih jh => exact fun e d q => and_congr (ih e d q) (jh e d q)
  | disj _ _ ih jh => exact fun e d q => or_congr (ih e d q) (jh e d q)
  | imp _ _ ih jh => exact fun e d q => imp_congr (ih e d q) (jh e d q)
  | iff _ _ ih jh => exact fun e d q => iff_congr (ih e d q) (jh e d q)
  | all _ ih => exact fun e d q => forall_congr' fun x => ih (e.pushBound (sort := N) x) (d.pushBound (sort := N) (show (model (fam hm U)).Carrier N from x)) (by
      rw [lift_push, lift_push, q]; rfl)
  | ex _ ih => exact fun e d q => exists_congr fun x => ih (e.pushBound (sort := N) x) (d.pushBound (sort := N) (show (model (fam hm U)).Carrier N from x)) (by
      rw [lift_push, lift_push, q]; rfl)

/-- An assignment in a smaller family, read in a larger one. -/
theorem raise {A U : Family M} (s : ∀ Y, A.belongs Y → U.belongs Y) (e : Env (model A) B F) : ∃ d : Env (model U) B F, liftEnv U d = liftEnv A e := by
  let g : ∀ s : SortName, (model A).Carrier s → (model U).Carrier s := fun
    | .num => id
    | .set => fun Y => ⟨Y.1, s _ Y.2⟩
  have hg : ∀ (s : SortName) x, BMSBounds.RealSubmodel.incl U s (g s x) = BMSBounds.RealSubmodel.incl A s x := fun
    | .num, _ => rfl
    | .set, _ => rfl
  exact ⟨⟨fun i => g _ (e.boundVal i), fun i => g _ (e.freeVal i)⟩, Env.ext (fun _ => hg _ _) fun _ => hg _ _⟩

/-- Two families that agree with a third one agree with each other. -/
theorem Same.of_both {A B' U : Family M} (h1 : Same h A U) (h2 : Same h B' U) (s : ∀ Y, A.belongs Y → U.belongs Y) : Same h A B' := by
  intro B F a mx e d q
  obtain ⟨d', hd⟩ := raise s e
  exact (h1 a mx e d' hd.symm).trans (h2 a mx d d' (q.symm.trans hd.symm)).symm

/-- **From chains of closed sets to chains of models.** -/
theorem chain_of_reflection (hm : Theory.Models M (theory m)) (r : Reflection M h) (X : Real M) (t : ℕ) : ∃ f : Fin (t + 2) → Code M,
    owns (bits (f 0).name) (bits X) ∧ Next f ∧ ∀ i j, i < j → Same h (f i).sets (f j).sets := by
  obtain ⟨U, fin⟩ := r X t
  obtain ⟨C⟩ := RelativeChains.decode hm fin
  choose R hR using fun i => real_of hm (C.inside i)
  have good : ∀ i, eligible (bits X) (bits (R i)) := fun i => by rw [hR]; exact C.valid i
  let f : Fin (t + 2) → Code M := Fin.snoc (α := fun _ => Code M) (fun i : Fin (t + 1) => code hm (R i) (good i).1) (code hm U C.top.1)
  have f1 : ∀ i : Fin (t + 1), f i.castSucc = code hm (R i) (good i).1 := fun i => Fin.snoc_castSucc (α := fun _ => Code M) _ _ i
  have f2 : f (Fin.last (t + 1)) = code hm U C.top.1 := Fin.snoc_last (α := fun _ => Code M) _ _
  have last : ∀ i : Fin (t + 1), Same h (f i.castSucc).sets (f (Fin.last (t + 1))).sets := fun i => by
    rw [f1, f2]
    refine same (h := h) hm (good i) C.top (by rw [hR]; exact C.inside i) fun k hk e p hp => ?_
    rw [hR] at hp ⊢
    exact C.correct i k hk e p hp
  have sub : ∀ i Y, (f i).sets.belongs Y → (f (Fin.last (t + 1))).sets.belongs Y := fun i => by
    refine Fin.lastCases (fun _ h => h) (fun i Y hY => ?_) i
    rw [f1] at hY; rw [f2]
    obtain ⟨n, hn⟩ : owns (bits (R i)) (bits Y) := hY
    show owns (bits U) (bits Y)
    rw [← hn]; exact C.top.1.proj (by rw [hR]; exact C.inside i) n
  refine ⟨f, ?_, fun i lt => ?_, fun i j lt => ?_⟩
  · rw [show (0 : Fin (t + 2)) = (0 : Fin (t + 1)).castSucc from rfl, f1]
    exact (good 0).2
  · have fi : f i = code hm (R ⟨i.val, by omega⟩) (good _).1 := f1 ⟨i.val, by omega⟩
    rw [fi]
    show owns (bits (f ⟨i.val + 1, lt⟩).name) (bits (R _))
    by_cases c : i.val + 1 < t + 1
    · have e' : (⟨i.val + 1, lt⟩ : Fin (t + 2)) = (⟨i.val + 1, c⟩ : Fin (t + 1)).castSucc := rfl
      rw [e', f1]
      show owns (bits (R _)) (bits (R _))
      rw [hR, hR]
      exact C.nested _ _ (Nat.lt_succ_self i.val)
    · have e' : (⟨i.val + 1, lt⟩ : Fin (t + 2)) = Fin.last (t + 1) := Fin.ext (show i.val + 1 = t + 1 by omega)
      rw [e', f2]
      show owns (bits U) (bits (R _))
      rw [hR]; exact C.inside _
  · have hi : i ≠ Fin.last (t + 1) := fun e => absurd (e ▸ lt) (Fin.le_last j).not_gt
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    by_cases hj : j = Fin.last (t + 1)
    · rw [hj]; exact last i
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      exact (last i).of_both (last j) (sub _)

theorem beta_of_reflection (hm : Theory.Models M (theory m)) (r : Reflection M h) : BetaChains M h := fun X t => by
  obtain ⟨f, h1, h2, h3⟩ := chain_of_reflection hm r X t
  exact ⟨f, h1, h2, fun i => (h3 _ _ (Fin.castSucc_lt_last i)).agrees⟩

/-- **P2b: in each model of Π¹ₙ-CA₀, n ≥ 1, each set lies in chains of every finite length of coded models of ACA₀, each a member of the next one,
that agree with the last one on all Σ¹ₙ formulas with parameters.** -/
theorem beta_chains {n : ℕ} (hn : 1 ≤ n) (hm : Theory.Models M (theory n)) : BetaChains M n :=
  beta_of_reflection hm (positive_reflection n hn M hm)

theorem beta_reflection {n : ℕ} (hn : 1 ≤ n) : BetaReflection n := fun _ hm => beta_chains hn hm

/-- **The same in the form for the count:** any two members agree on all formulas made from Σ¹ₙ and Π¹ₙ formulas by connectives and quantifiers over
numbers, with number and set parameters from the smaller one. -/
theorem chains {n : ℕ} (hn : 1 ≤ n) (hm : Theory.Models M (theory n)) (X : Real M) (t : ℕ) : ∃ f : Fin (t + 2) → Code M,
    owns (bits (f 0).name) (bits X) ∧ Next f ∧ ∀ i j, i < j → Same n (f i).sets (f j).sets :=
  chain_of_reflection hm (positive_reflection n hn M hm) X t

#print axioms beta_chains
#print axioms beta_reflection
#print axioms chains
end QiOutside.Chains
