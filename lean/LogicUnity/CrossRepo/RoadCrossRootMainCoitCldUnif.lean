import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldLos

/-!
# One formula for all nice sets, and maps that keep bounded formulas

A transitive set X is nice for V if it is closed under pairs, differences and x ↦ x ∩ V (`Nice`). `Un n Q`: the relation Q is given by one formula in all nice X. The certificates of
`PlainJCert` and `PlainJForm` for "y is a definable subset of u" are such relations (`un_crt`). In each nice set a certificate is right (`crt_sound`), and the levels at limits of limits have one
for each definable subset of an element (`crt_exists`).

`nice_image`, `Un.transfer`: a map that keeps bounded formulas maps nice sets to nice sets and keeps these relations.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel
open PlainMeas.Jh (Nice Hi LL FD FT p1 p2 p1_pair p2_pair p1_not p2_not tg cco cop ccm cfr cun code Ru Just RV RF kTz kMem kSing kBig kImp kAll kNeg kDif kAnd kEx kSep tSep Tm val hi_L
  rf_exists rf_sound val_cert just_val cst_low sep_cst)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- **Given by one formula in all nice sets.** -/
def Un (n : ℕ) (Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop) : Prop := ∃ φ : F n, ∀ V X, Nice V X → ∀ v, Q V X v ↔ In' V X φ v

section Closure
variable {n : ℕ} {Q R : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop}

theorem Un.congr (k : Un n Q) (e : ∀ V X, Nice V X → ∀ v, R V X v ↔ Q V X v) : Un n R := by
  obtain ⟨φ, k⟩ := k; exact ⟨φ, fun V X t v => (e V X t v).trans (k V X t v)⟩
theorem Un.of (k : Ud n Q) : Un n Q := by
  obtain ⟨φ, k⟩ := k; exact ⟨φ, fun V X N v => k V X N.tr v⟩
theorem Un.ren (k : Un n Q) {m : ℕ} (ρ : Fin n → Fin m) : Un m fun V X v => Q V X fun i => v (ρ i) := by
  obtain ⟨φ, k⟩ := k
  exact ⟨Rel.sub.{u+1} φ ρ, fun V X t v => (k V X t _).trans (tr_sub _ _ φ ρ v).symm⟩
theorem Un.true : Un.{u} n fun _ _ _ => True := .of (Ud.const True)
theorem Un.imp (k : Un n Q) (l : Un n R) : Un n fun V X v => Q V X v → R V X v := by
  obtain ⟨φ, k⟩ := k; obtain ⟨ψ, l⟩ := l
  exact ⟨imp' φ ψ, fun V X t v => imp_congr (k V X t v) (l V X t v)⟩
theorem Un.not (k : Un n Q) : Un n fun V X v => ¬ Q V X v := k.imp (.of .false)
theorem Un.and (k : Un n Q) (l : Un n R) : Un n fun V X v => Q V X v ∧ R V X v := (k.imp l.not).not.congr fun _ _ _ _ => by tauto
theorem Un.or (k : Un n Q) (l : Un n R) : Un n fun V X v => Q V X v ∨ R V X v := (k.not.imp l).congr fun _ _ _ _ => by tauto
theorem Un.iff (k : Un n Q) (l : Un n R) : Un n fun V X v => (Q V X v ↔ R V X v) := ((k.imp l).and (l.imp k)).congr fun _ _ _ _ => by tauto
theorem Un.all {Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X → Prop} (k : Un (n+1) fun V X v => Q V X (Fin.init v) (v (Fin.last n))) : Un n fun V X v => ∀ y : X, Q V X v y := by
  obtain ⟨φ, k⟩ := k
  refine ⟨all' fun _ => φ, fun V X t v => Iff.trans (forall_congr' fun y => ?_) (tr_all _ _ _ _).symm⟩
  have := k V X t (Fin.snoc v y)
  simp only [Fin.init_snoc, Fin.snoc_last] at this
  exact this
theorem Un.ex {Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X → Prop} (k : Un (n+1) fun V X v => Q V X (Fin.init v) (v (Fin.last n))) : Un n fun V X v => ∃ y : X, Q V X v y :=
  (Un.all (Q := fun V X v y => ¬ Q V X v y) k.not).not.congr fun _ _ _ _ => by simp

/-- A function with one formula for its graph in all nice sets. -/
def UFn (n : ℕ) (f : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → ZFSet.{u}) : Prop :=
  (∀ V X, Nice V X → ∀ v, f V X v ∈ X) ∧ Un (n+1) fun V X v => (v (Fin.last n)).1 = f V X (Fin.init v)

theorem un_up2 {R : ∀ (_ X : Set ZFSet.{u}), (Fin (n+1) → X) → Prop} (h : Un (n+1) R) :
    Un (n+2) fun V X v => R V X (Fin.snoc (Fin.init (Fin.init v)) (v (Fin.last (n+1))) : Fin (n+1) → X) := by
  refine (h.ren (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))).congr fun V X _ v => iff_of_eq (congrArg (R V X) ?_)
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]

theorem UFn.vr {g : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X} (h : Vx n g) : UFn n fun V X v => (g V X v).1 := by
  obtain ⟨i, e⟩ := h
  exact ⟨fun V X _ v => (g V X v).2, (Un.of (Ud.eq ⟨Fin.last n, fun _ _ _ => rfl⟩ ⟨i.castSucc, fun _ _ _ => rfl⟩)).congr fun V X _ v => by beta_reduce; rw [e]; rfl⟩

variable {f g : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → ZFSet.{u}}

theorem UFn.up (h : UFn n f) : UFn (n+1) fun V X v => f V X (Fin.init v) :=
  ⟨fun V X N v => h.1 V X N _, (un_up2 h.2).congr fun V X _ v => by rw [Fin.snoc_last, Fin.init_snoc]⟩

/-- Substitution; the relation is written for sets. -/
theorem un_sub {R : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → ZFSet.{u} → Prop} (hR : Un (n+1) fun V X v => R V X (Fin.init v) (v (Fin.last n)).1) (h : UFn n f) :
    Un n fun V X v => R V X v (f V X v) :=
  (Un.ex (Q := fun V X v x => x.1 = f V X v ∧ R V X v x.1) (h.2.and hR)).congr fun V X N v =>
    ⟨fun k => ⟨⟨_, h.1 V X N v⟩, rfl, k⟩, fun ⟨x, e, k⟩ => e ▸ k⟩

theorem un_mem (h : UFn n f) (k : UFn n g) : Un n fun V X v => f V X v ∈ g V X v :=
  un_sub (R := fun V X v x => f V X v ∈ x) (un_sub (R := fun _ _ v x => x ∈ (v (Fin.last n)).1) (.of (Ud.mem ⟨Fin.last (n+1), fun _ _ _ => rfl⟩ ⟨(Fin.last n).castSucc, fun _ _ _ => rfl⟩)) h.up) k
theorem un_eq (h : UFn n f) (k : UFn n g) : Un n fun V X v => f V X v = g V X v := un_sub (R := fun V X v z => z = g V X v) k.2 h
theorem un_V (h : UFn n f) : Un n fun V X v => f V X v ∈ V := un_sub (R := fun V _ _ x => x ∈ V) (.of (Ud.big ⟨Fin.last n, fun _ _ _ => rfl⟩)) h

theorem UFn.ext (hf : ∀ V X, Nice V X → ∀ v, f V X v ∈ X) (h : Un (n+1) fun V X v => (v (Fin.last n)).1 ∈ f V X (Fin.init v)) : UFn n f := by
  refine ⟨hf, (Un.all (Q := fun V X v (z : X) => z.1 ∈ (v (Fin.last n)).1 ↔ z.1 ∈ f V X (Fin.init v)) (Un.iff
    (.of (Ud.mem ⟨Fin.last (n+1), fun _ _ _ => rfl⟩ ⟨(Fin.last n).castSucc, fun _ _ _ => rfl⟩))
    ((un_up2 h).congr fun V X _ v => by rw [Fin.snoc_last, Fin.init_snoc]))).congr fun V X N v => ?_⟩
  refine ⟨fun e z => by rw [e], fun k => ?_⟩
  ext z
  exact ⟨fun hz => (k ⟨z, N.tr _ (v _).2 z hz⟩).mp hz, fun hz => (k ⟨z, N.tr _ (hf V X N _) z hz⟩).mpr hz⟩

theorem un_exOp {R : PlainMeas.Jh.Op → ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop} (h : ∀ o, Un n (R o)) : Un n fun V X v => ∃ o, R o V X v :=
  ((h .id).or ((h .fst).or ((h .snd).or ((h .upr).or ((h .dif).or (h .cap)))))).congr fun V X _ v => by
    constructor
    · rintro ⟨o, k⟩; cases o <;> simp [k]
    · rintro (k | k | k | k | k | k); exacts [⟨_, k⟩, ⟨_, k⟩, ⟨_, k⟩, ⟨_, k⟩, ⟨_, k⟩, ⟨_, k⟩]

/-! Operations. -/

local macro "vv" : term => `(UFn.vr ⟨_, fun _ _ _ => rfl⟩)

theorem UFn.emp : UFn.{u} n fun _ _ _ => ∅ := .ext (fun _ _ N _ => N.emp) ((Un.of .false).congr fun _ _ _ v => iff_false_intro (ZFSet.notMem_empty _))
theorem UFn.upr (h : UFn n f) (k : UFn n g) : UFn n fun V X v => {f V X v, g V X v} :=
  .ext (fun V X N v => N.upr (h.1 V X N v) (k.1 V X N v)) (((un_eq vv h.up).or (un_eq vv k.up)).congr fun V X _ v => ZFSet.mem_pair)
theorem UFn.sing (h : UFn n f) : UFn n fun V X v => {f V X v} := by have := h.upr h; simpa only [ZFSet.pair_eq_singleton] using this
theorem UFn.pair (h : UFn n f) (k : UFn n g) : UFn n fun V X v => ZFSet.pair (f V X v) (g V X v) := h.sing.upr (h.upr k)
theorem UFn.tg : ∀ k, UFn.{u} n fun _ _ _ => tg k
  | 0 => .emp
  | k+1 => (UFn.tg k).sing
theorem UFn.p1 (h : UFn n f) : UFn n fun V X v => p1 (f V X v) := by
  refine .ext (fun V X N v => (N.ps (h.1 V X N v)).1) ((Un.ex (Q := fun V X v (a : X) => ∃ b : X, f V X (Fin.init v) = ZFSet.pair a.1 b.1 ∧ (v (Fin.last n)).1 ∈ a.1)
    (Un.ex (Q := fun V X v (b : X) => f V X (Fin.init (Fin.init v)) = ZFSet.pair (v (Fin.last (n+1))).1 b.1 ∧ (Fin.init v (Fin.last n)).1 ∈ (v (Fin.last (n+1))).1)
      ((un_eq h.up.up.up (UFn.pair vv vv)).and (un_mem vv vv)))).congr fun V X N v => ?_)
  by_cases c : ∃ a b, f V X (Fin.init v) = ZFSet.pair a b
  · obtain ⟨a, b, e⟩ := c
    have := N.parts (e ▸ h.1 V X N (Fin.init v))
    rw [e, p1_pair]
    refine ⟨fun k => ⟨⟨a, this.1⟩, ⟨b, this.2⟩, rfl, k⟩, fun ⟨a', b', e', k⟩ => ?_⟩
    rw [(ZFSet.pair_inj.mp e').1]; exact k
  · rw [p1_not c]
    exact ⟨fun k => absurd k (ZFSet.notMem_empty _), fun ⟨a', b', e', _⟩ => absurd ⟨_, _, e'⟩ c⟩
theorem UFn.p2 (h : UFn n f) : UFn n fun V X v => p2 (f V X v) := by
  refine .ext (fun V X N v => (N.ps (h.1 V X N v)).2) ((Un.ex (Q := fun V X v (a : X) => ∃ b : X, f V X (Fin.init v) = ZFSet.pair a.1 b.1 ∧ (v (Fin.last n)).1 ∈ b.1)
    (Un.ex (Q := fun V X v (b : X) => f V X (Fin.init (Fin.init v)) = ZFSet.pair (v (Fin.last (n+1))).1 b.1 ∧ (Fin.init v (Fin.last n)).1 ∈ b.1)
      ((un_eq h.up.up.up (UFn.pair vv vv)).and (un_mem vv vv)))).congr fun V X N v => ?_)
  by_cases c : ∃ a b, f V X (Fin.init v) = ZFSet.pair a b
  · obtain ⟨a, b, e⟩ := c
    have := N.parts (e ▸ h.1 V X N (Fin.init v))
    rw [e, p2_pair]
    refine ⟨fun k => ⟨⟨a, this.1⟩, ⟨b, this.2⟩, rfl, k⟩, fun ⟨a', b', e', k⟩ => ?_⟩
    rw [(ZFSet.pair_inj.mp e').2]; exact k
  · rw [p2_not c]
    exact ⟨fun k => absurd k (ZFSet.notMem_empty _), fun ⟨a', b', e', _⟩ => absurd ⟨_, _, e'⟩ c⟩
theorem UFn.dif (h : UFn n f) (k : UFn n g) : UFn n fun V X v => f V X v \ g V X v :=
  .ext (fun V X N v => N.dif (h.1 V X N v) (k.1 V X N v)) (((un_mem vv h.up).and (un_mem vv k.up).not).congr fun V X _ v => ZFSet.mem_sdiff)
theorem UFn.cap (h : UFn n f) : UFn n fun V X v => ZFSet.sep (fun z => z ∈ V) (f V X v) :=
  .ext (fun V X N v => N.cap (h.1 V X N v)) (((un_mem vv h.up).and (un_V vv)).congr fun V X _ v => ZFSet.mem_sep)
theorem UFn.opv (h : UFn n f) (o : PlainMeas.Jh.Op) : UFn n fun V X v => PlainMeas.Jh.opv V o (f V X v) := by
  cases o with
  | id => exact h
  | fst => exact h.p1
  | snd => exact h.p2
  | upr => exact h.p1.upr h.p2
  | dif => exact h.p1.dif h.p2
  | cap => exact h.cap
theorem UFn.cop (o : PlainMeas.Jh.Op) : UFn.{u} n fun _ _ _ => cop o := (UFn.tg _).pair (.tg _)
theorem UFn.cco (h : UFn n f) : UFn n fun V X v => cco (f V X v) := (UFn.tg _).pair h
theorem UFn.ccm (h : UFn n f) (k : UFn n g) : UFn n fun V X v => ccm (f V X v) (g V X v) := (UFn.tg _).pair (h.pair k)
theorem UFn.cfr (h : UFn n f) (k : UFn n g) : UFn n fun V X v => cfr (f V X v) (g V X v) := (UFn.tg _).pair (h.pair k)
theorem UFn.cun (h : UFn n f) : UFn n fun V X v => cun (f V X v) := (UFn.tg _).pair h
end Closure

/-- Relations and functions with one formula in all nice sets, by their form. -/
macro "ul" : tactic => `(tactic| repeat' (first
  | with_reducible exact Un.true
  | with_reducible assumption
  | with_reducible refine Un.and ?_ ?_
  | with_reducible refine Un.or ?_ ?_
  | with_reducible refine Un.iff ?_ ?_
  | with_reducible refine Un.not ?_
  | with_reducible refine un_exOp fun _ => ?_
  | with_reducible refine Un.ex ?_
  | with_reducible refine Un.all ?_
  | with_reducible refine Un.imp ?_ ?_
  | with_reducible refine un_mem ?_ ?_
  | with_reducible refine un_eq ?_ ?_
  | with_reducible exact UFn.emp
  | exact UFn.vr ⟨_, fun _ _ _ => rfl⟩
  | with_reducible exact UFn.cop _
  | with_reducible refine UFn.opv ?_ _
  | with_reducible refine UFn.cco ?_
  | with_reducible refine UFn.ccm ?_ ?_
  | with_reducible refine UFn.cfr ?_ ?_
  | with_reducible refine UFn.cun ?_
  | with_reducible refine UFn.p1 ?_
  | with_reducible refine UFn.p2 ?_
  | with_reducible refine UFn.pair ?_ ?_))

/-! ### Certificates for definable subsets -/

/-- X has a certificate for "y is a definable subset of u". -/
def Crt (V X : Set ZFSet.{u}) (y u : ZFSet.{u}) : Prop := ∃ c d t e : X, (∀ q : X, q.1 ∈ c.1 → RV X u c.1 q.1) ∧ (∀ q : X, q.1 ∈ d.1 → RF X u c.1 d.1 q.1) ∧ t.1 ∈ d.1 ∧
  Just V X e.1 ∧ ZFSet.pair (kSep u t.1) (ZFSet.pair ∅ y) ∈ e.1

set_option maxRecDepth 4000 in
theorem un_crt : Un.{u} 2 fun V X v => Crt V X (v 0).1 (v 1).1 := by
  unfold Crt
  refine Un.ex (Un.ex (Un.ex (Un.ex (Un.and ?_ (Un.and ?_ (Un.and ?_ (Un.and ?_ ?_)))))))
  · simp only [RV]; ul
  · simp only [RF, kMem, kNeg, kDif, kSing, kTz, kBig, kImp, kAnd, kAll, kEx]; ul
  · ul
  · simp only [Just, Ru]; ul
  · simp only [kSep, kSing]; ul

/-- **A certificate is right in each nice set.** -/
theorem crt_sound {V X : Set ZFSet.{u}} (N : Nice V X) {y u : ZFSet.{u}} (h : Crt V X y u) : y ∈ FD V u := by
  obtain ⟨c, d, t, w, c2, d2, d3, w2, w3⟩ := h
  obtain ⟨τ, h, e⟩ := rf_sound N.tr c.2 d.2 c2 d2 t.1 d3
  refine ⟨τ, h, just_val N w.2 w2 (tSep u τ) _ _ ?_⟩
  rw [← e] at w3; exact w3

/-- **Each definable subset has a certificate** in the levels at limits of limits. -/
theorem crt_exists {V : Set ZFSet.{u}} {γ : Ordinal.{u}} (hγ : LL γ) {y u : ZFSet.{u}} (hu : u ∈ Lev V γ) (h : y ∈ FD V u) : Crt V (Lev V γ) y u := by
  have H := hi_L V
  have N := H.nice hγ.lim
  obtain ⟨τ, h, e⟩ := h
  obtain ⟨c, c1, d, d1, c2, d2, d3⟩ := rf_exists H hγ.lim hu h
  obtain ⟨w, w1, w2, w3⟩ := val_cert H hγ _ (cst_low H hu (sep_cst h))
  exact ⟨⟨c, c1⟩, ⟨d, d1⟩, ⟨_, N.tr _ d1 _ d3⟩, ⟨w, w1⟩, c2, d2, d3, w2, e ▸ w3⟩

/-! ### Transfer -/

section Transfer
variable {S T V V' : Set ZFSet.{u}} {j : S → T} (hj : Bdd V V' j)
include hj

/-- The image of a nice set is nice. -/
theorem nice_image {B : S} (N : Nice V {z | z ∈ B.1}) : Nice V' {z | z ∈ (j B).1} := by
  have tB := N.tr
  have tr' (Q : ∀ (_ X : Set ZFSet.{u}), (Fin 0 → X) → Prop) (hQ : Ud 0 Q) (h : Q V {z | z ∈ B.1} Fin.elim0) : Q V' {z | z ∈ (j B).1} Fin.elim0 := by
    have := (hQ.transfer hj tB (Fin.elim0 : Fin 0 → S) fun i => i.elim0).mp (by convert h)
    convert this
  have t' := hj.trans tB
  refine ⟨t', ?_, fun {a b} ha hb => ?_, fun {a b} ha hb => ?_, fun {a} ha => ?_⟩
  · obtain ⟨x, hx⟩ := tr' (fun _ X _ => ∃ x : X, ∀ z : X, ¬ z.1 ∈ x.1) (by udf) ⟨⟨∅, N.emp⟩, fun z => ZFSet.notMem_empty _⟩
    have : x.1 = ∅ := (ZFSet.eq_empty _).mpr fun z hz => hx ⟨z, t' _ x.2 _ hz⟩ hz
    exact this ▸ x.2
  · obtain ⟨x, hx⟩ := tr' (fun _ X _ => ∀ a b : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 = a.1 ∨ z.1 = b.1) (by udf) (fun a b => ⟨⟨_, N.upr a.2 b.2⟩, fun z => ZFSet.mem_pair⟩) ⟨a, ha⟩ ⟨b, hb⟩
    have : x.1 = {a, b} := ZFSet.ext fun z => by
      rw [ZFSet.mem_pair]
      exact ⟨fun hz => (hx ⟨z, t' _ x.2 _ hz⟩).mp hz, fun hz => (hx ⟨z, hz.elim (fun e => e ▸ ha) fun e => e ▸ hb⟩).mpr hz⟩
    exact this ▸ x.2
  · obtain ⟨x, hx⟩ := tr' (fun _ X _ => ∀ a b : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 ∈ a.1 ∧ ¬ z.1 ∈ b.1) (by udf) (fun a b => ⟨⟨_, N.dif a.2 b.2⟩, fun z => ZFSet.mem_sdiff⟩) ⟨a, ha⟩ ⟨b, hb⟩
    have : x.1 = a \ b := ZFSet.ext fun z => by
      rw [ZFSet.mem_sdiff]
      exact ⟨fun hz => (hx ⟨z, t' _ x.2 _ hz⟩).mp hz, fun hz => (hx ⟨z, t' _ ha _ hz.1⟩).mpr hz⟩
    exact this ▸ x.2
  · obtain ⟨x, hx⟩ := tr' (fun V X _ => ∀ a : X, ∃ x : X, ∀ z : X, z.1 ∈ x.1 ↔ z.1 ∈ a.1 ∧ z.1 ∈ V) (by udf) (fun a => ⟨⟨_, N.cap a.2⟩, fun z => ZFSet.mem_sep⟩) ⟨a, ha⟩
    have : x.1 = ZFSet.sep (fun z => z ∈ V') a := ZFSet.ext fun z => by
      rw [ZFSet.mem_sep]
      exact ⟨fun hz => (hx ⟨z, t' _ x.2 _ hz⟩).mp hz, fun hz => (hx ⟨z, t' _ ha _ hz.1⟩).mpr hz⟩
    exact this ▸ x.2

/-- **Transfer.** -/
theorem Un.transfer {n : ℕ} {Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop} (hQ : Un n Q) {B : S} (N : Nice V {z | z ∈ B.1}) (v : Fin n → S)
    (hv : ∀ i, (v i).1 ∈ B.1) : Q V {z | z ∈ B.1} (fun i => ⟨(v i).1, hv i⟩) ↔ Q V' {z | z ∈ (j B).1} fun i => ⟨(j (v i)).1, hj.mem.mp (hv i)⟩ := by
  obtain ⟨φ, k⟩ := hQ
  have h : Ud n fun V X v => In' V X φ v := ⟨φ, fun _ _ _ _ => Iff.rfl⟩
  exact (k _ _ N _).trans ((h.transfer hj N.tr v hv).trans (k _ _ (nice_image hj N) _).symm)
end Transfer

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
