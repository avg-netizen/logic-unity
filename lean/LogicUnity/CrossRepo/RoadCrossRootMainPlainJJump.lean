import LogicUnity.CrossRepo.RoadCrossRootMainPlainJLev
import LogicUnity.CrossRepo.RoadCrossRootMainCoitTruSet

/-!
# One step of the levels J, and why ω·δ = δ is needed

`pow_fr` (Lemma 1.4 of the source, for V ⊆ U): **the subsets of a transitive set U that are in rud_V(U ∪ {U}) are the subsets that are definable over (U, ∈, V).** The proof is the one of
the source: the values of terms can be replaced in bounded formulas (`BZ.sub`, `simple`).

`levels_differ`: **if d > 0 and ω·d = d, then J_{d+ω}[∅] ≠ L_{d+ω}[∅].** The truth relation of L_d is in L_{d+2}, but not in J_{d+ω}.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Jh
open Ordinal
open MainCoitPart (Df)
open MainCoitPart.Rel (Dl Trans' Lev lev_succ lev_mono lev_transitive)

set_option autoImplicit false

universe u

variable {V : Set ZFSet.{u}} {u : ZFSet.{u}}

/-- A variable or a constant from u ∪ {u}. -/
abbrev At (u : ZFSet.{u}) (n : ℕ) : Type (u+1) := Fin n ⊕ {a : ZFSet.{u} // a ∈ u ∨ a = u}
def At.v {n : ℕ} (τ : At u n) (x : Fin n → ZFSet.{u}) : ZFSet.{u} := Sum.elim x Subtype.val τ

/-- Relations given by bounded formulas with constants from u ∪ {u}. -/
inductive BZ (V : Set ZFSet.{u}) (u : ZFSet.{u}) : ∀ {n : ℕ}, ((Fin n → ZFSet.{u}) → Prop) → Prop
  | false {n : ℕ} : BZ V u fun _ : Fin n → ZFSet.{u} => False
  | mem {n : ℕ} (σ τ : At u n) : BZ V u fun x => σ.v x ∈ τ.v x
  | eq {n : ℕ} (σ τ : At u n) : BZ V u fun x => σ.v x = τ.v x
  | big {n : ℕ} (σ : At u n) : BZ V u fun x => σ.v x ∈ V
  | imp {n : ℕ} {Q R : (Fin n → ZFSet.{u}) → Prop} : BZ V u Q → BZ V u R → BZ V u fun x => Q x → R x
  | all {n : ℕ} (τ : At u n) {R : (Fin (n+1) → ZFSet.{u}) → Prop} : BZ V u R → BZ V u fun x => ∀ y ∈ τ.v x, R (Fin.snoc x y)

namespace BZ
variable {n : ℕ} {Q R : (Fin n → ZFSet.{u}) → Prop}
theorem congr (h : BZ V u Q) (e : ∀ x, R x ↔ Q x) : BZ V u R := (funext fun x => propext (e x) : R = Q) ▸ h
theorem not (h : BZ V u Q) : BZ V u fun x => ¬ Q x := h.imp .false
theorem and (h : BZ V u Q) (k : BZ V u R) : BZ V u fun x => Q x ∧ R x := (h.imp k.not).not.congr fun x => by tauto
theorem or (h : BZ V u Q) (k : BZ V u R) : BZ V u fun x => Q x ∨ R x := (h.not.imp k).congr fun x => by tauto
end BZ

/-- f is simple: w ∈ f(x) and ∀w ∈ f(x) are bounded, also in more variables. -/
structure Sim (V : Set ZFSet.{u}) (u : ZFSet.{u}) {n : ℕ} (f : (Fin n → ZFSet.{u}) → ZFSet.{u}) : Prop where
  mem : ∀ {m : ℕ} (ρ : Fin n → Fin m) (σ : At u m), BZ V u fun x => σ.v x ∈ f fun i => x (ρ i)
  all : ∀ {m : ℕ} (ρ : Fin n → Fin m) {R : (Fin (m+1) → ZFSet.{u}) → Prop}, BZ V u R → BZ V u fun x => ∀ w ∈ f fun i => x (ρ i), R (Fin.snoc x w)

theorem Sim.up {n m : ℕ} {f : (Fin n → ZFSet.{u}) → ZFSet.{u}} (h : Sim V u f) (ρ : Fin n → Fin m) : Sim V u fun x : Fin m → ZFSet.{u} => f fun i => x (ρ i) :=
  ⟨fun ρ' σ => h.mem (fun i => ρ' (ρ i)) σ, fun ρ' _ k => h.all (fun i => ρ' (ρ i)) k⟩
theorem Sim.cast {n : ℕ} {f g : (Fin n → ZFSet.{u}) → ZFSet.{u}} (h : Sim V u f) (e : ∀ x, g x = f x) : Sim V u g := (funext e : g = f) ▸ h

/-- An atom read after a renaming of its variables. -/
def At.re {n m : ℕ} (ρ : Fin n → Fin m) : At u n → At u m := Sum.map ρ id
theorem At.re_v {n m : ℕ} (ρ : Fin n → Fin m) (τ : At u n) (x : Fin m → ZFSet.{u}) : (At.re ρ τ).v x = τ.v fun i => x (ρ i) := by cases τ <;> rfl

theorem Sim.at {n : ℕ} (τ : At u n) : Sim V u τ.v :=
  ⟨fun ρ σ => (BZ.mem σ (At.re ρ τ)).congr fun x => by rw [At.re_v], fun ρ _ k => (BZ.all (At.re ρ τ) k).congr fun x => by rw [At.re_v]⟩

section Forms
variable {n : ℕ} {f g : (Fin n → ZFSet.{u}) → ZFSet.{u}}

theorem Sim.memv (h : Sim V u f) (σ : At u n) : BZ V u fun x => σ.v x ∈ f x := h.mem id σ
theorem Sim.allv (h : Sim V u f) {R : (Fin (n+1) → ZFSet.{u}) → Prop} (k : BZ V u R) : BZ V u fun x => ∀ w ∈ f x, R (Fin.snoc x w) := h.all id k
theorem Sim.exv (h : Sim V u f) {R : (Fin (n+1) → ZFSet.{u}) → Prop} (k : BZ V u R) : BZ V u fun x => ∃ w ∈ f x, R (Fin.snoc x w) :=
  (h.allv k.not).not.congr fun x => by push Not; rfl

/-- One more variable. -/
theorem Sim.lift (h : Sim V u f) : Sim V u fun x : Fin (n+1) → ZFSet.{u} => f (Fin.init x) := h.up Fin.castSucc
abbrev lst (n : ℕ) : At u (n+1) := .inl (Fin.last n)

theorem sim_mem (hf : Sim V u f) (hg : Sim V u g) : BZ V u fun x => f x ∈ g x := by
  -- some w ∈ g x has the same elements as f x
  have e1 : BZ V u fun x : Fin (n+1) → ZFSet.{u} => ∀ z ∈ f (Fin.init x), z ∈ x (Fin.last n) :=
    (hf.lift.allv (.mem (lst (n+1)) (.inl (Fin.last n).castSucc))).congr fun x => by simp [At.v]
  have e2 : BZ V u fun x : Fin (n+1) → ZFSet.{u} => ∀ z ∈ x (Fin.last n), z ∈ f (Fin.init x) :=
    (BZ.all (lst n) (hf.lift.lift.memv (lst (n+1)))).congr fun x => by simp [At.v]
  refine (hg.exv (e1.and e2)).congr fun x => ?_
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun h => ⟨_, h, fun _ h => h, fun _ h => h⟩, fun ⟨w, h, a, b⟩ => (ZFSet.ext fun z => ⟨a z, b z⟩ : f x = w) ▸ h⟩
theorem sim_eq (hf : Sim V u f) (hg : Sim V u g) : BZ V u fun x => f x = g x := by
  refine ((hf.allv (hg.lift.memv (lst n))).and (hg.allv (hf.lift.memv (lst n)))).congr fun x => ?_
  simp only [At.v, Sum.elim_inl, Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun h => ⟨fun w k => h ▸ k, fun w k => h ▸ k⟩, fun ⟨a, b⟩ => ZFSet.ext fun z => ⟨a z, b z⟩⟩
theorem sim_big (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) : BZ V u fun x => f x ∈ V := by
  have a : BZ V u fun x : Fin (n+1) → ZFSet.{u} => f (Fin.init x) = x (Fin.last n) := sim_eq hf.lift (.at (lst n))
  refine ((Sim.at (V := V) (.inr ⟨u, .inr rfl⟩ : At u n)).exv (a.and (.big (lst n)))).congr fun x => ?_
  simp only [At.v, Sum.elim_inl, Sum.elim_inr, Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun h => ⟨_, hV _ h, rfl, h⟩, fun ⟨w, _, e, h⟩ => e ▸ h⟩
end Forms

/-- **Simple functions can be substituted in bounded formulas.** -/
theorem BZ.sub (hV : ∀ x ∈ V, x ∈ u) {m : ℕ} {R : (Fin m → ZFSet.{u}) → Prop} (h : BZ V u R) :
    ∀ {n : ℕ} (f : Fin m → (Fin n → ZFSet.{u}) → ZFSet.{u}), (∀ i, Sim V u (f i)) → BZ V u fun x => R fun i => f i x := by
  have at' {m n : ℕ} (f : Fin m → (Fin n → ZFSet.{u}) → ZFSet.{u}) (hf : ∀ i, Sim V u (f i)) (τ : At u m) : Sim V u fun x => τ.v fun i => f i x := by
    cases τ with
    | inl i => exact hf i
    | inr a => exact Sim.at (.inr a)
  induction h with
  | false => exact fun f hf => .false
  | mem σ τ => exact fun f hf => sim_mem (at' f hf σ) (at' f hf τ)
  | eq σ τ => exact fun f hf => sim_eq (at' f hf σ) (at' f hf τ)
  | big σ => exact fun f hf => sim_big hV (at' f hf σ)
  | imp _ _ ih ih' => exact fun f hf => (ih f hf).imp (ih' f hf)
  | @all m τ R _ ih =>
    intro n f hf
    have k := ih (n := n+1) (Fin.snoc (fun i x => f i (Fin.init x)) fun x => x (Fin.last n)) (fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact .at (lst n)
      · rw [Fin.snoc_castSucc]; exact (hf i).lift)
    refine ((at' f hf τ).allv k).congr fun x => forall₂_congr fun w _ => iff_of_eq (congrArg R (funext fun i => ?_))
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc, Fin.init_snoc]

section Simple
variable {n : ℕ} {f g : (Fin n → ZFSet.{u}) → ZFSet.{u}}

/-- A simple function from its two properties without renaming. -/
theorem Sim.mk' (hV : ∀ x ∈ V, x ∈ u) (a : BZ V u fun x : Fin (n+1) → ZFSet.{u} => x (Fin.last n) ∈ f (Fin.init x))
    (b : ∀ {m : ℕ} (ρ : Fin n → Fin m) {R : (Fin (m+1) → ZFSet.{u}) → Prop}, BZ V u R → BZ V u fun x => ∀ w ∈ f fun i => x (ρ i), R (Fin.snoc x w)) : Sim V u f := by
  refine ⟨fun {m} ρ σ => ?_, b⟩
  refine (a.sub hV (Fin.snoc (fun i x => x (ρ i)) σ.v) fun i => ?_).congr fun x => ?_
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact .at σ
    · rw [Fin.snoc_castSucc]; exact .at (.inl (ρ i))
  · simp only [Fin.snoc_last]
    exact iff_of_eq (congrArg (fun y => σ.v x ∈ f y) (funext fun i => by simp [Fin.init]))

/-- Replace the last variable by a simple function. -/
theorem BZ.last (hV : ∀ x ∈ V, x ∈ u) {R : (Fin (n+1) → ZFSet.{u}) → Prop} (h : BZ V u R) (hf : Sim V u f) : BZ V u fun x => R (Fin.snoc x (f x)) := by
  refine (h.sub hV (Fin.snoc (fun i x => x i) f) fun i => ?_).congr fun x => iff_of_eq (congrArg R (funext fun i => ?_))
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact hf
    · rw [Fin.snoc_castSucc]; exact .at (.inl i)
  · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem sim_upr (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) (hg : Sim V u g) : Sim V u fun x => ({f x, g x} : ZFSet.{u}) := by
  refine .mk' hV (((sim_eq (.at (lst n)) hf.lift).or (sim_eq (.at (lst n)) hg.lift)).congr fun x => ZFSet.mem_pair) fun ρ R k => ?_
  exact ((k.last hV (hf.up ρ)).and (k.last hV (hg.up ρ))).congr fun x => by simp only [ZFSet.mem_pair, forall_eq_or_imp, forall_eq]
theorem sim_pair (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) (hg : Sim V u g) : Sim V u fun x => ZFSet.pair (f x) (g x) :=
  sim_upr hV ((sim_upr hV hf hf).cast fun _ => (ZFSet.pair_eq_singleton _).symm) (sim_upr hV hf hg)
theorem sim_dif (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) (hg : Sim V u g) : Sim V u fun x => f x \ g x := by
  refine .mk' hV (((hf.lift.memv (lst n)).and (hg.lift.memv (lst n)).not).congr fun x => ZFSet.mem_sdiff) fun ρ R k => ?_
  refine ((hf.up ρ).allv ((((hg.up ρ).lift.memv (lst _)).not).imp k)).congr fun x => ?_
  simp only [ZFSet.mem_sdiff, and_imp, At.v, Sum.elim_inl, Fin.snoc_last, Fin.init_snoc]
theorem sim_cap (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) : Sim V u fun x => ZFSet.sep (fun z => z ∈ V) (f x) := by
  refine .mk' hV (((hf.lift.memv (lst n)).and (.big (lst n))).congr fun x => ZFSet.mem_sep) fun ρ R k => ?_
  refine ((hf.up ρ).allv ((BZ.big (lst _)).imp k)).congr fun x => ?_
  simp only [ZFSet.mem_sep, and_imp, At.v, Sum.elim_inl, Fin.snoc_last]
/-- The union of G(x, y) over y ∈ f x. -/
theorem sim_union (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) {G : (Fin (n+1) → ZFSet.{u}) → ZFSet.{u}} (hG : Sim V u G) : Sim V u fun x => big (f x) fun y => G (Fin.snoc x y) := by
  have re {m : ℕ} (ρ : Fin n → Fin m) (x : Fin m → ZFSet.{u}) (y : ZFSet.{u}) :
      (fun i => (Fin.snoc x y : Fin (m+1) → ZFSet.{u}) ((Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1)) i)) = Fin.snoc (fun i => x (ρ i)) y := by
    funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  refine .mk' hV ?_ fun {m} ρ R k => ?_
  · refine ((hf.up Fin.castSucc).exv ((hG.up (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n+1)) : Fin (n+1) → Fin (n+2))).memv (.inl (Fin.last n).castSucc))).congr fun x => ?_
    refine mem_big.trans (exists_congr fun y => and_congr_right fun _ => iff_of_eq ?_)
    rw [re Fin.castSucc x y]; simp only [At.v, Sum.elim_inl, Fin.snoc_castSucc]; rfl
  · have k' : BZ V u fun x : Fin (m+2) → ZFSet.{u} => R (Fin.snoc (Fin.init (Fin.init x)) (x (Fin.last (m+1)))) := by
      refine (k.sub hV (Fin.snoc (fun i x => x i.castSucc.castSucc) fun x => x (Fin.last (m+1))) fun i => ?_).congr fun x => iff_of_eq (congrArg R (funext fun i => ?_))
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [Fin.snoc_last]; exact .at (lst _)
        · rw [Fin.snoc_castSucc]; exact .at (.inl i.castSucc.castSucc)
      · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Fin.init]
    refine ((hf.up ρ).allv ((hG.up (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) : Fin (n+1) → Fin (m+1))).allv k')).congr fun x => ?_
    simp only [re, Fin.init_snoc, Fin.snoc_last]
    exact ⟨fun h y hy w hw => h w (mem_big.mpr ⟨y, hy, hw⟩), fun h w hw => by obtain ⟨y, hy, k⟩ := mem_big.mp hw; exact h y hy w k⟩
theorem sim_uni (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) : Sim V u fun x => (f x).sUnion :=
  (sim_union hV hf (.at (lst n))).cast fun x => by
    ext z; rw [mem_big, ZFSet.mem_sUnion]; simp only [At.v, Sum.elim_inl, Fin.snoc_last]
open Classical in
theorem sim_ife (hV : ∀ x ∈ V, x ∈ u) {h : (Fin n → ZFSet.{u}) → ZFSet.{u}} (hf : Sim V u f) (hg : Sim V u g) (hh : Sim V u h) : Sim V u fun x => if f x = g x then h x else ∅ := by
  refine .mk' hV (((sim_eq hf.lift hg.lift).and (hh.lift.memv (lst n))).congr fun x => ?_) fun ρ R k => ?_
  · split_ifs with c
    · exact ⟨fun h => ⟨c, h⟩, fun h => h.2⟩
    · exact ⟨fun h => absurd h (ZFSet.notMem_empty _), fun h => absurd h.1 c⟩
  · refine ((sim_eq (hf.up ρ) (hg.up ρ)).imp ((hh.up ρ).allv k)).congr fun x => ?_
    split_ifs with c
    · exact ⟨fun h _ => h, fun h => h c⟩
    · exact ⟨fun _ h => absurd h c, fun _ w hw => absurd hw (ZFSet.notMem_empty _)⟩
theorem sim_p1 (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) : Sim V u fun x => p1 (f x) := by
  classical
  refine (sim_union hV (sim_uni hV hf) (sim_union hV (sim_uni hV hf).lift (sim_ife hV hf.lift.lift (sim_pair hV (.at (.inl (Fin.last n).castSucc)) (.at (lst (n+1)))) (.at (.inl (Fin.last n).castSucc))))).cast fun x => ?_
  simp only [At.v, Sum.elim_inl, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]; exact p1_eq _
theorem sim_p2 (hV : ∀ x ∈ V, x ∈ u) (hf : Sim V u f) : Sim V u fun x => p2 (f x) := by
  classical
  refine (sim_union hV (sim_uni hV hf) (sim_union hV (sim_uni hV hf).lift (sim_ife hV hf.lift.lift (sim_pair hV (.at (.inl (Fin.last n).castSucc)) (.at (lst (n+1)))) (.at (lst (n+1)))))).cast fun x => ?_
  simp only [At.v, Sum.elim_inl, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc]; exact p2_eq _
end Simple

/-- **Every term is simple.** -/
theorem simple (hV : ∀ x ∈ V, x ∈ u) {t : Tm.{u}} (c : Cst (fun a => a ∈ u ∨ a = u) t) : ∀ {n : ℕ} {g : (Fin n → ZFSet.{u}) → ZFSet.{u}}, Sim V u g → Sim V u fun x => val V t (g x) := by
  induction t with
  | con a => exact fun _ => .at (.inr ⟨a, c⟩)
  | op o =>
    intro n g hg
    cases o with
    | id => exact hg
    | fst => exact sim_p1 hV hg
    | snd => exact sim_p2 hV hg
    | upr => exact sim_upr hV (sim_p1 hV hg) (sim_p2 hV hg)
    | dif => exact sim_dif hV (sim_p1 hV hg) (sim_p2 hV hg)
    | cap => exact sim_cap hV hg
  | cmp t t' ih ih' => exact fun hg => ih c.1 (ih' c.2 hg)
  | frk t t' ih ih' => exact fun hg => sim_pair hV (ih c.1 hg) (ih' c.2 hg)
  | uni t ih =>
    intro n g hg
    refine (sim_union hV (sim_p1 hV hg) (ih c (sim_pair hV (.at (lst n)) (sim_p2 hV hg).lift))).cast fun x => ?_
    simp only [At.v, Sum.elim_inl, Fin.init_snoc, Fin.snoc_last]; rfl

/-- A bounded relation, restricted to u, is definable over (u, ∈, V). -/
theorem BZ.dl {U : Set ZFSet.{u}} (hu : S u U) (tU : Trans' U) {n : ℕ} {R : (Fin n → ZFSet.{u}) → Prop} (h : BZ V u R) : Dl V U n fun v => R fun i => (v i).1 := by
  have no (x : U) : ¬ u ∈ x.1 := fun h => ZFSet.mem_irrefl u ((hu u).mpr (tU _ x.2 _ h))
  have nu : ¬ u ∈ U := fun h => ZFSet.mem_irrefl u ((hu u).mpr h)
  -- an atom is u, or an element of U
  have at' {n : ℕ} (τ : At u n) : (∀ v : Fin n → U, τ.v (fun i => (v i).1) = u) ∨ DFn V U n fun v => τ.v fun i => (v i).1 := by
    rcases τ with i | ⟨a, h | h⟩
    · exact .inr (.vr ⟨i, fun _ => rfl⟩)
    · exact .inr (.con ((hu a).mp h))
    · exact .inl fun _ => h
  induction h with
  | false => exact Df.false
  | mem σ τ =>
    rcases at' σ with a | a <;> rcases at' τ with b | b
    · exact Df.false.congr fun v => by beta_reduce; rw [a, b]; exact iff_false_intro (ZFSet.mem_irrefl u)
    · exact Df.false.congr fun v => by beta_reduce; rw [a]; exact iff_false_intro (no ⟨_, b.1 v⟩)
    · exact Df.true.congr fun v => by beta_reduce; rw [b]; exact iff_true_intro ((hu _).mpr (a.1 v))
    · exact df_mem a b
  | eq σ τ =>
    rcases at' σ with a | a <;> rcases at' τ with b | b
    · exact Df.true.congr fun v => by beta_reduce; rw [a, b]; exact iff_true_intro rfl
    · exact Df.false.congr fun v => by beta_reduce; rw [a]; exact iff_false_intro fun e => nu (e ▸ b.1 v)
    · exact Df.false.congr fun v => by beta_reduce; rw [b]; exact iff_false_intro fun e => nu (e ▸ a.1 v)
    · exact df_eq a b
  | big σ =>
    rcases at' σ with a | a
    · exact (Df.const (u ∈ V)).congr fun v => by beta_reduce; rw [a]
    · exact df_V a
  | imp _ _ ih ih' => exact ih.imp ih'
  | @all n τ R _ ih =>
    have sn (v : Fin n → U) (y : U) : (fun i => ((Fin.snoc v y : Fin (n+1) → U) i).1) = Fin.snoc (fun i => (v i).1) y.1 := by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have k : Dl V U (n+1) fun v => R (Fin.snoc (fun i => (Fin.init v i).1) (v (Fin.last n)).1) := ih.congr fun v => by rw [← sn, Fin.snoc_init_self]
    rcases at' τ with b | b
    · refine (Df.all (Q := fun v (y : U) => R (Fin.snoc (fun i => (v i).1) y.1)) k).congr fun v => ?_
      beta_reduce; rw [b]; exact ⟨fun h y => h y.1 ((hu _).mpr y.2), fun h y hy => h ⟨y, (hu _).mp hy⟩⟩
    · refine (Df.all (Q := fun v (y : U) => y.1 ∈ τ.v (fun i => (v i).1) → R (Fin.snoc (fun i => (v i).1) y.1)) ((df_mem (.vr ⟨_, fun _ => rfl⟩) b.up).imp k)).congr fun v => ?_
      exact ⟨fun h y => h y.1, fun h y hy => h ⟨y, tU _ (b.1 v) _ hy⟩ hy⟩

/-- **The subsets of U in rud_V(U ∪ {U}) are the definable ones**, for transitive U and V ⊆ U. -/
theorem pow_fr {U : Set ZFSet.{u}} (hu : S u U) (tU : Trans' U) (hV : ∀ x ∈ V, x ∈ u) {y : ZFSet.{u}} (s : ∀ z ∈ y, z ∈ u) : y ∈ FR V u ↔ y ∈ MainCoitPart.Rel.Def V U := by
  constructor
  · rintro ⟨t, c, rfl⟩
    have h := (simple hV c (n := 1) (Sim.at (.inr ⟨u, .inr rfl⟩))).mem id (.inl 0)
    have h0 := (simple hV (t := .cmp t tz) ⟨c, trivial, trivial, trivial⟩ (n := 1) (Sim.at (.inr ⟨u, .inr rfl⟩))).mem id (.inl 0)
    refine dl_def (Q := fun z => z ∈ val V t ∅) ((h0.dl hu tU).congr fun v => ?_) fun z => ⟨fun h => ⟨(hu z).mp (s z h), h⟩, fun h => h.2⟩
    change _ ↔ (v 0).1 ∈ val V t (val V tz _)
    rw [val_tz]
  · exact fun h => fd_sub (by rw [fd_eq hu tU]; exact h)

/-- One step: the subsets of J_{ω·γ}[V] in the next level J are the definable ones, if V ⊆ J_{ω·γ}[V]. -/
theorem kj_pow {γ : Ordinal.{u}} (hV : V ⊆ Kj V γ) {y : ZFSet.{u}} (s : ∀ z ∈ y, z ∈ Kj V γ) : y ∈ Kj V (Order.succ γ) ↔ y ∈ MainCoitPart.Rel.Def V (Kj V γ) := by
  obtain ⟨u, hu⟩ := kj_sets V γ
  rw [← kj_succ hu]
  exact pow_fr hu (kj_trans V γ) (fun x h => (hu x).mpr (hV h)) fun z h => (hu z).mpr (s z h)

end Jh
open Ordinal

universe u

/-- **"δ is a limit" is not enough**: J_{d+ω}[∅] ≠ L_{d+ω}[∅] whenever d > 0 and ω·d = d. -/
theorem levels_differ {d : Ordinal.{u}} (h0 : 0 < d) (h : ω * d = d) : J (∅ : Set ZFSet.{u}) (d + ω) ≠ L ∅ (d + ω) := by
  intro e
  have hd : Order.IsSuccLimit d := by rw [← h]; exact isSuccLimit_mul_left isSuccLimit_omega0 h0
  obtain ⟨C, -, T, hT, k⟩ := MainCoitPart.Tru.truth_mem (V := (∅ : Set ZFSet.{u})) hd
  have eK := Jh.kj_eq (∅ : Set ZFSet.{u}) h
  have sub : ∀ z ∈ T, z ∈ Jh.Kj (∅ : Set ZFSet.{u}) d := by
    intro z hz
    obtain ⟨p, x, hx, rfl, -⟩ := (((MainCoitPart.Tru.full_iff (MainCoitPart.Tru.goo_lz hd)).mp k).2 z).mp hz
    rw [eK]
    exact MainCoitPart.pair_lim hd ((MainCoitPart.Tru.mem_lz _ d).mp (MainCoitPart.Tru.gc_mem (MainCoitPart.Tru.goo_lz hd) p)) ((MainCoitPart.Tru.mem_lz _ d).mp hx)
  have up : T ∈ L ∅ (d + ω) := by
    rw [L_eq]
    refine MainCoitPart.Rel.lev_mono ?_ hT
    have l : Order.IsSuccLimit (d + ω) := isSuccLimit_add d isSuccLimit_omega0
    exact Order.succ_le_of_lt (l.succ_lt (lt_add_of_pos_right d omega0_pos))
  rw [← e] at up
  have : d + ω = ω * Order.succ d := by rw [mul_succ, h]
  rw [this] at up
  have := (Jh.kj_pow (Set.empty_subset _) sub).mp up
  rw [eK, ← MainCoitPart.Rel.lev_succ] at this
  exact MainCoitPart.Tru.truth_not hd k this

end LogicUnity.CrossRepo.PlainMeas
