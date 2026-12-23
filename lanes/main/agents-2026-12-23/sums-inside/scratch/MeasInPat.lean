import MeasInSys

/-!
# Patterns with order, sums, indecomposable points and points

`LangOK D`: the pattern uses only the facts x a < x b, x a + x b = x c, "x a is indecomposable" and "x a is a point"; the last kind of fact is given
for the points that are indecomposable by the pattern, and only for them. `SPat`: these patterns, if they are decomposed (`IsFull`).
`trP`: the translation into patterns for the iterates of ordinals with addition and the club filter: "x a is not 1" is added for each indecomposable point;
`cop_trP`. `typ k o q`: the pattern of k indecomposable points with order o and colours q and of the sums of their beginnings.
-/

namespace LogicUnity.CrossRepo.MainMeasIn
open Set Ordinal Cardinal
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasExp (Fx Built Full Cop Ind fholds patx mem_patx factx IsFull isFull_iff isFull_primrec codex Occ OccFin occ_infinite occFin_iff occ_primrec occFin_primrec)
open LogicUnity.CrossRepo.MainMeasPat (Ft Cd Dat In fact holds)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasMov

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v b

/-! ### The language -/

def LangOK (D : Dat) : Prop := ∀ f ∈ D.2, In D.1 f.1 →
  ((f.1.1 = 0 ∨ f.1.1 = 1 ∨ f.1.1 = 4) ∨ (f.1.1 = 2 ∧ ∃ g ∈ D.2, (In D.1 g.1 ∧ g.1.1 = 4) ∧ g.1.2.1 = f.1.2.1 ∧ g.2 = true)) ∧
  (f.1.1 = 4 → f.2 = true → ∃ g ∈ D.2, (In D.1 g.1 ∧ g.1.1 = 2) ∧ g.1.2.1 = f.1.2.1)

instance (D : Dat) : Decidable (LangOK D) := by unfold LangOK; infer_instance

theorem factx_cases {n : ℕ} {c : Cd} (hc : In n c) :
    (c.1 = 0 ∧ factx c hc = .base (.lt ⟨_, hc.1⟩ ⟨_, hc.2.1⟩)) ∨ (c.1 = 1 ∧ factx c hc = .base (.sum ⟨_, hc.1⟩ ⟨_, hc.2.1⟩ ⟨_, hc.2.2⟩)) ∨
    (c.1 = 2 ∧ factx c hc = .base (.closed ⟨_, hc.1⟩)) ∨ (c.1 = 3 ∧ factx c hc = .base (.one ⟨_, hc.1⟩)) ∨ (c.1 = 4 ∧ factx c hc = .ind ⟨_, hc.1⟩) ∨
    (4 < c.1 ∧ factx c hc = .mul (c.1 - 5) ⟨_, hc.1⟩ ⟨_, hc.2.1⟩) := by
  unfold factx fact
  by_cases h0 : c.1 = 0
  · exact .inl ⟨h0, by simp [h0]⟩
  by_cases h1 : c.1 = 1
  · exact .inr (.inl ⟨h1, by simp [h1]⟩)
  by_cases h2 : c.1 = 2
  · exact .inr (.inr (.inl ⟨h2, by simp [h2]⟩))
  by_cases h3 : c.1 = 3
  · exact .inr (.inr (.inr (.inl ⟨h3, by simp [h3]⟩)))
  by_cases h4 : c.1 = 4
  · exact .inr (.inr (.inr (.inr (.inl ⟨h4, by simp [h4]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨by omega, by rw [if_neg (by omega), if_neg h4]⟩))))

/-- Which code a fact has. -/
theorem factx_ind {n : ℕ} {c : Cd} (hc : In n c) {a : Fin n} : factx c hc = .ind a ↔ c.1 = 4 ∧ c.2.1 = a := by
  rcases factx_cases hc with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> simp [Fin.ext_iff] <;> omega
theorem factx_closed {n : ℕ} {c : Cd} (hc : In n c) {a : Fin n} : factx c hc = .base (.closed a) ↔ c.1 = 2 ∧ c.2.1 = a := by
  rcases factx_cases hc with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] <;> simp [Fin.ext_iff] <;> omega

/-- The code is right. -/
theorem deco_iff (D : Dat) : IsFull D ∧ LangOK D ↔ Deco (patx D) := by
  have mi (a : Fin D.1) : (.ind a, true) ∈ patx D ↔ ∃ g ∈ D.2, (In D.1 g.1 ∧ g.1.1 = 4) ∧ g.1.2.1 = a ∧ g.2 = true := by
    rw [mem_patx]
    refine exists_congr fun g => and_congr_right fun _ => ⟨fun ⟨h, e⟩ => ?_, fun ⟨⟨h, h4⟩, h1, h2⟩ => ⟨h, Prod.ext ((factx_ind h).mpr ⟨h4, h1⟩).symm h2.symm⟩⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨h4, h1⟩ := (factx_ind h).mp e1.symm
    exact ⟨⟨h, h4⟩, h1, e2.symm⟩
  have mc (a : Fin D.1) : (∃ c, (.base (.closed a), c) ∈ patx D) ↔ ∃ g ∈ D.2, (In D.1 g.1 ∧ g.1.1 = 2) ∧ g.1.2.1 = a := by
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨g, hg, h, e⟩ := mem_patx.mp hc
      obtain ⟨h4, h1⟩ := (factx_closed h).mp (Prod.mk.inj e).1.symm
      exact ⟨g, hg, ⟨h, h4⟩, h1⟩
    · rintro ⟨g, hg, ⟨h, h4⟩, h1⟩
      exact ⟨g.2, mem_patx.mpr ⟨g, hg, h, Prod.ext ((factx_closed h).mpr ⟨h4, h1⟩).symm rfl⟩⟩
  rw [isFull_iff]
  constructor
  · rintro ⟨F, L⟩
    refine ⟨F, ?_, fun a ha => ?_⟩
    · rintro ⟨f, b⟩ hf
      obtain ⟨g, hg, h, e⟩ := mem_patx.mp hf
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have K := (L g hg h).1
      rcases factx_cases h with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> simp only [e]
      · rcases K with K | ⟨-, g', k1, k2, k3, k4⟩
        · omega
        · exact (mi _).mpr ⟨g', k1, k2, k3, k4⟩
      · rcases K with K | K <;> omega
      · rcases K with K | K <;> omega
    · obtain ⟨g, hg, ⟨h, h4⟩, h1, h2⟩ := (mi a).mp ha
      obtain ⟨g', k1, k2, k3⟩ := (L g hg h).2 h4 h2
      exact (mc a).mpr ⟨g', k1, k2, k3.trans h1⟩
  · rintro ⟨F, L, C⟩
    refine ⟨F, fun f hf h => ⟨?_, fun h4 h2 => ?_⟩⟩
    · have K := L _ (mem_patx.mpr ⟨f, hf, h, rfl⟩)
      rcases factx_cases h with ⟨h', e⟩ | ⟨h', e⟩ | ⟨h', e⟩ | ⟨h', e⟩ | ⟨h', e⟩ | ⟨h', e⟩ <;> simp only [e] at K
      · exact .inl (.inl h')
      · exact .inl (.inr (.inl h'))
      · obtain ⟨g, k1, k2, k3, k4⟩ := (mi _).mp K
        exact .inr ⟨h', g, k1, k2, k3, k4⟩
      · exact .inl (.inr (.inr h'))
    · exact (mc ⟨f.1.2.1, h.1⟩).mp (C _ ((mi ⟨f.1.2.1, h.1⟩).mpr ⟨f, hf, ⟨h, h4⟩, rfl, h2⟩))

theorem langOK_primrec : PrimrecPred LangOK := by
  have inp {α : Type} [Primcodable α] {n : α → ℕ} {c : α → Cd} (hn : Primrec n) (hc : Primrec c) : PrimrecPred fun x => In (n x) (c x) :=
    (pr_lt (Primrec.fst.comp (Primrec.snd.comp hc)) hn).and ((pr_lt (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hc))) hn).and
      (pr_lt (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc))) hn))
  let T := Dat × (Cd × Bool)
  let E := T × (Cd × Bool)
  have D : Primrec fun x : T => x.1 := Primrec.fst
  have f : Primrec fun x : T => x.2.1 := Primrec.fst.comp Primrec.snd
  have f0 : Primrec fun x : T => x.2.1.1 := Primrec.fst.comp f
  have fb : PrimrecPred fun x : T => x.2.2 = true := Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true)
  have D' : Primrec fun x : E => x.1.1 := Primrec.fst.comp Primrec.fst
  have f1 : Primrec fun x : E => x.1.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
  have g : Primrec fun x : E => x.2.1 := Primrec.fst.comp Primrec.snd
  have g0 : Primrec fun x : E => x.2.1.1 := Primrec.fst.comp g
  have g1 : Primrec fun x : E => x.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp g)
  have gb : PrimrecPred fun x : E => x.2.2 = true := Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true)
  have e1 : PrimrecPred fun x : T => ∃ g ∈ x.1.2, (In x.1.1 g.1 ∧ g.1.1 = 4) ∧ g.1.2.1 = x.2.1.2.1 ∧ g.2 = true :=
    pr_ex (P := fun (x : T) (g : Cd × Bool) => (In x.1.1 g.1 ∧ g.1.1 = 4) ∧ g.1.2.1 = x.2.1.2.1 ∧ g.2 = true) (Primrec.snd.comp D)
      (((inp (Primrec.fst.comp D') g).and (pr_eq g0 (Primrec.const 4))).and ((pr_eq g1 f1).and gb))
  have e2 : PrimrecPred fun x : T => ∃ g ∈ x.1.2, (In x.1.1 g.1 ∧ g.1.1 = 2) ∧ g.1.2.1 = x.2.1.2.1 :=
    pr_ex (P := fun (x : T) (g : Cd × Bool) => (In x.1.1 g.1 ∧ g.1.1 = 2) ∧ g.1.2.1 = x.2.1.2.1) (Primrec.snd.comp D)
      (((inp (Primrec.fst.comp D') g).and (pr_eq g0 (Primrec.const 2))).and (pr_eq g1 f1))
  refine pr_all (P := fun (D : Dat) (f : Cd × Bool) => In D.1 f.1 →
    ((f.1.1 = 0 ∨ f.1.1 = 1 ∨ f.1.1 = 4) ∨ (f.1.1 = 2 ∧ ∃ g ∈ D.2, (In D.1 g.1 ∧ g.1.1 = 4) ∧ g.1.2.1 = f.1.2.1 ∧ g.2 = true)) ∧
    (f.1.1 = 4 → f.2 = true → ∃ g ∈ D.2, (In D.1 g.1 ∧ g.1.1 = 2) ∧ g.1.2.1 = f.1.2.1)) Primrec.snd ?_
  exact pr_imp (inp (Primrec.fst.comp D) f) ((((pr_eq f0 (Primrec.const 0)).or ((pr_eq f0 (Primrec.const 1)).or (pr_eq f0 (Primrec.const 4)))).or
    ((pr_eq f0 (Primrec.const 2)).and e1)).and (pr_imp (pr_eq f0 (Primrec.const 4)) (pr_imp fb e2)))

theorem ok_primrec : PrimrecPred fun D : Dat => IsFull D ∧ LangOK D := isFull_primrec.and langOK_primrec

/-- **The patterns**: decomposed, with order, sums, indecomposable points and points. -/
abbrev SPat : Type := {D : Dat // IsFull D ∧ LangOK D}
instance : Primcodable SPat := Primcodable.subtype ok_primrec
theorem SPat.deco (D : SPat) : Deco (patx D.1) := (deco_iff D.1).mp D.2

/-! ### Translation -/

/-- Add "x a is not 1" for the indecomposable points. -/
def trD (D : Dat) : Dat := (D.1, D.2 ++ (D.2.filter fun f => decide (f.1.1 = 4 ∧ f.2 = true)).map fun f => ((3, f.1.2), false))

theorem mem_trD {D : Dat} {f : Cd × Bool} : f ∈ (trD D).2 ↔ f ∈ D.2 ∨ ∃ g ∈ D.2, (g.1.1 = 4 ∧ g.2 = true) ∧ f = ((3, g.1.2), false) := by
  simp only [trD, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_iff, and_assoc]
  exact or_congr_right (exists_congr fun g => and_congr_right fun _ => by constructor <;> (rintro ⟨a, b, c⟩; exact ⟨a, b, c.symm⟩))

theorem patx_trD {D : Dat} {f : Fx D.1 × Bool} : f ∈ (patx (trD D) : List (Fx D.1 × Bool)) ↔ f ∈ patx D ∨ ∃ a, (.ind a, true) ∈ patx D ∧ f = (.base (.one a), false) := by
  have three {n : ℕ} {q : ℕ × ℕ × ℕ} (h : In n (3, q)) : factx (3, q) h = .base (.one ⟨_, h.1⟩) := by simp [factx, fact]
  constructor
  · intro h
    obtain ⟨g, hg, hi, e⟩ := mem_patx.mp h
    rcases mem_trD.mp hg with hg | ⟨k, hk, ⟨k1, k2⟩, rfl⟩
    · exact .inl (mem_patx.mpr ⟨g, hg, hi, e⟩)
    · exact .inr ⟨⟨_, hi.1⟩, mem_patx.mpr ⟨k, hk, hi, Prod.ext ((factx_ind (c := k.1) hi).mpr ⟨k1, rfl⟩).symm k2.symm⟩, by rw [e]; exact Prod.ext (three hi) rfl⟩
  · rintro (h | ⟨a, h, rfl⟩)
    · obtain ⟨g, hg, hi, e⟩ := mem_patx.mp h
      exact mem_patx.mpr ⟨g, mem_trD.mpr (.inl hg), hi, e⟩
    · obtain ⟨g, hg, hi, e⟩ := mem_patx.mp h
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨k1, k2⟩ := (factx_ind hi).mp e1.symm
      refine mem_patx.mpr ⟨((3, g.1.2), false), mem_trD.mpr (.inr ⟨g, hg, ⟨k1, e2.symm⟩, rfl⟩), hi, Prod.ext ?_ rfl⟩
      rw [three]
      exact congrArg (fun a => Fx.base (Ft.one a)) (Fin.ext k2.symm)

theorem trD_full {D : Dat} (h : IsFull D) : IsFull (trD D) := by
  rw [isFull_iff] at h ⊢
  have sub (f : Fx D.1 × Bool) (hf : f ∈ patx D) : f ∈ (patx (trD D) : List (Fx D.1 × Bool)) := patx_trD.mpr (.inl hf)
  have inv {a : Fin D.1} (hf : (.ind a, true) ∈ (patx (trD D) : List (Fx D.1 × Bool))) : (.ind a, true) ∈ patx D := by
    rcases patx_trD.mp hf with h | ⟨b, -, e⟩
    · exact h
    · cases (Prod.mk.inj e).1
  refine ⟨fun a => ?_, fun a b ne ha hb => (h.2 a b ne (inv ha) (inv hb)).imp fun c hc => sub _ hc⟩
  have B := h.1 a
  induction B with
  | zero a m => exact .zero a (sub _ m)
  | ind a m => exact .ind a (sub _ m)
  | sum a b c m _ _ i j => exact .sum a b c (sub _ m) i j

/-- **The translation**. -/
def trP (D : SPat) : DPat := ⟨trD D.1, trD_full D.2.1⟩

theorem trP_primrec : Primrec trP := by
  have v : Primrec fun D : SPat => D.1 := Primrec.subtype_val (hp := ok_primrec)
  have L : Primrec fun D : SPat => D.1.2 := Primrec.snd.comp v
  have k : PrimrecPred fun f : Cd × Bool => f.1.1 = 4 ∧ f.2 = true :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 4)).and (Primrec.eq.comp Primrec.snd (Primrec.const true))
  have m : Primrec₂ fun (_ : SPat) (f : Cd × Bool) => (((3, f.1.2), false) : Cd × Bool) :=
    ((Primrec.const 3).pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.const false)
  have t : Primrec fun D : SPat => trD D.1 := (Primrec.fst.comp v).pair (Primrec.list_append.comp L (Primrec.list_map ((Primrec.listFilter k).comp L) m))
  exact Primrec.subtype_mk (hp := isFull_primrec) t

/-- **The translation is right.** -/
theorem cop_trP {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] (D : SPat) (x : Fin D.1.1 → (plus r h).Iter I) :
    Cop r h (patx (trP D).1) x ↔ ACop (plS r h I) (Closed r h) (Ne1 r h I) (patx D.1) x := by
  have L := D.deco.lang
  constructor
  · intro H
    refine ⟨fun f hf => ?_, fun a ha => ?_⟩
    · have := H f (patx_trD.mpr (.inl hf))
      have L := L f hf
      rcases f with ⟨(⟨a, b⟩ | ⟨a, b, d⟩ | a | a) | a | ⟨j, a, b⟩, c⟩
      · exact this
      · exact this
      · exact this
      · exact absurd L id
      · exact this
      · exact absurd L id
    · have := H (.base (.one a), false) (patx_trD.mpr (.inr ⟨a, ha, rfl⟩))
      exact fun e => absurd (this.mp e) (by simp)
  · rintro ⟨H, G⟩ f hf
    rcases patx_trD.mp hf with hf | ⟨a, ha, rfl⟩
    · have := H f hf
      have L := L f hf
      rcases f with ⟨(⟨a, b⟩ | ⟨a, b, d⟩ | a | a) | a | ⟨j, a, b⟩, c⟩
      · exact this
      · exact this
      · exact this
      · exact absurd L id
      · exact this
      · exact absurd L id
    · exact iff_of_false (G a ha) (by simp)

/-! ### Typical patterns -/

/-- k indecomposable points with order o and colours q; the points k, …, 2k are the sums of the beginnings. -/
def typL (k : ℕ) (o : ℕ → ℕ → Bool) (q : ℕ → Bool) : List (Cd × Bool) :=
  ((1, k, k, k), true) :: ((List.range k).map fun i => ((4, i, 0, 0), true)) ++ ((List.range k).map fun i => ((2, i, 0, 0), q i)) ++
    ((List.range k).map fun i => ((1, k+i, i, k+i+1), true)) ++ (List.range k).flatMap fun i => (List.range k).map fun j => ((0, i, j, 0), o i j)

theorem mem_typL {k : ℕ} {o : ℕ → ℕ → Bool} {q : ℕ → Bool} {f : Cd × Bool} : f ∈ typL k o q ↔ f = ((1, k, k, k), true) ∨ (∃ i < k, f = ((4, i, 0, 0), true)) ∨
    (∃ i < k, f = ((2, i, 0, 0), q i)) ∨ (∃ i < k, f = ((1, k+i, i, k+i+1), true)) ∨ ∃ i < k, ∃ j < k, f = ((0, i, j, 0), o i j) := by
  simp only [typL, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.mem_flatMap, or_assoc, eq_comm (b := f)]

theorem typ_in {k : ℕ} {o : ℕ → ℕ → Bool} {q : ℕ → Bool} {f : Cd × Bool} (h : f ∈ typL k o q) : In (2*k+1) f.1 := by
  rcases mem_typL.mp h with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega

theorem typ_ok (k : ℕ) (o : ℕ → ℕ → Bool) (q : ℕ → Bool) : IsFull (2*k+1, typL k o q) ∧ LangOK (2*k+1, typL k o q) := by
  have pm {f : Cd × Bool} (h : f ∈ typL k o q) : (factx f.1 (typ_in h), f.2) ∈ patx (2*k+1, typL k o q) := mem_patx.mpr ⟨f, h, typ_in h, rfl⟩
  constructor
  · rw [isFull_iff]
    have b1 (i : ℕ) (hi : i < k) : Built (patx (2*k+1, typL k o q)) (⟨i, by omega⟩ : Fin (2*k+1)) := by
      have m := pm (mem_typL.mpr (.inr (.inl ⟨i, hi, rfl⟩)))
      exact .ind _ m
    have b2 (i : ℕ) : ∀ hi : i ≤ k, Built (patx (2*k+1, typL k o q)) (⟨k+i, by omega⟩ : Fin (2*k+1)) := by
      induction i with
      | zero => exact fun _ => .zero _ (pm (mem_typL.mpr (.inl rfl)))
      | succ i ih => exact fun hi => .sum ⟨k+i, by omega⟩ ⟨i, by omega⟩ _ (pm (mem_typL.mpr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))))) (ih (by omega)) (b1 i hi)
    refine ⟨fun a => ?_, fun a b ne ha hb => ?_⟩
    · obtain ⟨a, ha⟩ := a
      simp only at ha
      by_cases l : a < k
      · exact b1 a l
      · obtain ⟨i, rfl⟩ : ∃ i, a = k + i := ⟨a - k, by omega⟩
        exact b2 i (by omega)
    · have key {a : Fin (2*k+1)} (ha : (.ind a, true) ∈ (patx (2*k+1, typL k o q) : List (Fx (2*k+1) × Bool))) : a.1 < k := by
        obtain ⟨g, hg, hi, e⟩ := mem_patx.mp ha
        obtain ⟨k1, k2⟩ := (factx_ind hi).mp (Prod.mk.inj e).1.symm
        rcases mem_typL.mp hg with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ <;> simp only at k1 k2 <;> omega
      exact ⟨_, pm (mem_typL.mpr (.inr (.inr (.inr (.inr ⟨a, key ha, b, key hb, rfl⟩)))))⟩
  · intro f hf _
    have g4 (i : ℕ) (hi : i < k) := mem_typL (o := o) (q := q) (f := ((4, i, 0, 0), true)) |>.mpr (.inr (.inl ⟨i, hi, rfl⟩))
    have g2 (i : ℕ) (hi : i < k) := mem_typL (o := o) (q := q) (f := ((2, i, 0, 0), q i)) |>.mpr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))
    rcases mem_typL.mp hf with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · exact ⟨.inl (.inr (.inl rfl)), fun h => absurd h (by simp)⟩
    · exact ⟨.inl (.inr (.inr rfl)), fun _ _ => ⟨_, g2 i hi, ⟨typ_in (g2 i hi), rfl⟩, rfl⟩⟩
    · exact ⟨.inr ⟨rfl, _, g4 i hi, ⟨typ_in (g4 i hi), rfl⟩, rfl, rfl⟩, fun h => absurd h (by simp)⟩
    · exact ⟨.inl (.inr (.inl rfl)), fun h => absurd h (by simp)⟩
    · exact ⟨.inl (.inl rfl), fun h => absurd h (by simp)⟩

/-- **The typical pattern** of k indecomposable points. -/
def typ (k : ℕ) (o : ℕ → ℕ → Bool) (q : ℕ → Bool) : SPat := ⟨(2*k+1, typL k o q), typ_ok k o q⟩

/-- Its copies. -/
theorem typ_cop {k : ℕ} {o : ℕ → ℕ → Bool} {q : ℕ → Bool} {O : Type b} [LinearOrder O] {S : Sums O} {Q G : O → Prop} (y : ℕ → O) :
    ACop S Q G (patx (typ k o q).1) (fun a : Fin (2*k+1) => y a) ↔ S.add (y k) (y k) = y k ∧ (∀ i < k, (S.Ind (y i) ∧ G (y i)) ∧ (Q (y i) ↔ q i = true)) ∧
      (∀ i < k, S.add (y (k+i)) (y i) = y (k+i+1)) ∧ ∀ i < k, ∀ j < k, (y i < y j ↔ o i j = true) := by
  have pm {f : Cd × Bool} (h : f ∈ typL k o q) : (factx f.1 (typ_in h), f.2) ∈ patx (2*k+1, typL k o q) := mem_patx.mpr ⟨f, h, typ_in h, rfl⟩
  constructor
  · rintro ⟨H, K⟩
    refine ⟨(H _ (pm (mem_typL.mpr (.inl rfl)))).mpr rfl, fun i hi => ?_, fun i hi => (H _ (pm (mem_typL.mpr (.inr (.inr (.inr (.inl ⟨i, hi, rfl⟩))))))).mpr rfl,
      fun i hi j hj => H _ (pm (mem_typL.mpr (.inr (.inr (.inr (.inr ⟨i, hi, j, hj, rfl⟩))))))⟩
    have m := pm (mem_typL.mpr (.inr (.inl ⟨i, hi, rfl⟩)))
    exact ⟨⟨(H _ m).mpr rfl, K _ m⟩, H _ (pm (mem_typL.mpr (.inr (.inr (.inl ⟨i, hi, rfl⟩)))))⟩
  · rintro ⟨H1, H2, H3, H4⟩
    refine ⟨fun f hf => ?_, fun a ha => ?_⟩
    · obtain ⟨g, hg, hin, rfl⟩ := mem_patx.mp hf
      rcases mem_typL.mp hg with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
      · exact iff_of_true H1 rfl
      · exact iff_of_true (H2 i hi).1.1 rfl
      · exact (H2 i hi).2
      · exact iff_of_true (H3 i hi) rfl
      · exact H4 i hi j hj
    · obtain ⟨g, hg, hi, e⟩ := mem_patx.mp ha
      obtain ⟨k1, k2⟩ := (factx_ind hi).mp (Prod.mk.inj e).1.symm
      rcases mem_typL.mp hg with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ <;> simp only at k1 k2
      · omega
      · have : y i = y a.1 := congrArg y k2
        change G (y a.1); rw [← this]; exact (H2 i (by assumption)).1.2
      · omega
      · omega
      · omega

end LogicUnity.CrossRepo.MainMeasIn
#print axioms LogicUnity.CrossRepo.MainMeasIn.typ_cop
#print axioms LogicUnity.CrossRepo.MainMeasIn.cop_trP
#print axioms LogicUnity.CrossRepo.MainMeasIn.trP_primrec
