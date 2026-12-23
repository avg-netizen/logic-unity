import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContMov
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpLang
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMixed

/-!
# Which known levels meet the conditions B and F

The conditions are in `RoadCrossRootMainBenchContDef`: B = `Level.Types`, F = `Level.Few`, C = `Level.Omit`.

* `closedMovers_not_types`, `allMovers_not_types`, `oneMover_not_types`: **the levels of movers do not meet B**. Along ω the points 0, 1, 2 are moved by one step
  and 0, 2, 3 are not, but every pattern with the copy 0, 2, 3 has the copy 0, 1, 2 too: movers say what is possible, never what is impossible.
* `filled_few`, `filled_types`, `filled_omit`: `filledLevel R` meets F and C, and B only if R does not distinguish any pairs x < y.
* `decomp_not_few`: the level of decomposed names does not meet F.
* `charts_not_types`: no pattern of the charts has one point, so B fails for a trivial reason.
* `col_passes`, `col_types`, `col_few`: **a new artificial level that passes with B and F**: ℕ with the order and any computable set of numbers (with infinitely
  many elements inside and outside) as a colour.
-/

namespace LogicUnity.CrossRepo.MainBench

set_option autoImplicit false

universe u v

/-! ### Movers -/

section
open Ordinal Set
open LogicUnity.CrossRepo.MainMeasMov LogicUnity.CrossRepo.MainMeasBoth LogicUnity.CrossRepo.MainMeasCalc

/-- 0 goes to 1, 1 goes to 2. -/
def stepD : Data := (3, [[(0, 1), (1, 2)]])

theorem step_fit : ∀ i j i' j' : Fin 3, Fit ((![0, 2, 3] : Fin 3 → ℕ) i, (![0, 2, 3] : Fin 3 → ℕ) j) ((![0, 2, 3] : Fin 3 → ℕ) i', (![0, 2, 3] : Fin 3 → ℕ) j') →
    Fit ((![0, 2, 3] : Fin 3 → ℕ) i', (![0, 2, 3] : Fin 3 → ℕ) j') ((![0, 2, 3] : Fin 3 → ℕ) i, (![0, 2, 3] : Fin 3 → ℕ) j) → Fit (i.val, j.val) (i'.val, j'.val) := by
  unfold Fit; decide

/-- Every pattern with movers and the copy 0, 2, 3 has the copy 0, 1, 2. -/
theorem ext_023 {ι : Type*} {G : ι → Fin 3 → Fin 3 → Prop} (E : Ext G (![0, 2, 3] : Fin 3 → ℕ)) : Ext G (fun i : Fin 3 => i.val) := by
  rw [ext_nat] at E ⊢
  exact fun a i j g i' j' g' => step_fit i j i' j' (E a i j g i' j' g') (E a i' j' g' i j g)

theorem ext_023' {D : Data} (e : D.1 = 3) (E : Ext (rel D) ((![0, 2, 3] : Fin 3 → ℕ) ∘ Fin.cast e)) :
    Ext (rel D) ((fun i : Fin 3 => i.val) ∘ Fin.cast e) := by
  obtain ⟨k, l⟩ := D
  have e : k = 3 := e
  subst e
  exact ext_023 E

theorem step_012 : Ext (rel stepD) (fun i : Fin 3 => i.val) := by
  rw [ext_nat]
  have key : ∀ i j i' j' : Fin 3, (i.val, j.val) ∈ [(0, 1), (1, 2)] → (i'.val, j'.val) ∈ [(0, 1), (1, 2)] → Fit (i.val, j.val) (i'.val, j'.val) := by
    unfold Fit; decide
  rintro ⟨l, hl⟩ i j g i' j' g'
  obtain rfl := List.mem_singleton.mp hl
  exact key i j i' j' g g'

theorem step_023 : ¬ Ext (rel stepD) (![0, 2, 3] : Fin 3 → ℕ) := by
  rw [ext_nat]
  intro E
  have := E ⟨[(0, 1), (1, 2)], List.mem_singleton.mpr rfl⟩ (0 : Fin 3) (1 : Fin 3) (show (0, 1) ∈ [(0, 1), (1, 2)] by decide) (1 : Fin 3) (2 : Fin 3)
    (show (1, 2) ∈ [(0, 1), (1, 2)] by decide)
  exact absurd (this.2 (by decide)) (by decide)

theorem strict_iso {I J : Type*} [LinearOrder I] [LinearOrder J] {m : ℕ} (e : I ≃o J) (ρ : Fin m → I) : StrictMono (e ∘ ρ) ↔ StrictMono ρ :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => e.lt_iff_lt

/-- The argument for all levels of movers: `D` gives the movers of a pattern, and some pattern has the movers `stepD`. -/
theorem movers_out (L : Level.{u+1, u+1}) (w : L.World) (iso : ℕ ≃o L.Pt w) (D : L.Pat → Data) (sz : ∀ p, L.size p = (D p).1)
    (cp : ∀ p (ρ : Fin (L.size p) → ℕ), L.Copy p w (iso ∘ ρ) ↔ StrictMono ρ ∧ Ext (rel (D p)) (ρ ∘ Fin.cast (sz p).symm))
    (q : L.Pat) (hq : D q = stepD) : ¬ L.Types := by
  intro h
  have m : StrictMono (![0, 2, 3] : Fin 3 → ℕ) := by decide
  obtain ⟨p, e, hp, H⟩ := h w 3 (iso ∘ (![0, 2, 3] : Fin 3 → ℕ)) (by omega) (iso.strictMono.comp m)
  have e' : (D p).1 = 3 := (sz p).symm.trans e
  have E := ((cp p ((![0, 2, 3] : Fin 3 → ℕ) ∘ Fin.cast e)).mp hp).2
  -- 0, 1, 2 is a copy of p
  have h1 : L.Copy p w ((iso ∘ fun i : Fin 3 => i.val) ∘ Fin.cast e) := by
    exact (cp p ((fun i : Fin 3 => i.val) ∘ Fin.cast e)).mpr ⟨Fin.val_strictMono.comp (Fin.cast_strictMono e), ext_023' e' E⟩
  have sq : L.size q = 3 := (sz q).trans (congrArg Prod.fst hq)
  have S := H w _ h1 q (Fin.cast sq)
  have a := (cp q ((![0, 2, 3] : Fin 3 → ℕ) ∘ Fin.cast sq))
  have b := (cp q ((fun i : Fin 3 => i.val) ∘ Fin.cast sq))
  have h2 : L.Copy q w ((iso ∘ fun i : Fin 3 => i.val) ∘ Fin.cast sq) := by
    refine b.mpr ⟨Fin.val_strictMono.comp (Fin.cast_strictMono sq), ?_⟩
    have := step_012
    generalize sz q = t
    generalize D q = d at hq t
    subst hq; exact this
  have h3 := (a.mp (S.mpr h2)).2
  refine step_023 ?_
  generalize sz q = t at h3
  generalize D q = d at hq t h3
  subst hq; exact h3

/-- **`closedMovers` does not meet B.** -/
theorem closedMovers_not_types : ¬ (closedMovers.{u}).Types :=
  movers_out closedMovers om natIso (fun p => p.1) (fun _ => rfl)
    (fun _ ρ => and_congr (strict_iso natIso ρ) (ext_iso natIso _ ρ))
    ⟨stepD, ((MainBenchCont.closed_om stepD).mpr step_012).1⟩ rfl

theorem allMovers_not_types : ¬ (allMovers.{u}).Types :=
  movers_out allMovers om natIso (fun p => p) (fun _ => rfl)
    (fun _ ρ => and_congr (strict_iso natIso ρ) (ext_iso natIso _ ρ)) stepD rfl

theorem oneMover_not_types : ¬ (oneMover.{u}).Types :=
  movers_out oneMover om natIso single (fun _ => rfl)
    (fun _ ρ => and_congr (strict_iso natIso ρ) (ext_iso natIso _ ρ)) (3, [(0, 1), (1, 2)]) rfl

end

/-! ### Any relation on ℕ, with patterns that hold for 0, …, m-1 -/

section
open MainBenchCont
variable (R : ℕ → ℕ → Prop) [DecidableRel R] (h : PrimrecRel R)

theorem filled_few : (filledLevel R h).Few := by
  refine Level.OfLang.few (S := ⟨Bool, fun _ => 2⟩) ⟨fun _ s (y : Fin 2 → ℕ) => if s then y 0 < y 1 else R (y 0) (y 1), fun _ => True,
    fun p s (y : Fin 2 → Fin p.1.1) => if s then y 0 < y 1 else (((y 0).val, (y 1).val), true) ∈ p.1.2,
    fun p s (y : Fin 2 → Fin p.1.1) => if s then False else (((y 0).val, (y 1).val), false) ∈ p.1.2, fun p w c => ?_⟩
  constructor
  · rintro ⟨m, H⟩
    refine ⟨trivial, fun s y => ?_⟩
    cases s
    · exact ⟨fun k => of_decide_eq_true (H _ k (y (0 : Fin 2)).2 (y (1 : Fin 2)).2), fun k => of_decide_eq_false (H _ k (y (0 : Fin 2)).2 (y (1 : Fin 2)).2)⟩
    · exact ⟨fun k => m k, fun k => k.elim⟩
  · rintro ⟨-, H⟩
    refine ⟨fun i j l => (H true (![i, j] : Fin 2 → Fin p.1.1)).1 l, ?_⟩
    rintro ⟨⟨i, j⟩, t⟩ hf a b
    have := H false (![⟨i, a⟩, ⟨j, b⟩] : Fin 2 → Fin p.1.1)
    cases t
    · exact decide_eq_false (this.2 hf)
    · exact decide_eq_true (this.1 hf)

/-- **`filledLevel R` meets B only if R is the same for all pairs x < y.** -/
theorem filled_types (H : (filledLevel R h).Types) {x y : ℕ} (l : x < y) : (R x y ↔ R 0 1) ∧ (R y x ↔ R 1 0) ∧ (R x x ↔ R 0 0) := by
  obtain ⟨p, e, hp, S⟩ := H () 2 (![x, y] : Fin 2 → ℕ) two_pos
    (by intro i j k; fin_cases i <;> fin_cases j <;> first | exact l | exact absurd k (by decide))
  let q : (filledLevel R h).Pat := ⟨(2, [((0, 1), decide (R 0 1)), ((1, 0), decide (R 1 0)), ((0, 0), decide (R 0 0))]), by
    intro f hf _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> rfl⟩
  have h1 : (filledLevel R h).Copy p () ((fun i : Fin 2 => i.val) ∘ Fin.cast e) := ⟨Fin.val_strictMono.comp (Fin.cast_strictMono e), p.2⟩
  have h2 : (filledLevel R h).Copy q () ((fun i : Fin 2 => i.val) ∘ id) := ⟨Fin.val_strictMono, q.2⟩
  obtain ⟨-, F⟩ := (S () _ h1 q id).mpr h2
  have f1 := F ((0, 1), decide (R 0 1)) (by simp [q]) two_pos one_lt_two
  have f2 := F ((1, 0), decide (R 1 0)) (by simp [q]) one_lt_two two_pos
  have f3 := F ((0, 0), decide (R 0 0)) (by simp [q]) two_pos two_pos
  exact ⟨by simpa using f1, by simpa using f2, by simpa using f3⟩

/-- C is met without reason: the pattern with no facts is always there. -/
theorem filled_omit : (filledLevel R h).Omit := by
  intro p k s _ hs
  exact ⟨⟨(k, []), fun f hf => by simp at hf⟩, rfl, fun w c hc => ⟨hc.1.comp hs, fun f hf => by simp at hf⟩⟩

end

/-! ### Decomposed names and charts -/

section
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp

/-- **The level of decomposed names does not meet F.** The proof is that of `decomp_not_lang`. -/
theorem decomp_not_few : ¬ (decomp.{u, v}).Few := by
  obtain ⟨w⟩ := iterate_nonempty.{u, v}
  intro H
  let c (j : ℕ) : Fin 2 → (plus w.reg w.unc).Iter w.I := ![pt w.reg w.unc [(none, [])], pt w.reg w.unc [(none, [j])]]
  have inC (j : ℕ) : {c j} ∈ (decomp.{u, v}).copySets w 2 :=
    ⟨powD j, rfl, Set.ext fun x => (powD_copy j w x).symm⟩
  refine Set.infinite_of_injective_forall_mem (f := fun j => ({c j} : Set _)) (fun i j e => ?_) inC (H.world w 2)
  have : c i 1 = c j 1 := congrFun (Set.singleton_injective e) 1
  have := (pt_eq_iff w.reg w.unc _ _).mp this
  have : ([(none, [i])] : Tm w.I) = [(none, [j])] := this
  simpa using this

/-- The charts have no pattern with one point. -/
theorem charts_not_types (K : TrackA.Raw.Pat → Prop) (E : (ℕ → ℕ) → Prop) : ¬ (charts K E).Types := by
  intro h
  obtain ⟨P, e, -⟩ := h () 1 (fun _ => (0 : ℕ)) one_pos (Subsingleton.strictMono _)
  have e : P.length + 2 = 1 := e
  omega

end

/-! ### Order and a computable set -/

/-- ℕ with the order and one colour: a pattern is a word, and a copy is an increasing tuple with these colours. -/
abbrev col (c : ℕ → Bool) : Level.{0, 0} where
  Pat := List Bool
  size s := s.length
  size_comp := Computable.list_length
  World := Unit
  Pt _ := ℕ
  Copy s _ x := StrictMono x ∧ ∀ i, c (x i) = s.get i
  Emb _ _ g := StrictMono g ∧ ∀ n, c (g n) = c n

section
variable {c : ℕ → Bool} (inf : ∀ b n, ∃ m, n ≤ m ∧ c m = b)

/-- The next number with the colour. -/
def nx (n : ℕ × Bool) : ℕ := Nat.find (inf n.2 n.1)

theorem nx_comp (hc : Computable c) : Computable (nx inf) := by
  have : Partrec fun n : ℕ × Bool => Nat.rfind fun m => Part.some (decide (n.1 ≤ m) && (c m == n.2)) := by
    refine Partrec.rfind (Computable.partrec (Primrec.and.to_comp.comp ?_ ?_))
    · exact (Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp
    · exact (Primrec.beq (α := Bool)).to_comp.comp (hc.comp Computable.snd) (Computable.snd.comp Computable.fst)
  refine this.of_eq fun n => Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_, fun {m} hm => ?_⟩)
  · have s := Nat.find_spec (inf n.2 n.1)
    rw [Part.mem_some_iff]
    symm
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true s.1, beq_iff_eq.mpr s.2⟩
  · have := Nat.find_min (inf n.2 n.1) hm
    simp only [Part.mem_some_iff]
    symm
    rw [Bool.and_eq_false_iff]
    by_cases k : n.1 ≤ m
    · exact .inr (by simpa using fun e => this ⟨k, e⟩)
    · exact .inl (by simpa using k)

/-- One place after the other, by a function f. -/
def stp (f : ℕ × Bool → ℕ) (s : List Bool) : ℕ → ℕ
  | 0 => f (0, s.getD 0 false)
  | i+1 => f (stp f s i + 1, s.getD (i+1) false)

theorem getD_comp : Computable fun p : List Bool × ℕ => p.1.getD p.2 false := (Primrec.list_getD false).to_comp

theorem stp_comp {f : ℕ × Bool → ℕ} (hf : Computable f) : Computable fun p : List Bool × ℕ => stp f p.1 p.2 := by
  have a : Computable fun p : List Bool × ℕ => f (0, p.1.getD 0 false) :=
    hf.comp ((Computable.const 0).pair (getD_comp.comp (Computable.fst.pair (Computable.const 0))))
  have b0 : Primrec fun q : (List Bool × ℕ) × ℕ × ℕ => q.2.1 + 1 := Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
  have b1 : Computable fun q : (List Bool × ℕ) × ℕ × ℕ => q.1.1.getD (q.2.1 + 1) false :=
    ((Primrec.list_getD false).comp (Primrec.fst.comp Primrec.fst) b0).to_comp
  have b2 : Computable fun q : (List Bool × ℕ) × ℕ × ℕ => q.2.2 + 1 := Computable.succ.comp (Computable.snd.comp Computable.snd)
  have b : Computable₂ fun (p : List Bool × ℕ) (y : ℕ × ℕ) => f (y.2 + 1, p.1.getD (y.1+1) false) := (hf.comp (b2.pair b1)).to₂
  have e (s : List Bool) (i : ℕ) : stp f s i = Nat.rec (motive := fun _ => ℕ) (f (0, s.getD 0 false)) (fun j r => f (r + 1, s.getD (j+1) false)) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [stp, ih]
  exact (Computable.nat_rec Computable.snd a b).of_eq fun p => (e p.1 p.2).symm

/-- The places of the least copy. -/
def grd (s : List Bool) : ℕ → ℕ := stp (nx inf) s

theorem grd_comp (hc : Computable c) : Computable fun p : List Bool × ℕ => grd inf p.1 p.2 := stp_comp (nx_comp inf hc)

theorem grd_mono (s : List Bool) : StrictMono (grd inf s) :=
  strictMono_nat_of_lt_succ fun i => (Nat.find_spec (inf (s.getD (i+1) false) (grd inf s i + 1))).1

theorem grd_col (s : List Bool) (i : ℕ) : c (grd inf s i) = s.getD i false := by
  cases i with
  | zero => exact (Nat.find_spec (inf (s.getD 0 false) 0)).2
  | succ i => exact (Nat.find_spec (inf (s.getD (i+1) false) (grd inf s i + 1))).2

theorem grd_least (s : List Bool) : (col c).LeastCopy s () fun i => grd inf s i.val := by
  refine ⟨⟨(grd_mono inf s).comp Fin.val_strictMono, fun i => (grd_col inf s i.val).trans (by simp)⟩, fun d hd => ?_⟩
  have key : ∀ i (hi : i < s.length), grd inf s i ≤ d ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => exact fun hi => Nat.find_min' _ ⟨Nat.zero_le _, by rw [hd.2]; simp [hi]⟩
    | succ i ih =>
      intro hi
      refine Nat.find_min' _ ⟨(ih (by omega)).trans_lt (hd.1 (show (⟨i, by omega⟩ : Fin s.length) < ⟨i+1, hi⟩ from Nat.lt_succ_self i)), ?_⟩
      rw [hd.2]; simp [hi]
  exact fun i => key i.val i.2

include inf in
/-- **Order and any computable set of numbers passes the test**, if the set and its complement are infinite. -/
theorem col_passes (hc : Computable c) : (col c).Passes := by
  have g := grd_comp inf hc
  refine Level.passes_of (fun _ => computablePred_of (Computable.const true) fun s => iff_of_true rfl ⟨_, (grd_least inf s).1⟩)
    ⟨fun n => decide (grd inf n.1.1 n.1.2 ≤ grd inf n.2.1 n.2.2), ?_, fun _ s t _ _ => ⟨_, _, grd_least inf s, grd_least inf t, fun i j => decide_eq_true_iff⟩⟩
    fun _ _ f => ⟨fun G => ⟨fun x y l => ?_, fun n => ?_⟩, fun G s x hx => ⟨G.1.comp hx.1, fun i => (G.2 _).trans (hx.2 i)⟩⟩
  · exact Primrec.nat_le.decide.to_comp.comp (g.comp Computable.fst) (g.comp Computable.snd)
  · exact (G [c x, c y] (![x, y] : Fin 2 → ℕ) ⟨by intro i j k; fin_cases i <;> fin_cases j <;> simp_all, fun i => by fin_cases i <;> rfl⟩).1
      (show (0 : Fin 2) < 1 by decide)
  · exact (G [c n] (fun _ => n) ⟨Subsingleton.strictMono (α := Fin 1) _, fun i => by fin_cases i; rfl⟩).2 (0 : Fin 1)

theorem strict_cast {X : Type*} [Preorder X] {n m : ℕ} (e : n = m) {y : Fin m → X} (h : StrictMono (y ∘ Fin.cast e)) : StrictMono y := by
  subst e; exact h

theorem col_types (c : ℕ → Bool) : (col c).Types := by
  intro w n x _ hx
  refine ⟨List.ofFn fun i => c (x i), List.length_ofFn, ⟨hx.comp (Fin.cast_strictMono _), fun i => by simp only [Function.comp, List.get_ofFn]⟩, fun w' y hy q s => ?_⟩
  have m : StrictMono y := strict_cast _ hy.1
  have k (i : Fin n) : c (x i) = c (y i) := by
    have := hy.2 (Fin.cast (List.length_ofFn (f := fun i => c (x i))).symm i)
    simp only [Function.comp, List.get_ofFn] at this
    exact this.symm
  refine and_congr (forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => hx.lt_iff_lt.trans m.lt_iff_lt.symm) ?_
  exact forall_congr' fun i => by simp only [Function.comp, k]

theorem col_few (c : ℕ → Bool) : (col c).Few := by
  intro n
  refine (Set.finite_range fun (s : Fin n → Bool) (_ : Unit) => {x : Fin n → ℕ | StrictMono x ∧ ∀ i, c (x i) = s i}).subset ?_
  rintro C ⟨p, e, rfl⟩
  have e : p.length = n := e
  subst e
  exact ⟨p.get, rfl⟩

end

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.closedMovers_not_types
#print axioms LogicUnity.CrossRepo.MainBench.allMovers_not_types
#print axioms LogicUnity.CrossRepo.MainBench.oneMover_not_types
#print axioms LogicUnity.CrossRepo.MainBench.filled_few
#print axioms LogicUnity.CrossRepo.MainBench.filled_types
#print axioms LogicUnity.CrossRepo.MainBench.filled_omit
#print axioms LogicUnity.CrossRepo.MainBench.decomp_not_few
#print axioms LogicUnity.CrossRepo.MainBench.charts_not_types
#print axioms LogicUnity.CrossRepo.MainBench.col_passes
#print axioms LogicUnity.CrossRepo.MainBench.col_types
#print axioms LogicUnity.CrossRepo.MainBench.col_few
