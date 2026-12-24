import LogicUnity.CrossRepo.RoadWeakBaseFiniteTermsMap
import LogicUnity.CrossRepo.RoadWeakBaseKcnSen
import Mathlib.Combinatorics.Compactness

/-!
# WEAK BASE: the finite form of Kruskal's theorem for terms with symbols of 1 and 3 places, and the system with variables for sets

`T3`: the terms over a constant c, g (one place), f (three places). `T3.Le`: embedding, where the places are kept. `T3.size`: the number of symbols.

* **`ftmSent`**: for every k there is n such that among any n terms t_0, …, t_(n-1), t_i with at most k + i symbols, some t_i is embedded in a later t_j. A sentence without a set variable (`ar_ftm`). **`ftm_std`**: what it says on ℕ, about `T3`. **`ftm_nat`, `ftmSent_nat`**: it is true, by compactness from `gfSent`; no bound for n. `ftcSent`: the same for the terms over c and f.
* **`ftm_u2_prv`**: **RCA₀ derives `ftmSent ⟹ u2Sent`**: the usual system with variables for sets, comprehension for formulas without quantifiers over sets and induction for all formulas does not derive ⊥. `ftm_s_prv`: the same for S.
* **`ftc_pa_prv`, `ftc_pat_prv`**: RCA₀ derives that already `ftcSent` implies that the usual Peano arithmetic does not derive ⊥, and that PAT has no derivation of the empty sequent. `ftm_ftc_prv`: `ftmSent ⟹ ftcSent`.

Not claimed: that one of the sentences is not provable in one of the systems; a converse; a bound for n.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ftm
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 Ktc Kcn
open LogicUnity.CrossRepo.WeakBase.Fnf (Af AfF paArSent aPa ar_pa)
open LogicUnity.CrossRepo.WeakBase.Gtz (Ar patArSent aPat ar_pat)

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

/-! ### The formulas -/

open Classical in
def dSy : AfF (n := 1) (k := 0) fun 𝔐 _ v _ => sy (v 0) :=
  .reco (fun _ _ G t => if t = node (lb t) (t1 t) (t2 t) (t3 t) then (if lb t = 1 + 1 + 1 then 1 + G (t3 t) else 1 + G (t1 t) + G (t2 t) + G (t3 t)) else 1) (by afr) (fun _ _ => fn_sy)
    (fun _ _ t => sy_def t) fun _ _ G G' t h => by
      by_cases b : t = node (lb t) (t1 t) (t2 t) (t3 t)
      · have e : t ≠ 0 := by rw [b]; exact node_ne _ _ _ _
        rw [h _ (t1_lt e), h _ (t2_lt e), h _ (t3_lt e)]
      · rw [if_neg b, if_neg b]
/-- A class of terms, from a formula for its symbols. -/
def dCxA {A : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (hA : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], Sig0 𝔐 fun v : Fin 1 → 𝔐.N => A 𝔐 (v 0))
    (a : Af (n := 1) (k := 0) fun 𝔐 _ v _ => A 𝔐 (v 0)) : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Cx (A 𝔐) All (v 0) :=
  .reco (fun 𝔐 _ R t => t = atom (1 + 1) ∨ (t = node (lb t) (t1 t) (t2 t) (t3 t) ∧ A 𝔐 (lb t) ∧ ((lb t = 0 ∧ t3 t = atom (1 + 1)) ∨ (lb t = 1 ∧ t3 t = atom (1 + 1) ∧ (0 : 𝔐.N) = 0) ∨ lb t = 1 + 1 ∨ (lb t = 1 + 1 + 1 ∧ t1 t = atom (1 + 1) ∧ t2 t = atom (1 + 1))) ∧
      R (t1 t) ∧ R (t2 t) ∧ R (t3 t))) (by afr [a.ap1])
    (fun 𝔐 _ => sig_cx (hA 𝔐) sig_all) (fun 𝔐 _ t => (cx_iff (hA 𝔐) sig_all).trans (by simp only [Shp, All, cc])) fun 𝔐 _ R R' t h => by
      by_cases e : t = 0
      · subst e; simp [atom, fun j x y z : 𝔐.N => (node_ne (j := j) (x := x) (y := y) (z := z)).symm, (cons_ne _ _).symm]
      · rw [h _ (t1_lt e), h _ (t2_lt e), h _ (t3_lt e)]
def dTgfA : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Tgf (v 0 : 𝔐.N) := dCxA (A := fun _ _ => GF) (fun _ _ => sig_gf) (by unfold GF; afr)
def dTcfA : Af (n := 1) (k := 0) fun 𝔐 _ v _ => Tcf (v 0 : 𝔐.N) := dCxA (A := fun _ _ => F3) (fun _ _ => sig_f3) (by unfold F3; afr)
/-- The finite form for a class with a formula. -/
def aFin {C : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], 𝔐.N → Prop} (c : Af (n := 1) (k := 0) fun 𝔐 _ v _ => C 𝔐 (v 0)) : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Fin3 (C 𝔐) :=
  .all (R := fun 𝔐 _ _ k _ => ∃ n : 𝔐.N, ∀ s : 𝔐.N, (∀ i, i < n → C 𝔐 (ent s i) ∧ sy (ent s i) ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Emb (ent s i) (ent s j))
    (.ex (R := fun 𝔐 _ v n _ => ∀ s : 𝔐.N, (∀ i, i < n → C 𝔐 (ent s i) ∧ sy (ent s i) ≤ v 0 + i) → ∃ i j, i < j ∧ j < n ∧ Emb (ent s i) (ent s j))
      (.all (R := fun 𝔐 _ v s _ => (∀ i, i < v 0 → C 𝔐 (ent s i) ∧ sy (ent s i) ≤ v 1 + i) → ∃ i j, i < j ∧ j < v 0 ∧ Emb (ent s i) (ent s j))
        (.imp (.all (R := fun 𝔐 _ v i _ => i < v 1 → C 𝔐 (ent (v 0) i) ∧ sy (ent (v 0) i) ≤ v 2 + i)
            (.imp (.ltF (.var 0) (.var 2)) (.and (.ap1 (P := fun 𝔐 _ U => C 𝔐 U) c (.ent (.var 1) (.var 0)))
              (.leF (.app1 (F := fun _ _ U => sy U) dSy (.ent (.var 1) (.var 0))) (.add (.var 3) (.var 0))))))
          (.ex (R := fun 𝔐 _ v i _ => ∃ j, i < j ∧ j < v 1 ∧ Emb (ent (v 0) i) (ent (v 0) j)) (.ex (R := fun 𝔐 _ v j _ => v 0 < j ∧ j < v 2 ∧ Emb (ent (v 1) (v 0)) (ent (v 1) j))
            (.and (.ltF (.var 1) (.var 0)) (.and (.ltF (.var 0) (.var 3)) (.ap2 (P := fun _ _ U V => Emb U V) Fnf.Num.dEmb (.ent (.var 2) (.var 1)) (.ent (.var 2) (.var 0))))))))))

/-! ### The sentences -/

def aFtm : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Fin3 (𝔐 := 𝔐) Tgf := aFin (C := fun _ _ => Tgf) dTgfA
def aFtc : Af (n := 0) (k := 0) fun 𝔐 _ _ _ => Fin3 (𝔐 := 𝔐) Tcf := aFin (C := fun _ _ => Tcf) dTcfA
/-- **The finite form for the terms over a constant c, g with one place and f with three places**, with at most k + i symbols for the term number i. -/
def ftmSent : Sentence := aFtm.φ
/-- The same for the terms over c and f. -/
def ftcSent : Sentence := aFtc.φ
/-- **The two sentences have no set variable, free or bound.** -/
theorem ar_ftm : Ar ftmSent = true ∧ Ar ftcSent = true := ⟨aFtm.ar, aFtc.ar⟩
/-- What the two sentences say in a model of RCA₀. -/
theorem tru_ftmSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ftmSent ↔ Fin3 (𝔐 := 𝔐) Tgf := aFtm.df.tru_iff 𝔐
theorem tru_ftcSent (𝔐 : Model.{0}) [RCA0 𝔐] : Tru 𝔐 ftcSent ↔ Fin3 (𝔐 := 𝔐) Tcf := aFtc.df.tru_iff 𝔐

/-- **RCA₀ derives: the finite form for the terms over c, g, f implies that the usual system with variables for sets, comprehension for formulas without quantifiers over sets and induction for all formulas does not derive ⊥.** -/
theorem ftm_u2_prv : Prv RCA (ftmSent ⟹ Gts.Hil.u2Sent) := Uni.prv_imp aFtm.df Gts.Hil.dU2 fun _ _ w ⟨_, hd, b⟩ => s_of_fin w (Gts.Hil.hder_bot hd b)
theorem ftm_s_prv : Prv RCA (ftmSent ⟹ Gts.sSent) := Uni.prv_imp aFtm.df Gts.dSno fun _ _ => s_of_fin
theorem ftm_ftc_prv : Prv RCA (ftmSent ⟹ ftcSent) := Uni.prv_imp aFtm.df aFtc.df fun _ _ w => w.mono fun _ => tcf_tgf
/-- **RCA₀ derives: the finite form for the terms over c and f implies that the usual Peano arithmetic does not derive ⊥.** -/
theorem ftc_pa_prv : Prv RCA (ftcSent ⟹ paArSent) := Uni.prv_imp aFtc.df aPa.df fun _ _ w ⟨_, hd, b⟩ => pat_of_fin w (Gtz.Hil.hder_bot hd b)
theorem ftc_pat_prv : Prv RCA (ftcSent ⟹ patArSent) := Uni.prv_imp aFtc.df aPat fun _ _ => pat_of_fin
theorem ftm_pa_prv : Prv RCA (ftmSent ⟹ paArSent) := Uni.prv_imp aFtm.df aPa.df fun _ _ w ⟨_, hd, b⟩ => pat_of_fin (w.mono fun _ => tcf_tgf) (Gtz.Hil.hder_bot hd b)
theorem ftm_pat_prv : Prv RCA (ftmSent ⟹ patArSent) := Uni.prv_imp aFtm.df aPat fun _ _ w => pat_of_fin (w.mono fun _ => tcf_tgf)
/-- No set variable occurs in the implications to PAT and to Peano arithmetic. -/
theorem ar_imp : Ar (ftmSent ⟹ ftcSent) = true ∧ Ar (ftcSent ⟹ paArSent) = true ∧ Ar (ftcSent ⟹ patArSent) = true :=
  ⟨Af.ar2 ar_ftm.1 ar_ftm.2, Af.ar2 ar_ftm.2 ar_pa, Af.ar2 ar_ftm.2 ar_pat⟩
end

/-! ### On ℕ -/

/-- **The terms over a constant c, g with one place and f with three places.** -/
inductive T3
  | c
  | g (x : T3)
  | f (x y z : T3)
namespace T3
/-- **Embedding**: s goes into an argument of t, or s and t begin with the same symbol and the arguments are embedded place by place. -/
inductive Le : T3 → T3 → Prop
  | c : Le c c
  | g {x x'} : Le x x' → Le (g x) (g x')
  | f {x y z x' y' z'} : Le x x' → Le y y' → Le z z' → Le (f x y z) (f x' y' z')
  | g1 {s x} : Le s x → Le s (g x)
  | f1 {s x y z} : Le s x → Le s (f x y z)
  | f2 {s x y z} : Le s y → Le s (f x y z)
  | f3 {s x y z} : Le s z → Le s (f x y z)
/-- **The number of symbols.** -/
def size : T3 → ℕ
  | c => 1
  | g x => 1 + size x
  | f x y z => 1 + size x + size y + size z
/-- g does not occur. -/
def NoG : T3 → Prop
  | c => True
  | g _ => False
  | f x y z => NoG x ∧ NoG y ∧ NoG z
open LogicUnity.CrossRepo.WeakBase.Uni (KTm)
def toK : T3 → KTm
  | c => .c
  | g x => .g (toK x)
  | f x y z => .f (toK x) (toK y) (toK z)
theorem toK_ok (t : T3) : (toK t).NoHK := by induction t with
  | c => trivial
  | g _ a => exact a
  | f _ _ _ a b d => exact ⟨a, b, d⟩
theorem toK_onto : ∀ s : KTm, s.NoHK → ∃ t, toK t = s
  | .c, _ => ⟨.c, rfl⟩
  | .g x, h => by obtain ⟨t, rfl⟩ := toK_onto x h; exact ⟨.g t, rfl⟩
  | .f x y z, h => by obtain ⟨t, rfl⟩ := toK_onto x h.1; obtain ⟨u, rfl⟩ := toK_onto y h.2.1; obtain ⟨v, rfl⟩ := toK_onto z h.2.2; exact ⟨.f t u v, rfl⟩
theorem le_toK {s t : T3} : KTm.Le (toK s) (toK t) ↔ Le s t := by
  constructor
  · intro h
    induction t generalizing s with
    | c => cases s <;> cases h; exact .c
    | g x a => cases h' : s <;> subst h' <;> cases h <;> first | (rename_i h; exact .g (a h)) | (rename_i h; exact .g1 (a h))
    | f x y z a b d =>
      cases h' : s <;> subst h' <;> cases h <;> first | (rename_i h1 h2 h3; exact .f (a h1) (b h2) (d h3)) | (rename_i h; exact .f1 (a h)) | (rename_i h; exact .f2 (b h)) | (rename_i h; exact .f3 (d h))
  · intro h; induction h with
    | c => exact .c
    | g _ a => exact .g a
    | f _ _ _ a b d => exact .f a b d
    | g1 _ a => exact .g1 a
    | f1 _ a => exact .f1 a
    | f2 _ a => exact .f2 a
    | f3 _ a => exact .f3 a
/-- The code of a term. -/
def cod (t : T3) : standard.N := (toK t).cod
theorem tgf_cod (t : standard.N) : Tgf t ↔ ∃ s : T3, s.cod = t :=
  (Uni.tgf_std t).trans ⟨fun ⟨s, h, e⟩ => by obtain ⟨u, rfl⟩ := toK_onto s h; exact ⟨u, e⟩, fun ⟨s, e⟩ => ⟨_, toK_ok s, e⟩⟩
theorem emb_cod {s t : T3} : Emb s.cod t.cod ↔ Le s t := Uni.le_std.trans le_toK
theorem sy_cod (t : T3) : sy t.cod = Std.nn t.size := by
  induction t with
  | c => exact sy_cc (𝔐 := standard)
  | g x a => exact (sy_gg (𝔐 := standard)).trans (by rw [show sy (toK x).cod = Std.nn x.size from a]; rfl)
  | f x y z a b d => exact (sy_ff (𝔐 := standard)).trans (by rw [show sy (toK x).cod = Std.nn x.size from a, show sy (toK y).cod = Std.nn y.size from b, show sy (toK z).cod = Std.nn z.size from d]; rfl)
theorem fin_size (m : ℕ) : {t : T3 | t.size ≤ m}.Finite := by
  induction m with
  | zero => exact Set.finite_empty.subset fun t h => by cases t <;> simp [size] at h
  | succ m ih =>
    refine ((Set.finite_singleton c).union ((ih.image g).union ((ih.prod (ih.prod ih)).image fun p => f p.1 p.2.1 p.2.2))).subset ?_
    rintro (_ | x | ⟨x, y, z⟩) h
    · exact .inl rfl
    · exact .inr (.inl ⟨x, by simp only [size, Set.mem_setOf_eq] at h ⊢; omega, rfl⟩)
    · refine .inr (.inr ⟨(x, y, z), ⟨?_, ?_, ?_⟩, rfl⟩) <;> simp only [size, Set.mem_setOf_eq] at h ⊢ <;> omega
/-- Kruskal's theorem for these terms, on ℕ. -/
theorem good (s : ℕ → T3) : ∃ i j, i < j ∧ Le (s i) (s j) := by
  obtain ⟨i, j, l, h⟩ := Uni.gf_std.mp Uni.gfSent_nat (fun n => toK (s n)) fun n => toK_ok _
  exact ⟨i, j, l, le_toK.mp h⟩
/-- **The finite form with any bound B on the number of symbols.** No bound for n. -/
theorem finite_form (B : ℕ → ℕ) : ∃ n : ℕ, ∀ t : ℕ → T3, (∀ i, i < n → (t i).size ≤ B i) → ∃ i j, i < j ∧ j < n ∧ Le (t i) (t j) := by
  classical
  by_contra r
  push Not at r
  let A (i : ℕ) := {t : T3 // t.size ≤ B i}
  have fin (i : ℕ) : Finite (A i) := fin_size (B i)
  have d (i : ℕ) : A i := by
    choose f h _ using r (i + 1)
    exact ⟨f i, h i (Nat.lt_succ_self i)⟩
  have p (s : Finset ℕ) : ∃ f : (i : ℕ) → A i, ∀ i ∈ s, ∀ j ∈ s, i < j → ¬ Le (f i).1 (f j).1 := by
    obtain ⟨f, l, a⟩ := r (s.sup id + 1)
    refine ⟨fun i => if h : i < s.sup id + 1 then ⟨f i, l i h⟩ else d i, fun i _ j hj ij => ?_⟩
    have b : j < s.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
    simp only [dif_pos (ij.trans b), dif_pos b]
    exact a i j ij b
  choose f u using p
  obtain ⟨g, a⟩ := Finset.rado_selection f
  obtain ⟨i, j, h, t⟩ := good fun i => (g i).1
  obtain ⟨s, l, b⟩ := a {i, j}
  rw [b i (by simp), b j (by simp)] at t
  exact u s i (l (by simp)) j (l (by simp)) h t
end T3
open T3

/-- **What `ftmSent` says on ℕ**: for every k there is n such that among any n terms, the i-th with at most k + i symbols, an earlier one is embedded in a later one. -/
theorem ftm_std : Tru standard ftmSent ↔ ∀ k : ℕ, ∃ n : ℕ, ∀ t : ℕ → T3, (∀ i, i < n → (t i).size ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Le (t i) (t j) := by
  classical
  rw [tru_ftmSent]
  refine forall_congr' fun k => exists_congr fun n => ⟨fun h t ht => ?_, fun h s hs => ?_⟩
  · obtain ⟨-, -, val⟩ := mkS_spec (𝔐 := standard) (g := fun i => (t i).cod) (Std.fn_all fun i => (t i).cod) n
    obtain ⟨i, j, l, l', e⟩ := h (mkS (𝔐 := standard) n fun i => (t i).cod) fun i hi => by
      rw [val i hi]; exact ⟨(tgf_cod _).mpr ⟨_, rfl⟩, by rw [sy_cod]; exact Std.nn_le.mpr (ht i hi)⟩
    rw [val i (l.trans l'), val j l'] at e
    exact ⟨i, j, l, l', emb_cod.mp e⟩
  · have c (i : ℕ) : ∃ t : T3, i < n → t.cod = ent (𝔐 := standard) s i := by
      by_cases hi : i < n
      · obtain ⟨t, e⟩ := (tgf_cod _).mp (hs i hi).1; exact ⟨t, fun _ => e⟩
      · exact ⟨.c, fun h => absurd h hi⟩
    choose t e using c
    obtain ⟨i, j, l, l', r⟩ := h t fun i hi => by
      have := (hs i hi).2
      rw [← e i hi, sy_cod] at this; exact Std.nn_le.mp this
    exact ⟨i, j, l, l', by rw [← e i (l.trans l'), ← e j l']; exact emb_cod.mpr r⟩
/-- **The finite form for terms is true**, for the inductive terms. No bound for n. -/
theorem ftm_nat (k : ℕ) : ∃ n : ℕ, ∀ t : ℕ → T3, (∀ i, i < n → (t i).size ≤ k + i) → ∃ i j, i < j ∧ j < n ∧ Le (t i) (t j) := finite_form fun i => k + i
/-- **`ftmSent` and `ftcSent` are true on ℕ.** -/
theorem ftmSent_nat : Tru standard ftmSent := ftm_std.mpr ftm_nat
theorem ftcSent_nat : Tru standard ftcSent := (tru_ftcSent _).mpr (((tru_ftmSent _).mp ftmSent_nat).mono fun _ => tcf_tgf)
end LogicUnity.CrossRepo.WeakBase.Ftm
