import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldName

/-!
# A function with values below ω is constant almost everywhere

`omega_lt`: ω < κ if V is normal at κ and δ. `press_all`: a function of finitely many variables with values below a fixed point w of κ is constant almost everywhere.
`lg_omega`: if for almost all s there is a natural number m with P(F(s), m), then one m is right for almost all s. P has to be definable over the levels.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel
open PlainMeas.Jh (hi_L Nice DFn df_exOp df_mem df_eq)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {n k : ℕ}

/-- A relation with other variables. -/
theorem dl_re {X : Set ZFSet.{u}} {R : (Fin (k+1) → ZFSet.{u}) → Prop} (h : Dl V X (k+1) fun v => R fun i => (v i).1) {m : ℕ} (ρ : Fin k → Fin m) (j : Fin m) :
    Dl V X m fun v => R (Fin.snoc (fun i => (v (ρ i)).1) (v j).1) := by
  refine (h.rename (Fin.snoc ρ j : Fin (k+1) → Fin m)).congr fun v => iff_of_eq (congrArg R (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.snoc_last, Function.comp_apply]
  · simp only [Fin.snoc_castSucc, Function.comp_apply]

section Press
variable (hL : Lims (typeLT A)) (H : NormalAt V (place c) (typeLT A))
include hL H

theorem big_pt {X : Set (Iio c)} (h : X ∈ dfil hL H) (a : Iio c) : ∃ x ∈ X, a < x := by
  haveI := dfil_neBot hL H
  exact Filter.nonempty_of_mem (Filter.inter_mem h (tail_dfil hL H a))

/-- **ω < κ.** -/
theorem omega_lt : ω < place c := by
  classical
  by_contra c'
  have c' := not_lt.mp c'
  -- the predecessor
  have pr (x : Iio c) : ∃ y : Iio c, (place y.1 < place x.1 ∧ place x.1 = Order.succ (place y.1)) ∨ (place x.1 = 0 ∧ y = x) := by
    obtain ⟨m, hm⟩ := lt_omega0.mp ((place_lt.mpr x.2).trans_le c')
    cases m with
    | zero => exact ⟨x, .inr ⟨by simpa using hm, rfl⟩⟩
    | succ m =>
      have l : (m : Ordinal.{u}) < place x.1 := by rw [hm]; exact_mod_cast Nat.lt_succ_self m
      obtain ⟨y, hy⟩ := below (l.trans (place_lt.mpr x.2))
      refine ⟨y, .inl ⟨by rw [hy]; exact l, ?_⟩⟩
      rw [hy, hm]; simp
  choose f hf using pr
  have lx (x : Iio c) : place x.1 < Order.succ (place c) := (place_lt.mpr x.2).trans (Order.lt_succ _)
  have LE := hL.limit (pos_type c)
  have kf : KF V fun s : Fin 1 → Iio c => f (s 0) := by
    refine sfun_of hL (k := 1) (F := fun _ s => (place (s 0).1).toZFSet) (fun _ => sfun_co hL 0) (a := place c) (typein_lt_type _ c) (fun s => place_lev' _)
      (Q := fun b v => (v 1 ∈ v 0 ∧ ∀ z : Lev V b, z.1 ∈ v 0 → z.1 ∈ v 1 ∨ z.1 = v 1) ∨ (∀ z : Lev V b, ¬ z.1 ∈ v 0) ∧ v 1 = v 0) (fun b hb lb => ?_) fun b hb lb s y hy => ?_
    · have N := (hi_L V).nice lb
      dl N
    · have e0 : (Fin.snoc (fun _ : Fin 1 => (place (s 0).1).toZFSet) y : Fin 2 → ZFSet.{u}) 0 = (place (s 0).1).toZFSet := rfl
      have e1 : (Fin.snoc (fun _ : Fin 1 => (place (s 0).1).toZFSet) y : Fin 2 → ZFSet.{u}) 1 = y := rfl
      simp only [e0, e1]
      have ob {o : Ordinal.{u}} (ho : o < place (s 0).1) : o.toZFSet ∈ Lev V b := (ord_mem _ _).mpr (ho.trans ((place_lt.mpr (s 0).2).trans hb))
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
          refine congrArg _ ?_
          rcases hf (s 0) with ⟨h3, h4⟩ | ⟨h3, -⟩
          · refine le_antisymm (Order.lt_succ_iff.mp (h4 ▸ ho)) (not_lt.mp fun l => ?_)
            rcases h2 ⟨_, ob h3⟩ (ozm.mpr h3) with q | q
            · exact lt_asymm l (ozm.mp q)
            · exact l.ne' (Ordinal.toZFSet_injective q)
          · rw [h3] at ho; exact absurd ho not_lt_zero
        · rcases hf (s 0) with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact absurd (ozm.mpr h3) (h1 ⟨_, ob h3⟩)
          · rw [h2, h4]
      · rintro rfl
        rcases hf (s 0) with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · refine .inl ⟨ozm.mpr h3, fun z hz => ?_⟩
          obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp hz
          rw [← e]
          rcases (Order.lt_succ_iff.mp (h4 ▸ ho)).lt_or_eq with q | q
          · exact .inl (ozm.mpr q)
          · exact .inr (by rw [q])
        · refine .inr ⟨fun z hz => ?_, by rw [h4]⟩
          rw [h3, Ordinal.toZFSet_zero] at hz; exact ZFSet.notMem_empty _ hz
  haveI := dfil_neBot hL H
  obtain ⟨x₀, -⟩ := Filter.nonempty_of_mem (f := dfil hL H) Filter.univ_mem
  obtain ⟨a, ha⟩ := fil_press hL H (f := fun s => f (s 0)) kf (Filter.mem_of_superset (tail_dfil hL H x₀) fun x (hx : x₀ < x) => by
    rcases hf x with ⟨h3, -⟩ | ⟨h3, -⟩
    · exact place_lt.mp h3
    · have : place x₀.1 < place x.1 := place_lt.mpr hx
      rw [h3] at this; exact absurd this not_lt_zero)
  obtain ⟨x1, h1, l1⟩ := big_pt hL H ha a
  obtain ⟨x2, h2, l2⟩ := big_pt hL H ha x1
  have key {x : Iio c} (h : f x = a) (l : a < x) : place x.1 = Order.succ (place a.1) := by
    rcases hf x with ⟨-, h4⟩ | ⟨-, h4⟩
    · rw [h4, h]
    · rw [h] at h4; exact absurd h4 l.ne
  have e := (key h1 l1).trans (key h2 (l1.trans l2)).symm
  exact l2.ne (Subtype.ext (place_inj e))

/-- **Values below a fixed point are constant.** -/
theorem press_all {I : Type u} [LinearOrder I] (w : Iio c) : ∀ (n : ℕ) (f : (Fin n → Iio c) → Iio c) (a : Fin n → I), KF V f → StrictMono a → (∀ s, f s < w) →
    ∃ x, Lg hL H I {s | f (s ∘ a) = x}
  | 0, f, a, _, _, _ => ⟨f Fin.elim0, ae_of_forall _ fun s => congrArg f (Subsingleton.elim _ _)⟩
  | n+1, f, a, hf, ha, l => by
    let M := dm hL H
    obtain ⟨g, hg, k⟩ := M.press (n := n) (f := f) hf
    have e := M.drop_last (i := a (Fin.last n)) hf k ha le_rfl (by
      have := M.ae_snoc (a := a ∘ Fin.castSucc) (i := a (Fin.last n)) (fun k => ha (Fin.castSucc_lt_last k)) (fun _ => Ioi w) (ae_of_forall _ fun _ => tail_dfil hL H w)
      exact AE.mono this fun s hs => (l _).trans hs)
    have lg (s : Fin n → Iio c) : g s < w := by
      have h1 := k s (Filter.mem_of_superset (tail_dfil hL H w) fun x hx => (l _).trans hx)
      obtain ⟨x, hx, -⟩ := big_pt hL H h1 w
      rw [← show f (sn s x) = g s from hx]; exact l _
    obtain ⟨x, hx⟩ := press_all w n g (a ∘ Fin.castSucc) hg (ha.comp Fin.strictMono_castSucc) lg
    exact ⟨x, AE.mono (AE.inter e hx) fun s hs => (show f (s ∘ a) = _ from hs.1).trans hs.2⟩

/-- **Countably many cases.** -/
theorem lg_omega {I : Type u} [LinearOrder I] (F : Fin k → SName c V I) {P : (Fin (k+1) → ZFSet.{u}) → Prop} {a₀ : Ordinal.{u}} (h0 : a₀ < typeLT A)
    (hP : ∀ b, a₀ < b → Order.IsSuccLimit b → Dl V (Lev V b) (k+1) fun v => P fun i => (v i).1)
    (h : Lg hL H I {s | ∃ m : ℕ, P (Fin.snoc (fun i => (F i).1 s) (m : Ordinal.{u}).toZFSet)}) :
    ∃ m : ℕ, Lg hL H I {s | P (Fin.snoc (fun i => (F i).1 s) (m : Ordinal.{u}).toZFSet)} := by
  classical
  obtain ⟨N, a, f, hf, e⟩ := common hL F
  have wκ := omega_lt hL H
  obtain ⟨w, hw⟩ := below wκ
  -- the least m
  let g (s : Fin N → Iio c) : ℕ := if h : ∃ m : ℕ, P (Fin.snoc (fun i => f i s) (m : Ordinal.{u}).toZFSet) then Nat.find h else 0
  have nκ (m : ℕ) : (m : Ordinal.{u}) < place c := (natCast_lt_omega0 m).trans wκ
  choose pt hpt using fun m : ℕ => below (nκ m)
  have kg : KF V fun s => pt (g s) := by
    change SFun V _
    simp only [hpt]
    refine sfun_of hL hf (a := max a₀ (place c)) (max_lt h0 (typein_lt_type _ c)) (fun s => lev_mono (le_max_right _ _) ((ord_mem _ _).mpr (nκ _)))
      (Q := fun b v => (v (Fin.last k) ∈ (ω : Ordinal.{u}).toZFSet ∧ P (Fin.snoc (fun i => v i.castSucc) (v (Fin.last k))) ∧
          ∀ m : Lev V b, m.1 ∈ v (Fin.last k) → ¬ P (Fin.snoc (fun i => v i.castSucc) m.1)) ∨
        (∀ m : Lev V b, m.1 ∈ (ω : Ordinal.{u}).toZFSet → ¬ P (Fin.snoc (fun i => v i.castSucc) m.1)) ∧ v (Fin.last k) = ∅) (fun b hb lb => ?_) fun b hb lb s y hy => ?_
    · have N' := (hi_L V).nice lb
      have wb : (ω : Ordinal.{u}).toZFSet ∈ Lev V b := (ord_mem _ _).mpr (wκ.trans ((le_max_right _ _).trans_lt hb))
      have hP := hP b ((le_max_left _ _).trans_lt hb) lb
      dl N'
      · exact dl_re hP _ _
      · exact dl_re hP (fun i => i.castSucc.castSucc) _
      · exact dl_re hP (fun i => i.castSucc.castSucc) _
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      have mb (m : ℕ) : (m : Ordinal.{u}).toZFSet ∈ Lev V b := (ord_mem _ _).mpr ((nκ m).trans ((le_max_right _ _).trans_lt hb))
      have wm {z : ZFSet.{u}} : z ∈ (ω : Ordinal.{u}).toZFSet ↔ ∃ m : ℕ, z = (m : Ordinal.{u}).toZFSet := by
        rw [Ordinal.mem_toZFSet_iff]
        constructor
        · rintro ⟨o, ho, rfl⟩; obtain ⟨m, rfl⟩ := lt_omega0.mp ho; exact ⟨m, rfl⟩
        · rintro ⟨m, rfl⟩; exact ⟨_, natCast_lt_omega0 m, rfl⟩
      by_cases c1 : ∃ m : ℕ, P (Fin.snoc (fun i => f i s) (m : Ordinal.{u}).toZFSet)
      · have eg : g s = Nat.find c1 := dif_pos c1
        rw [eg]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, -⟩)
          · obtain ⟨m, rfl⟩ := wm.mp h1
            refine congrArg (fun m : ℕ => (m : Ordinal.{u}).toZFSet) (le_antisymm (not_lt.mp fun l => ?_) (Nat.find_min' c1 h2))
            exact h3 ⟨_, mb _⟩ (ozm.mpr (by exact_mod_cast l)) (Nat.find_spec c1)
          · obtain ⟨m, hm⟩ := c1; exact absurd hm (h1 ⟨_, mb m⟩ (wm.mpr ⟨m, rfl⟩))
        · rintro rfl
          refine .inl ⟨wm.mpr ⟨_, rfl⟩, Nat.find_spec c1, fun m hm => ?_⟩
          obtain ⟨o, ho, e⟩ := Ordinal.mem_toZFSet_iff.mp hm
          obtain ⟨i, rfl⟩ := lt_omega0.mp (ho.trans (natCast_lt_omega0 _))
          rw [← e]; exact Nat.find_min c1 (by exact_mod_cast ho)
      · have eg : g s = 0 := dif_neg c1
        rw [eg, Nat.cast_zero, Ordinal.toZFSet_zero]
        constructor
        · rintro (⟨h1, h2, -⟩ | ⟨-, h⟩)
          · obtain ⟨m, rfl⟩ := wm.mp h1; exact absurd ⟨m, h2⟩ c1
          · exact h
        · rintro rfl
          refine .inr ⟨fun m hm h => ?_, rfl⟩
          obtain ⟨i, e⟩ := wm.mp hm
          rw [e] at h; exact c1 ⟨i, h⟩
  -- increasing indices
  obtain ⟨N', g', a', hg', ha', eq⟩ := (dm hL H).name_increasing ((dm hL H).el (fun s => pt (g (s ∘ a))) ⟨N, _, a, kg, rfl⟩)
  have eq := (dm hL H).el_eq.mp eq
  let g2 (s : Fin N' → Iio c) : Iio c := if g' s < w then g' s else pt 0
  have ptw (m : ℕ) : pt m < w := show (pt m).1 < w.1 from place_lt.mp (by rw [hpt, hw]; exact natCast_lt_omega0 m)
  have k2 : KF V g2 := by
    change SFun V _
    refine sfun_of hL (k := 1) (F := fun _ s => (place (g' s).1).toZFSet) (fun _ => hg') (a := place c) (typein_lt_type _ c) (fun s => place_lev' _)
      (Q := fun _ v => (v 0 ∈ (ω : Ordinal.{u}).toZFSet ∧ v 1 = v 0) ∨ ¬ v 0 ∈ (ω : Ordinal.{u}).toZFSet ∧ v 1 = ∅) (fun b hb lb => ?_) fun b hb lb s y hy => ?_
    · have N' := (hi_L V).nice lb
      have wb : (ω : Ordinal.{u}).toZFSet ∈ Lev V b := (ord_mem _ _).mpr (wκ.trans hb)
      dl N'
    · change ((place (g' s).1).toZFSet ∈ _ ∧ y = (place (g' s).1).toZFSet) ∨ ¬ (place (g' s).1).toZFSet ∈ _ ∧ y = ∅ ↔ y = (place (g2 s).1).toZFSet
      have e1 : (place (g' s).1).toZFSet ∈ (ω : Ordinal.{u}).toZFSet ↔ g' s < w := by rw [ozm, ← hw]; exact place_lt
      rw [e1]
      by_cases q : g' s < w
      · simp [g2, q]
      · simp [g2, q, hpt]
  obtain ⟨x, hx⟩ := press_all hL H w N' g2 a' k2 ha' fun s => by
    change (if g' s < w then g' s else pt 0) < w
    split_ifs with q; exacts [q, ptw 0]
  have all := AE.inter (AE.inter h eq) hx
  obtain ⟨s₀, ⟨-, h2⟩, h3⟩ := lg_ne hL H all
  have val (s : I → Iio c) (h2 : pt (g (s ∘ a)) = g' (s ∘ a')) (h3 : g2 (s ∘ a') = x) : pt (g (s ∘ a)) = x := by
    rw [← h3]; change _ = if g' (s ∘ a') < w then g' (s ∘ a') else pt 0
    rw [← h2, if_pos (ptw _)]
  have v0 := val s₀ h2 h3
  refine ⟨g (s₀ ∘ a), AE.mono all fun s ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  have v1 := (val s h2 h3).trans v0.symm
  have e1 : g (s ∘ a) = g (s₀ ∘ a) := by
    have := congrArg (fun x : Iio c => place x.1) v1
    simp only [hpt] at this; exact_mod_cast this
  have e' : (fun i => (F i).1 s) = fun i => f i (s ∘ a) := funext fun i => congrFun (e i) s
  have h1 : ∃ m : ℕ, P (Fin.snoc (fun i => (F i).1 s) (m : Ordinal.{u}).toZFSet) := h1
  change P (Fin.snoc (fun i => (F i).1 s) _)
  rw [e'] at h1 ⊢
  rw [← e1, show g (s ∘ a) = Nat.find h1 from dif_pos h1]
  exact Nat.find_spec h1

end Press
end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
