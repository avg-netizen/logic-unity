import LogicUnity.CrossRepo.Gain2VeblenCollapse
import LogicUnity.CrossRepo.FiniteArityVeblen
import LogicUnity.CrossRepo.RnSmallVeblenOrdinal

/-!
# Uniform Finite-Arity Veblen Collapse (`ψ_S(SVO_Ω) ≤ BOCutSeries.gain 2`)

Constructs a uniform arbitrary-finite-arity Veblen collapsing function `psiS` above `Ω = ω₁`
whose hull `HullS a` is closed under `0`, `< a`, `Ω`, `+`, `ω^·`, and arbitrary finite-arity
Veblen functions `V band l x` (`FiniteArityVeblen.V`), proves the uniform `nu`-boost induction
across all finite arities `m : ℕ` on `C_iter k = O15Gain2.nu^[k] O15Gain2.mu`, and establishes
unconditionally in ZFC:

  `howardThreshold < r KPRoot ≤ psiV (deriv gammaΩ 0) 0 < psiS (Sec 2 band 1 0) 0 < ...`
  `< psiS (Sec (m + 1) band 1 0) 0 < psiS svoOmega 0 ≤ BOCutSeries.gain 2`

where `svoOmega := ⨆ m : ℕ, Sec (m + 1) band 1 0` is the Small Veblen Ordinal above `Ω = ω₁`.
-/

namespace LogicUnity.CrossRepo.Gain2SvoCollapse

open Ordinal Order O6Gain2 O10Gain2 O13Gain2 O14Gain2 O15Gain2
open O11Gain2 (Fam Rel Drop pair above one Cof Branch chain pre dyCof)
open O12Gain2 (run)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open LogicUnity.Lanes.AstraA6 (rangeHierarchy rangeHierarchy_zero rangeHierarchy_succ
  rangeHierarchy_limit rangeHierarchy_stages higherDerivative higherDerivative_step)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V sec_props sec_zero sec_zero_len
  V_props V_normal V_pos V_zeros V_cons V_nil base_fixes)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (sec_normal sec_pos sec_succ_eq
  sec_fix_of_lt sec_le_of_le sec_diag_normal sec_limit_split sec_eq_rangeHierarchy)
open LogicUnity.CrossRepo.Gain2VeblenCollapse
open scoped Ordinal

/-! ### Section 1: Uniform `peel`, `stepFn`, `nextSec`, and finite-arity Veblen arithmetic -/

section FiniteArityArithmetic

theorem band_pos : (0 : O) < band 0 := by
  rw [bandZero]; exact omega_pos 1

/-- Peel a prefix list `p` of outer Veblen coordinates from `f`, leaving arity `m`. -/
noncomputable def peel (m : ℕ) (f : O → O) : List O → O → O
  | [] => f
  | a :: p => peel m (Sec (m + 1 + p.length) f a) p

theorem peel_nil (m : ℕ) (f : O → O) : peel m f [] = f := rfl

theorem peel_cons (m : ℕ) (f : O → O) (a : O) (p : List O) :
    peel m f (a :: p) = peel m (Sec (m + 1 + p.length) f a) p := rfl

theorem peel_props (m : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (p : List O) :
    IsNormal (peel m f p) ∧ 0 < peel m f p 0 := by
  induction p generalizing f with
  | nil => exact ⟨hn, hp⟩
  | cons a p ih =>
    rw [peel_cons]
    exact ih (sec_normal _ hn hp a) (sec_pos _ hn hp a)

theorem peel_normal (m : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (p : List O) :
    IsNormal (peel m f p) := (peel_props m hn hp p).1

theorem peel_pos (m : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (p : List O) :
    0 < peel m f p 0 := (peel_props m hn hp p).2

theorem peel_append_singleton (m : ℕ) (f : O → O) (p : List O) (α : O) :
    peel m f (p ++ [α]) = Sec (m + 1) (peel (m + 1) f p) α := by
  induction p generalizing f with
  | nil => simp [peel]
  | cons a p ih =>
    simp only [List.cons_append, peel_cons, List.length_append, List.length_singleton]
    have hidx : m + 1 + (p.length + 1) = (m + 1) + 1 + p.length := by omega
    rw [hidx]
    exact ih (Sec (m + 1 + 1 + p.length) f a)

theorem V_append_eq_peel (m : ℕ) (f : O → O) (p l : List O) (hl : l.length = m + 1) :
    V f (p ++ l) = V (peel m f p) l := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih =>
    simp only [List.cons_append, V_cons, peel_cons, List.length_append, hl]
    have hidx : p.length + (m + 1) = m + 1 + p.length := by omega
    rw [hidx]
    exact ih (Sec (m + 1 + p.length) f a)

theorem sec_peel_eq_V (m : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (p : List O) (α : O) :
    Sec m (peel m f p) α = V f (p ++ α :: List.replicate m 0) := by
  have hl : (α :: List.replicate m 0).length = m + 1 := by simp
  rw [V_append_eq_peel m f p _ hl, V_cons, List.length_replicate,
    V_zeros (sec_normal m (peel_normal m hn hp p) (peel_pos m hn hp p) α)
      (sec_pos m (peel_normal m hn hp p) (peel_pos m hn hp p) α)]

theorem peel_eq_V (m : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (p : List O) :
    peel m f p = V f (p ++ List.replicate (m + 1) 0) := by
  have hl : (List.replicate (m + 1) (0 : O)).length = m + 1 := by simp
  rw [V_append_eq_peel m f p _ hl, V_zeros (peel_normal m hn hp p) (peel_pos m hn hp p)]

theorem V_zero_cons {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (l : List O) :
    V f (0 :: l) = V f l := by
  rw [V_cons, sec_zero l.length hn hp]

theorem V_replicate_zero_append {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (n : ℕ) (l : List O) :
    V f (List.replicate n 0 ++ l) = V f l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, V_zero_cons hn hp, ih]

theorem V_mem_range_base {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) (l : List O) (x : O) :
    V f l x ∈ Set.range f :=
  (V_props hn hp l).2.2.1 (V f l x) ⟨x, rfl⟩

theorem peel_mem_range_base (m : ℕ) {f : O → O} (hn : IsNormal f) (hp : 0 < f 0)
    (p : List O) (x : O) : peel m f p x ∈ Set.range f := by
  rw [peel_eq_V m hn hp]; exact V_mem_range_base hn hp _ x

theorem V_band_E (l : List O) (x : O) : E (V band l x) := by
  obtain ⟨y, hy⟩ := V_mem_range_base bandNormal band_pos l x
  rw [← hy]; exact bandE y

theorem V_band_ge_Omega (l : List O) (x : O) : Ω ≤ V band l x := by
  obtain ⟨y, hy⟩ := V_mem_range_base bandNormal band_pos l x
  rw [← hy]; exact bandHigh y

theorem sec_peel_band_E (m : ℕ) (p : List O) (α x : O) :
    E (Sec m (peel m band p) α x) := by
  rw [sec_peel_eq_V m bandNormal band_pos]; exact V_band_E _ x

theorem sec_peel_band_ge_Omega (m : ℕ) (p : List O) (α x : O) :
    Ω ≤ Sec m (peel m band p) α x := by
  rw [sec_peel_eq_V m bandNormal band_pos]; exact V_band_ge_Omega _ x

theorem isSuccLimit_of_E {x : O} (hx : E x) : IsSuccLimit x := by
  rw [Order.isSuccLimit_iff]
  refine ⟨not_isMin_iff.mpr ⟨0, ep hx⟩, fun a ha => ?_⟩
  exact ha.2 (lt_add_one a) (plus hx ha.1 (big hx))

theorem mem_le_V {f : O → O} (hn : IsNormal f) (hp : 0 < f 0) {l : List O} {c : O}
    (hc : c ∈ l) (x : O) : c ≤ V f l x :=
  (V_props hn hp l).2.2.2 x c hc

/-- Uniform fixed-point absorption for finite-arity Veblen: if `Y` is a limit ordinal
lying in `Set.range (Sec m g (α + 1))` and every coordinate of `t` (length `m`) is `< Y`,
then `V (Sec m g α) t Y = Y`. -/
theorem V_sec_fix_of_succ_range : ∀ (m : ℕ) {g : O → O} (_hn : IsNormal g) (_hp : 0 < g 0)
    {α Y : O}, IsSuccLimit Y → Y ∈ Set.range (Sec m g (α + 1)) →
    ∀ {t : List O}, t.length = m → (∀ c ∈ t, c < Y) →
    V (Sec m g α) t Y = Y
  | 0, g, hn, hp, α, Y, _, ⟨u, hu⟩, [], _, _ => by
    rw [V_nil, ← hu]
    exact sec_fix_of_lt 0 hn hp (lt_add_one α) u
  | m + 1, g, hn, hp, α, Y, hY, ⟨u, hu⟩, c :: t', hlen, hlt => by
    rw [V_cons]
    have hlen' : t'.length = m := by simpa using hlen
    rw [hlen']
    have hsucc : Sec (m + 1) g (α + 1) = deriv (fun ξ => Sec m (Sec (m + 1) g α) ξ 0) :=
      sec_succ_eq m hn hp α
    have hfp : Sec m (Sec (m + 1) g α) Y 0 = Y := by
      rw [← hu, hsucc]
      exact deriv_fp (sec_diag_normal m (sec_normal (m + 1) hn hp α) (sec_pos (m + 1) hn hp α)) u
    have hc1 : c + 1 < Y := hY.add_one_lt (hlt c (List.mem_cons_self ..))
    have hrange' : Y ∈ Set.range (Sec m (Sec (m + 1) g α) (c + 1)) := by
      refine ⟨Y, ?_⟩
      rw [← hfp]
      exact sec_fix_of_lt m (sec_normal (m + 1) hn hp α) (sec_pos (m + 1) hn hp α) hc1 0
    exact V_sec_fix_of_succ_range m (sec_normal (m + 1) hn hp α) (sec_pos (m + 1) hn hp α)
      hY hrange' hlen' (fun d hd => hlt d (List.mem_cons_of_mem c hd))

theorem mem_range_sec_of_lt {m : ℕ} {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {α β Y : O} (h : α < β) (hY : Y ∈ Set.range (Sec m g β)) :
    Y ∈ Set.range (Sec m g (α + 1)) := by
  rcases (add_one_le_of_lt h).eq_or_lt with heq | hlt
  · rwa [heq]
  · obtain ⟨u, rfl⟩ := hY
    exact ⟨Sec m g β u, sec_fix_of_lt m hn hp hlt u⟩

/-- The step function whose derivative is `Sec m g (α + 1)`. -/
noncomputable def stepFn : ℕ → (O → O) → O → O → O
  | 0, g, α => Sec 0 g α
  | m + 1, g, α => fun ξ => Sec m (Sec (m + 1) g α) ξ 0

theorem stepFn_normal (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0) (α : O) :
    IsNormal (stepFn m g α) := by
  cases m with
  | zero => exact sec_normal 0 hn hp α
  | succ m => exact sec_diag_normal m (sec_normal (m + 1) hn hp α) (sec_pos (m + 1) hn hp α)

theorem sec_add_one_eq_deriv_stepFn (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0) (α : O) :
    Sec m g (α + 1) = deriv (stepFn m g α) := by
  cases m with
  | zero => rw [sec_zero_len, veblenWith_add_one hn]; rfl
  | succ m => exact sec_succ_eq m hn hp α

theorem stepFn_fix_of_lt (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {δ α : O} (h : δ < α) (x : O) :
    stepFn m g δ (Sec m g α x) = Sec m g α x := by
  have hr : Sec m g α x ∈ Set.range (Sec m g (δ + 1)) :=
    mem_range_sec_of_lt hn hp h ⟨x, rfl⟩
  rw [sec_add_one_eq_deriv_stepFn m hn hp δ] at hr
  obtain ⟨u, hu⟩ := hr
  rw [← hu]
  exact deriv_fp (stepFn_normal m hn hp δ) u

theorem sec_zero_le_stepFn (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0) (α x : O) :
    Sec m g α 0 ≤ stepFn m g α x := by
  cases m with
  | zero => exact (sec_normal 0 hn hp α).monotone (zero_le (a := x))
  | succ m =>
    have hn' := sec_normal (m + 1) hn hp α
    have hp' := sec_pos (m + 1) hn hp α
    change Sec (m + 1) g α 0 ≤ Sec m (Sec (m + 1) g α) x 0
    conv_lhs => rw [← sec_zero m hn' hp']
    exact sec_le_of_le m hn' hp' (zero_le (a := x)) 0

theorem stepFn_fix_implies_sec_fix (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {α x : O} (h : stepFn m g α x = x) : Sec m g α x = x := by
  cases m with
  | zero => exact h
  | succ m =>
    have hn' := sec_normal (m + 1) hn hp α
    have hp' := sec_pos (m + 1) hn hp α
    refine le_antisymm ?_ (hn'.strictMono.id_le x)
    have hle : Sec (m + 1) g α x ≤ Sec m (Sec (m + 1) g α) x 0 := by
      rcases eq_or_ne x 0 with rfl | hne
      · rw [sec_zero m hn' hp']
      · have hpos : 0 < x := pos_iff_ne_zero.mpr hne
        have hfix : Sec (m + 1) g α (Sec m (Sec (m + 1) g α) x 0) = Sec m (Sec (m + 1) g α) x 0 :=
          (sec_props m hn' hp' x).2.2.1 hpos 0
        rw [← hfix]
        exact hn'.monotone (sec_props m hn' hp' x).2.2.2
    exact hle.trans_eq h

/-- Uniform next common fixed point of `{stepFn m g δ | δ < γ}` strictly above `β`. -/
noncomputable def nextSec (m : ℕ) (g : O → O) (γ β : O) : O :=
  nfpFamily (fun δ : Set.Iio γ => stepFn m g δ.1) (β + 1)

theorem lt_nextSec (m : ℕ) (g : O → O) (γ β : O) : β < nextSec m g γ β :=
  (lt_add_one β).trans_le (le_nfpFamily _ _)

theorem add_one_le_nextSec (m : ℕ) (g : O → O) (γ β : O) : β + 1 ≤ nextSec m g γ β :=
  le_nfpFamily _ _

theorem stepFn_nextSec (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {γ β δ : O} (h : δ < γ) : stepFn m g δ (nextSec m g γ β) = nextSec m g γ β := by
  refine le_antisymm ?_ ((stepFn_normal m hn hp δ).strictMono.id_le _)
  rw [nextSec, nfpFamily, Order.IsNormal.map_iSup (stepFn_normal m hn hp δ) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun l => ?_
  exact Ordinal.le_iSup (fun l : List (Set.Iio γ) => l.foldr (fun x => stepFn m g x.1) (β + 1))
    (⟨δ, h⟩ :: l)

theorem sec_nextSec (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {γ β δ : O} (h : δ < γ) : Sec m g δ (nextSec m g γ β) = nextSec m g γ β :=
  stepFn_fix_implies_sec_fix m hn hp (stepFn_nextSec m hn hp h)

theorem nextSec_mem_range_sec (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {γ β δ : O} (h : δ < γ) : nextSec m g γ β ∈ Set.range (Sec m g (δ + 1)) := by
  rw [sec_add_one_eq_deriv_stepFn m hn hp δ, mem_range_deriv (stepFn_normal m hn hp δ)]
  exact stepFn_nextSec m hn hp h

theorem nextSec_le_of_fix (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {γ β x : O} (hβ : β + 1 ≤ x) (hfix : ∀ δ < γ, stepFn m g δ x = x) :
    nextSec m g γ β ≤ x := by
  refine nfpFamily_le fun l => ?_
  induction l with
  | nil => exact hβ
  | cons δ l ihl =>
    simp only [List.foldr_cons]
    exact ((stepFn_normal m hn hp δ.1).monotone ihl).trans_eq (hfix δ.1 δ.2)

theorem nextSec_mono_left (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {γ₁ γ₂ : O} (h : γ₁ ≤ γ₂) (β : O) : nextSec m g γ₁ β ≤ nextSec m g γ₂ β :=
  nextSec_le_of_fix m hn hp (add_one_le_nextSec m g γ₂ β)
    (fun _ hδ => stepFn_nextSec m hn hp (hδ.trans_le h))

theorem nextSec_band_E (m : ℕ) (p : List O) {γ β : O} (hγ : 0 < γ) :
    E (nextSec m (peel m band p) γ β) := by
  have hn := peel_normal m bandNormal band_pos p
  have hp := peel_pos m bandNormal band_pos p
  have hfix : peel m band p (nextSec m (peel m band p) γ β) = nextSec m (peel m band p) γ β := by
    have h := sec_nextSec m hn hp hγ (β := β)
    rwa [sec_zero m hn hp] at h
  obtain ⟨y, hy⟩ := peel_mem_range_base m bandNormal band_pos p (nextSec m (peel m band p) γ β)
  rw [← hfix, ← hy]; exact bandE y

theorem nextSec_add_one_eq_nfp (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0) (α β : O) :
    nextSec m g (α + 1) β = ⨆ n : ℕ, (stepFn m g α)^[n] (β + 1) := by
  refine le_antisymm ?_ ?_
  · let L := ⨆ n : ℕ, (stepFn m g α)^[n] (β + 1)
    have h0 : β + 1 ≤ L := Ordinal.le_iSup (fun n : ℕ => (stepFn m g α)^[n] (β + 1)) 0
    have hfixα : stepFn m g α L = L := by
      refine le_antisymm ?_ ((stepFn_normal m hn hp α).strictMono.id_le L)
      rw [Order.IsNormal.map_iSup (stepFn_normal m hn hp α) Ordinal.bddAbove_of_small]
      refine Ordinal.iSup_le fun n => ?_
      rw [← Function.iterate_succ_apply' (stepFn m g α) n (β + 1)]
      exact Ordinal.le_iSup (fun n : ℕ => (stepFn m g α)^[n] (β + 1)) (n + 1)
    refine nextSec_le_of_fix m hn hp h0 fun δ hδ => ?_
    rcases (lt_add_one_iff.mp hδ).eq_or_lt with rfl | hlt
    · exact hfixα
    · have hmem : L ∈ Set.range (Sec m g (α + 1)) := by
        rw [sec_add_one_eq_deriv_stepFn m hn hp α, mem_range_deriv (stepFn_normal m hn hp α)]
        exact hfixα
      obtain ⟨u, hu⟩ := hmem
      change stepFn m g δ L = L
      rw [← hu]
      exact stepFn_fix_of_lt m hn hp (hlt.trans (lt_add_one α)) u
  · refine Ordinal.iSup_le fun n => ?_
    induction n with
    | zero => exact add_one_le_nextSec m g (α + 1) β
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((stepFn_normal m hn hp α).monotone ih).trans_eq (stepFn_nextSec m hn hp (lt_add_one α))

private theorem normal_apply_le_of_limit_S {f : O → O} (hf : IsNormal f) {lam B : O}
    (hpos : 0 < lam) (hlim : ∀ x < lam, x + 1 < lam) (hbound : ∀ x < lam, f x ≤ B) :
    f lam ≤ B := by
  by_contra! hgt
  obtain ⟨y, hy, hm⟩ := pre hf hpos hgt
  exact (hm (y + 1) (lt_add_one y)).not_ge (hbound (y + 1) (hlim y hy))

theorem nextSec_le_iSup_of_limit (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {lam : O} (hpos : 0 < lam) (hlim : ∀ γ < lam, γ + 1 < lam) (β : O) :
    nextSec m g lam β ≤ ⨆ γ : Set.Iio lam, Sec m g γ.1 (β + 1) := by
  let L := ⨆ γ : Set.Iio lam, Sec m g γ.1 (β + 1)
  haveI : Nonempty (Set.Iio lam) := ⟨⟨0, hpos⟩⟩
  have h0 : β + 1 ≤ L :=
    ((sec_normal m hn hp 0).strictMono.id_le _).trans
      (Ordinal.le_iSup (fun γ : Set.Iio lam => Sec m g γ.1 (β + 1)) ⟨0, hpos⟩)
  refine nextSec_le_of_fix m hn hp h0 fun γ hγ => ?_
  refine le_antisymm ?_ ((stepFn_normal m hn hp γ).strictMono.id_le L)
  rw [Order.IsNormal.map_iSup (stepFn_normal m hn hp γ) Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun δ => ?_
  rcases lt_or_ge γ δ.1 with hlt | hge
  · rw [stepFn_fix_of_lt m hn hp hlt]
    exact Ordinal.le_iSup (fun γ : Set.Iio lam => Sec m g γ.1 (β + 1)) δ
  · have hsucc : γ + 1 < lam := hlim γ hγ
    have h1 : Sec m g δ.1 (β + 1) ≤ Sec m g (γ + 1) (β + 1) :=
      sec_le_of_le m hn hp (hge.trans (lt_add_one γ).le) _
    calc stepFn m g γ (Sec m g δ.1 (β + 1))
        ≤ stepFn m g γ (Sec m g (γ + 1) (β + 1)) := (stepFn_normal m hn hp γ).monotone h1
      _ = Sec m g (γ + 1) (β + 1) := stepFn_fix_of_lt m hn hp (lt_add_one γ) _
      _ ≤ L := Ordinal.le_iSup (fun γ : Set.Iio lam => Sec m g γ.1 (β + 1)) ⟨γ + 1, hsucc⟩

theorem sec_zero_le_of_fix (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {γ x : O} (hγ : 0 < γ) (hfix : ∀ δ < γ, stepFn m g δ x = x) :
    Sec m g γ 0 ≤ x := by
  rcases zero_or_succ_or_isSuccLimit γ with rfl | ⟨α, rfl⟩ | hlim
  · exact False.elim hγ.false
  · rw [Order.succ_eq_add_one, sec_add_one_eq_deriv_stepFn m hn hp α, deriv_zero_right]
    refine nfp_le fun n => ?_
    induction n with
    | zero => exact zero_le (a := x)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((stepFn_normal m hn hp α).monotone ih).trans_eq
        (hfix α (by rw [Order.succ_eq_add_one]; exact lt_add_one α))
  · have hx_mem : x ∈ Set.range (Sec m g γ) := by
      cases m with
      | zero =>
        rw [sec_zero_len, veblenWith_of_ne_zero g hlim.ne_bot,
          mem_range_derivFamily (fun i : Set.Iio γ => isNormal_veblenWith hn i.1)]
        intro i; exact hfix i.1 i.2
      | succ k =>
        rw [sec_eq_rangeHierarchy k hn hp, rangeHierarchy_limit _ _ hlim]
        have hub : ¬ BddAbove {z : O | ∀ j < γ, z ∈ Set.range (rangeHierarchy (higherDerivative k) g j)} := by
          intro hbdd
          apply (sec_normal (k + 1) hn hp γ).strictMono.not_bddAbove_range_of_wellFoundedLT
          apply hbdd.mono
          rintro _ ⟨u, rfl⟩ j hj
          rw [← sec_eq_rangeHierarchy k hn hp j]
          exact ⟨Sec (k + 1) g γ u, sec_fix_of_lt (k + 1) hn hp hj u⟩
        rw [range_enumOrd hub]
        intro j hj
        rw [← sec_eq_rangeHierarchy k hn hp j]
        exact ⟨x, stepFn_fix_implies_sec_fix (k + 1) hn hp (hfix j hj)⟩
    obtain ⟨u, rfl⟩ := hx_mem
    exact (sec_normal m hn hp γ).monotone (zero_le (a := u))

theorem exists_sec_eq_of_fix (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {γ x : O} (hγ : 0 < γ) (hfix : ∀ δ < γ, stepFn m g δ x = x) :
    ∃ δ, Sec m g γ δ = x := by
  let S : Set O := {δ | x ≤ Sec m g γ δ}
  have hne : S.Nonempty := ⟨x, (sec_normal m hn hp γ).strictMono.id_le x⟩
  have hmem : x ≤ Sec m g γ (sInf S) := csInf_mem hne
  refine ⟨sInf S, le_antisymm ?_ hmem⟩
  generalize hδeq : sInf S = δ
  rw [hδeq] at hmem
  by_contra! hlt
  induction δ using Ordinal.limitRecOn with
  | zero => exact hlt.not_ge (sec_zero_le_of_fix m hn hp hγ hfix)
  | add_one δ' _ =>
    have hlt' : Sec m g γ δ' < x := by
      by_contra! hge
      have hle' : sInf S ≤ δ' := csInf_le (OrderBot.bddBelow S) hge
      rw [hδeq] at hle'
      exact (lt_add_one δ').not_ge hle'
    have hnext : Sec m g γ (δ' + 1) ≤ nextSec m g γ (Sec m g γ δ') := by
      rcases zero_or_succ_or_isSuccLimit γ with rfl | ⟨α, rfl⟩ | hlim
      · exact False.elim hγ.false
      · rw [Order.succ_eq_add_one, sec_add_one_eq_deriv_stepFn m hn hp α, deriv_add_one,
          ← sec_add_one_eq_deriv_stepFn m hn hp α, nextSec_add_one_eq_nfp m hn hp α]
        exact nfp_le fun n => Ordinal.le_iSup (fun n : ℕ => (stepFn m g α)^[n] (Sec m g (α + 1) δ' + 1)) n
      · have hfix_next : ∀ j < γ, stepFn m g j (nextSec m g γ (Sec m g γ δ')) =
            nextSec m g γ (Sec m g γ δ') := fun j hj => stepFn_nextSec m hn hp hj
        have hmem_next : nextSec m g γ (Sec m g γ δ') ∈ Set.range (Sec m g γ) := by
          cases m with
          | zero =>
            let y := nextSec 0 g γ (Sec 0 g γ δ')
            change y ∈ Set.range (Sec 0 g γ)
            rw [sec_zero_len, veblenWith_of_ne_zero g hlim.ne_bot,
              mem_range_derivFamily (fun i : Set.Iio γ => isNormal_veblenWith hn i.1)]
            intro i; exact hfix_next i.1 i.2
          | succ k =>
            let y := nextSec (k + 1) g γ (Sec (k + 1) g γ δ')
            change y ∈ Set.range (Sec (k + 1) g γ)
            rw [sec_eq_rangeHierarchy k hn hp, rangeHierarchy_limit _ _ hlim]
            have hub : ¬ BddAbove {z : O | ∀ j < γ, z ∈ Set.range (rangeHierarchy (higherDerivative k) g j)} := by
              intro hbdd
              apply (sec_normal (k + 1) hn hp γ).strictMono.not_bddAbove_range_of_wellFoundedLT
              apply hbdd.mono
              rintro _ ⟨u, rfl⟩ j hj
              rw [← sec_eq_rangeHierarchy k hn hp j]
              exact ⟨Sec (k + 1) g γ u, sec_fix_of_lt (k + 1) hn hp hj u⟩
            rw [range_enumOrd hub]
            intro j hj
            rw [← sec_eq_rangeHierarchy k hn hp j]
            exact ⟨y, stepFn_fix_implies_sec_fix (k + 1) hn hp (hfix_next j hj)⟩
        obtain ⟨u, hu⟩ := hmem_next
        have hgt : δ' < u := by
          rw [← (sec_normal m hn hp γ).strictMono.lt_iff_lt, hu]
          exact lt_nextSec m g γ (Sec m g γ δ')
        rw [← hu]
        exact (sec_normal m hn hp γ).monotone (add_one_le_of_lt hgt)
    have hle_x : nextSec m g γ (Sec m g γ δ') ≤ x :=
      nextSec_le_of_fix m hn hp (add_one_le_of_lt hlt') hfix
    exact hlt.not_ge (hnext.trans hle_x)
  | limit δ' hlim _ =>
    have hle' : Sec m g γ δ' ≤ x :=
      normal_apply_le_of_limit_S (sec_normal m hn hp γ) hlim.pos
        (fun z hz => hlim.add_one_lt hz)
        (fun z hz => by
          by_contra! hgt
          have hle_z : sInf S ≤ z := csInf_le (OrderBot.bddBelow S) hgt.le
          rw [hδeq] at hle_z
          exact hz.not_ge hle_z)
    exact hlt.not_ge hle'

theorem nextSec_sec (m : ℕ) {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    {γ : O} (hγ : 0 < γ) (δ : O) :
    nextSec m g γ (Sec m g γ δ) = Sec m g γ (δ + 1) := by
  refine le_antisymm ?_ ?_
  · exact nextSec_le_of_fix m hn hp
      (add_one_le_of_lt ((sec_normal m hn hp γ).strictMono (lt_add_one δ)))
      (fun j hj => stepFn_fix_of_lt m hn hp hj (δ + 1))
  · obtain ⟨u, hu⟩ := exists_sec_eq_of_fix m hn hp hγ
      (fun j hj => stepFn_nextSec m hn hp hj (β := Sec m g γ δ))
    have hgt : δ < u := by
      rw [← (sec_normal m hn hp γ).strictMono.lt_iff_lt, hu]
      exact lt_nextSec m g γ (Sec m g γ δ)
    rw [← hu]
    exact (sec_normal m hn hp γ).monotone (add_one_le_of_lt hgt)

/-- Largest `δ` with `f δ ≤ β < f (δ + 1)` for any normal `f` and `f 0 ≤ β`. -/
theorem exists_normal_bracket {f : O → O} (hf : IsNormal f) {β : O} (h0 : f 0 ≤ β) :
    ∃ δ, f δ ≤ β ∧ β < f (δ + 1) := by
  let S : Set O := {γ | β < f γ}
  have hne : S.Nonempty := ⟨β + 1, (lt_add_one β).trans_le (hf.strictMono.id_le (β + 1))⟩
  let γ₀ := sInf S
  have hmem : β < f γ₀ := csInf_mem hne
  have hne0 : γ₀ ≠ 0 := by
    rintro h; rw [h] at hmem; exact h0.not_gt hmem
  rcases zero_or_succ_or_isSuccLimit γ₀ with h0' | ⟨δ, hδ⟩ | hlim
  · exact False.elim (hne0 h0')
  · rw [Order.succ_eq_add_one] at hδ
    refine ⟨δ, ?_, hδ ▸ hmem⟩
    by_contra! hgt
    have hle : γ₀ ≤ δ := csInf_le (OrderBot.bddBelow S) hgt
    rw [← hδ] at hle
    exact (lt_add_one δ).not_ge hle
  · exfalso
    have hle : f γ₀ ≤ β :=
      normal_apply_le_of_limit_S hf hlim.pos (fun z hz => hlim.add_one_lt hz)
        (fun z hz => by
          by_contra! hgt
          exact hz.not_ge (csInf_le (OrderBot.bddBelow S) hgt))
    exact hmem.not_ge hle

end FiniteArityArithmetic

/-! ### Section 2: Finite-arity Veblen hull `HullS`, `ReflectS`, `psiS`, and uniform interpolation -/

section HullAndInterpolation

inductive HullS (a : O) : O → Prop
  | zero : HullS a 0
  | old {x : O} : x < a → HullS a x
  | top : HullS a Ω
  | add {x y : O} : HullS a x → HullS a y → HullS a (x + y)
  | exp {x : O} : HullS a x → HullS a (ω ^ x)
  | veb {l : List O} {x : O} : (∀ y ∈ l, HullS a y) → HullS a x → HullS a (V band l x)

theorem HullS.up {a b t : O} (d : HullS a t) (h : a ≤ b) : HullS b t := by
  induction d with
  | zero => exact .zero
  | old l => exact .old (l.trans_le h)
  | top => exact .top
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r
  | veb _ _ ihl ihx => exact .veb (fun y hy => ihl y hy) ihx

theorem HullS.of_band {a β : O} (h : HullS a β) : HullS a (O13Gain2.band β) := by
  rw [← V_nil O13Gain2.band]; exact .veb (fun _ hy => False.elim (List.not_mem_nil hy)) h

theorem HullS.one {a : O} : HullS a 1 := by
  rw [← opow_zero (ω : O)]; exact .exp .zero

theorem HullS.nat {a : O} (n : ℕ) : HullS a (n : O) := by
  induction n with
  | zero => exact .zero
  | succ n ih => rw [Nat.cast_succ]; exact .add ih .one

theorem HullS.omega {a : O} : HullS a ω := by
  rw [← opow_one (ω : O)]; exact .exp .one

theorem HullS.sec_band {a α β : O} (m : ℕ) (hα : HullS a α) (hβ : HullS a β) :
    HullS a (Sec m O13Gain2.band α β) := by
  have heq : Sec m O13Gain2.band α = V O13Gain2.band (α :: List.replicate m 0) := by
    simpa [peel] using sec_peel_eq_V m bandNormal band_pos [] α
  rw [heq]
  refine .veb (fun y hy => ?_) hβ
  rcases List.mem_cons.mp hy with rfl | hrep
  · exact hα
  · rw [List.eq_of_mem_replicate hrep]; exact .zero

private theorem finiteSupportS_list {f : ℕ → O} (m : Monotone f) {l : List O}
    (hl : ∀ y ∈ l, ∃ n, HullS (f n) y) : ∃ N, ∀ y ∈ l, HullS (f N) y := by
  induction l with
  | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons hd tl ih =>
    obtain ⟨n₁, hn₁⟩ := hl hd (List.mem_cons_self ..)
    obtain ⟨n₂, hn₂⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem hd hy))
    refine ⟨max n₁ n₂, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | htl
    · exact hn₁.up (m (le_max_left ..))
    · exact (hn₂ y htl).up (m (le_max_right ..))

private theorem finiteSupportS {f : ℕ → O} (m : Monotone f) {t : O}
    (d : HullS (⨆ n, f n) t) : ∃ n, HullS (f n) t := by
  induction d with
  | zero => exact ⟨0, .zero⟩
  | old l => obtain ⟨n, k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n, .old k⟩
  | top => exact ⟨0, .top⟩
  | add _ _ r s =>
    obtain ⟨j, h⟩ := r; obtain ⟨k, g⟩ := s
    exact ⟨max j k, .add (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j, h⟩ := r; exact ⟨j, .exp h⟩
  | veb _ _ ihl ihx =>
    obtain ⟨j, hj⟩ := finiteSupportS_list m ihl
    obtain ⟨k, hk⟩ := ihx
    exact ⟨max j k, .veb (fun y hy => (hj y hy).up (m (le_max_left ..)))
      (hk.up (m (le_max_right ..)))⟩

private theorem smallHullS {a : O} (h : a < Ω) : Set.Countable {t | HullS a t} := by
  have c : Set.Countable (Set.Iio a) := by
    apply Set.countable_coe_iff.mp
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp h)
  let vebImg (s : Set O) : Set O :=
    {z | ∃ l : List O, (∀ y ∈ l, y ∈ s) ∧ ∃ x ∈ s, z = V band l x}
  have vebImg_countable {s : Set O} (hs : s.Countable) : (vebImg s).Countable := by
    haveI : Countable s := hs.to_subtype
    haveI : Countable (List s × s) := inferInstance
    let φ : List s × s → O := fun p => V band (p.1.map Subtype.val) p.2.1
    apply (Set.countable_range φ).mono
    rintro z ⟨l, hl, x, hx, rfl⟩
    let l' : List s := l.pmap (fun y hy => ⟨y, hy⟩) hl
    refine ⟨(l', ⟨x, hx⟩), ?_⟩
    show V band (l'.map Subtype.val) x = V band l x
    have hmap : l'.map Subtype.val = l := by
      simp [l', List.map_pmap]
    rw [hmap]
  let step (s : Set O) :=
    s ∪ Set.image2 (· + ·) s s ∪ (fun z => ω ^ z) '' s ∪ vebImg s
  let f (n : ℕ) := step^[n] ({0} ∪ Set.Iio a ∪ {Ω})
  have m : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ l => Or.inl (Or.inl (Or.inl l))
  have d (n : ℕ) : (f n).Countable := by
    induction n with
    | zero => exact ((Set.countable_singleton _).union c).union (Set.countable_singleton _)
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']
      exact ((ih.union (ih.image2 ih _)).union (ih.image _)).union (vebImg_countable ih)
  apply (Set.countable_iUnion d).mono
  intro z hz; apply Set.mem_iUnion.mpr
  change HullS a z at hz
  induction hz with
  | zero => exact ⟨0, Or.inl (Or.inl rfl)⟩
  | old l => exact ⟨0, Or.inl (Or.inr l)⟩
  | top => exact ⟨0, Or.inr rfl⟩
  | add _ _ r s =>
    obtain ⟨j, hj⟩ := r; obtain ⟨k, hk⟩ := s
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inl (Or.inr ⟨_, m (le_max_left j k) hj, _, m (le_max_right j k) hk, rfl⟩))
  | exp _ r =>
    obtain ⟨j, hj⟩ := r; refine ⟨j + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr ⟨_, hj, rfl⟩)
  | @veb l x hl hx ihl ihx =>
    have hlist : ∃ N, ∀ y ∈ l, y ∈ f N := by
      clear hl hx ihx
      induction l with
      | nil => exact ⟨0, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons hd tl ihtl =>
        obtain ⟨n₁, hn₁⟩ := ihl hd (List.mem_cons_self ..)
        obtain ⟨n₂, hn₂⟩ := ihtl (fun y hy => ihl y (List.mem_cons_of_mem hd hy))
        refine ⟨max n₁ n₂, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | htl
        · exact m (le_max_left ..) hn₁
        · exact m (le_max_right ..) (hn₂ y htl)
    obtain ⟨j, hj⟩ := hlist
    obtain ⟨k, hk⟩ := ihx
    refine ⟨max j k + 1, ?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inr ⟨l, fun y hy => m (le_max_left j k) (hj y hy), x, m (le_max_right j k) hk, rfl⟩

theorem oldHullS {a z : O} (e : E a) (d : HullS a z) (l : z < Ω) : z < a := by
  induction d with
  | zero => exact ep e
  | old b => exact b
  | top => exact False.elim l.false
  | add _ _ r s => exact plus e (r (le_self_add.trans_lt l)) (s (le_add_self.trans_lt l))
  | exp _ r => exact pow e (r ((right_le_opow _ one_lt_omega0).trans_lt l))
  | veb _ _ _ _ => exact False.elim (l.not_ge (V_band_ge_Omega _ _))

theorem interpolateS {a z t : O} (_e : E a) (d : HullS a z) (p : 0 < t) (v : O)
    (l : z < v + ω ^ t) : ∃ y < t, HullS a y ∧ z < v + ω ^ (y + 1) := by
  have atom {w : O} (c : HullS a w) {u : O} (h : ω ^ w < u + ω ^ t) :
      ∃ y < t, HullS a y ∧ ω ^ w < u + ω ^ (y + 1) := by
    rcases le_or_gt (ω ^ w) u with b | b
    · exact ⟨0, p, .zero, b.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))⟩
    have m : w < t := by
      by_contra! k
      exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos k)).trans_eq (add_omega0_opow b))
    exact ⟨w, m, c, ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le le_add_self⟩
  induction d generalizing v with
  | zero =>
    exact ⟨0, p, .zero, (opow_pos _ omega0_pos).trans_le le_add_self⟩
  | @old z b =>
    rcases lt_or_ge z t with k | k
    · exact ⟨z, k, .old b, ((lt_add_one z).trans_le (right_le_opow _ one_lt_omega0)).trans_le le_add_self⟩
    obtain ⟨y, u, m⟩ := pre ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0)) p l
    exact ⟨y, u, .old (u.trans (k.trans_lt b)), m _ (lt_add_one _)⟩
  | top =>
    have h : ω ^ Ω = Ω := bandZero ▸ bandE 0
    simpa only [h] using atom .top (u := v) (by rwa [h])
  | exp c _ => exact atom c l
  | @veb l' x' cl cx _ _ =>
    have h : ω ^ V band l' x' = V band l' x' := V_band_E l' x'
    simpa only [h] using atom (.veb cl cx) (u := v) (by rwa [h])
  | @add x y _ _ r s =>
    rcases le_total x v with b | b
    · have k : y < v - x + ω ^ t := by
        apply (add_lt_add_iff_left x).mp
        rwa [← add_assoc, Ordinal.add_sub_cancel_of_le b]
      obtain ⟨w, m, c, g⟩ := s _ k
      exact ⟨w, m, c, by simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using
        (add_lt_add_iff_left x).mpr g⟩
    have k : y < 0 + ω ^ t := by
      rw [zero_add]; exact (add_lt_add_iff_left v).mp ((add_le_add b le_rfl).trans_lt l)
    obtain ⟨i, u, c, f⟩ := r v (le_self_add.trans_lt l)
    obtain ⟨j, w, g, m⟩ := s _ k
    rw [zero_add] at m
    have inc {b d : O} (h : b ≤ d) : ω ^ (b + 1) ≤ ω ^ (d + 1) :=
      opow_le_opow_right omega0_pos (add_le_add h le_rfl)
    refine ⟨max i j, max_lt u w, by rcases le_total i j with h | h; rw [max_eq_right h]; exact g; rw [max_eq_left h]; exact c, ?_⟩
    have f' : x < v + ω ^ (max i j + 1) := f.trans_le (add_le_add le_rfl (inc (le_max_left ..)))
    have q : x - v < ω ^ (max i j + 1) := (add_lt_add_iff_left v).mp (by rwa [Ordinal.add_sub_cancel_of_le b])
    simpa only [← add_assoc, Ordinal.add_sub_cancel_of_le b] using (add_lt_add_iff_left v).mpr
      (isPrincipal_add_omega0_opow _ q (m.trans_le (inc (le_max_right ..))))

/-- Lexicographic trichotomy for two equal-length lists of ordinals. -/
theorem list_lex_trichotomy : ∀ {l₁ l₂ : List O}, l₁.length = l₂.length →
    l₁ = l₂ ∨
    (∃ q a₁ a₂ t₁ t₂, l₁ = q ++ a₁ :: t₁ ∧ l₂ = q ++ a₂ :: t₂ ∧ t₁.length = t₂.length ∧ a₁ < a₂) ∨
    (∃ q a₁ a₂ t₁ t₂, l₁ = q ++ a₁ :: t₁ ∧ l₂ = q ++ a₂ :: t₂ ∧ t₁.length = t₂.length ∧ a₂ < a₁)
  | [], [], _ => Or.inl rfl
  | a₁ :: t₁, a₂ :: t₂, hlen => by
    have htl : t₁.length = t₂.length := by simpa using hlen
    rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
    · exact Or.inr (Or.inl ⟨[], a₁, a₂, t₁, t₂, rfl, rfl, htl, hlt⟩)
    · rcases list_lex_trichotomy htl with rfl | ⟨q, b₁, b₂, s₁, s₂, h1, h2, hs, hlt⟩ |
          ⟨q, b₁, b₂, s₁, s₂, h1, h2, hs, hgt⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨a₁ :: q, b₁, b₂, s₁, s₂, by simp [h1], by simp [h2], hs, hlt⟩)
      · exact Or.inr (Or.inr ⟨a₁ :: q, b₁, b₂, s₁, s₂, by simp [h1], by simp [h2], hs, hgt⟩)
    · exact Or.inr (Or.inr ⟨[], a₁, a₂, t₁, t₂, rfl, rfl, htl, hgt⟩)

private theorem hullS_max {a x y : O} (hx : HullS a x) (hy : HullS a y) : HullS a (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem hullS_list_bound {a t : O} {B : O → O} (hB : Monotone B) (ht : 0 < t)
    {l : List O} (hl : ∀ c ∈ l, ∃ y < t, HullS a y ∧ c < B y) :
    ∃ y < t, HullS a y ∧ ∀ c ∈ l, c < B y := by
  induction l with
  | nil => exact ⟨0, ht, .zero, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons hd tl ih =>
    obtain ⟨y₁, hy₁, hc₁, hlt₁⟩ := hl hd (List.mem_cons_self ..)
    obtain ⟨y₂, hy₂, hc₂, hlt₂⟩ := ih (fun c hc => hl c (List.mem_cons_of_mem hd hc))
    refine ⟨max y₁ y₂, max_lt hy₁ hy₂, hullS_max hc₁ hc₂, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | htl
    · exact hlt₁.trans_le (hB (le_max_left ..))
    · exact (hlt₂ c htl).trans_le (hB (le_max_right ..))

/-- Abstract interpolation property for normal target functions `Φ` against `HullS`. -/
structure InterpΦS (Φ : O → O) : Prop where
  normal : IsNormal Φ
  interp : ∀ {a z t v}, E a → HullS a z → 0 < t → z < Φ (v + ω ^ t) →
    ∃ y < t, HullS a y ∧ z < Φ (v + ω ^ (y + 1))

theorem interpΦS_id : InterpΦS id where
  normal := Order.IsNormal.id
  interp := fun e d p hz => interpolateS e d p _ hz

/-- Uniform interpolation for `V band L` for ANY coordinate list `L : List O`. -/
theorem interpΦS_V_band (L : List O) : InterpΦS (V band L) where
  normal := V_normal bandNormal band_pos L
  interp := by
    intro a z t v e d p hz
    have hnorm := V_normal bandNormal band_pos L
    have hE (y : O) : E (V band L (v + ω ^ (y + 1))) := V_band_E L _
    have hΩ_lt (y : O) : Ω < V band L (v + ω ^ (y + 1)) :=
      (V_band_ge_Omega L 0).trans_lt
        (hnorm.strictMono (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self))
    have hmono : Monotone (fun y : O => V band L (v + ω ^ (y + 1))) := fun y₁ y₂ h =>
      hnorm.monotone (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl)))
    induction d with
    | zero => exact ⟨0, p, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
    | top => exact ⟨0, p, .zero, hΩ_lt 0⟩
    | @old u hu =>
      rcases lt_or_ge u t with k | k
      · refine ⟨u, k, .old hu, ?_⟩
        calc u < ω ^ (u + 1) := (lt_add_one u).trans_le (right_le_opow _ one_lt_omega0)
          _ ≤ v + ω ^ (u + 1) := le_add_self
          _ ≤ V band L (v + ω ^ (u + 1)) := hnorm.strictMono.id_le _
      · obtain ⟨y, hy, hm⟩ := pre (hnorm.comp ((isNormal_add_right v).comp (isNormal_opow one_lt_omega0))) p hz
        exact ⟨y, hy, .old (hy.trans (k.trans_lt hu)), hm _ (lt_add_one _)⟩
    | add _ _ r s =>
      obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
      obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
      refine ⟨max y₁ y₂, max_lt hy₁ hy₂, hullS_max h₁ h₂, ?_⟩
      exact isPrincipal_add_of_E (hE _)
        (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
    | exp _ r =>
      obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
      exact ⟨y, hy, hc, opow_lt_of_E (hE y) l⟩
    | @veb l' x' hl' hx' ihl' ihx' =>
      let N := max l'.length L.length
      let l₁ := List.replicate (N - l'.length) 0 ++ l'
      let l₂ := List.replicate (N - L.length) 0 ++ L
      have hl₁_eq : V band l₁ = V band l' := V_replicate_zero_append bandNormal band_pos _ l'
      have hl₂_eq : V band l₂ = V band L := V_replicate_zero_append bandNormal band_pos _ L
      have hlen : l₁.length = l₂.length := by
        simp only [l₁, l₂, List.length_append, List.length_replicate, N]; omega
      rcases list_lex_trichotomy hlen with heq | ⟨q, a₁, a₂, t₁, t₂, h1, h2, htlen, hlt⟩ |
          ⟨q, a₁, a₂, t₁, t₂, h1, h2, htlen, hgt⟩
      · have hxlt : x' < v + ω ^ t := by
          rw [← hl₁_eq, heq, hl₂_eq] at hz
          exact hnorm.strictMono.lt_iff_lt.mp hz
        obtain ⟨y, hy, hc, l⟩ := interpolateS e hx' p v hxlt
        refine ⟨y, hy, hc, ?_⟩
        rw [← hl₁_eq, heq, hl₂_eq]
        exact hnorm.strictMono l
      · have ht₁_bound : ∀ c ∈ t₁, ∃ y < t, HullS a y ∧ c < V band L (v + ω ^ (y + 1)) := by
          intro c hc
          have hmem_l₁ : c ∈ l₁ := by rw [h1]; exact List.mem_append_right q (List.mem_cons_of_mem a₁ hc)
          rcases List.mem_append.mp hmem_l₁ with hrep | hmem_l'
          · rw [List.eq_of_mem_replicate hrep]
            exact ⟨0, p, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
          · exact ihl' c hmem_l' ((mem_le_V bandNormal band_pos hmem_l' x').trans_lt hz)
        obtain ⟨y₁, hy₁, hc₁, hlt₁⟩ := hullS_list_bound hmono p ht₁_bound
        obtain ⟨y₂, hy₂, hc₂, hlt₂⟩ := ihx'
          (((V_normal bandNormal band_pos l').strictMono.id_le x').trans_lt hz)
        let y := max y₁ y₂
        refine ⟨y, max_lt hy₁ hy₂, hullS_max hc₁ hc₂, ?_⟩
        let Y := V band L (v + ω ^ (y + 1))
        have hY_lim : IsSuccLimit Y := isSuccLimit_of_E (hE y)
        have hY_range : Y ∈ Set.range (Sec t₂.length (peel t₂.length band q) a₂) := by
          have hlen2 : (a₂ :: t₂).length = t₂.length + 1 := rfl
          have hY_eq : Y = V (Sec t₂.length (peel t₂.length band q) a₂) t₂ (v + ω ^ (y + 1)) := by
            show V band L (v + ω ^ (y + 1)) = _
            rw [← hl₂_eq, h2, V_append_eq_peel t₂.length band q (a₂ :: t₂) hlen2, V_cons]
          rw [hY_eq]
          exact V_mem_range_base
            (sec_normal t₂.length (peel_normal t₂.length bandNormal band_pos q)
              (peel_pos t₂.length bandNormal band_pos q) a₂)
            (sec_pos t₂.length (peel_normal t₂.length bandNormal band_pos q)
              (peel_pos t₂.length bandNormal band_pos q) a₂) t₂ _
        have hY_succ : Y ∈ Set.range (Sec t₂.length (peel t₂.length band q) (a₁ + 1)) :=
          mem_range_sec_of_lt (peel_normal t₂.length bandNormal band_pos q)
            (peel_pos t₂.length bandNormal band_pos q) hlt hY_range
        have hfix : V (Sec t₂.length (peel t₂.length band q) a₁) t₁ Y = Y :=
          V_sec_fix_of_succ_range t₂.length (peel_normal t₂.length bandNormal band_pos q)
            (peel_pos t₂.length bandNormal band_pos q) hY_lim hY_succ htlen
            (fun c hc => (hlt₁ c hc).trans_le (hmono (le_max_left ..)))
        have hlen1 : (a₁ :: t₁).length = t₂.length + 1 := by simp [htlen]
        have hz_eq : V band l' x' = V (Sec t₂.length (peel t₂.length band q) a₁) t₁ x' := by
          rw [← hl₁_eq, h1, V_append_eq_peel t₂.length band q (a₁ :: t₁) hlen1, V_cons, htlen]
        change V band l' x' < Y
        rw [hz_eq, ← hfix]
        exact (V_normal (sec_normal t₂.length (peel_normal t₂.length bandNormal band_pos q)
          (peel_pos t₂.length bandNormal band_pos q) a₁)
          (sec_pos t₂.length (peel_normal t₂.length bandNormal band_pos q)
            (peel_pos t₂.length bandNormal band_pos q) a₁) t₁).strictMono
          (hlt₂.trans_le (hmono (le_max_right ..)))
      · by_cases hbig : ∀ c ∈ t₂, c < V band l' x'
        · have hz_lim : IsSuccLimit (V band l' x') := isSuccLimit_of_E (V_band_E l' x')
          have hz_range : V band l' x' ∈ Set.range (Sec t₂.length (peel t₂.length band q) a₁) := by
            have hlen1 : (a₁ :: t₁).length = t₂.length + 1 := by simp [htlen]
            have hz_eq : V band l' x' = V (Sec t₂.length (peel t₂.length band q) a₁) t₁ x' := by
              rw [← hl₁_eq, h1, V_append_eq_peel t₂.length band q (a₁ :: t₁) hlen1, V_cons, htlen]
            rw [hz_eq]
            exact V_mem_range_base
              (sec_normal t₂.length (peel_normal t₂.length bandNormal band_pos q)
                (peel_pos t₂.length bandNormal band_pos q) a₁)
              (sec_pos t₂.length (peel_normal t₂.length bandNormal band_pos q)
                (peel_pos t₂.length bandNormal band_pos q) a₁) t₁ x'
          have hz_succ : V band l' x' ∈ Set.range (Sec t₂.length (peel t₂.length band q) (a₂ + 1)) :=
            mem_range_sec_of_lt (peel_normal t₂.length bandNormal band_pos q)
              (peel_pos t₂.length bandNormal band_pos q) hgt hz_range
          have hfix : V band L (V band l' x') = V band l' x' := by
            have hlen2 : (a₂ :: t₂).length = t₂.length + 1 := rfl
            rw [← hl₂_eq, h2, V_append_eq_peel t₂.length band q (a₂ :: t₂) hlen2, V_cons]
            exact V_sec_fix_of_succ_range t₂.length (peel_normal t₂.length bandNormal band_pos q)
              (peel_pos t₂.length bandNormal band_pos q) hz_lim hz_succ rfl hbig
          have hlt_arg : V band l' x' < v + ω ^ t :=
            hnorm.strictMono.lt_iff_lt.mp (by rwa [hfix])
          obtain ⟨y, hy, hc, l⟩ := interpolateS e (.veb hl' hx') p v hlt_arg
          exact ⟨y, hy, hc, l.trans_le (hnorm.strictMono.id_le _)⟩
        · push Not at hbig
          obtain ⟨c, hc, hle⟩ := hbig
          have hmem_l₂ : c ∈ l₂ := by rw [h2]; exact List.mem_append_right q (List.mem_cons_of_mem a₂ hc)
          have hcle : c ≤ V band L 0 := by
            rw [← hl₂_eq]; exact mem_le_V bandNormal band_pos hmem_l₂ 0
          refine ⟨0, p, .zero, (hle.trans hcle).trans_lt ?_⟩
          exact hnorm.strictMono (lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self)

theorem interpΦS_sec (m : ℕ) (p : List O) (α : O) : InterpΦS (Sec m (peel m band p) α) := by
  rw [sec_peel_eq_V m bandNormal band_pos p α]
  exact interpΦS_V_band _

theorem interpΦS_peel (m : ℕ) (p : List O) : InterpΦS (peel m band p) := by
  rw [peel_eq_V m bandNormal band_pos p]
  exact interpΦS_V_band _

theorem interpΦS_band : InterpΦS band := by
  rw [← V_nil band]; exact interpΦS_V_band []

set_option maxHeartbeats 800000 in
/-- Uniform interpolation for `nextSec m (peel m band p) (α + ω ^ t) β` at `peel m band p 0 ≤ β`
and `0 < t`. -/
theorem interpNextSec (m : ℕ) (p : List O) {α β t a z : O}
    (hβ : peel m band p 0 ≤ β) (ht : 0 < t) (e : E a) (d : HullS a z)
    (hz : z < nextSec m (peel m band p) (α + ω ^ t) β) :
    ∃ y < t, HullS a y ∧ z < nextSec m (peel m band p) (α + ω ^ (y + 1)) β := by
  let g := peel m band p
  have hgn : IsNormal g := peel_normal m bandNormal band_pos p
  have hgp : 0 < g 0 := peel_pos m bandNormal band_pos p
  have hαt_pos : 0 < α + ω ^ t := lt_of_lt_of_le (opow_pos t omega0_pos) le_add_self
  have hαy_pos (y : O) : 0 < α + ω ^ (y + 1) := lt_of_lt_of_le (opow_pos _ omega0_pos) le_add_self
  have hlim_pow (u : O) (hu : 0 < u) : ∀ γ < α + ω ^ u, γ + 1 < α + ω ^ u := by
    intro γ hγ
    by_cases hlim : ∀ y < u, y + 1 < u
    · obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_opow one_lt_omega0)) hu hγ
      exact (add_one_le_of_lt (hm (y + 1) (lt_add_one y))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_opow one_lt_omega0).strictMono (hlim y hy)))
    · push Not at hlim
      obtain ⟨s, hs, hle⟩ := hlim
      have hu_eq : u = s + 1 := le_antisymm hle (add_one_le_of_lt hs)
      rw [hu_eq, opow_add_one] at hγ ⊢
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos s omega0_pos)))
        omega0_pos hγ
      have hy1 : y + 1 < ω := by
        obtain ⟨n, rfl⟩ := lt_omega0.mp hy
        exact_mod_cast natCast_lt_omega0 (n + 1)
      exact (add_one_le_of_lt (hm (y + 1) (lt_add_one y))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos s omega0_pos)).strictMono hy1))
  have hlam : ∀ γ < α + ω ^ t, γ + 1 < α + ω ^ t := hlim_pow t ht
  have hlim_y (y : O) : ∀ γ < α + ω ^ (y + 1), γ + 1 < α + ω ^ (y + 1) :=
    hlim_pow (y + 1) (lt_of_le_of_lt (zero_le (a := y)) (lt_add_one y))
  have hΩ_lt (y : O) : Ω < nextSec m g (α + ω ^ (y + 1)) β :=
    ((V_band_ge_Omega _ 0).trans_eq (congrFun (peel_eq_V m bandNormal band_pos p).symm 0)).trans_lt
      (hβ.trans_lt (lt_nextSec m g _ β))
  have hE (y : O) : E (nextSec m g (α + ω ^ (y + 1)) β) := nextSec_band_E m p (hαy_pos y)
  have hmono : Monotone (fun y : O => nextSec m g (α + ω ^ (y + 1)) β) := fun y₁ y₂ h =>
    nextSec_mono_left m hgn hgp (add_le_add le_rfl (opow_le_opow_right omega0_pos (add_le_add h le_rfl))) β
  have hlt_of_lt_idx {y γ : O} (hγ : γ < α + ω ^ (y + 1)) :
      γ < nextSec m g (α + ω ^ (y + 1)) β := by
    have hγ1 : γ + 1 < α + ω ^ (y + 1) := hlim_y y γ hγ
    calc γ < γ + 1 := lt_add_one γ
      _ ≤ Sec m g (γ + 1) 0 := (sec_props m hgn hgp (γ + 1)).2.2.2
      _ ≤ Sec m g (γ + 1) (nextSec m g (α + ω ^ (y + 1)) β) :=
        (sec_normal m hgn hgp (γ + 1)).monotone (zero_le (a := _))
      _ = nextSec m g (α + ω ^ (y + 1)) β := sec_nextSec m hgn hgp hγ1
  induction d with
  | zero => exact ⟨0, ht, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
  | top => exact ⟨0, ht, .zero, hΩ_lt 0⟩
  | @old u hu =>
    rcases lt_or_ge u t with k | k
    · refine ⟨u, k, .old hu, hlt_of_lt_idx ?_⟩
      calc u < ω ^ (u + 1) := (lt_add_one u).trans_le (right_le_opow _ one_lt_omega0)
        _ ≤ α + ω ^ (u + 1) := le_add_self
    · have hz' := hz.trans_le (nextSec_le_iSup_of_limit m hgn hgp hαt_pos hlam β)
      obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
      obtain ⟨y, hy, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_opow one_lt_omega0)) ht hγ
      have hγ' : γ < α + ω ^ (y + 1) := hm (y + 1) (lt_add_one y)
      refine ⟨y, hy, .old (hy.trans (k.trans_lt hu)), ?_⟩
      calc u < Sec m g γ (β + 1) := hltγ
        _ ≤ Sec m g γ (nextSec m g (α + ω ^ (y + 1)) β) :=
          (sec_normal m hgn hgp γ).monotone (add_one_le_nextSec m g _ β)
        _ = nextSec m g (α + ω ^ (y + 1)) β := sec_nextSec m hgn hgp hγ'
  | add _ _ r s =>
    obtain ⟨y₁, hy₁, h₁, l₁⟩ := r (le_self_add.trans_lt hz)
    obtain ⟨y₂, hy₂, h₂, l₂⟩ := s (le_add_self.trans_lt hz)
    refine ⟨max y₁ y₂, max_lt hy₁ hy₂, hullS_max h₁ h₂, ?_⟩
    exact isPrincipal_add_of_E (hE _)
      (l₁.trans_le (hmono (le_max_left ..))) (l₂.trans_le (hmono (le_max_right ..)))
  | exp _ r =>
    obtain ⟨y, hy, hc, l⟩ := r ((right_le_opow _ one_lt_omega0).trans_lt hz)
    exact ⟨y, hy, hc, opow_lt_of_E (hE y) l⟩
  | @veb l' x' hl' hx' ihl' ihx' =>
    let L0 := p ++ List.replicate (m + 1) 0
    let N := max l'.length L0.length
    let l₁ := List.replicate (N - l'.length) 0 ++ l'
    let p_pad := List.replicate (N - L0.length) 0 ++ p
    have hl₁_eq : V band l₁ = V band l' := V_replicate_zero_append bandNormal band_pos _ l'
    have hL0_len : L0.length = p.length + (m + 1) := by simp [L0]
    have hl₁_len : l₁.length = p_pad.length + (m + 1) := by
      simp only [l₁, p_pad, List.length_append, List.length_replicate, hL0_len, N]; omega
    let l₁_pref := l₁.take p_pad.length
    let l₁_suf := l₁.drop p_pad.length
    have hl₁_split : l₁ = l₁_pref ++ l₁_suf := (List.take_append_drop p_pad.length l₁).symm
    have hpref_len : l₁_pref.length = p_pad.length := by
      simp [l₁_pref, hl₁_len]
    have hsuf_len : l₁_suf.length = m + 1 := by
      simp [l₁_suf, hl₁_len]
    have hpeel_pad : peel m band p_pad = g := by
      show peel m band (List.replicate (N - L0.length) 0 ++ p) = peel m band p
      rw [peel_eq_V m bandNormal band_pos, peel_eq_V m bandNormal band_pos, List.append_assoc]
      exact V_replicate_zero_append bandNormal band_pos _ _
    rcases list_lex_trichotomy hpref_len with hpeq |
        ⟨q, b₁, b₂, r₁, r₂, h1, h2, hrlen, hlt⟩ |
        ⟨q, b₁, b₂, r₁, r₂, h1, h2, hrlen, hgt⟩
    · -- `l₁_pref = p_pad`: peel `p_pad`, leaving `l₁_suf = a₁ :: t₁` of length `m + 1`!
      cases hsuf : l₁_suf with
      | nil => simp [hsuf] at hsuf_len
      | cons a₁ t₁ =>
        have ht₁_len : t₁.length = m := by simpa [hsuf] using hsuf_len
        have ha₁_hull : HullS a a₁ := by
          have hmem : a₁ ∈ l₁ := by rw [hl₁_split, hsuf]; exact List.mem_append_right _ (List.mem_cons_self ..)
          rcases List.mem_append.mp hmem with hrep | hmem_l'
          · rw [List.eq_of_mem_replicate hrep]; exact .zero
          · exact hl' a₁ hmem_l'
        have hz_eq : V band l' x' = V (Sec m g a₁) t₁ x' := by
          rw [← hl₁_eq, hl₁_split, hpeq, hsuf,
            V_append_eq_peel m band p_pad (a₁ :: t₁) (by simp [ht₁_len]), hpeel_pad, V_cons, ht₁_len]
        rcases lt_or_ge a₁ (α + ω ^ t) with hlt_a | hge_a
        · obtain ⟨y₁, hy₁, hc₁, ha₁_lt⟩ := interpolateS e ha₁_hull ht α hlt_a
          have ht₁_bound : ∀ c ∈ t₁, ∃ y < t, HullS a y ∧ c < nextSec m g (α + ω ^ (y + 1)) β := by
            intro c hc
            have hmem : c ∈ l₁ := by
              rw [hl₁_split, hsuf]; exact List.mem_append_right _ (List.mem_cons_of_mem a₁ hc)
            rcases List.mem_append.mp hmem with hrep | hmem_l'
            · rw [List.eq_of_mem_replicate hrep]; exact ⟨0, ht, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
            · exact ihl' c hmem_l' ((mem_le_V bandNormal band_pos hmem_l' x').trans_lt hz)
          obtain ⟨y₂, hy₂, hc₂, ht₁_lt⟩ := hullS_list_bound hmono ht ht₁_bound
          obtain ⟨y₃, hy₃, hc₃, hx'_lt⟩ := ihx'
            (((V_normal bandNormal band_pos l').strictMono.id_le x').trans_lt hz)
          let y := max y₁ (max y₂ y₃)
          refine ⟨y, max_lt hy₁ (max_lt hy₂ hy₃), hullS_max hc₁ (hullS_max hc₂ hc₃), ?_⟩
          let Y := nextSec m g (α + ω ^ (y + 1)) β
          have ha₁_lt' : a₁ < α + ω ^ (y + 1) :=
            ha₁_lt.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
              (add_le_add (le_max_left ..) le_rfl)))
          have hY_lim : IsSuccLimit Y := isSuccLimit_of_E (hE y)
          have hY_succ : Y ∈ Set.range (Sec m g (a₁ + 1)) :=
            nextSec_mem_range_sec m hgn hgp ha₁_lt'
          have hfix : V (Sec m g a₁) t₁ Y = Y :=
            V_sec_fix_of_succ_range m hgn hgp hY_lim hY_succ ht₁_len
              (fun c hc => (ht₁_lt c hc).trans_le (hmono ((le_max_left ..).trans (le_max_right ..))))
          change V band l' x' < Y
          rw [hz_eq, ← hfix]
          exact (V_normal (sec_normal m hgn hgp a₁) (sec_pos m hgn hgp a₁) t₁).strictMono
            (hx'_lt.trans_le (hmono ((le_max_right ..).trans (le_max_right ..))))
        · refine ⟨0, ht, .zero, ?_⟩
          have hle_β : V band l' x' ≤ β := by
            by_contra! hgt_β
            have hz_range : V band l' x' ∈ Set.range (Sec m g a₁) := by
              rw [hz_eq]
              exact V_mem_range_base (sec_normal m hgn hgp a₁) (sec_pos m hgn hgp a₁) t₁ x'
            have hfix_all : ∀ δ < α + ω ^ t, stepFn m g δ (V band l' x') = V band l' x' := by
              intro δ hδ
              obtain ⟨u, hu⟩ := hz_range
              rw [← hu]
              exact stepFn_fix_of_lt m hgn hgp (hδ.trans_le hge_a) u
            exact hz.not_ge (nextSec_le_of_fix m hgn hgp (add_one_le_of_lt hgt_β) hfix_all)
          exact hle_β.trans_lt (lt_nextSec m g _ β)
    · -- `l₁_pref <ₗₑₓ p_pad`: `b₁ < b₂` at position `q`!
      let k := r₂.length + (m + 1)
      let t₁ := r₁ ++ l₁_suf
      let t₂ := r₂ ++ List.replicate (m + 1) 0
      have ht₁_len : t₁.length = k := by simp [t₁, k, hrlen, hsuf_len]
      have ht₂_len : t₂.length = k := by simp [t₂, k]
      have ht₁_bound : ∀ c ∈ t₁, ∃ y < t, HullS a y ∧ c < nextSec m g (α + ω ^ (y + 1)) β := by
        intro c hc
        have hmem : c ∈ l₁ := by
          rw [hl₁_split, h1, List.append_assoc, List.cons_append]
          exact List.mem_append_right q (List.mem_cons_of_mem b₁ hc)
        rcases List.mem_append.mp hmem with hrep | hmem_l'
        · rw [List.eq_of_mem_replicate hrep]; exact ⟨0, ht, .zero, (omega_pos 1).trans (hΩ_lt 0)⟩
        · exact ihl' c hmem_l' ((mem_le_V bandNormal band_pos hmem_l' x').trans_lt hz)
      obtain ⟨y₁, hy₁, hc₁, ht₁_lt⟩ := hullS_list_bound hmono ht ht₁_bound
      obtain ⟨y₂, hy₂, hc₂, hx'_lt⟩ := ihx'
        (((V_normal bandNormal band_pos l').strictMono.id_le x').trans_lt hz)
      let y := max y₁ y₂
      refine ⟨y, max_lt hy₁ hy₂, hullS_max hc₁ hc₂, ?_⟩
      let Y := nextSec m g (α + ω ^ (y + 1)) β
      have hY_lim : IsSuccLimit Y := isSuccLimit_of_E (hE y)
      have hY_fix_g : g Y = Y := by
        have h := sec_nextSec m hgn hgp (hαy_pos y) (β := β)
        rwa [sec_zero m hgn hgp] at h
      have hY_range : Y ∈ Set.range (Sec k (peel k band q) b₂) := by
        have hlen2 : (b₂ :: t₂).length = k + 1 := by simp [ht₂_len]
        have hg_eq : g Y = V (Sec k (peel k band q) b₂) t₂ Y := by
          rw [← hpeel_pad, peel_eq_V m bandNormal band_pos p_pad, h2,
            List.append_assoc, List.cons_append,
            V_append_eq_peel k band q (b₂ :: t₂) hlen2, V_cons, ht₂_len]
        rw [← hY_fix_g, hg_eq]
        exact V_mem_range_base
          (sec_normal k (peel_normal k bandNormal band_pos q) (peel_pos k bandNormal band_pos q) b₂)
          (sec_pos k (peel_normal k bandNormal band_pos q) (peel_pos k bandNormal band_pos q) b₂) t₂ Y
      have hY_succ : Y ∈ Set.range (Sec k (peel k band q) (b₁ + 1)) :=
        mem_range_sec_of_lt (peel_normal k bandNormal band_pos q)
          (peel_pos k bandNormal band_pos q) hlt hY_range
      have hfix : V (Sec k (peel k band q) b₁) t₁ Y = Y :=
        V_sec_fix_of_succ_range k (peel_normal k bandNormal band_pos q)
          (peel_pos k bandNormal band_pos q) hY_lim hY_succ ht₁_len
          (fun c hc => (ht₁_lt c hc).trans_le (hmono (le_max_left ..)))
      have hlen1 : (b₁ :: t₁).length = k + 1 := by simp [ht₁_len]
      have hz_eq : V band l' x' = V (Sec k (peel k band q) b₁) t₁ x' := by
        rw [← hl₁_eq, hl₁_split, h1, List.append_assoc, List.cons_append,
          V_append_eq_peel k band q (b₁ :: t₁) hlen1, V_cons, ht₁_len]
      change V band l' x' < Y
      rw [hz_eq, ← hfix]
      exact (V_normal (sec_normal k (peel_normal k bandNormal band_pos q)
        (peel_pos k bandNormal band_pos q) b₁)
        (sec_pos k (peel_normal k bandNormal band_pos q)
          (peel_pos k bandNormal band_pos q) b₁) t₁).strictMono
        (hx'_lt.trans_le (hmono (le_max_right ..)))
    · -- `p_pad <ₗₑₓ l₁_pref`: `b₂ < b₁` at position `q`!
      let k := r₂.length + (m + 1)
      let t₁ := r₁ ++ l₁_suf
      have ht₁_len : t₁.length = k := by simp [t₁, k, hrlen, hsuf_len]
      by_cases hbig : ∀ c ∈ r₂, c < V band l' x'
      · rcases lt_or_ge (V band l' x') (α + ω ^ t) with hlt_α | hge_α
        · obtain ⟨y, hy, hc, l⟩ := interpolateS e (.veb hl' hx') ht α hlt_α
          exact ⟨y, hy, hc, hlt_of_lt_idx l⟩
        · refine ⟨0, ht, .zero, ?_⟩
          have hle_β : V band l' x' ≤ β := by
            by_contra! hgt_β
            have hz_lim : IsSuccLimit (V band l' x') := isSuccLimit_of_E (V_band_E l' x')
            have hz_range : V band l' x' ∈ Set.range (Sec k (peel k band q) b₁) := by
              have hlen1 : (b₁ :: t₁).length = k + 1 := by simp [ht₁_len]
              have hz_eq : V band l' x' = V (Sec k (peel k band q) b₁) t₁ x' := by
                rw [← hl₁_eq, hl₁_split, h1, List.append_assoc, List.cons_append,
                  V_append_eq_peel k band q (b₁ :: t₁) hlen1, V_cons, ht₁_len]
              rw [hz_eq]
              exact V_mem_range_base
                (sec_normal k (peel_normal k bandNormal band_pos q) (peel_pos k bandNormal band_pos q) b₁)
                (sec_pos k (peel_normal k bandNormal band_pos q) (peel_pos k bandNormal band_pos q) b₁) t₁ x'
            have hz_succ : V band l' x' ∈ Set.range (Sec k (peel k band q) (b₂ + 1)) :=
              mem_range_sec_of_lt (peel_normal k bandNormal band_pos q)
                (peel_pos k bandNormal band_pos q) hgt hz_range
            have hfix_all : ∀ δ < α + ω ^ t, stepFn m g δ (V band l' x') = V band l' x' := by
              intro δ hδ
              have hδ_lt : δ < V band l' x' := hδ.trans_le hge_α
              have hδ1_lt : δ + 1 < V band l' x' := hz_lim.add_one_lt hδ_lt
              -- Show `Sec m g (δ + 1) (V band l' x') = V band l' x'`
              let t₂' := r₂ ++ (δ + 1) :: List.replicate m 0
              have ht₂'_len : t₂'.length = k := by simp [t₂', k]
              have ht₂'_lt : ∀ c ∈ t₂', c < V band l' x' := by
                intro c hc
                rcases List.mem_append.mp hc with hr | hcons
                · exact hbig c hr
                · rcases List.mem_cons.mp hcons with rfl | hrep
                  · exact hδ1_lt
                  · rw [List.eq_of_mem_replicate hrep]; exact ep (V_band_E l' x')
              have hsec_fix : Sec m g (δ + 1) (V band l' x') = V band l' x' := by
                have hlen2 : (b₂ :: t₂').length = k + 1 := by simp [ht₂'_len]
                rw [← hpeel_pad, sec_peel_eq_V m bandNormal band_pos p_pad (δ + 1), h2,
                  List.append_assoc, List.cons_append,
                  V_append_eq_peel k band q (b₂ :: t₂') hlen2, V_cons, ht₂'_len]
                exact V_sec_fix_of_succ_range k (peel_normal k bandNormal band_pos q)
                  (peel_pos k bandNormal band_pos q) hz_lim hz_succ ht₂'_len ht₂'_lt
              rw [← hsec_fix]
              exact stepFn_fix_of_lt m hgn hgp (lt_add_one δ) (V band l' x')
            exact hz.not_ge (nextSec_le_of_fix m hgn hgp (add_one_le_of_lt hgt_β) hfix_all)
          exact hle_β.trans_lt (lt_nextSec m g _ β)
      · push Not at hbig
        obtain ⟨c, hc, hle⟩ := hbig
        have hmem_L0 : c ∈ p_pad ++ List.replicate (m + 1) 0 := by
          rw [h2, List.append_assoc, List.cons_append]
          exact List.mem_append_right q (List.mem_cons_of_mem b₂ (List.mem_append_left _ hc))
        have hcle : c ≤ g 0 := by
          rw [← hpeel_pad, peel_eq_V m bandNormal band_pos p_pad]
          exact mem_le_V bandNormal band_pos hmem_L0 0
        exact ⟨0, ht, .zero, ((hle.trans hcle).trans hβ).trans_lt (lt_nextSec m g _ β)⟩

/-! ### Section 2b: `ReflectS` and `psiS` -/

def ReflectS (a t : O) : Prop :=
  E a ∧ ∀ ⦃z⦄, z < t → HullS a z → ∀ ⦃x⦄, x < a → ∃ b, x < b ∧ b < a ∧ ReflectS b z
termination_by t

theorem reflectS_iff {a t : O} :
    ReflectS a t ↔ E a ∧ ∀ ⦃z⦄, z < t → HullS a z → ∀ ⦃x⦄, x < a → ∃ b, x < b ∧ b < a ∧ ReflectS b z := by
  rw [ReflectS]

theorem ReflectS.e {a t : O} (h : ReflectS a t) : E a := (reflectS_iff.mp h).1

theorem ReflectS.sub {a t : O} (h : ReflectS a t) {z : O} (hz : z < t) (c : HullS a z) {x : O}
    (hx : x < a) : ∃ b, x < b ∧ b < a ∧ ReflectS b z :=
  (reflectS_iff.mp h).2 hz c hx

theorem ReflectS.down {a s t : O} (h : ReflectS a t) (hst : s ≤ t) : ReflectS a s :=
  reflectS_iff.mpr ⟨h.e, fun _ hz c _ hx => h.sub (hz.trans_le hst) c hx⟩

theorem existsCapS (t : O) (x : O) (l : x < Ω) : ∃ a, x < a ∧ a < Ω ∧ ReflectS a t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio Ω) : ∃ z : Set.Iio Ω, y.val < z.val ∧ ω ^ y.val ≤ z.val ∧
        ∀ u < t, HullS y.val u → ∃ b, y.val < b ∧ b < z.val ∧ ReflectS b u := by
      let s := {u | HullS y.val u ∧ u < t}
      haveI : Countable s := ((smallHullS y.2).mono (show s ⊆ _ from fun _ d => d.1)).to_subtype
      choose f hf using fun u : s => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : s, f u + 1
      have hw : w < Ω := Ordinal.iSup_lt_omega_one fun u => omegaSucc (hf u).2.1
      refine ⟨⟨max (ω ^ y.val + 1) w, max_lt (omegaSucc (omegaPow y.2)) hw⟩, ?_, ?_, ?_⟩
      · exact ((right_le_opow _ one_lt_omega0).trans_lt (lt_add_one _)).trans_le (le_max_left ..)
      · exact le_self_add.trans (le_max_left ..)
      intro u ut hu; let j : s := ⟨u, hu, ut⟩
      exact ⟨_, (hf j).1, (lt_add_one _).trans_le ((Ordinal.le_iSup (fun k => f k + 1) j).trans
        (le_max_right ..)), (hf j).2.2⟩
    choose g hg using step
    let seq (n : ℕ) := g^[n] ⟨x, l⟩
    let f (n : ℕ) := (seq n).val
    have eq (n) : seq (n + 1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      unfold f; rw [eq]; exact (hg _).1
    have low (n) : f n < ⨆ j, f j := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)
    refine ⟨_, low 0, Ordinal.iSup_lt_omega_one (fun n => (seq n).2), ?_⟩
    rw [reflectS_iff]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n + 1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j, r⟩ := finiteSupportS m.monotone c
    obtain ⟨k, h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    obtain ⟨b, l', b', d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n + 1) := by unfold f; rw [eq]; exact b'
    exact ⟨b, (h.trans_le (m.monotone (le_max_right ..))).trans l', bn.trans (low _), d⟩

noncomputable def psiS (t x : O) : O := sInf {a | x < a ∧ ReflectS a t}

theorem psiSSpec (t : O) {x : O} (hx : x < Ω) :
    x < psiS t x ∧ psiS t x < Ω ∧ ReflectS (psiS t x) t := by
  obtain ⟨a, hxa, ha, hra⟩ := existsCapS t x hx
  have hmem : psiS t x ∈ {b | x < b ∧ ReflectS b t} := csInf_mem ⟨a, hxa, hra⟩
  exact ⟨hmem.1, (csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ ReflectS b t} from ⟨hxa, hra⟩)).trans_lt ha, hmem.2⟩

theorem leastS {a x t : O} (hx : x < a) (hr : ReflectS a t) : psiS t x ≤ a :=
  csInf_le (OrderBot.bddBelow _) (show a ∈ {b | x < b ∧ ReflectS b t} from ⟨hx, hr⟩)

theorem psiS_mono {s t x : O} (hst : s ≤ t) (hx : x < Ω) : psiS s x ≤ psiS t x :=
  leastS (psiSSpec t hx).1 ((psiSSpec t hx).2.2.down hst)

theorem psiS_strictMono_of_hull {s t x : O} (hst : s < t) (hx : x < Ω) (hs : HullS (psiS t x) s) :
    psiS s x < psiS t x := by
  have hspec := psiSSpec t hx
  obtain ⟨b, hxb, hba, hrb⟩ := hspec.2.2.sub hst hs hspec.1
  exact (leastS hxb hrb).trans_lt hba

end HullAndInterpolation

/-! ### Section 3: Generalized `HullS`-based lower semantics (`TestS`, `IsBaseS`, `StrongAllS`, `woodTestS`) -/

section LowerSemanticsS

variable {α β : Type} {p q t w i : O} {P : Fam α} {L : Fam β}

structure TestS (α : Type) where
  r : Rel α
  refl : ∀ x v, r x v v
  R : Check α
  join : ∀ {p t P}, (∃ b ≤ p, ∃ w, Part r R P b w) →
    (∀ a, E a → p < a → ∀ z < t, HullS a z → ∃ q < a, ∃ w, z < w ∧ Part r R P q w) → R p t P

theorem TestS.project (A : TestS α) (d : A.R p t P) {Q} (l : Drop A.r p Q P) : A.R p t Q :=
  A.join ⟨p, le_rfl, t, P, d, l⟩ fun _ _ h _ z _ => ⟨p, h, t, z, P, d, l⟩

theorem TestS.weaken (A : TestS α) (d : A.R p t P) (h : p ≤ q) (k : w ≤ t) : A.R q w P := by
  have u : Part A.r A.R P p t := ⟨P, d, fun _ _ _ v => ⟨_, v, A.refl ..⟩⟩
  exact A.join ⟨p, h, t, u⟩ fun _ _ l _ z _ => ⟨p, h.trans_lt l, t, z.trans_le k, u⟩

def LiftS (A : TestS α) (op : α → β → α) : Check β := fun p t L =>
  ∀ ⦃q v G⦄, p ≤ q → A.R q v G → A.R q (bill v t) (pair op G L)

def promoteS (A : TestS α) (op : α → β → α) (r : Rel β) (re : ∀ x v, r x v v)
    (mo : ∀ {x v w}, r x v w → ∀ g, A.r x (op g v) (op g w)) : TestS β where
  r := r
  refl := re
  R := LiftS A op
  join := by
    intro p t P first co q v G pq d
    have sub {b w} (h : Part r (LiftS A op) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part A.r A.R (pair op G P) c (bill v w) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (A.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, mo le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine A.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos (zero_le (a := u)))),
        sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := interpolateS e c k v hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, bill v w, m.trans_le (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j))), sub s (le_max_left ..) (le_max_right ..)⟩

def BaseS : Check F := fun p t G =>
  (∀ ⦃g⦄, G g → ∀ ⦃x⦄, p ≤ ht x → ht x < ht (g x)) ∧
  ∀ ⦃a⦄, p < a → Cof G a → ReflectS a t

def groundS : TestS F where
  r := fun x g f => ht (g x) ≤ ht (f x)
  refl := fun _ _ => le_rfl
  R := BaseS
  join := by
    rintro p t G ⟨b, bp, u, L, d, s⟩ co
    constructor
    · intro g hg x hx
      obtain ⟨w, hw, l⟩ := s (bp.trans hx) hg
      exact (d.1 hw (bp.trans hx)).trans_le l
    intro a pa c
    have close {q w} (qa : q < a) (v : Part (fun x g f => ht (g x) ≤ ht (f x)) BaseS G q w) :
        ReflectS a w := by
      obtain ⟨J, j, k⟩ := v
      apply j.2 qa; intro y ya
      obtain ⟨g, hg, x, hx, l⟩ := c _ (max_lt qa ya)
      obtain ⟨w, hw, m⟩ := k ((le_max_left ..).trans hx) hg
      exact ⟨_, hw, _, (le_max_right ..).trans hx, m.trans_lt l⟩
    have e := (close (bp.trans_lt pa) (w := u) ⟨L, d, s⟩).e
    rw [reflectS_iff]; refine ⟨e, ?_⟩
    intro z hz f y l
    obtain ⟨q, qa, w, j, v⟩ := co a e pa z hz f
    obtain ⟨b, h, k, r⟩ := (close qa v).sub j f l
    exact ⟨b, h, k, r⟩

def bodiesS : TestS B := promoteS groundS (fun g b => b g)
  (fun x b c => ∀ g, ht (b g x) ≤ ht (c g x)) (fun _ _ _ => le_rfl) (fun h => h)

private theorem throughS {x v w} (h : Branch x v w) (b : B) : bodiesS.r x (copy b v) (copy b w) := by
  change ∀ g, ht (copy b v g x) ≤ ht (copy b w g x)
  intro g
  induction h with
  | same => exact le_rfl
  | @lim f n _ ih => rw [copy, ht]; exact ih.trans (Ordinal.le_iSup _ n)
  | ask _ ih => rw [copy]; exact ih

private theorem viaS {x v w} (h : Branch x v w) (u : D) : Branch x (request u v) (request u w) := by
  induction h with
  | same => exact .same _
  | @lim f n _ ih => rw [request]; exact .lim (n := n) ih
  | ask _ ih => rw [request]; exact .ask ih

theorem rollS (A : TestS α) (op : α → β → α) (d : A.R p t P) (u : 0 < w)
    (step : ∀ {v G}, A.R p v G → A.R p (v + w) (pair op G L)) {Q}
    (sel : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∀ n : ℕ, ∃ g, P g ∧ ∃ b, L b ∧
      A.r x (dy (fun a => op a b) g n) v) : A.R p (t + w * ω) Q := by
  have aux (j : ℕ) : ∃ H, A.R p (t + w * (j : O)) H ∧
      ∀ g, P g → ∀ b, L b → H ((fun a => op a b)^[j] g) := by
    induction j with
    | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨P, d, fun _ h _ _ => h⟩
    | succ j ih =>
      obtain ⟨H, r, h⟩ := ih
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
      refine ⟨_, step r, fun g hg b hb => ?_⟩
      rw [Function.iterate_succ_apply']; exact ⟨_, h g hg b hb, b, hb, rfl⟩
  have sub (n : ℕ) : Part A.r A.R Q p (t + w * ((2 ^ n : ℕ) : O)) := by
    obtain ⟨H, r, h⟩ := aux (2 ^ n)
    refine ⟨H, r, fun x hx v hv => ?_⟩
    obtain ⟨g, hg, b, hb, l⟩ := sel hx hv n
    exact ⟨_, h g hg b hb, l⟩
  refine A.join ⟨p, le_rfl, _, sub 0⟩ ?_
  intro a _ pa z hz _
  obtain ⟨j, h⟩ := dyCof ((isNormal_add_right t).comp (isNormal_mul_right u)) hz
  exact ⟨p, pa, _, h, sub j⟩

theorem riseS (A : TestS α) (op : α → β → α) (s : β → β)
    (sel : ∀ x g b n, A.r x (dy (fun a => op a b) g n) (op g (s b)))
    (d : LiftS A op p t L) : LiftS A op p (t + 1) (fun v => ∃ b, L b ∧ v = s b) := by
  intro q v G pq r
  rw [O13Gain2.bill, opow_add_one]
  refine rollS A op (L := L) r (opow_pos _ omega0_pos) (fun h => d pq h) ?_
  rintro x _ _ ⟨g, hg, _, ⟨b, hb, rfl⟩, rfl⟩ n
  exact ⟨g, hg, b, hb, sel ..⟩

structure SchemeS (A : TestS α) (op : α → S → α) : Prop where
  trans : ∀ {x u v w}, A.r x u v → A.r x v w → A.r x u w
  lim : ∀ x g v n, A.r x (op g (v n)) (op g (.lim v))
  suc : ∀ x g y n, A.r x (dy (fun a => op a y) g n) (op g (.s y))
  zero : ∀ {p t P}, A.R p t P → A.R p (t + 1) (pair op P (· = .z))

theorem nodesS {A : TestS α} {op : α → S → α} (m : SchemeS A op) (i : O)
    (d : A.R p t P) : A.R p (t + ω ^ i) (pair op P (above i)) := by
  induction i using Ordinal.limitRecOn generalizing P t with
  | zero =>
    rw [opow_zero]; apply A.project (m.zero d)
    rintro x _ _ ⟨g, hg, y, _, rfl⟩
    have h (v : S) : A.r x (op g .z) (op g v) := by
      induction v with
      | z => exact A.refl ..
      | s v ih => exact m.trans ih (m.suc x g v 0)
      | lim v ih => exact m.trans (ih 0) (m.lim x g v 0)
    exact ⟨_, ⟨g, hg, .z, rfl, rfl⟩, h y⟩
  | add_one i ih =>
    rw [opow_add_one]; refine rollS A op (L := above i) d (opow_pos _ omega0_pos) (fun r => ih r) ?_
    rintro x _ _ ⟨g, hg, y, hy, rfl⟩ n
    refine ⟨g, hg, ?_⟩
    have k : i < ht y := lt_of_lt_of_le (lt_add_one i) hy
    clear hy
    induction y with
    | z => exact False.elim ((not_lt_of_ge zero_le) k)
    | s y => exact ⟨y, lt_add_one_iff.mp k, m.suc ..⟩
    | lim v hv =>
      rw [ht] at k
      obtain ⟨b, bh⟩ := Ordinal.lt_iSup_iff.mp k
      obtain ⟨w, hw, r⟩ := hv b bh
      exact ⟨w, hw, m.trans r (m.lim ..)⟩
  | limit i li ih =>
    have sub (j) (u : j < i) : Part A.r A.R (pair op P (above i)) p (t + ω ^ j) := by
      refine ⟨_, ih j u d, ?_⟩
      rintro x _ _ ⟨g, hg, y, hy, rfl⟩
      exact ⟨_, ⟨g, hg, y, u.le.trans hy, rfl⟩, A.refl ..⟩
    refine A.join ⟨p, le_rfl, _, sub 0 li.pos⟩ ?_
    intro a _ pa z hz _
    obtain ⟨y, hy, b⟩ := pre ((isNormal_add_right t).comp (isNormal_opow one_lt_omega0)) li.pos hz
    exact ⟨p, pa, _, b (y + 1) (lt_add_one y), sub _ (li.add_one_lt hy)⟩

theorem diagonalS {A : TestS α} {op : α → S → α} (m : SchemeS A op)
    (d : A.R p t P) {Q} (s : ∀ ⦃x⦄, p ≤ ht x → ∀ ⦃v⦄, Q v → ∃ g, P g ∧ A.r x (op g x) v) :
    A.R p (bill t Ω) Q := by
  have sub (i) (l : p ≤ i) : Part A.r A.R Q i (t + ω ^ i) := by
    refine ⟨_, nodesS m i (A.weaken d l le_rfl), fun x hx v hv => ?_⟩
    obtain ⟨g, hg, u⟩ := s (l.trans hx) hv
    exact ⟨_, ⟨g, hg, x, hx, rfl⟩, u⟩
  refine A.join ⟨p, le_rfl, _, sub p le_rfl⟩ ?_
  intro a e pa z hz c
  obtain ⟨y, hy, f, b⟩ := interpolateS e c (omega_pos 1) t hz
  have ya := plus e (oldHullS e f hy) (big e)
  exact ⟨_, max_lt pa ya, _, b.trans_le (add_le_add le_rfl (opow_le_opow_right omega0_pos
    (le_max_right ..))), sub _ (le_max_left ..)⟩

private theorem orbitS {G : Fam F} (d : BaseS p t G) {g} (hg : G g) {x} (hx : p ≤ ht x) :
    ht x < ht (forest g .z x) ∧ ReflectS (ht (forest g .z x)) t := by
  let v (n : ℕ) := ht (g^[n] x)
  have inc (n : ℕ) : v n < v (n + 1) := by
    have l : p ≤ ht (g^[n] x) := by
      induction n with
      | zero => exact hx
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (d.1 hg ih).le
    unfold v; rw [Function.iterate_succ_apply']; exact d.1 hg l
  have mono := strictMono_nat_of_lt_succ inc
  have bound (n) : v n < ht (forest g .z x) := by
    rw [forest, ht]; exact (mono (Nat.lt_two_pow_self (n := n))).trans_le
      (Ordinal.le_iSup (fun j => ht (dy g x j)) n)
  refine ⟨bound 0, d.2 (hx.trans_lt (bound 0)) ?_⟩
  intro y hy; rw [forest, ht] at hy
  obtain ⟨n, h⟩ := Ordinal.lt_iSup_iff.mp hy
  refine ⟨g, hg, _, h.le, ?_⟩
  simpa only [v, dy, Function.iterate_succ_apply'] using bound (2 ^ n + 1)

private theorem groveS : SchemeS groundS forest := by
  refine ⟨fun l h => le_trans l h, ?_, ?_, ?_⟩
  · intro x g v n; change ht _ ≤ ht _; rw [forest.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n; change ht _ ≤ ht _; rw [forest, ht]; exact Ordinal.le_iSup _ n
  intro p t G d
  change BaseS p (t + 1) _
  constructor
  · rintro _ ⟨g, hg, _, rfl, rfl⟩ x hx; exact (orbitS d hg hx).1
  intro a pa c
  have co (y) (h : y < a) : ∃ b < a, y < b ∧ ReflectS b t := by
    obtain ⟨_, ⟨g, hg, _, rfl, rfl⟩, x, hx, b⟩ := c _ (max_lt pa h)
    obtain ⟨l, r⟩ := orbitS d hg ((le_max_left ..).trans hx)
    exact ⟨_, b, ((le_max_right ..).trans hx).trans_lt l, r⟩
  rw [reflectS_iff]; constructor
  · refine le_antisymm (le_of_not_gt ?_) (right_le_opow _ one_lt_omega0)
    intro h
    obtain ⟨y, hy, m⟩ := pre (isNormal_opow one_lt_omega0) (zero_le.trans_lt pa) h
    obtain ⟨b, ba, yb, r⟩ := co y hy
    exact ba.not_ge ((m b yb).trans_eq r.e).le
  intro z hz _ x l
  obtain ⟨b, k, m, r⟩ := co x l
  exact ⟨b, m, k, r.down (lt_add_one_iff.mp hz)⟩

private theorem deltaRankS : bodiesS.R 0 Ω (one delta) := by
  change LiftS groundS (fun g (b : B) => b g) _ _ _
  intro p v G _ r
  apply diagonalS groveS r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, groundS.refl ..⟩

private theorem stemsS : SchemeS bodiesS body := by
  refine ⟨fun l h g => le_trans (l g) (h g), ?_, ?_, ?_⟩
  · intro x g v n b; rw [body.eq_3, ht]; exact Ordinal.le_iSup _ n
  · intro x g y n b; rw [body, ht]; exact Ordinal.le_iSup _ n
  intro p t P d
  have r := riseS groundS (fun g (b : B) => b g) (fun b => body b .z) (fun x g b n => by
    change ht _ ≤ ht _; rw [body, ht]; exact Ordinal.le_iSup _ n) d
  apply bodiesS.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, bodiesS.refl _ _⟩

def stageS0 : TestS D := promoteS bodiesS copy Branch (fun _ _ => .same _) throughS

structure IsBaseS (A : TestS D) : Prop where
  rel : A.r = Branch
  zero : A.R 0 Ω (one .z)
  succ : ∀ {p t P}, A.R p t P → A.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b)

theorem stageS0_isBaseS : IsBaseS stageS0 where
  rel := rfl
  zero := by
    change LiftS bodiesS copy _ _ _
    intro p v G _ r
    apply diagonalS stemsS r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, fun b => by rw [copy]⟩
  succ := fun d => riseS bodiesS copy D.s (fun x b u k g => by rw [copy, ht]; exact Ordinal.le_iSup _ k) d

def towerS (A : TestS D) (hrel : A.r = Branch) : ℕ → {B : TestS D // B.r = Branch}
  | 0 => ⟨A, hrel⟩
  | n + 1 => ⟨promoteS (towerS A hrel n).1 request Branch (fun _ _ => .same _) (by
      intro x v w h u; rw [(towerS A hrel n).2]; exact viaS h u), rfl⟩

private theorem hangingS (A : TestS D) (hA : IsBaseS A) (n : ℕ) :
    SchemeS (towerS A hA.rel n).1 hang := by
  constructor
  · rw [(towerS A hA.rel n).2]; exact fun a b => chain a b
  · rw [(towerS A hA.rel n).2]; intro x g v k; rw [hang.eq_3]; exact .lim (n := k) (.same _)
  · rw [(towerS A hA.rel n).2]; intro x g y k; rw [hang]; exact .lim (n := k) (.same _)
  intro p t P d
  have r : (towerS A hA.rel n).1.R p (t + 1) (fun v => ∃ b, P b ∧ v = D.s b) := by
    cases n with
    | zero => exact hA.succ d
    | succ n =>
      exact riseS (towerS A hA.rel n).1 request D.s (fun x g u k => by
        rw [(towerS A hA.rel n).2, request]; exact .lim (n := k) (.same _)) d
  apply (towerS A hA.rel n).1.project r
  rintro x _ _ ⟨g, hg, _, rfl, rfl⟩; rw [hang]; exact ⟨_, ⟨g, hg, rfl⟩, (towerS A hA.rel n).1.refl ..⟩

def StrongAllFamS (p t : O) (G : Fam D) : Prop :=
  ∀ (A : TestS D) (hA : IsBaseS A) (n : ℕ), (towerS A hA.rel n).1.R p t G

def univDS : TestS D where
  r := Branch
  refl := fun _ _ => .same _
  R := StrongAllFamS
  join := by
    intro p t P first co A hA n
    have liftPart {b w} (h : Part Branch StrongAllFamS P b w) :
        Part (towerS A hA.rel n).1.r (towerS A hA.rel n).1.R P b w := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨L, l A hA n, ?_⟩
      rw [(towerS A hA.rel n).2]; exact s
    obtain ⟨b, bp, w, h⟩ := first
    refine (towerS A hA.rel n).1.join ⟨b, bp, w, liftPart h⟩ ?_
    intro a e pa z hz c
    obtain ⟨q, qa, w', j, s⟩ := co a e pa z hz c
    exact ⟨q, qa, w', j, liftPart s⟩

theorem startAllS : univDS.R 0 Ω (one .z) := by
  intro A hA n
  cases n with
  | zero => exact hA.zero
  | succ n =>
    change LiftS (towerS A hA.rel n).1 request _ _ _
    intro p v G _ r
    apply diagonalS (hangingS A hA n) r
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    rw [(towerS A hA.rel n).2, request]; exact ⟨g, hg, .ask (.same _)⟩

theorem univDS_to_base {p t : O} {G : Fam D} (d : univDS.R p t G) (A : TestS D) (hA : IsBaseS A) :
    A.R p t G := d A hA 0

theorem runRankS {t : O} {u : D} (d : univDS.R 0 t (one u)) : BaseS 0 t (one (run u)) := by
  have k : BaseS 0 0 (one K) := by
    refine ⟨O11Gain2.kRank.1, ?_⟩
    intro a p c; rw [reflectS_iff]
    exact ⟨(O11Gain2.kRank.2 p c).1, fun _ l => False.elim ((not_lt_of_ge zero_le) l)⟩
  have f : LiftS bodiesS copy 0 t (one u) := d stageS0 stageS0_isBaseS 0
  have b : LiftS groundS (fun g (c : B) => c g) 0 (bill Ω t) _ := f le_rfl deltaRankS
  have low (z v : O) : z ≤ bill v z := (right_le_opow _ one_lt_omega0).trans le_add_self
  apply groundS.project (groundS.weaken (b le_rfl k) le_rfl ((low t Ω).trans (low _ 0)))
  rintro x _ _ rfl; exact ⟨_, ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩, le_rfl⟩

theorem strongAllS_to_psiS {t : O} {u : D} (d : univDS.R 0 t (one u)) :
    psiS t 0 ≤ ht (run (send u (.s .z)) .z) :=
  leastS (by simpa [ht] using grows (send u (.s .z)) .z)
    ((runRankS d).2 (by simpa [ht] using grows (send u (.s .z)) .z) (closed u .z .z 0))

theorem strongAllS_dy_nu_mu_to_gain2 {t : O} {n : ℕ} (d : univDS.R 0 t (one (dy nu mu n seed .z))) :
    psiS t 0 ≤ BOCutSeries.gain 2 := by
  calc psiS t 0 ≤ ht (run (send (dy nu mu n seed .z) (.s .z)) .z) := strongAllS_to_psiS d
    _ ≤ ht (run O15Gain2.inner .z) := projectRunV (branch_send_dy_nu_mu_inner n .z)
    _ ≤ O9Gain2.mass (ht (run O15Gain2.inner .z)) := O9Gain2.massStrict.id_le _
    _ = BOCutSeries.gain 2 := O15Gain2.blockExact.symm

def woodTestS (Φ : O → O) (hΦ : InterpΦS Φ) : TestS U where
  r := woodRel
  refl := fun _ _ _ => .same _
  R := fun p t L =>
    ∀ ⦃q β G⦄, p ≤ q → univDS.R q (Φ β) G →
      univDS.R q (Φ (bill β t)) (pair (fun v u => u v) G L)
  join := by
    intro p t P first co q β G pq d
    have sub {b w} (h : Part woodRel (fun p t L => ∀ ⦃q β G⦄, p ≤ q → univDS.R q (Φ β) G →
        univDS.R q (Φ (bill β t)) (pair (fun v u => u v) G L)) P b w) {c} (bc : b ≤ c) (qc : q ≤ c) :
        Part univDS.r univDS.R (pair (fun v u => u v) G P) c (Φ (bill β w)) := by
      obtain ⟨L, l, s⟩ := h
      refine ⟨_, l bc (univDS.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨g, hg, y, hy, rfl⟩
      obtain ⟨u, hu, le⟩ := s (bc.trans hx) hy
      exact ⟨_, ⟨g, hg, u, hu, rfl⟩, le g⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univDS.join ⟨q, le_rfl, _, sub h (bp.trans pq) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q, qa, _, hz.trans_le (hΦ.normal.monotone (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (zero_le (a := u))))), sub h (bp.trans pq) le_rfl⟩
    obtain ⟨y, l, f, m⟩ := hΦ.interp e c k hz
    obtain ⟨b, ba, w, j, s⟩ := co a e (pq.trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, Φ (bill β w), m.trans_le (hΦ.normal.monotone (add_le_add le_rfl
      (opow_le_opow_right omega0_pos (add_one_le_of_lt j)))), sub s (le_max_left ..) (le_max_right ..)⟩

theorem woodSchemeS (Φ : O → O) (hΦ : InterpΦS Φ) : SchemeS (woodTestS Φ hΦ) wood where
  trans := fun h₁ h₂ v => chain (h₁ v) (h₂ v)
  lim := fun _ _ _ n _ => by rw [wood]; exact .lim (n := n) (.same _)
  suc := fun _ _ _ n _ => by rw [wood]; exact .lim (n := n) (.same _)
  zero := by
    intro p t P d q β G pq r
    have aux (j : ℕ) : ∃ H, univDS.R q (Φ (β + ω ^ t * (j : O))) H ∧
        ∀ g, G g → ∀ u, P u → H (u^[j] g) := by
      induction j with
      | zero => simp only [Nat.cast_zero, mul_zero, add_zero]; exact ⟨G, r, fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨H, hr, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, d pq hr, fun g hg u hu => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh g hg u hu, u, hu, rfl⟩
    have sub (n : ℕ) : Part univDS.r univDS.R
        (pair (fun v u => u v) G (pair wood P (· = .z))) q (Φ (β + ω ^ t * ((2 ^ n : ℕ) : O))) := by
      obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
      refine ⟨H, hr, ?_⟩
      rintro x _ _ ⟨g, hg, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      refine ⟨_, hh g hg u hu, ?_⟩
      rw [wood]; exact .lim (n := n) (.same _)
    rw [O13Gain2.bill, opow_add_one]
    refine univDS.join ⟨q, le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    obtain ⟨j, hj⟩ := dyCof (hΦ.normal.comp ((isNormal_add_right β).comp
      (isNormal_mul_right (opow_pos t omega0_pos)))) hz
    exact ⟨q, qa, _, hj, sub j⟩

def queryTestS (Φ : O → O) (hΦ : InterpΦS Φ) : TestS D :=
  promoteS (woodTestS Φ hΦ) query Branch (fun _ _ => .same _) (fun h u => query_branch_mono h u)

theorem queryTestS_isBaseS (Φ : O → O) (hΦ : InterpΦS Φ) : IsBaseS (queryTestS Φ hΦ) where
  rel := rfl
  zero := by
    change LiftS (woodTestS Φ hΦ) query _ _ _
    intro p v G _ r
    apply diagonalS (woodSchemeS Φ hΦ) r
    rintro x _ _ ⟨u, hu, _, rfl, rfl⟩
    refine ⟨u, hu, fun w => ?_⟩
    rw [query]; exact .ask (.same _)
  succ := fun d => riseS (woodTestS Φ hΦ) query D.s (fun _ _ _ n _ => by
    rw [query]; exact .lim (n := n) (.same _)) d

theorem mu_step_woodTestS {Φ : O → O} (hΦ : InterpΦS Φ) (hΦE : ∀ β, E (Φ β))
    {p q β : O} {L : Fam U} {G : Fam D} (pq : p ≤ q)
    (hu : (woodTestS Φ hΦ).R p 0 L) (hg : univDS.R q (Φ β) G) :
    univDS.R q (Φ (β + Φ β)) (pair (fun v u => mu u v) G L) := by
  have hq : LiftS (woodTestS Φ hΦ) query q (Φ β) G :=
    univDS_to_base hg (queryTestS Φ hΦ) (queryTestS_isBaseS Φ hΦ)
  have hqu : (woodTestS Φ hΦ).R q (O13Gain2.bill 0 (Φ β)) (pair query L G) :=
    hq le_rfl ((woodTestS Φ hΦ).weaken hu pq le_rfl)
  have hbill : O13Gain2.bill 0 (Φ β) = Φ β := by rw [O13Gain2.bill, zero_add, hΦE β]
  rw [hbill] at hqu
  have hres := hqu le_rfl hg
  have hbill2 : O13Gain2.bill β (Φ β) = β + Φ β := by rw [O13Gain2.bill, hΦE β]
  rw [hbill2] at hres
  apply univDS.project hres
  rintro x _ _ ⟨v, hv, u, huL, rfl⟩
  exact ⟨mu u v, ⟨v, hv, query u v, ⟨u, huL, v, hv, rfl⟩, rfl⟩, .same _⟩

end LowerSemanticsS

/-! ### Section 4: Uniform arbitrary-arity `nextSecWood`, `nextSecTest`, and `m`-induction -/

section UniformArityInduction

theorem peel_band_E (m : ℕ) (p : List O) (x : O) : E (peel m band p x) := by
  obtain ⟨y, hy⟩ := peel_mem_range_base m bandNormal band_pos p x
  rw [← hy]; exact bandE y

theorem woodTestS_id_seed : (woodTestS id interpΦS_id).R 0 0 (one seed) := by
  intro q β G _ d
  rw [O13Gain2.bill, opow_zero, id_eq]
  have hreq : univDS.R q (O13Gain2.bill β β) (pair request G G) := by
    intro A hA n
    exact d A hA (n + 1) le_rfl (d A hA n)
  have hle : β + 1 ≤ O13Gain2.bill β β :=
    add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos β omega0_pos))
  apply univDS.project (univDS.weaken hreq le_rfl hle)
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  refine ⟨request v v, ⟨v, hv, v, hv, rfl⟩, ?_⟩
  change Branch x (request v v) (send v .z)
  rw [send]
  exact .ask (.same _)

theorem mu_seed_stepS {q β : O} {G : Fam D} (d : univDS.R q β G) :
    univDS.R q (β + ω ^ (ω ^ β)) (pair (fun v u => mu u v) G (one seed)) := by
  have hq : LiftS (woodTestS id interpΦS_id) query q β G :=
    univDS_to_base d (queryTestS id interpΦS_id) (queryTestS_isBaseS id interpΦS_id)
  have hqu := hq le_rfl ((woodTestS id interpΦS_id).weaken woodTestS_id_seed (zero_le (a := q)) le_rfl)
  rw [O13Gain2.bill, zero_add] at hqu
  have hres := hqu le_rfl d
  rw [O13Gain2.bill, id_eq] at hres
  apply univDS.project hres
  rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
  exact ⟨mu seed v, ⟨v, hv, query seed v, ⟨seed, rfl, v, hv, rfl⟩, rfl⟩, .same _⟩

theorem C1_seed_woodTestS_band : (woodTestS band interpΦS_band).R 0 0 (one (C_iter 1 seed)) := by
  intro q β G _ d
  rw [O13Gain2.bill, opow_zero]
  let f : O → O := fun y => y + ω ^ (ω ^ y)
  have hf_ge_succ (y : O) : y + 1 ≤ f y :=
    add_le_add le_rfl (one_le_iff_pos.mpr (opow_pos _ omega0_pos))
  have hf_ge_opow (y : O) : ω ^ y ≤ f y :=
    (opow_le_opow_right omega0_pos (right_le_opow y one_lt_omega0)).trans le_add_self
  have aux (k : ℕ) : ∃ H, univDS.R q (f^[k] (band β)) H ∧ ∀ g, G g → H ((mu seed)^[k] g) := by
    induction k with
    | zero => exact ⟨G, d, fun _ h => h⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨_, mu_seed_stepS hr, fun g hg => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu seed)^[k] g, hh g hg, seed, rfl, rfl⟩
  have hpow_le (k : ℕ) : (fun x : O => ω ^ x)^[k] (band β + 1) ≤ f^[k + 1] (band β) := by
    induction k with
    | zero => exact hf_ge_succ (band β)
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f (k + 1) (band β)]
      exact (opow_le_opow_right omega0_pos ih).trans (hf_ge_opow _)
  have sub (n : ℕ) : Part univDS.r univDS.R
      (pair (fun v u => u v) G (one (C_iter 1 seed))) q (f^[2 ^ n] (band β)) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨g, hg, _, rfl, rfl⟩
    refine ⟨(mu seed)^[2 ^ n] g, hh g hg, ?_⟩
    have h1 : Branch x ((mu seed)^[2 ^ n] g) (wood (mu seed) .z g) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have h2 : Branch x (wood (mu seed) .z g) (mu (mu seed) g) := mu_ge_wood_zero x (mu seed) g
    have h3 : Branch x (mu (mu seed) g) (C_iter 1 seed g) := C_double_le_succ 0 x seed g
    exact chain h1 (chain h2 h3)
  have hmono_iter : ∀ {j k : ℕ}, j ≤ k → f^[j] (band β) ≤ f^[k] (band β) := by
    intro j k h
    induction h with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans le_self_add
  have hband_eq : band (β + 1) = ⨆ n : ℕ, (fun x : O => ω ^ x)^[n] (band β + 1) := by
    have h1 : band (β + 1) = veblen 1 (Ω + β + 1) := by
      rw [← vebΩ_zero, vebΩ, add_zero, add_assoc]
    have h2 : band β = veblen 1 (Ω + β) := by
      rw [← vebΩ_zero, vebΩ, add_zero]
    rw [h1, ← nextVeb_veblen zero_lt_one (Ω + β), ← h2, nextVeb_one_eq_nfp]
  rw [hband_eq]
  refine univDS.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
  exact ⟨q, qa, _, hk.trans_le ((hpow_le k).trans (hmono_iter hle)), sub (k + 1)⟩

/-- Uniform `nextSec`-advancing property on `U = D → D` for fixed arity `m` and prefix `p`. -/
def nextSecWood (m : ℕ) (p : List O) (γ : O) (q : O) (L : Fam U) : Prop :=
  ∀ ⦃q' β G⦄, q ≤ q' → peel m band p 0 ≤ β → univDS.R q' β G →
    univDS.R q' (nextSec m (peel m band p) γ β) (pair (fun v u => u v) G L)

theorem nextSecWood_to_woodTestS_sec (m : ℕ) (p : List O) {γ q : O} {L : Fam U}
    (hγ : 0 < γ) (hL : nextSecWood m p γ q L) :
    (woodTestS (Sec m (peel m band p) γ) (interpΦS_sec m p γ)).R q 0 L := by
  intro q' δ G qq' d
  have hgn := peel_normal m bandNormal band_pos p
  have hgp := peel_pos m bandNormal band_pos p
  rw [O13Gain2.bill, opow_zero]
  have hβ : peel m band p 0 ≤ Sec m (peel m band p) γ δ := by
    calc peel m band p 0 = Sec m (peel m band p) 0 0 := (congrFun (sec_zero m hgn hgp) 0).symm
      _ ≤ Sec m (peel m band p) γ 0 := sec_le_of_le m hgn hgp (zero_le (a := γ)) 0
      _ ≤ Sec m (peel m band p) γ δ := (sec_normal m hgn hgp γ).monotone (zero_le (a := δ))
  have hres := hL qq' hβ d
  rwa [nextSec_sec m hgn hgp hγ δ] at hres

/-- `nextSecTest m p` tests `C = U → U` as a `nextSec`-index transformer on `nextSecWood m p`. -/
def nextSecTest (m : ℕ) (p : List O) : TestS C where
  r := barkRel
  refl := fun _ _ _ _ => .same _
  R := fun q t K =>
    ∀ ⦃q' α L⦄, q ≤ q' → 1 ≤ α → nextSecWood m p α q' L →
      nextSecWood m p (bill α t) q' (pair (fun u c => c u) L K)
  join := by
    intro q t P first co q' α L qq' hα hL q'' β G q'q'' hβ d
    have hgn := peel_normal m bandNormal band_pos p
    have hgp := peel_pos m bandNormal band_pos p
    have sub {b w} (h : Part barkRel
        (fun q t K => ∀ ⦃q' α L⦄, q ≤ q' → 1 ≤ α → nextSecWood m p α q' L →
          nextSecWood m p (bill α t) q' (pair (fun u c => c u) L K)) P b w)
        {c} (bc : b ≤ c) (qc : q'' ≤ c) :
        Part univDS.r univDS.R (pair (fun v u => u v) G (pair (fun u c => c u) L P))
          c (nextSec m (peel m band p) (bill α w) β) := by
      obtain ⟨K, hk, s⟩ := h
      have hL' : nextSecWood m p α c L := fun q₃ β₃ G₃ cq₃ hβ₃ d₃ =>
        hL (q'q''.trans (qc.trans cq₃)) hβ₃ d₃
      refine ⟨_, hk bc hα hL' le_rfl hβ (univDS.weaken d qc le_rfl), ?_⟩
      rintro x hx _ ⟨v, hv, _, ⟨u, hu, y, hy, rfl⟩, rfl⟩
      obtain ⟨k, hkK, le⟩ := s (bc.trans hx) hy
      exact ⟨k u v, ⟨v, hv, k u, ⟨u, hu, k, hkK, rfl⟩, rfl⟩, le u v⟩
    obtain ⟨b, bp, u, h⟩ := first
    refine univDS.join ⟨q'', le_rfl, _, sub h (bp.trans (qq'.trans q'q'')) le_rfl⟩ ?_
    intro a e qa z hz c
    rcases eq_zero_or_pos t with rfl | k
    · exact ⟨q'', qa, _, hz.trans_le (nextSec_mono_left m hgn hgp (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (zero_le (a := u)))) β),
        sub h (bp.trans (qq'.trans q'q'')) le_rfl⟩
    obtain ⟨y, l, f, m_lt⟩ := interpNextSec m p hβ k e c hz
    obtain ⟨b, ba, w, j, s⟩ := co a e ((qq'.trans q'q'').trans_lt qa) y l f
    exact ⟨_, max_lt ba qa, nextSec m (peel m band p) (bill α w) β,
      m_lt.trans_le (nextSec_mono_left m hgn hgp (add_le_add le_rfl
        (opow_le_opow_right omega0_pos (add_one_le_of_lt j))) β),
      sub s (le_max_left ..) (le_max_right ..)⟩

theorem nextSecScheme (m : ℕ) (p : List O) : SchemeS (nextSecTest m p) bark where
  trans := fun h₁ h₂ u v => chain (h₁ u v) (h₂ u v)
  lim := fun _ _ _ n _ _ => by rw [bark]; exact .lim (n := n) (.same _)
  suc := fun _ _ _ n _ _ => by rw [bark]; exact .lim (n := n) (.same _)
  zero := by
    intro q t P d q' α L qq' hα hL q'' β G q'q'' hβ dG
    have hgn := peel_normal m bandNormal band_pos p
    have hgp := peel_pos m bandNormal band_pos p
    have aux (j : ℕ) : ∃ M, nextSecWood m p (α + ω ^ t * (j : O)) q'' M ∧
        ∀ u, L u → ∀ c, P c → M (c^[j] u) := by
      induction j with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact ⟨L, fun q₃ β₃ G₃ cq₃ => hL (q'q''.trans cq₃), fun _ h _ _ => h⟩
      | succ j ih =>
        obtain ⟨M, hM, hh⟩ := ih
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        refine ⟨_, d (qq'.trans q'q'') (hα.trans le_self_add) hM, fun u hu c hc => ?_⟩
        rw [Function.iterate_succ_apply']; exact ⟨_, hh u hu c hc, c, hc, rfl⟩
    have sub (n : ℕ) : Part univDS.r univDS.R
        (pair (fun v u => u v) G (pair (fun u c => c u) L (pair bark P (· = .z))))
        q'' (nextSec m (peel m band p) (α + ω ^ t * ((2 ^ n : ℕ) : O)) β) := by
      obtain ⟨M, hM, hh⟩ := aux (2 ^ n)
      refine ⟨_, hM le_rfl hβ dG, ?_⟩
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, ⟨c, hc, _, rfl, rfl⟩, rfl⟩, rfl⟩
      refine ⟨c^[2 ^ n] u v, ⟨v, hv, c^[2 ^ n] u, hh u hu c hc, rfl⟩, ?_⟩
      rw [bark]; exact .lim (n := n) (.same _)
    rw [O13Gain2.bill, opow_add_one]
    refine univDS.join ⟨q'', le_rfl, _, sub 0⟩ ?_
    intro a _ qa z hz _
    have hlam_pos : 0 < α + ω ^ t * ω := lt_of_lt_of_le zero_lt_one (hα.trans le_self_add)
    have hlam : ∀ γ < α + ω ^ t * ω, γ + 1 < α + ω ^ t * ω := by
      intro γ hγ
      obtain ⟨w, hw, hm⟩ := pre ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos t omega0_pos)))
        omega0_pos hγ
      have hw1 : w + 1 < ω := by
        obtain ⟨n, rfl⟩ := lt_omega0.mp hw
        exact_mod_cast natCast_lt_omega0 (n + 1)
      exact (add_one_le_of_lt (hm (w + 1) (lt_add_one w))).trans_lt
        ((add_lt_add_iff_left α).mpr ((isNormal_mul_right (opow_pos t omega0_pos)).strictMono hw1))
    have hz' := hz.trans_le (nextSec_le_iSup_of_limit m hgn hgp hlam_pos hlam β)
    obtain ⟨⟨γ, hγ⟩, hltγ⟩ := Ordinal.lt_iSup_iff.mp hz'
    obtain ⟨j, hj⟩ := dyCof ((isNormal_add_right α).comp (isNormal_mul_right (opow_pos t omega0_pos))) hγ
    refine ⟨q'', qa, _, ?_, sub j⟩
    calc z < Sec m (peel m band p) γ (β + 1) := hltγ
      _ ≤ Sec m (peel m band p) γ (nextSec m (peel m band p) (α + ω ^ t * ((2 ^ j : ℕ) : O)) β) :=
        (sec_normal m hgn hgp γ).monotone (add_one_le_nextSec m (peel m band p) _ β)
      _ = nextSec m (peel m band p) (α + ω ^ t * ((2 ^ j : ℕ) : O)) β :=
        sec_nextSec m hgn hgp hj

def queryBNextSec (m : ℕ) (p : List O) : TestS D :=
  promoteS (nextSecTest m p) queryB Branch (fun _ _ => .same _) (fun h c => queryB_branch_mono h c)

theorem queryBNextSec_isBaseS (m : ℕ) (p : List O) : IsBaseS (queryBNextSec m p) where
  rel := rfl
  zero := by
    change LiftS (nextSecTest m p) queryB _ _ _
    intro q v G _ r
    apply diagonalS (nextSecScheme m p) r
    rintro x _ _ ⟨c, hc, _, rfl, rfl⟩
    refine ⟨c, hc, fun u w => ?_⟩
    rw [queryB]; exact .ask (.same _)
  succ := fun d => riseS (nextSecTest m p) queryB D.s (fun _ _ _ n _ _ => by
    rw [queryB]; exact .lim (n := n) (.same _)) d

/-- Inductive pair at arity `m` with `nu`-iteration budget `k`:
- `BootstrapOne m k`: any `+1` step on `peel m band p` boosts via `C_iter k` to `nextSec m ... 1`.
- `StepTest m k`: `C_iter k` satisfies `nextSecTest m p` at `(0, 0)`. -/
def BootstrapOne (m k : ℕ) : Prop :=
  ∀ (p : List O) (q : O) (L : Fam U),
    (woodTestS (peel m band p) (interpΦS_peel m p)).R q 0 L →
    nextSecWood m p 1 q (pair (fun u _ => C_iter k u) L (· = (D.z : D)))

def StepTest (m k : ℕ) : Prop :=
  ∀ (p : List O), (nextSecTest m p).R 0 0 (one (C_iter k))

/-- Base case `m = 0`: `BootstrapOne 0 1`. -/
theorem bootstrapOne_zero : BootstrapOne 0 1 := by
  intro p q L hL q' β G qq' hβ d
  let g := peel 0 band p
  have hgn := peel_normal 0 bandNormal band_pos p
  have hgp := peel_pos 0 bandNormal band_pos p
  obtain ⟨δ₀, hδ₀_le, hδ₀_gt⟩ := exists_normal_bracket hgn hβ
  let seq : ℕ → O := Nat.rec (δ₀ + 1) (fun _ δ => δ + g δ)
  have hseq_mono : ∀ {j k : ℕ}, j ≤ k → g (seq j) ≤ g (seq k) := by
    intro j k h
    induction h with
    | refl => exact le_rfl
    | @step n _ ih => exact ih.trans (hgn.monotone le_self_add)
  have hstep_le (k : ℕ) : (stepFn 0 g 0)^[k] (β + 1) ≤ g (seq k) := by
    induction k with
    | zero => exact add_one_le_of_lt hδ₀_gt
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hsf : stepFn 0 g 0 = g := sec_zero 0 hgn hgp
      rw [hsf] at ih ⊢
      exact (hgn.monotone ih).trans (hgn.monotone le_add_self)
  have aux (k : ℕ) : ∃ H, univDS.R q' (g (seq k)) H ∧
      ∀ v, G v → ∀ u, L u → H ((mu u)^[k + 1] v) := by
    induction k with
    | zero =>
      have hd0 : univDS.R q' (g δ₀) G := univDS.weaken d le_rfl hδ₀_le
      have h1 := hL qq' hd0
      rw [O13Gain2.bill, opow_zero] at h1
      refine ⟨pair (fun v u => mu u v) G L, ?_, fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
      apply univDS.project h1
      rintro x _ _ ⟨v, hv, u, hu, rfl⟩
      exact ⟨u v, ⟨v, hv, u, hu, rfl⟩, mu_ge_self x u v⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_step_woodTestS (interpΦS_peel 0 p) (peel_band_E 0 p) qq' hL hr
      refine ⟨_, hr', fun v hv u hu => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu u)^[k + 1] v, hh v hv u hu, u, hu, rfl⟩
  have sub (n : ℕ) : Part univDS.r univDS.R
      (pair (fun v u => u v) G (pair (fun u _ => C_iter 1 u) L (· = (D.z : D))))
      q' (g (seq (2 ^ n - 1))) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n - 1)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    have hpow : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
    refine ⟨(mu u)^[2 ^ n - 1 + 1] v, hh v hv u hu, ?_⟩
    rw [hpow]
    have h1 : Branch x ((mu u)^[2 ^ n] v) (wood (mu u) .z v) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have h2 : Branch x (wood (mu u) .z v) (mu (mu u) v) := mu_ge_wood_zero x (mu u) v
    have h3 : Branch x (mu (mu u) v) (C_iter 1 u v) := C_double_le_succ 0 x u v
    exact chain h1 (chain h2 h3)
  have h1eq : (1 : O) = 0 + 1 := (zero_add 1).symm
  change univDS.R q' (nextSec 0 g 1 β) _
  rw [h1eq, nextSec_add_one_eq_nfp 0 hgn hgp 0 β]
  refine univDS.join ⟨q', le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : k ≤ 2 ^ (k + 1) - 1 := by
    have : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    omega
  exact ⟨q', qa, _, hk.trans_le ((hstep_le k).trans (hseq_mono hle)), sub (k + 1)⟩

/-- Base case `m = 0`: `StepTest 0 1`. -/
theorem stepTest_zero : StepTest 0 1 := by
  intro p q α L _ hα hL q' β G qq' hβ d
  let g := peel 0 band p
  have hgn := peel_normal 0 bandNormal band_pos p
  have hgp := peel_pos 0 bandNormal band_pos p
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  rw [O13Gain2.bill, opow_zero]
  let x₀ := nextSec 0 g α β
  have hx₀_ge : β + 1 ≤ x₀ := add_one_le_nextSec 0 g α β
  obtain ⟨δ₀, hδ₀⟩ := exists_sec_eq_of_fix 0 hgn hgp hα_pos
    (fun δ hδ => stepFn_nextSec 0 hgn hgp hδ (β := β))
  have hwt : (woodTestS (Sec 0 g α) (interpΦS_sec 0 p α)).R q' 0 L :=
    nextSecWood_to_woodTestS_sec 0 p hα_pos (fun q'' β'' G'' hq'' => hL (qq'.trans hq''))
  let seq : ℕ → O := Nat.rec δ₀ (fun _ δ => δ + Sec 0 g α δ)
  have hseq_mono : ∀ {j k : ℕ}, j ≤ k → Sec 0 g α (seq j) ≤ Sec 0 g α (seq k) := by
    intro j k h
    induction h with
    | refl => exact le_rfl
    | @step n _ ih => exact ih.trans ((sec_normal 0 hgn hgp α).monotone le_self_add)
  have hstep_le (k : ℕ) : (stepFn 0 g α)^[k] (β + 1) ≤ Sec 0 g α (seq k) := by
    induction k with
    | zero => change β + 1 ≤ Sec 0 g α δ₀; rw [hδ₀]; exact hx₀_ge
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ((sec_normal 0 hgn hgp α).monotone ih).trans
        ((sec_normal 0 hgn hgp α).monotone le_add_self)
  have aux (k : ℕ) : ∃ H, univDS.R q' (Sec 0 g α (seq k)) H ∧
      ∀ v, G v → ∀ u, L u → H ((mu u)^[k + 1] v) := by
    induction k with
    | zero =>
      have h1 := hL qq' hβ d
      refine ⟨pair (fun v u => mu u v) G L, ?_, fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
      change univDS.R q' (Sec 0 g α δ₀) _
      rw [hδ₀]
      apply univDS.project h1
      rintro x _ _ ⟨v, hv, u, hu, rfl⟩
      exact ⟨u v, ⟨v, hv, u, hu, rfl⟩, mu_ge_self x u v⟩
    | succ k ih =>
      obtain ⟨H, hr, hh⟩ := ih
      have hr' := mu_step_woodTestS (interpΦS_sec 0 p α) (sec_peel_band_E 0 p α) le_rfl hwt hr
      refine ⟨_, hr', fun v hv u hu => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(mu u)^[k + 1] v, hh v hv u hu, u, hu, rfl⟩
  have sub (n : ℕ) : Part univDS.r univDS.R
      (pair (fun v u => u v) G (pair (fun u c => c u) L (one (C_iter 1))))
      q' (Sec 0 g α (seq (2 ^ n - 1))) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n - 1)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    have hpow : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
    refine ⟨(mu u)^[2 ^ n - 1 + 1] v, hh v hv u hu, ?_⟩
    rw [hpow]
    have h1 : Branch x ((mu u)^[2 ^ n] v) (wood (mu u) .z v) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have h2 : Branch x (wood (mu u) .z v) (mu (mu u) v) := mu_ge_wood_zero x (mu u) v
    have h3 : Branch x (mu (mu u) v) (C_iter 1 u v) := C_double_le_succ 0 x u v
    exact chain h1 (chain h2 h3)
  change univDS.R q' (nextSec 0 g (α + 1) β) _
  rw [nextSec_add_one_eq_nfp 0 hgn hgp α β]
  refine univDS.join ⟨q', le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : k ≤ 2 ^ (k + 1) - 1 := by
    have : k + 1 ≤ 2 ^ (k + 1) := Nat.lt_two_pow_self.le
    omega
  exact ⟨q', qa, _, hk.trans_le ((hstep_le k).trans (hseq_mono hle)), sub (k + 1)⟩

/-- Unified inductive core for arity `m + 1`: given `BootstrapOne m k` and `StepTest m k`,
any `L` with `woodTestS (peel m band (p ++ [α]))` and an initial reach `x₀ ≥ max (g' 0) (β + 1)`
boosts via `C_iter (k + 3)` to `nextSec (m + 1) (peel (m + 1) band p) (α + 1) β`. -/
theorem step_succ_core {m k : ℕ} (hB : BootstrapOne m k) (hS : StepTest m k)
    (p : List O) (α β x₀ q : O) (L : Fam U) (G : Fam D)
    (hwt' : (woodTestS (peel m band (p ++ [α])) (interpΦS_peel m (p ++ [α]))).R q 0 L)
    (hx₀_ge : peel m band (p ++ [α]) 0 ≤ x₀)
    (hx₀_gt : β + 1 ≤ x₀)
    (hstep1 : univDS.R q x₀ (pair (fun v u => C_iter (k + 2) u v) G L)) :
    univDS.R q (nextSec (m + 1) (peel (m + 1) band p) (α + 1) β)
      (pair (fun v u => C_iter (k + 3) u v) G L) := by
  let g := peel (m + 1) band p
  let p' := p ++ [α]
  let g' := peel m band p'
  have hgn := peel_normal (m + 1) bandNormal band_pos p
  have hgp := peel_pos (m + 1) bandNormal band_pos p
  have hg'n := peel_normal m bandNormal band_pos p'
  have hg'p := peel_pos m bandNormal band_pos p'
  have hg'_eq : g' = Sec (m + 1) g α := peel_append_singleton m band p α
  -- Boost `L` to `nextSecWood m p' 1` with `C_iter (k + 1)`.
  have hM₁ : nextSecWood m p' 1 q (pair (fun u _ => C_iter (k + 1) u) L (· = (D.z : D))) := by
    have h0 := hB p' q L hwt'
    intro q'' γ H qq'' hγ dH
    apply univDS.project (h0 qq'' hγ dH)
    rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
    exact ⟨C_iter k u v, ⟨v, hv, C_iter k u, ⟨u, hu, .z, rfl, rfl⟩, rfl⟩,
      C_iter_le_of_le (Nat.le_succ k) x u v⟩
  -- Define the one-step advancement function `f y := nextSec m g' (bill 1 (bill 0 y)) y`.
  let f : O → O := fun y => nextSec m g' (O13Gain2.bill 1 (O13Gain2.bill 0 y)) y
  have hf_ge_self (y : O) : y ≤ f y := (lt_nextSec m g' _ y).le
  have hf_ge_stepFn {y : O} (hy : g' 0 ≤ y) : stepFn (m + 1) g α y ≤ f y := by
    have hy_pos : 0 < y := hg'p.trans_le hy
    have hidx : y ≤ O13Gain2.bill 1 (O13Gain2.bill 0 y) := by
      rw [O13Gain2.bill, O13Gain2.bill, zero_add]
      exact ((right_le_opow y one_lt_omega0).trans (right_le_opow _ one_lt_omega0)).trans le_add_self
    have h1 : Sec m g' y 0 ≤ nextSec m g' y y :=
      sec_zero_le_of_fix m hg'n hg'p hy_pos (fun δ hδ => stepFn_nextSec m hg'n hg'p hδ)
    have h2 : nextSec m g' y y ≤ f y := nextSec_mono_left m hg'n hg'p hidx y
    change Sec m (Sec (m + 1) g α) y 0 ≤ f y
    rw [← hg'_eq]
    exact h1.trans h2
  -- One step of `C_iter (k + 2)` advances any `y ≥ g' 0` to `f y`.
  have hadvance : ∀ {y : O} {H : Fam D}, g' 0 ≤ y → univDS.R q y H →
      univDS.R q (f y) (pair (fun v u => C_iter (k + 2) u v) H L) := by
    intro y H hy dH
    have hq : LiftS (nextSecTest m p') queryB q y H :=
      univDS_to_base dH (queryBNextSec m p') (queryBNextSec_isBaseS m p')
    have hqc : (nextSecTest m p').R q (O13Gain2.bill 0 y) (pair queryB (one (C_iter k)) H) :=
      hq le_rfl ((nextSecTest m p').weaken (hS p') (zero_le (a := q)) le_rfl)
    have hnext := hqc le_rfl le_rfl hM₁ le_rfl hy dH
    apply univDS.project hnext
    rintro x _ _ ⟨v, hv, u, hu, rfl⟩
    refine ⟨queryB (C_iter k) v (C_iter (k + 1) u) v,
      ⟨v, hv, queryB (C_iter k) v (C_iter (k + 1) u),
        ⟨C_iter (k + 1) u, ⟨u, hu, .z, rfl, rfl⟩,
          queryB (C_iter k) v, ⟨C_iter k, rfl, v, hv, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    have hnu : queryB (C_iter k) v (C_iter (k + 1) u) v =
        C_iter (k + 1) (C_iter (k + 1) u) v := by
      have h1 : nu (C_iter k) = C_iter (k + 1) := (Function.iterate_succ_apply' nu k mu).symm
      rw [← h1]; rfl
    rw [hnu]
    exact C_double_le_succ (k + 1) x u v
  -- Iterate `hadvance` `j` times starting from `x₀`.
  have hf_iter_ge_g'0 (j : ℕ) : g' 0 ≤ f^[j] x₀ := by
    induction j with
    | zero => exact hx₀_ge
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih.trans (hf_ge_self _)
  have hf_iter_mono : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → f^[j₁] x₀ ≤ f^[j₂] x₀ := by
    intro j₁ j₂ h
    induction h with
    | refl => exact le_rfl
    | @step n _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hf_ge_self _)
  have hstep_le (j : ℕ) : (stepFn (m + 1) g α)^[j] (β + 1) ≤ f^[j] x₀ := by
    induction j with
    | zero => exact hx₀_gt
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ((stepFn_normal (m + 1) hgn hgp α).monotone ih).trans (hf_ge_stepFn (hf_iter_ge_g'0 j))
  have aux (j : ℕ) : ∃ H, univDS.R q (f^[j] x₀) H ∧
      ∀ v, G v → ∀ u, L u → H ((C_iter (k + 2) u)^[j + 1] v) := by
    induction j with
    | zero =>
      exact ⟨pair (fun v u => C_iter (k + 2) u v) G L, hstep1, fun v hv u hu => ⟨v, hv, u, hu, rfl⟩⟩
    | succ j ih =>
      obtain ⟨H, hr, hh⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨_, hadvance (hf_iter_ge_g'0 j) hr, fun v hv u hu => ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨(C_iter (k + 2) u)^[j + 1] v, hh v hv u hu, u, hu, rfl⟩
  have sub (n : ℕ) : Part univDS.r univDS.R
      (pair (fun v u => C_iter (k + 3) u v) G L) q (f^[2 ^ n - 1] x₀) := by
    obtain ⟨H, hr, hh⟩ := aux (2 ^ n - 1)
    refine ⟨H, hr, ?_⟩
    rintro x _ _ ⟨v, hv, u, hu, rfl⟩
    have hpow : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
    refine ⟨(C_iter (k + 2) u)^[2 ^ n - 1 + 1] v, hh v hv u hu, ?_⟩
    rw [hpow]
    have h1 : Branch x ((C_iter (k + 2) u)^[2 ^ n] v) (wood (C_iter (k + 2) u) .z v) := by
      rw [wood]; exact .lim (n := n) (.same _)
    have h2 : Branch x (wood (C_iter (k + 2) u) .z v) (mu (C_iter (k + 2) u) v) :=
      mu_ge_wood_zero x (C_iter (k + 2) u) v
    have h3 : Branch x (mu (C_iter (k + 2) u) v) (C_iter (k + 2) (C_iter (k + 2) u) v) :=
      C_iter_le_of_le (Nat.zero_le (k + 2)) x (C_iter (k + 2) u) v
    have h4 : Branch x (C_iter (k + 2) (C_iter (k + 2) u) v) (C_iter (k + 3) u v) :=
      C_double_le_succ (k + 2) x u v
    exact chain h1 (chain h2 (chain h3 h4))
  change univDS.R q (nextSec (m + 1) g (α + 1) β) _
  rw [nextSec_add_one_eq_nfp (m + 1) hgn hgp α β]
  refine univDS.join ⟨q, le_rfl, _, sub 0⟩ ?_
  intro a _ qa z hz _
  obtain ⟨j, hj⟩ := Ordinal.lt_iSup_iff.mp hz
  have hle : j ≤ 2 ^ (j + 1) - 1 := by
    have : j + 1 ≤ 2 ^ (j + 1) := Nat.lt_two_pow_self.le
    omega
  exact ⟨q, qa, _, hj.trans_le ((hstep_le j).trans (hf_iter_mono hle)), sub (j + 1)⟩

/-- Inductive step `m → m + 1` for `BootstrapOne` and `StepTest`. -/
theorem bootstrap_and_step (m : ℕ) : BootstrapOne m (3 * m + 1) ∧ StepTest m (3 * m + 1) := by
  induction m with
  | zero => exact ⟨bootstrapOne_zero, stepTest_zero⟩
  | succ m ih =>
    obtain ⟨hB, hS⟩ := ih
    have hk : 3 * (m + 1) + 1 = (3 * m + 1) + 3 := by omega
    rw [hk]
    refine ⟨?_, ?_⟩
    · -- `BootstrapOne (m + 1) ((3 * m + 1) + 3)`
      intro p q L hL q' β G qq' hβ d
      let g := peel (m + 1) band p
      have hgn := peel_normal (m + 1) bandNormal band_pos p
      have hgp := peel_pos (m + 1) bandNormal band_pos p
      have hg'_eq : peel m band (p ++ [0]) = g := by
        rw [peel_append_singleton m band p 0, sec_zero (m + 1) hgn hgp]
      obtain ⟨δ₀, hδ₀_le, hδ₀_gt⟩ := exists_normal_bracket hgn hβ
      have hwt' : (woodTestS (peel m band (p ++ [0])) (interpΦS_peel m (p ++ [0]))).R q' 0 L := by
        intro q'' γ H q'q'' dH
        have h := hL (qq'.trans q'q'') (by simpa only [hg'_eq] using dH)
        simpa only [hg'_eq] using h
      have hstep1 : univDS.R q' (g (δ₀ + 1)) (pair (fun v u => C_iter ((3 * m + 1) + 2) u v) G L) := by
        have h1 := hL qq' (univDS.weaken d le_rfl hδ₀_le)
        rw [O13Gain2.bill, opow_zero] at h1
        apply univDS.project h1
        rintro x _ _ ⟨v, hv, u, hu, rfl⟩
        exact ⟨u v, ⟨v, hv, u, hu, rfl⟩,
          chain (mu_ge_self x u v) (C_iter_le_of_le (Nat.zero_le _) x u v)⟩
      have hx₀_ge : peel m band (p ++ [0]) 0 ≤ g (δ₀ + 1) := by
        rw [hg'_eq]; exact hgn.monotone (zero_le (a := δ₀ + 1))
      have hres := step_succ_core hB hS p 0 β (g (δ₀ + 1)) q' L G hwt' hx₀_ge
        (add_one_le_of_lt hδ₀_gt) hstep1
      rw [zero_add] at hres
      apply univDS.project hres
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      exact ⟨C_iter ((3 * m + 1) + 3) u v, ⟨v, hv, u, hu, rfl⟩, .same _⟩
    · -- `StepTest (m + 1) ((3 * m + 1) + 3)`
      intro p q α L _ hα hL q' β G qq' hβ d
      let g := peel (m + 1) band p
      have hgn := peel_normal (m + 1) bandNormal band_pos p
      have hgp := peel_pos (m + 1) bandNormal band_pos p
      have hα_pos : 0 < α := zero_lt_one.trans_le hα
      have hg'_eq : peel m band (p ++ [α]) = Sec (m + 1) g α :=
        peel_append_singleton m band p α
      rw [O13Gain2.bill, opow_zero]
      let x₀ := nextSec (m + 1) g α β
      have hwt_sec : (woodTestS (Sec (m + 1) g α) (interpΦS_sec (m + 1) p α)).R q' 0 L :=
        nextSecWood_to_woodTestS_sec (m + 1) p hα_pos (fun q'' β'' G'' hq'' => hL (qq'.trans hq''))
      have hwt' : (woodTestS (peel m band (p ++ [α])) (interpΦS_peel m (p ++ [α]))).R q' 0 L := by
        intro q'' γ H q'q'' dH
        have h := hwt_sec q'q'' (by simpa only [hg'_eq] using dH)
        simpa only [hg'_eq] using h
      have hx₀_ge : peel m band (p ++ [α]) 0 ≤ x₀ := by
        rw [hg'_eq]
        exact sec_zero_le_of_fix (m + 1) hgn hgp hα_pos
          (fun δ hδ => stepFn_nextSec (m + 1) hgn hgp hδ)
      have hstep1 : univDS.R q' x₀ (pair (fun v u => C_iter ((3 * m + 1) + 2) u v) G L) := by
        apply univDS.project (hL qq' hβ d)
        rintro x _ _ ⟨v, hv, u, hu, rfl⟩
        exact ⟨u v, ⟨v, hv, u, hu, rfl⟩,
          chain (mu_ge_self x u v) (C_iter_le_of_le (Nat.zero_le _) x u v)⟩
      have hres := step_succ_core hB hS p α β x₀ q' L G hwt' hx₀_ge
        (add_one_le_nextSec (m + 1) g α β) hstep1
      apply univDS.project hres
      rintro x _ _ ⟨v, hv, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩
      exact ⟨C_iter ((3 * m + 1) + 3) u v, ⟨v, hv, u, hu, rfl⟩, .same _⟩

end UniformArityInduction

/-! ### Section 5: Reaching `Sec m band 1 0`, `svoOmega`, comparison with `psiV`, and headline chain -/

section SvoOmegaLowerBound

theorem band_zero_eq_Omega : band 0 = Ω := by
  rw [← vebΩ_zero, vebΩ, add_zero, add_zero]
  exact veblen_Omega_of_lt (one_lt_omega0.trans omega0_lt_omega_one)

/-- For every finite arity `m : ℕ`, `dy nu mu (3 * m + 2) seed .z` reaches `Sec m band 1 0`. -/
theorem univDS_sec_one_zero (m : ℕ) :
    univDS.R 0 (Sec m band 1 0) (one (dy nu mu (3 * m + 2) seed .z)) := by
  have hwt : (woodTestS (peel m band []) (interpΦS_peel m [])).R 0 0
      (one (C_iter (3 * m + 1) seed)) := by
    intro q β G pq d
    apply univDS.project (C1_seed_woodTestS_band pq d)
    rintro x _ _ ⟨v, hv, _, rfl, rfl⟩
    exact ⟨C_iter 1 seed v, ⟨v, hv, C_iter 1 seed, rfl, rfl⟩,
      C_iter_le_of_le (by omega) x seed v⟩
  have hnext := (bootstrap_and_step m).1 [] 0 (one (C_iter (3 * m + 1) seed)) hwt
    le_rfl (by change band 0 ≤ Ω; rw [band_zero_eq_Omega]) startAllS
  have hle : Sec m band 1 0 ≤ nextSec m band 1 Ω :=
    sec_zero_le_of_fix m bandNormal band_pos zero_lt_one
      (fun δ hδ => stepFn_nextSec m bandNormal band_pos hδ)
  apply univDS.project (univDS.weaken hnext le_rfl hle)
  rintro x _ _ rfl
  refine ⟨C_iter (3 * m + 1) (C_iter (3 * m + 1) seed) .z,
    ⟨.z, rfl, C_iter (3 * m + 1) (C_iter (3 * m + 1) seed),
      ⟨C_iter (3 * m + 1) seed, rfl, .z, rfl, rfl⟩, rfl⟩, ?_⟩
  have h1 : Branch x (C_iter (3 * m + 1) (C_iter (3 * m + 1) seed) .z)
      (C_iter (3 * m + 2) seed .z) := C_double_le_succ (3 * m + 1) x seed .z
  have hpow : 3 * m + 2 ≤ 2 ^ (3 * m + 2) := Nat.lt_two_pow_self.le
  have h2 : Branch x (C_iter (3 * m + 2) seed .z) (dy nu mu (3 * m + 2) seed .z) :=
    C_iter_le_of_le hpow x seed .z
  exact chain h1 h2

/-- For every finite arity `m : ℕ`, `psiS (Sec m band 1 0) 0 ≤ BOCutSeries.gain 2`. -/
theorem psiS_sec_le_gain2 (m : ℕ) : psiS (Sec m band 1 0) 0 ≤ BOCutSeries.gain 2 :=
  strongAllS_dy_nu_mu_to_gain2 (univDS_sec_one_zero m)

/-- The Small Veblen Ordinal above `Ω = ω₁`: `⨆ m : ℕ, Sec m band 1 0`. -/
noncomputable def svoOmega : O := ⨆ m : ℕ, Sec m band 1 0

theorem sec_one_zero_lt_succ (m : ℕ) : Sec m band 1 0 < Sec (m + 1) band 1 0 := by
  have h1_lt : (1 : O) < Sec (m + 1) band 1 0 := by
    calc (1 : O) < Ω := one_lt_omega0.trans omega0_lt_omega_one
      _ = band 0 := band_zero_eq_Omega.symm
      _ = Sec (m + 1) band 0 0 := (congrFun (sec_zero (m + 1) bandNormal band_pos) 0).symm
      _ ≤ Sec (m + 1) band 1 0 := sec_le_of_le (m + 1) bandNormal band_pos (zero_le (a := 1)) 0
  have hfix : Sec m band (Sec (m + 1) band 1 0) 0 = Sec (m + 1) band 1 0 := by
    have h := stepFn_fix_of_lt (m + 1) bandNormal band_pos zero_lt_one 0
    change Sec m (Sec (m + 1) band 0) (Sec (m + 1) band 1 0) 0 = Sec (m + 1) band 1 0 at h
    rwa [sec_zero (m + 1) bandNormal band_pos] at h
  calc Sec m band 1 0
      < Sec m band (Sec (m + 1) band 1 0) 0 :=
        (sec_diag_normal m bandNormal band_pos).strictMono h1_lt
    _ = Sec (m + 1) band 1 0 := hfix

theorem sec_one_zero_strictMono : StrictMono (fun m : ℕ => Sec m band 1 0) :=
  strictMono_nat_of_lt_succ sec_one_zero_lt_succ

theorem sec_one_zero_lt_svoOmega (m : ℕ) : Sec m band 1 0 < svoOmega :=
  (sec_one_zero_lt_succ m).trans_le (Ordinal.le_iSup (fun n : ℕ => Sec n band 1 0) (m + 1))

theorem hullS_zero_sec_one_zero (m : ℕ) : HullS 0 (Sec m band 1 0) := by
  have heq : Sec m band 1 0 = V band (1 :: List.replicate m 0) 0 := by
    have h := sec_peel_eq_V m bandNormal band_pos [] 1
    simp only [peel, List.nil_append] at h
    exact congrFun h 0
  rw [heq]
  refine HullS.veb (fun c hc => ?_) .zero
  rcases List.mem_cons.mp hc with rfl | hrep
  · exact HullS.one
  · rw [List.eq_of_mem_replicate hrep]; exact .zero

theorem psiS_sec_strictMono : StrictMono (fun m : ℕ => psiS (Sec m band 1 0) 0) :=
  strictMono_nat_of_lt_succ fun m =>
    psiS_strictMono_of_hull (sec_one_zero_lt_succ m) (omega_pos 1)
      ((hullS_zero_sec_one_zero m).up (zero_le (a := _)))

theorem psiS_sec_lt_psiS_svoOmega (m : ℕ) :
    psiS (Sec m band 1 0) 0 < psiS svoOmega 0 :=
  psiS_strictMono_of_hull (sec_one_zero_lt_svoOmega m) (omega_pos 1)
    ((hullS_zero_sec_one_zero m).up (zero_le (a := _)))

/-- **Headline Theorem**: `psiS svoOmega 0 ≤ BOCutSeries.gain 2`. -/
theorem psiS_svoOmega_le_gain2 : psiS svoOmega 0 ≤ BOCutSeries.gain 2 := by
  let A : O := ⨆ m : ℕ, psiS (Sec m band 1 0) 0
  have hA_le : A ≤ BOCutSeries.gain 2 := Ordinal.iSup_le psiS_sec_le_gain2
  have hA_pos : 0 < A :=
    (psiSSpec (Sec 0 band 1 0) (omega_pos 1)).1.trans_le
      (Ordinal.le_iSup (fun m : ℕ => psiS (Sec m band 1 0) 0) 0)
  have hAE : E A := by
    change ω ^ A = A
    rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
    refine le_antisymm (Ordinal.iSup_le fun m => ?_) (Ordinal.iSup_le fun m => ?_)
    · rw [(psiSSpec (Sec m band 1 0) (omega_pos 1)).2.2.e]
      exact Ordinal.le_iSup (fun n : ℕ => psiS (Sec n band 1 0) 0) m
    · rw [← (psiSSpec (Sec m band 1 0) (omega_pos 1)).2.2.e]
      exact Ordinal.le_iSup (fun n : ℕ => ω ^ psiS (Sec n band 1 0) 0) m
  have hA_refl : ReflectS A svoOmega := by
    rw [reflectS_iff]
    refine ⟨hAE, fun z hz hcz x hx => ?_⟩
    obtain ⟨m₁, hm₁⟩ := Ordinal.lt_iSup_iff.mp hz
    obtain ⟨m₂, hm₂⟩ := Ordinal.lt_iSup_iff.mp hx
    obtain ⟨m₃, hcm₃⟩ := finiteSupportS psiS_sec_strictMono.monotone hcz
    let m := max (max m₁ m₂) m₃
    have hz_m : z < Sec m band 1 0 :=
      hm₁.trans_le (sec_one_zero_strictMono.monotone ((le_max_left m₁ m₂).trans (le_max_left ..)))
    have hx_m : x < psiS (Sec m band 1 0) 0 :=
      hm₂.trans_le (psiS_sec_strictMono.monotone ((le_max_right m₁ m₂).trans (le_max_left ..)))
    have hcm : HullS (psiS (Sec m band 1 0) 0) z :=
      hcm₃.up (psiS_sec_strictMono.monotone (le_max_right ..))
    obtain ⟨b, hxb, hbm, hrb⟩ := (psiSSpec (Sec m band 1 0) (omega_pos 1)).2.2.sub hz_m hcm hx_m
    exact ⟨b, hxb, hbm.trans_le (Ordinal.le_iSup (fun n : ℕ => psiS (Sec n band 1 0) 0) m), hrb⟩
  exact (leastS hA_pos hA_refl).trans hA_le

/-! ### Comparison with `Gain2VeblenCollapse.psiV (deriv gammaΩ 0) 0` -/

theorem isNormal_eq_of_range_eq {f g : O → O} (hf : IsNormal f) (hg : IsNormal g)
    (hr : Set.range f = Set.range g) : f = g := by
  have hf_eq : f = enumOrd (Set.range f) := (enumOrd_range hf.strictMono).symm
  have hg_eq : g = enumOrd (Set.range g) := (enumOrd_range hg.strictMono).symm
  rw [hf_eq, hg_eq, hr]

theorem add_eq_right_of_E {a z : O} (hE : E z) (ha : a < z) : a + z = z :=
  le_antisymm
    (normal_apply_le_of_limit_S (isNormal_add_right a) (ep hE)
      (fun _ hw => (isSuccLimit_of_E hE).add_one_lt hw)
      (fun _ hw => (isPrincipal_add_of_E hE ha hw).le))
    le_add_self

theorem one_add_of_omega0_le {α : O} (h : ω ≤ α) : 1 + α = α := by
  rw [← Ordinal.add_sub_cancel_of_le h, ← add_assoc, one_add_omega0]

theorem sec_zero_band_eq_veblen (α : O) :
    Sec 0 band α =
      if α = 0 then fun y => veblen 1 (Ω + y)
      else if α < Ω then fun y => veblen (1 + α) (Ω + 1 + y)
      else if α = Ω then fun y => veblen Ω (1 + y)
      else veblen α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases eq_zero_or_pos α with rfl | hα_pos
    · simp only [↓reduceIte]
      rw [sec_zero 0 bandNormal band_pos]
      funext y; rw [← vebΩ_zero, vebΩ, add_zero]
    · have hne0 : α ≠ 0 := hα_pos.ne'
      have h1α_pos : 0 < 1 + α := lt_of_lt_of_le zero_lt_one le_self_add
      have hrange : Set.range (Sec 0 band α) = {x | Ω < x ∧ x ∈ Set.range (veblen (1 + α))} := by
        ext x
        have hsec_mem : x ∈ Set.range (Sec 0 band α) ↔ ∀ γ < α, Sec 0 band γ x = x := by
          rw [sec_zero_len, veblenWith_of_ne_zero band hne0,
            mem_range_derivFamily (fun i : Set.Iio α => isNormal_veblenWith bandNormal i.1)]
          exact ⟨fun h γ hγ => h ⟨γ, hγ⟩, fun h ⟨γ, hγ⟩ => h γ hγ⟩
        have hveb_mem : x ∈ Set.range (veblen (1 + α)) ↔ ∀ δ < 1 + α, veblen δ x = x := by
          rw [veblen_of_ne_zero h1α_pos.ne',
            mem_range_derivFamily (fun i : Set.Iio (1 + α) => isNormal_veblen i.1)]
          exact ⟨fun h δ hδ => h ⟨δ, hδ⟩, fun h ⟨δ, hδ⟩ => h δ hδ⟩
        simp only [Set.mem_setOf_eq, hsec_mem, hveb_mem]
        have heq_of_gt {γ : O} (hγ : γ < α) {z : O} (hz : Ω < z) (hEz : E z) :
            Sec 0 band γ z = veblen (1 + γ) z := by
          rw [ih γ hγ]
          split_ifs with h0 hlt heq
          · subst h0; dsimp only; rw [add_zero, add_eq_right_of_E hEz hz]
          · dsimp only; rw [add_eq_right_of_E hEz ((isSuccLimit_of_E hEz).add_one_lt hz)]
          · subst heq; dsimp only
            rw [one_add_of_omega0_le omega0_lt_omega_one.le,
              add_eq_right_of_E hEz ((one_lt_omega0.trans omega0_lt_omega_one).trans hz)]
          · have hgt : Ω < γ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            rw [one_add_of_omega0_le (omega0_lt_omega_one.trans hgt).le]
        constructor
        · intro h
          have hband_fix : band x = x := by
            have h0 := h 0 hα_pos
            rwa [sec_zero 0 bandNormal band_pos] at h0
          have hEx : E x := by rw [← hband_fix]; exact bandE x
          have hΩx : Ω < x := by
            have hge : Ω ≤ x := by
              rw [← hband_fix, ← band_zero_eq_Omega]
              exact bandNormal.monotone (zero_le (a := x))
            refine lt_of_le_of_ne hge ?_
            rintro rfl
            have hlt : Ω < band Ω := by
              rw [← vebΩ_zero, vebΩ, add_zero]
              exact (veblen_Omega_of_lt (one_lt_omega0.trans omega0_lt_omega_one)).symm.trans_lt
                ((isNormal_veblen 1).strictMono (lt_add_of_pos_right Ω (omega_pos 1)))
            exact hlt.ne hband_fix.symm
          refine ⟨hΩx, fun δ hδ => ?_⟩
          rcases eq_zero_or_pos δ with rfl | hδ_pos
          · simpa [veblen_zero_apply] using hEx
          · have h1δ : 1 ≤ δ := one_le_iff_pos.mpr hδ_pos
            let γ := δ - 1
            have hδeq : 1 + γ = δ := Ordinal.add_sub_cancel_of_le h1δ
            have hγlt : γ < α := by
              rw [← add_lt_add_iff_left (1 : O), hδeq]; exact hδ
            rw [← hδeq, ← heq_of_gt hγlt hΩx hEx]
            exact h γ hγlt
        · rintro ⟨hΩx, hveb⟩ γ hγ
          have hEx : E x := by
            simpa [veblen_zero_apply] using hveb 0 h1α_pos
          rw [heq_of_gt hγ hΩx hEx]
          exact hveb (1 + γ) ((add_lt_add_iff_left 1).mpr hγ)
      simp only [hne0, ↓reduceIte]
      split_ifs with hlt heq
      · refine isNormal_eq_of_range_eq (sec_normal 0 bandNormal band_pos α)
          ((isNormal_veblen (1 + α)).comp (isNormal_add_right (Ω + 1))) ?_
        rw [hrange]; ext x; constructor
        · rintro ⟨hΩx, z, rfl⟩
          have h1α_lt : 1 + α < Ω := by
            rcases lt_or_ge α ω with hfin | hinf
            · obtain ⟨n, rfl⟩ := lt_omega0.mp hfin
              calc (1 : O) + (n : ℕ) = ((1 + n : ℕ) : O) := by norm_num
                _ < ω := natCast_lt_omega0 _
                _ < Ω := omega0_lt_omega_one
            · rwa [one_add_of_omega0_le hinf]
          have hz_gt : Ω < z := by
            by_contra! hle
            have hle' : veblen (1 + α) z ≤ Ω :=
              ((isNormal_veblen (1 + α)).monotone hle).trans_eq (veblen_Omega_of_lt h1α_lt)
            exact hΩx.not_ge hle'
          refine ⟨z - (Ω + 1), ?_⟩
          dsimp only; rw [Ordinal.add_sub_cancel_of_le (add_one_le_of_lt hz_gt)]
        · rintro ⟨y, rfl⟩
          have h1α_lt : 1 + α < Ω := by
            rcases lt_or_ge α ω with hfin | hinf
            · obtain ⟨n, rfl⟩ := lt_omega0.mp hfin
              calc (1 : O) + (n : ℕ) = ((1 + n : ℕ) : O) := by norm_num
                _ < ω := natCast_lt_omega0 _
                _ < Ω := omega0_lt_omega_one
            · rwa [one_add_of_omega0_le hinf]
          refine ⟨?_, Ω + 1 + y, rfl⟩
          exact (veblen_Omega_of_lt h1α_lt).symm.trans_lt
            ((isNormal_veblen (1 + α)).strictMono ((lt_add_one Ω).trans_le le_self_add))
      · subst heq
        refine isNormal_eq_of_range_eq (sec_normal 0 bandNormal band_pos Ω)
          ((isNormal_veblen Ω).comp (isNormal_add_right 1)) ?_
        rw [hrange, one_add_of_omega0_le omega0_lt_omega_one.le]
        ext x; constructor
        · rintro ⟨hΩx, z, rfl⟩
          have hz_pos : 0 < z := by
            by_contra! hle
            have hz0 : z = 0 := le_antisymm hle (zero_le (a := _))
            rw [hz0, veblen_Omega_zero] at hΩx
            exact lt_irrefl Ω hΩx
          exact ⟨z - 1, by dsimp only; rw [Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr hz_pos)]⟩
        · rintro ⟨y, rfl⟩
          exact ⟨veblen_Omega_zero.symm.trans_lt
            ((isNormal_veblen Ω).strictMono (lt_of_lt_of_le zero_lt_one le_self_add)), 1 + y, rfl⟩
      · have hgt : Ω < α := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        refine isNormal_eq_of_range_eq (sec_normal 0 bandNormal band_pos α)
          (isNormal_veblen α) ?_
        rw [hrange, one_add_of_omega0_le (omega0_lt_omega_one.trans hgt).le]
        ext x; constructor
        · rintro ⟨_, hmem⟩; exact hmem
        · rintro ⟨y, rfl⟩
          refine ⟨?_, y, rfl⟩
          calc Ω = veblen Ω 0 := veblen_Omega_zero.symm
            _ < veblen α 0 := veblen_zero_normal.strictMono hgt
            _ ≤ veblen α y := (isNormal_veblen α).monotone (zero_le (a := y))

theorem sec_one_band_one_eq_gammaΩ : Sec 1 band 1 = fun y => gammaΩ (1 + y) := by
  have hnorm1 : IsNormal (Sec 1 band 1) := sec_normal 1 bandNormal band_pos 1
  have hnorm2 : IsNormal (fun y => gammaΩ (1 + y)) :=
    interpΦ_gammaΩ.normal.comp (isNormal_add_right 1)
  refine isNormal_eq_of_range_eq hnorm1 hnorm2 ?_
  have hsec1 : Sec 1 band 1 = deriv (fun x => Sec 0 band x 0) := by
    have h := sec_add_one_eq_deriv_stepFn 1 bandNormal band_pos 0
    rw [zero_add] at h
    rw [h]
    congr 1; funext x
    change Sec 0 (Sec 1 band 0) x 0 = Sec 0 band x 0
    rw [sec_zero 1 bandNormal band_pos]
  rw [hsec1]
  ext x
  rw [mem_range_deriv (sec_diag_normal 0 bandNormal band_pos)]
  constructor
  · intro hfix
    have hgt : Ω < x := by
      have hge : Ω ≤ x := by
        calc Ω = band 0 := band_zero_eq_Omega.symm
          _ = Sec 0 band 0 0 := (congrFun (sec_zero 0 bandNormal band_pos) 0).symm
          _ ≤ Sec 0 band x 0 := (sec_diag_normal 0 bandNormal band_pos).monotone (zero_le (a := x))
          _ = x := hfix
      refine lt_of_le_of_ne hge ?_
      rintro rfl
      have hΩ_lt : Ω < Sec 0 band Ω 0 := by
        rw [sec_zero_band_eq_veblen Ω]
        simp only [omega_pos 1 |>.ne', lt_irrefl, ↓reduceIte, add_zero]
        exact veblen_Omega_zero.symm.trans_lt ((isNormal_veblen Ω).strictMono zero_lt_one)
      exact hΩ_lt.ne hfix.symm
    have hveb_fix : veblen x 0 = x := by
      have h := congrFun (sec_zero_band_eq_veblen x) 0
      simp only [(omega_pos 1 |>.trans hgt).ne', not_lt_of_gt hgt, hgt.ne', ↓reduceIte] at h
      rwa [h] at hfix
    have hmem : x ∈ Set.range (deriv (fun α => veblen α 0)) := by
      rw [mem_range_deriv veblen_zero_normal]; exact hveb_fix
    obtain ⟨z, hz⟩ := hmem
    have hz_gt : Ω < z := by
      by_contra! hle
      have hle' : x ≤ Ω := by
        rw [← hz]
        exact ((isNormal_deriv (fun α => veblen α 0)).monotone hle).trans_eq
          (by simpa [gammaΩ, add_zero] using gammaΩ_zero)
      exact hgt.not_ge hle'
    refine ⟨z - (Ω + 1), ?_⟩
    change deriv (fun α => veblen α 0) (Ω + (1 + (z - (Ω + 1)))) = x
    rw [← add_assoc, Ordinal.add_sub_cancel_of_le (add_one_le_of_lt hz_gt), hz]
  · rintro ⟨y, rfl⟩
    have hgt : Ω < gammaΩ (1 + y) := by
      rw [← gammaΩ_zero]
      exact interpΦ_gammaΩ.normal.strictMono (lt_of_lt_of_le zero_lt_one le_self_add)
    have h := congrFun (sec_zero_band_eq_veblen (gammaΩ (1 + y))) 0
    simp only [(omega_pos 1 |>.trans hgt).ne', not_lt_of_gt hgt, hgt.ne', ↓reduceIte] at h
    rw [h]
    exact (mem_range_deriv veblen_zero_normal).mp ⟨Ω + (1 + y), rfl⟩

theorem hullS_sub_one {a β : O} (hβ : HullS a β) (hpos : 0 < β) : HullS a (β - 1) := by
  rcases lt_or_ge β ω with hfin | hinf
  · obtain ⟨n, rfl⟩ := lt_omega0.mp hfin
    cases n with
    | zero => exact False.elim hpos.false
    | succ k =>
      have heq : ((k + 1 : ℕ) : O) - 1 = (k : ℕ) := by
        have h1 : (1 : O) + (k : ℕ) = ((k + 1 : ℕ) : O) := by
          norm_cast; omega
        rw [← h1, Ordinal.add_sub_cancel]
      rw [heq]; exact HullS.nat k
  · have heq : β - 1 = β := by
      have h1 : 1 + β = β := one_add_of_omega0_le hinf
      conv_lhs => rw [← h1]
      exact Ordinal.add_sub_cancel 1 β
    rw [heq]; exact hβ

/-- Every element of `HullV a` belongs to `HullS a`. -/
theorem hullV_to_hullS {a z : O} (h : HullV a z) : HullS a z := by
  induction h with
  | zero => exact .zero
  | old hx => exact .old hx
  | top => exact .top
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | exp _ ih => exact .exp ih
  | @veb α β _ _ ihα ihβ =>
    rcases eq_zero_or_pos α with rfl | hα_pos
    · rw [vebΩ_zero]; exact HullS.of_band ihβ
    · rcases lt_trichotomy α Ω with hlt | rfl | hgt
      · rcases eq_zero_or_pos β with rfl | hβ_pos
        · have h1α_lt : 1 + α < Ω := by
            rcases lt_or_ge α ω with hfin | hinf
            · obtain ⟨n, rfl⟩ := lt_omega0.mp hfin
              calc (1 : O) + (n : ℕ) = ((1 + n : ℕ) : O) := by norm_num
                _ < ω := natCast_lt_omega0 _
                _ < Ω := omega0_lt_omega_one
            · rwa [one_add_of_omega0_le hinf]
          rw [vebΩ, add_zero, veblen_Omega_of_lt h1α_lt]; exact .top
        · have heq : vebΩ α β = Sec 0 band α (β - 1) := by
            have h := congrFun (sec_zero_band_eq_veblen α) (β - 1)
            simp only [hα_pos.ne', hlt, ↓reduceIte] at h
            rw [h, vebΩ, add_assoc, Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr hβ_pos)]
          rw [heq]
          exact HullS.sec_band 0 ihα (hullS_sub_one ihβ hβ_pos)
      · have heq : vebΩ Ω β = Sec 0 band Ω (Ω + β) := by
          have h := congrFun (sec_zero_band_eq_veblen Ω) (Ω + β)
          simp only [(omega_pos 1).ne', lt_irrefl, ↓reduceIte] at h
          rw [h, vebΩ, one_add_of_omega0_le omega0_lt_omega_one.le,
            one_add_of_omega0_le (omega0_lt_omega_one.le.trans le_self_add)]
        rw [heq]
        exact HullS.sec_band 0 .top (.add .top ihβ)
      · have heq : vebΩ α β = Sec 0 band α (Ω + β) := by
          have h := congrFun (sec_zero_band_eq_veblen α) (Ω + β)
          simp only [(omega_pos 1 |>.trans hgt).ne', not_lt_of_gt hgt, hgt.ne', ↓reduceIte] at h
          rw [h, vebΩ, one_add_of_omega0_le (omega0_lt_omega_one.trans hgt).le]
        rw [heq]
        exact HullS.sec_band 0 ihα (.add .top ihβ)
  | @gam β _ ihβ =>
    rcases eq_zero_or_pos β with rfl | hβ_pos
    · rw [gammaΩ_zero]; exact .top
    · have heq : gammaΩ β = Sec 1 band 1 (β - 1) := by
        rw [congrFun sec_one_band_one_eq_gammaΩ (β - 1),
          Ordinal.add_sub_cancel_of_le (one_le_iff_pos.mpr hβ_pos)]
      rw [heq]
      exact HullS.sec_band 1 HullS.one (hullS_sub_one ihβ hβ_pos)

theorem reflectS_to_reflectV {a t : O} (h : ReflectS a t) : ReflectV a t := by
  refine WellFoundedLT.induction (motive := fun t => ∀ a, ReflectS a t → ReflectV a t) t (fun t ih a h => ?_) a h
  rw [reflectV_iff]
  refine ⟨h.e, fun z hz c x hx => ?_⟩
  obtain ⟨b, hxb, hba, hrb⟩ := h.sub hz (hullV_to_hullS c) hx
  exact ⟨b, hxb, hba, ih z hz b hrb⟩

theorem psiV_le_psiS {x : O} (t : O) (hx : x < Ω) : psiV t x ≤ psiS t x :=
  leastV (psiSSpec t hx).1 (reflectS_to_reflectV (psiSSpec t hx).2.2)

/-- `deriv gammaΩ 0 = V band [1, 1] 0`. -/
theorem deriv_gammaΩ_zero_eq_V : deriv gammaΩ 0 = V band [1, 1] 0 := by
  have hV_eq : V band [1, 1] 0 = deriv (Sec 1 band 1) 0 := by
    have h1 : V band [1, 1] 0 = Sec 0 (Sec 1 band 1) 1 0 := by
      rw [V_cons]; simp only [List.length_singleton]; rw [V_cons]; simp only [List.length_nil, V_nil]
    rw [h1]
    have h2 := sec_add_one_eq_deriv_stepFn 0 (sec_normal 1 bandNormal band_pos 1)
      (sec_pos 1 bandNormal band_pos 1) 0
    rw [zero_add] at h2
    rw [congrFun h2 0]
    congr 1; funext x
    exact congrFun (sec_zero 0 (sec_normal 1 bandNormal band_pos 1)
      (sec_pos 1 bandNormal band_pos 1)) x
  rw [hV_eq, deriv_zero_right, deriv_zero_right, nfp, nfp, nfpFamily, nfpFamily]
  have hfold : ∀ (f : O → O) (l : List Unit), l.foldr (fun _ => f) 0 = f^[l.length] 0 := by
    intro f l
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.foldr_cons, List.length_cons, Function.iterate_succ_apply', ih]
  have hgam_eq_sec : ∀ y, Ω ≤ y → gammaΩ y = Sec 1 band 1 y := by
    intro y hy
    rw [congrFun sec_one_band_one_eq_gammaΩ y, one_add_of_omega0_le (omega0_lt_omega_one.le.trans hy)]
  have hle1 (n : ℕ) : gammaΩ^[n] 0 ≤ (Sec 1 band 1)^[n] 0 := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases n with _ | k
      · simp only [Function.iterate_zero_apply]
        rw [congrFun sec_one_band_one_eq_gammaΩ 0, add_zero]
        exact interpΦ_gammaΩ.normal.monotone (zero_le (a := 1))
      · have hge : Ω ≤ gammaΩ^[k + 1] 0 := by
          rw [Function.iterate_succ_apply']; exact gammaΩ_ge_Omega _
        rw [hgam_eq_sec _ hge]
        exact (sec_normal 1 bandNormal band_pos 1).monotone ih
  have hle2 (n : ℕ) : (Sec 1 band 1)^[n] 0 ≤ gammaΩ^[n + 1] 0 := by
    induction n with
    | zero => exact zero_le (a := _)
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' gammaΩ (n + 1) 0]
      have hge : Ω ≤ gammaΩ^[n + 1] 0 := by
        rw [Function.iterate_succ_apply']; exact gammaΩ_ge_Omega _
      rw [hgam_eq_sec _ hge]
      exact (sec_normal 1 bandNormal band_pos 1).monotone ih
  refine le_antisymm (Ordinal.iSup_le fun l => ?_) (Ordinal.iSup_le fun l => ?_)
  · rw [hfold]
    exact (hle1 l.length).trans
      ((hfold (Sec 1 band 1) l).symm ▸ Ordinal.le_iSup (fun l' : List Unit => l'.foldr (fun _ => Sec 1 band 1) 0) l)
  · rw [hfold]
    refine (hle2 l.length).trans ?_
    have h := Ordinal.le_iSup (fun l' : List Unit => l'.foldr (fun _ => gammaΩ) 0) (() :: l)
    simpa only [hfold, List.length_cons] using h

theorem hullS_zero_deriv_gammaΩ_zero : HullS 0 (deriv gammaΩ 0) := by
  rw [deriv_gammaΩ_zero_eq_V]
  refine HullS.veb (fun c hc => ?_) .zero
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact HullS.one
  · rcases List.mem_cons.mp hc' with rfl | hnil
    · exact HullS.one
    · exact False.elim (List.not_mem_nil hnil)

theorem deriv_gammaΩ_zero_lt_sec_two : deriv gammaΩ 0 < Sec 2 band 1 0 := by
  rw [deriv_gammaΩ_zero_eq_V]
  have hV_eq : V band [1, 1] 0 = Sec 0 (Sec 1 band 1) 1 0 := by
    rw [V_cons]; simp only [List.length_singleton]; rw [V_cons]; simp only [List.length_nil, V_nil]
  have h1_lt : (1 : O) < Sec 1 band 2 0 := by
    calc (1 : O) < Ω := one_lt_omega0.trans omega0_lt_omega_one
      _ = band 0 := band_zero_eq_Omega.symm
      _ = Sec 1 band 0 0 := (congrFun (sec_zero 1 bandNormal band_pos) 0).symm
      _ ≤ Sec 1 band 2 0 := sec_le_of_le 1 bandNormal band_pos (zero_le (a := 2)) 0
  have hfix1 : Sec 0 (Sec 1 band 1) (Sec 1 band 2 0) 0 = Sec 1 band 2 0 := by
    have h := stepFn_fix_of_lt 1 bandNormal band_pos (show (1 : O) < 2 by norm_num) 0
    exact h
  have hlt1 : V band [1, 1] 0 < Sec 1 band 2 0 := by
    rw [hV_eq]
    calc Sec 0 (Sec 1 band 1) 1 0
        < Sec 0 (Sec 1 band 1) (Sec 1 band 2 0) 0 :=
          (sec_diag_normal 0 (sec_normal 1 bandNormal band_pos 1)
            (sec_pos 1 bandNormal band_pos 1)).strictMono h1_lt
      _ = Sec 1 band 2 0 := hfix1
  have h2_lt : (2 : O) < Sec 2 band 1 0 := by
    calc (2 : O) < ω := by exact_mod_cast natCast_lt_omega0 2
      _ < Ω := omega0_lt_omega_one
      _ = band 0 := band_zero_eq_Omega.symm
      _ = Sec 2 band 0 0 := (congrFun (sec_zero 2 bandNormal band_pos) 0).symm
      _ ≤ Sec 2 band 1 0 := sec_le_of_le 2 bandNormal band_pos (zero_le (a := 1)) 0
  have hfix2 : Sec 1 band (Sec 2 band 1 0) 0 = Sec 2 band 1 0 := by
    have h := stepFn_fix_of_lt 2 bandNormal band_pos zero_lt_one 0
    change Sec 1 (Sec 2 band 0) (Sec 2 band 1 0) 0 = Sec 2 band 1 0 at h
    rwa [sec_zero 2 bandNormal band_pos] at h
  have hlt2 : Sec 1 band 2 0 < Sec 2 band 1 0 := by
    calc Sec 1 band 2 0
        < Sec 1 band (Sec 2 band 1 0) 0 := (sec_diag_normal 1 bandNormal band_pos).strictMono h2_lt
      _ = Sec 2 band 1 0 := hfix2
  exact hlt1.trans hlt2

/-- **Grand Headline Chain**: unconditional in ZFC, extending `Gain2VeblenCollapse`
strictly past `psiV (deriv gammaΩ 0) 0` through all finite-arity Veblen levels
`psiS (Sec (m + 1) band 1 0) 0` up to the Small Veblen Ordinal collapse `psiS svoOmega 0 ≤ gain 2`. -/
theorem gain2_svo_landmark_chain :
    howardThreshold < r KPRoot ∧
    r KPRoot ≤ psiV (deriv gammaΩ 0) 0 ∧
    psiV (deriv gammaΩ 0) 0 < psiS (Sec 2 band 1 0) 0 ∧
    (∀ m : ℕ, psiS (Sec m band 1 0) 0 < psiS (Sec (m + 1) band 1 0) 0) ∧
    (∀ m : ℕ, psiS (Sec m band 1 0) 0 < psiS svoOmega 0) ∧
    psiS svoOmega 0 ≤ BOCutSeries.gain 2 := by
  have hchain := gain2_strict_landmark_chain
  have hr_le : r KPRoot ≤ psiV (deriv gammaΩ 0) 0 :=
    hchain.2.1.trans (hchain.2.2.1.le.trans (hchain.2.2.2.1.le.trans
      (hchain.2.2.2.2.1.le.trans (hchain.2.2.2.2.2.1.le.trans
        (hchain.2.2.2.2.2.2.1.le.trans (hchain.2.2.2.2.2.2.2.1.le.trans
          (hchain.2.2.2.2.2.2.2.2.1.le.trans hchain.2.2.2.2.2.2.2.2.2.1.le)))))))
  have hpsiV_lt : psiV (deriv gammaΩ 0) 0 < psiS (Sec 2 band 1 0) 0 :=
    (psiV_le_psiS (deriv gammaΩ 0) (omega_pos 1)).trans_lt
      (psiS_strictMono_of_hull deriv_gammaΩ_zero_lt_sec_two (omega_pos 1)
        (hullS_zero_deriv_gammaΩ_zero.up (zero_le (a := _))))
  exact ⟨hchain.1, hr_le, hpsiV_lt,
    fun m => psiS_sec_strictMono (Nat.lt_succ_self m),
    psiS_sec_lt_psiS_svoOmega,
    psiS_svoOmega_le_gain2⟩

end SvoOmegaLowerBound

end LogicUnity.CrossRepo.Gain2SvoCollapse

#print axioms LogicUnity.CrossRepo.Gain2SvoCollapse.psiS_sec_le_gain2
#print axioms LogicUnity.CrossRepo.Gain2SvoCollapse.psiS_svoOmega_le_gain2
#print axioms LogicUnity.CrossRepo.Gain2SvoCollapse.gain2_svo_landmark_chain
