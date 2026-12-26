import LogicUnity.CrossRepo.RoadFootReach

/-!
# Foothills B: words that change at the end only need not have a program for names

`names_fail`: one computable stack system, all runs end, each step gives `z ++ v ++ … ++ v` (`n` copies) with computable
`z`, `v`, and no program tells the words of rank `ω` from the others.
`rank_limit`, `rank_small`: if the copies do not see each other (`Free`), the rank of a limit comes from the ranks of two of its
calls, `rank w = rank z + g·ω`, and all ranks are below `ω^ω`.
-/

namespace LogicUnity.CrossRepo.RoadFootNames
open Relation Nat.Partrec LogicUnity.CrossRepo.RoadFootReach

/-- Program `e` stops on input 0 within `n`, and not within a smaller number. -/
def fst (e n : ℕ) : Bool :=
  (Code.evaln n (Denumerable.ofNat Code e) 0).isSome && !(Code.evaln (n - 1) (Denumerable.ofNat Code e) 0).isSome
def lst (w : List ℕ) : ℕ := w.reverse.headI
def dl (w : List ℕ) : List ℕ := w.reverse.tail.reverse
/-- The fixed part. An odd last letter `2e+3` becomes `2e+2`; every other last letter falls away. -/
def zz (w : List ℕ) : List ℕ := if 3 ≤ lst w ∧ lst w % 2 = 1 then dl w ++ [lst w - 1] else dl w
/-- The part to be copied: `1` after an odd last letter `≥ 3`; `0` if the last letter is 1, the first is `2e+2`, and the length
shows that program `e` stops just now; nothing otherwise. -/
def vv (w : List ℕ) : List ℕ :=
  if 3 ≤ lst w ∧ lst w % 2 = 1 then [1]
  else if (lst w = 1 ∧ 2 ≤ w.length) ∧ fst ((w.headI - 2) / 2) (w.length - 1) = true then [0] else []
def sN (w : List ℕ) (n : ℕ) : List ℕ := zz w ++ (List.replicate n (vv w)).flatten

theorem dl_eq (w : List ℕ) : dl w = w.dropLast := by simp [dl, List.tail_reverse]
theorem lst_append (w : List ℕ) (a) : lst (w ++ [a]) = a := by simp [lst]
theorem dl_append (w : List ℕ) (a) : dl (w ++ [a]) = w := by simp [dl_eq]

theorem sN_stack : Stack sN := by
  refine ⟨fun w n h => ?_, fun w n h => ?_, fun w h => ?_⟩
  · unfold sN zz; rw [dl_eq]; split_ifs <;> simp [List.append_assoc]
  · unfold sN
    rw [List.replicate_succ' (n := n), List.flatten_append, ← List.append_assoc]; exact List.prefix_append _ _
  · by_cases e : vv w = []
    · left; intro n; simp [sN, e]
    · right; intro n
      have : 1 ≤ (vv w).length := List.length_pos_iff.2 e
      simp only [sN, List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      nlinarith

def odds (w : List ℕ) : ℕ := w.countP fun a => decide (3 ≤ a ∧ a % 2 = 1)
def ones (w : List ℕ) : ℕ := w.count 1

theorem sN_wf : WellFounded (St ne sN) := by
  have key : ∀ y x, St ne sN y x → Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (odds y, ones y, y.length) (odds x, ones x, x.length) := by
    rintro y x ⟨hx, n, rfl⟩
    have x0 : x ≠ [] := by simpa [ne] using hx
    obtain ⟨u, a, rfl⟩ : ∃ u a, x = u ++ [a] := ⟨x.dropLast, x.getLast x0, (List.dropLast_append_getLast x0).symm⟩
    by_cases h1 : 3 ≤ a ∧ a % 2 = 1
    · left
      have e : sN (u ++ [a]) n = u ++ [a - 1] ++ (List.replicate n [1]).flatten := by
        simp only [sN, zz, vv, lst_append, dl_append, if_pos h1]
      have o1 : odds ((List.replicate n [1]).flatten) = 0 := by simp [odds, List.countP_eq_zero]
      have o2 : ∀ p q, odds (p ++ q) = odds p + odds q := fun p q => List.countP_append
      have o3 : odds [a] = 1 := by simp [odds, h1]
      have o4 : odds [a - 1] = 0 := by simp only [odds, List.countP_singleton]; rw [if_neg (by simp; omega)]
      rw [e, o2, o2, o2, o1, o3, o4]; omega
    · have z : zz (u ++ [a]) = u := by simp only [zz, lst_append, dl_append, if_neg h1]
      have o2 : ∀ p q, odds (p ++ q) = odds p + odds q := fun p q => List.countP_append
      have o3 : odds [a] = 0 := by simp only [odds, List.countP_singleton]; rw [if_neg (by simp; omega)]
      by_cases h2 : (a = 1 ∧ 2 ≤ (u ++ [a]).length) ∧ fst (((u ++ [a]).headI - 2) / 2) ((u ++ [a]).length - 1) = true
      · have e : sN (u ++ [a]) n = u ++ (List.replicate n [0]).flatten := by
          simp only [sN, z]; simp only [vv, lst_append, if_neg h1, if_pos h2]
        have o1 : odds ((List.replicate n [0]).flatten) = 0 := by simp [odds, List.countP_eq_zero]
        have i1 : ones ((List.replicate n [0]).flatten) = 0 := by simp [ones, List.count_eq_zero]
        have i2 : ∀ p q, ones (p ++ q) = ones p + ones q := fun p q => List.count_append
        have i3 : ones [a] = 1 := by simp [ones, h2.1.1]
        rw [e, o2, o2, o1, o3]; right; left; rw [i2, i2, i1, i3]; omega
      · have v0 : vv (u ++ [a]) = [] := by unfold vv; rw [lst_append, if_neg h1, if_neg h2]
        have e : sN (u ++ [a]) n = u := by simp [sN, z, v0]
        have i2 : ones (u ++ [a]) = ones u + ones [a] := List.count_append
        rw [e, o2, o3, add_zero]; right
        rcases Nat.eq_zero_or_pos (ones [a]) with q | q
        · rw [i2, q, add_zero]; right; simp
        · left; omega
  exact Subrelation.wf (fun h => key _ _ h) (InvImage.wf (fun w : List ℕ => (odds w, ones w, w.length))
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt)))

instance : IsWellFounded (List ℕ) (St ne sN) := ⟨sN_wf⟩
noncomputable def rk : List ℕ → Ordinal.{0} := IsWellFounded.rank (St ne sN)

theorem rk_lt {y x} (h : St ne sN y x) : rk y < rk x := IsWellFounded.rank_lt_of_rel h
theorem rk_le {x} {o : Ordinal.{0}} (h : ∀ n, rk (sN x n) < o) : rk x ≤ o := by
  unfold rk; rw [IsWellFounded.rank_eq]
  refine Ordinal.iSup_le fun ⟨y, _, n, hn⟩ => ?_
  subst hn; exact Order.succ_le_of_lt (h n)
theorem rk_nil : rk [] = 0 := by
  unfold rk; rw [IsWellFounded.rank_eq]
  refine nonpos_iff_eq_zero.1 (Ordinal.iSup_le fun ⟨y, h, _⟩ => ?_)
  simp [ne] at h

theorem step (w : List ℕ) (h : w ≠ []) (n) : St ne sN (sN w n) w := ⟨by simp [ne, h], n, rfl⟩
theorem s_start (e n : ℕ) : sN [2 * e + 3] n = (2 * e + 2) :: List.replicate n 1 := by
  have h : 3 ≤ lst [2 * e + 3] ∧ lst [2 * e + 3] % 2 = 1 := by constructor <;> simp [lst]
  simp only [sN, zz, vv, if_pos h]
  simp [lst, dl]
theorem body_snoc (c n : ℕ) : c :: List.replicate (n + 1) 1 = (c :: List.replicate n 1) ++ [1] := by
  rw [List.replicate_succ', List.cons_append]
theorem s_one {e n : ℕ} (h : fst e (n + 1) = false) (m) :
    sN ((2 * e + 2) :: List.replicate (n + 1) 1) m = (2 * e + 2) :: List.replicate n 1 := by
  rw [body_snoc]
  simp only [sN, zz, vv, lst_append, dl_append]
  have : (2 * e + 2 - 2) / 2 = e := by omega
  simp [this, h]
theorem s_hit {e n : ℕ} (h : fst e (n + 1) = true) (m) :
    sN ((2 * e + 2) :: List.replicate (n + 1) 1) m = (2 * e + 2) :: List.replicate n 1 ++ List.replicate m 0 := by
  rw [body_snoc]
  simp only [sN, zz, vv, lst_append, dl_append]
  have : (2 * e + 2 - 2) / 2 = e := by omega
  simp [this, h]
theorem s_zero (u : List ℕ) (m) : sN (u ++ [0]) m = u := by
  simp [sN, zz, vv, lst_append, dl_append]

theorem rk_zeros (u : List ℕ) (m : ℕ) : (m : Ordinal.{0}) ≤ rk (u ++ List.replicate m 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ', ← List.append_assoc]
    have := rk_lt (step ((u ++ List.replicate m 0) ++ [0]) (by simp) 0)
    rw [s_zero] at this
    push_cast
    exact Order.add_one_le_of_lt (ih.trans_lt this)
theorem rk_body {e : ℕ} (h : ∀ n, fst e (n + 1) = false) (n : ℕ) :
    rk ((2 * e + 2) :: List.replicate n 1) ≤ ((n + 1 : ℕ) : Ordinal.{0}) := by
  induction n with
  | zero =>
    refine rk_le fun m => ?_
    have : sN ((2 * e + 2) :: List.replicate 0 1) m = [] := by
      have h : ¬ (3 ≤ lst [2 * e + 2] ∧ lst [2 * e + 2] % 2 = 1) := by
        have : lst [2 * e + 2] = 2 * e + 2 := rfl
        omega
      simp only [List.replicate_zero, sN, zz, vv, if_neg h]
      simp [lst, dl]
    rw [this, rk_nil]; simp
  | succ n ih =>
    refine rk_le fun m => ?_
    rw [s_one (h n)]
    refine ih.trans_lt ?_
    exact_mod_cast Nat.lt_succ_self _

/-- The start of `e` has rank `ω` exactly if program `e` does not stop. -/
theorem rk_start (e : ℕ) : rk [2 * e + 3] = Ordinal.omega0 ↔ ∀ n, fst e (n + 1) = false := by
  constructor
  · intro h n
    by_contra q
    have q : fst e (n + 1) = true := by simpa using q
    have a : Ordinal.omega0 ≤ rk ((2 * e + 2) :: List.replicate (n + 1) 1) := by
      refine Ordinal.omega0_le.2 fun m => ?_
      have := rk_lt (step ((2 * e + 2) :: List.replicate (n + 1) 1) (by simp) m)
      rw [s_hit q] at this
      exact (rk_zeros _ m).trans this.le
    have b := rk_lt (step [2 * e + 3] (by simp) (n + 1))
    rw [s_start, h] at b
    exact absurd a (not_le.2 b)
  · intro h
    refine le_antisymm (rk_le fun n => ?_) (Ordinal.omega0_le.2 fun n => ?_)
    · rw [s_start]; exact (rk_body h n).trans_lt (Ordinal.natCast_lt_omega0 _)
    · have low : ∀ n : ℕ, (n : Ordinal.{0}) ≤ rk ((2 * e + 2) :: List.replicate n 1) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          have := rk_lt (step ((2 * e + 2) :: List.replicate (n + 1) 1) (by simp) 0)
          rw [s_one (h n)] at this
          push_cast; exact Order.add_one_le_of_lt (ih.trans_lt this)
      have := rk_lt (step [2 * e + 3] (by simp) n)
      rw [s_start] at this
      exact (low n).trans this.le

theorem fst_prim : Primrec₂ fst := by
  have ev : Primrec₂ fun e n : ℕ => (Code.evaln n (Denumerable.ofNat Code e) 0).isSome :=
    Primrec.option_isSome.comp (Code.primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Code).comp .fst)).pair (.const 0)))
  exact Primrec.and.comp ev (Primrec.not.comp (ev.comp .fst (Primrec.pred.comp .snd)))
theorem lst_prim : Primrec lst := Primrec.list_headI.comp Primrec.list_reverse
theorem dl_prim : Primrec dl := Primrec.list_reverse.comp (Primrec.list_tail.comp Primrec.list_reverse)
theorem odd_prim : PrimrecPred fun w : List ℕ => 3 ≤ lst w ∧ lst w % 2 = 1 :=
  PrimrecPred.and (Primrec.nat_le.comp (.const 3) lst_prim) (Primrec.eq.comp (Primrec.nat_mod.comp lst_prim (.const 2)) (.const 1))
theorem zz_prim : Primrec zz :=
  Primrec.ite odd_prim (Primrec.list_append.comp dl_prim (Primrec.list_cons.comp (Primrec.pred.comp lst_prim) (.const []))) dl_prim
theorem vv_prim : Primrec vv := by
  refine Primrec.ite odd_prim (.const _) (Primrec.ite (PrimrecPred.and (PrimrecPred.and (Primrec.eq.comp lst_prim (.const 1))
    (Primrec.nat_le.comp (.const 2) Primrec.list_length)) (Primrec.eq.comp (fst_prim.comp ?_ (Primrec.pred.comp Primrec.list_length)) (.const true)))
    (.const _) (.const _))
  exact Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.list_headI (.const 2)) (.const 2)
theorem sN_prim : Primrec₂ sN := by
  have h : ∀ (v : List ℕ) (n : ℕ), (List.replicate n v).flatten = Nat.rec [] (fun _ acc => acc ++ v) n := by
    intro v n; induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ', List.flatten_append, ih]; simp
  have r : Primrec fun p : List ℕ × ℕ => (List.replicate p.2 (vv p.1)).flatten := by
    refine (Primrec.nat_rec' (f := fun p : List ℕ × ℕ => p.2) (g := fun _ => ([] : List ℕ))
      (h := fun p (q : ℕ × List ℕ) => q.2 ++ vv p.1) .snd (.const []) ?_).of_eq fun p => (h _ _).symm
    exact Primrec.list_append.comp (Primrec.snd.comp .snd) (vv_prim.comp (Primrec.fst.comp .fst))
  exact Primrec.list_append.comp (zz_prim.comp .fst) r

/-- **A computable system of words that change at the end only, where a step gives `z v v … v` with computable `z` and `v`, all runs
end, and no program tells whether a word has rank `ω`.** So there is no program for names of the ranks. -/
theorem names_fail : ∃ (s : List ℕ → ℕ → List ℕ) (z v : List ℕ → List ℕ) (_ : IsWellFounded (List ℕ) (St ne s)),
    Primrec z ∧ Primrec v ∧ Primrec₂ s ∧ (∀ w n, s w n = z w ++ (List.replicate n (v w)).flatten) ∧ Stack s ∧
    ¬ ∃ g : List ℕ → Bool, Computable g ∧ ∀ w, g w = true ↔ IsWellFounded.rank (St ne s) w = Ordinal.omega0 := by
  refine ⟨sN, zz, vv, inferInstance, zz_prim, vv_prim, sN_prim, fun _ _ => rfl, sN_stack, ?_⟩
  rintro ⟨g, hg, h⟩
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.2 ⟨fun c => !(g [2 * Encodable.encode c + 3]), ?_, ?_⟩)
  · refine Primrec.not.to_comp.comp (hg.comp ?_)
    exact (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) Primrec.encode) (.const 3)) (.const [])).to_comp
  · funext c
    refine propext ?_
    have hof : Denumerable.ofNat Code (Encodable.encode c) = c := Denumerable.ofNat_encode c
    have a : g [2 * Encodable.encode c + 3] = true ↔ ∀ n, fst (Encodable.encode c) (n + 1) = false :=
      (h _).trans (rk_start _)
    have b : (∃ n, fst (Encodable.encode c) (n + 1) = true) ↔ (Code.eval c 0).Dom := by
      rw [Part.dom_iff_mem]
      constructor
      · rintro ⟨n, hn⟩
        simp only [fst, hof, Bool.and_eq_true] at hn
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hn.1
        exact ⟨v, Code.evaln_sound hv⟩
      · rintro ⟨v, hv⟩
        obtain ⟨k, hk⟩ := Code.evaln_complete.1 hv
        have ex : ∃ k, (Code.evaln k c 0).isSome = true := ⟨k, Option.isSome_iff_exists.2 ⟨v, hk⟩⟩
        classical
        have p := Nat.find_spec ex
        have pos : Nat.find ex ≠ 0 := by
          intro q; rw [q] at p; simp [Code.evaln] at p
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero pos
        refine ⟨m, ?_⟩
        have q := Nat.find_min ex (show m < Nat.find ex by omega)
        rw [hm] at p
        simp only [fst, hof, Nat.add_sub_cancel, Bool.and_eq_true]
        exact ⟨p, by simpa using q⟩
    rw [← b]
    have q : (!g [2 * Encodable.encode c + 3]) = true ↔ ¬ g [2 * Encodable.encode c + 3] = true := by simp
    rw [q, a]
    push Not
    exact exists_congr fun n => by simp

/-! ### Copies that do not see each other -/
/-- `n` copies of `v`. -/
def cp (v : List ℕ) (n : ℕ) : List ℕ := (List.replicate n v).flatten
theorem cp_succ (v n) : cp v (n + 1) = cp v n ++ v := by simp [cp, List.replicate_succ']
/-- Each step gives `z ++ v ++ … ++ v`, and what stands above `z` moves in the same way above `z ++ v ++ … ++ v`. -/
structure Free (s : List ℕ → ℕ → List ℕ) (z v : List ℕ → List ℕ) : Prop where
  form : ∀ w n, s w n = z w ++ cp (v w) n
  same : ∀ w, w ≠ [] → v w ≠ [] → ∀ n y m, y ≠ [] →
    ∃ y', s (z w ++ y) m = z w ++ y' ∧ s (z w ++ cp (v w) n ++ y) m = z w ++ cp (v w) n ++ y'

section
variable {s : List ℕ → ℕ → List ℕ} [I : IsWellFounded (List ℕ) (St ne s)]
local notation "ρ" => IsWellFounded.rank (St ne s)

theorem rank_sup {w : List ℕ} (h : w ≠ []) : ρ w = ⨆ n : ℕ, Order.succ (ρ (s w n)) := by
  have hw : ne w = true := by simp [ne, h]
  apply le_antisymm
  · rw [IsWellFounded.rank_eq]
    refine Ordinal.iSup_le fun ⟨y, _, n, hn⟩ => ?_
    subst hn
    exact Ordinal.le_iSup (fun n => Order.succ (ρ (s w n))) n
  · exact Ordinal.iSup_le fun n => Order.succ_le_of_lt (IsWellFounded.rank_lt_of_rel ⟨hw, n, rfl⟩)

/-- What stands above `z` adds the same amount above `p`, if it moves in the same way. -/
theorem same_gain {z p : List ℕ} (h : ∀ y m, y ≠ [] → ∃ y', s (z ++ y) m = z ++ y' ∧ s (p ++ y) m = p ++ y') (y : List ℕ) :
    ∃ g : Ordinal.{0}, ρ (z ++ y) = ρ z + g ∧ ρ (p ++ y) = ρ p + g := by
  generalize hx : z ++ y = x
  induction x using I.wf.induction generalizing y with
  | _ x ih =>
    subst hx
    by_cases y0 : y = []
    · subst y0; exact ⟨0, by simp, by simp⟩
    choose f h1 h2 using fun m => h y m y0
    have hl : ne (z ++ y) = true := by simp [ne, y0]
    choose g g1 g2 using fun m => ih (z ++ f m) ⟨hl, m, h1 m⟩ (f m) rfl
    refine ⟨⨆ m, Order.succ (g m), ?_, ?_⟩
    · rw [rank_sup (by simp [y0]), Ordinal.add_iSup]
      exact iSup_congr fun m => by rw [h1, g1, Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc]
    · rw [rank_sup (by simp [y0]), Ordinal.add_iSup]
      exact iSup_congr fun m => by rw [h2, g2, Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc]

variable {z v : List ℕ → List ℕ} (F : Free s z v)
include F
theorem rank_cp {w : List ℕ} (h : w ≠ []) (hv : v w ≠ []) {g : Ordinal.{0}} (hg : ρ (z w ++ v w) = ρ (z w) + g) (n : ℕ) :
    ρ (z w ++ cp (v w) n) = ρ (z w) + g * n := by
  induction n with
  | zero => simp [cp]
  | succ n ih =>
    obtain ⟨k, k1, k2⟩ := same_gain (z := z w) (p := z w ++ cp (v w) n) (fun y m hy => F.same w h hv n y m hy) (v w)
    have : k = g := (add_right_inj (ρ (z w))).1 (k1.symm.trans hg)
    rw [cp_succ, ← List.append_assoc, k2, this, ih, add_assoc]
    push_cast; rw [mul_add, mul_one]
/-- **The rank of a limit from the ranks of two of its calls**: if `rank (z ++ v) = rank z + g`, then `rank w = rank z + g·ω`. -/
theorem rank_limit {w : List ℕ} (h : w ≠ []) (hv : v w ≠ []) {g : Ordinal.{0}} (hg : ρ (z w ++ v w) = ρ (z w) + g)
    (pos : 0 < g) : ρ w = ρ (z w) + g * Ordinal.omega0 := by
  have all := rank_cp F h hv hg
  rw [rank_sup h]
  apply le_antisymm
  · refine Ordinal.iSup_le fun n => Order.succ_le_of_lt ?_
    rw [F.form, all]
    exact (add_lt_add_iff_left _).2 ((mul_lt_mul_iff_right₀ pos).2 (Ordinal.natCast_lt_omega0 n))
  · refine le_of_forall_lt fun o ho => ?_
    have up : ∀ n : ℕ, ρ (z w) + g * n < ⨆ n : ℕ, Order.succ (ρ (s w n)) := fun n => by
      refine lt_of_lt_of_le ?_ (Ordinal.le_iSup (fun n => Order.succ (ρ (s w n))) n)
      rw [F.form, all]; exact Order.lt_succ _
    by_cases q : o < ρ (z w)
    · exact q.trans_le (by have := (up 0).le; simpa using this)
    · obtain ⟨d, rfl⟩ := exists_add_of_le (not_lt.1 q)
      have hd : d < g * Ordinal.omega0 := (add_lt_add_iff_left _).1 ho
      obtain ⟨c, hc, dc⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0).1 hd
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hc
      exact ((add_lt_add_iff_left _).2 dc).trans (up n)
theorem rank_pop {w : List ℕ} (h : w ≠ []) (hv : v w = []) : ρ w = ρ (z w) + 1 := by
  rw [rank_sup h]
  have : ∀ n, s w n = z w := fun n => by rw [F.form, hv]; simp [cp]
  simp [this, Order.succ_eq_add_one]

/-- **Copies that do not see each other give ranks below `ω^ω` only.** -/
theorem rank_small (w : List ℕ) : ρ w < Ordinal.omega0 ^ Ordinal.omega0 := by
  have pr := Ordinal.isPrincipal_add_omega0_opow Ordinal.omega0
  induction w using I.wf.induction with
  | _ w ih =>
    by_cases h : w = []
    · subst h
      have : ρ [] = 0 := by
        rw [IsWellFounded.rank_eq]
        refine nonpos_iff_eq_zero.1 (Ordinal.iSup_le fun ⟨y, h, _⟩ => ?_)
        simp [ne] at h
      rw [this]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
    have hl : ne w = true := by simp [ne, h]
    have a : ρ (z w) < Ordinal.omega0 ^ Ordinal.omega0 := ih _ ⟨hl, 0, by rw [F.form]; simp [cp]⟩
    by_cases hv : v w = []
    · rw [rank_pop F h hv]
      exact pr a (by simpa using Ordinal.one_lt_opow Ordinal.one_lt_omega0 Ordinal.omega0_ne_zero)
    · have b : ρ (z w ++ v w) < Ordinal.omega0 ^ Ordinal.omega0 := ih _ ⟨hl, 1, by rw [F.form]; simp [cp]⟩
      obtain ⟨g, g1, -⟩ := same_gain (z := z w) (p := z w ++ cp (v w) 0) (fun y m hy => F.same w h hv 0 y m hy) (v w)
      have gs : g < Ordinal.omega0 ^ Ordinal.omega0 := (le_add_self.trans g1.ge).trans_lt b
      rcases eq_or_ne g 0 with g0 | g0
      · have : ρ w = ρ (z w) + 1 := by
          rw [rank_sup h]
          have e : ∀ n, ρ (s w n) = ρ (z w) := fun n => by rw [F.form, rank_cp F h hv g1, g0]; simp
          simp [e, Order.succ_eq_add_one]
        rw [this]
        exact pr a (by simpa using Ordinal.one_lt_opow Ordinal.one_lt_omega0 Ordinal.omega0_ne_zero)
      · rw [rank_limit F h hv g1 (pos_iff_ne_zero.2 g0)]
        refine pr a ?_
        obtain ⟨k, hk, l⟩ := (Ordinal.lt_opow_of_isSuccLimit Ordinal.omega0_ne_zero Ordinal.isSuccLimit_omega0).1 gs
        refine lt_of_le_of_lt (mul_le_mul_left l.le Ordinal.omega0) ?_
        have e : Ordinal.omega0 ^ k * Ordinal.omega0 = Ordinal.omega0 ^ (Order.succ k) := (Ordinal.opow_succ _ _).symm
        show Ordinal.omega0 ^ k * Ordinal.omega0 < _
        rw [e]
        exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Ordinal.isSuccLimit_omega0.succ_lt hk)
end

end LogicUnity.CrossRepo.RoadFootNames
