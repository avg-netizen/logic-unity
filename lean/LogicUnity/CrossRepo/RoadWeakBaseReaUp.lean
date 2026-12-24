import LogicUnity.CrossRepo.RoadWeakBaseReaBox
import LogicUnity.CrossRepo.RoadWeakBaseResMulUp

/-!
# WEAK BASE: WO(ω^(ω²)) gives the restriction theorem for all numbers of points, in every model of RCA₀

* `E2`, `L2`: the pairs (u, s) of numbers, the first place first: the exponents ω·u + s. `WOq 𝔐` says that the names over this order are a well-order of the model: this is WO(ω^(ω²)).
* `sum_fn`: sums with a parameter are functions of the model.
* **`good_all`**: WO(ω^(ω²)) gives i < j with κ_i ≤ κ_j at each place, for each sequence of the model of m-tuples of names below ω^ω, **for every m of the model**, also a nonstandard one.
  A box gives for each place either no condition or a beginning z↾k: the name begins with z↾k, and all later exponents are below z_k. The measure is ω·u + s, u the number of places without a condition, s the sum of the bounds z_k.
* `good_allM`: the same for names below ω^(ω·2), by cutting them in two.
* **`rea_up`**, **`reaM_up`**: so `ResB 𝔐 m` and `ResM 𝔐 m` hold for every m of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rea
open LogicUnity.CrossRepo.WeakBase Res
open LogicUnity.CrossRepo.WeakBase.Clr (PrD PrL)
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The exponents ω·u + s -/

variable (𝔐) in
def E2 : Set 𝔐.N := PrD Set.univ Set.univ
variable (𝔐) in
def L2 : Set 𝔐.N := PrL (NLt 𝔐) (NLt 𝔐)
variable (𝔐) in
/-- **WO(ω^(ω²)) in the model**: no sequence of the model of nonincreasing sequences of pairs of numbers descends in the lexicographic order. -/
def WOq : Prop := WO (Pw (E2 𝔐) (L2 𝔐)) (LexL (L2 𝔐))

theorem e2_pair (a b : 𝔐.N) : pair a b ∈ E2 𝔐 := ⟨by rw [fst_pair, snd_pair], Set.mem_univ _, Set.mem_univ _⟩
theorem e2 {p : 𝔐.N} (h : p ∈ E2 𝔐) : p = pair (fst p) (snd p) := h.1
theorem l2 {p q : 𝔐.N} : Less (L2 𝔐) p q ↔ fst p < fst q ∨ fst p = fst q ∧ snd p < snd q := mem_relSet.trans (or_congr nlt (and_congr_right fun _ => nlt))
theorem l2_pair {a b c d : 𝔐.N} : Less (L2 𝔐) (pair a b) (pair c d) ↔ a < c ∨ a = c ∧ b < d := by rw [l2, fst_pair, fst_pair, snd_pair, snd_pair]
theorem e2_lin : Lin (E2 𝔐) (L2 𝔐) := by
  have hN := (nlt_lin (𝔐 := 𝔐)).graph
  refine ⟨?_, relSet_mem (by bdd [Fn0.less hN, Fn0.fst, Fn0.snd]), fun x _ h => ?_, fun x y z _ _ _ h k => l2.mpr ?_, fun x y hx hy => ?_⟩
  · have e : E2 𝔐 = {p | p = pair (fst p) (snd p)} := Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _, Set.mem_univ _⟩⟩
    rw [e]; exact set0 (by bdd [Fn0.fst, Fn0.snd])
  · rcases l2.mp h with h | h
    exacts [RCA0.irrefl _ h, RCA0.irrefl _ h.2]
  · rcases l2.mp h with h | ⟨h, h'⟩ <;> rcases l2.mp k with k | ⟨k, k'⟩
    · exact .inl (h.trans k)
    · exact .inl (k ▸ h)
    · exact .inl (h ▸ k)
    · exact .inr ⟨h.trans k, h'.trans k'⟩
  · rcases lt_trichotomy (fst x) (fst y) with c | c | c
    · exact .inl (l2.mpr (.inl c))
    · rcases lt_trichotomy (snd x) (snd y) with d | d | d
      · exact .inl (l2.mpr (.inr ⟨c, d⟩))
      · exact .inr (.inl (by rw [e2 hx, e2 hy, c, d]))
      · exact .inr (.inr (l2.mpr (.inr ⟨c.symm, d⟩)))
    · exact .inr (.inr (l2.mpr (.inl c)))

/-! ### Sums -/

theorem sum_fn {g : 𝔐.N → 𝔐.N → 𝔐.N} (hg : Fn fun v : Fin 2 → 𝔐.N => g (v 0) (v 1)) :
    ∃ S : 𝔐.N → 𝔐.N → 𝔐.N, Fn (fun v : Fin 2 → 𝔐.N => S (v 0) (v 1)) ∧ ∀ b, S b 0 = 0 ∧ ∀ c, S b (c + 1) = S b c + g b c := by
  classical
  obtain ⟨S, hS, e⟩ := rec_sum (𝔐 := 𝔐) (H := fun b c s => if c = 0 then 0 else ent s (pair b (sb c 1)) + g b (sb c 1)) (by rdd [fn_sb.app2, hg.app2])
  refine ⟨S, hS, fun b => ⟨?_, fun c => ?_⟩⟩
  · obtain ⟨s, h, -⟩ := e b 0; rw [h, if_pos rfl]
  · obtain ⟨s, h, k⟩ := e b (c + 1)
    have : sb (c + 1) 1 = c := by rw [add_comm]; exact sb_left 1 c
    rw [h, if_neg (succ_ne_zero c), this, k b c (add_lt_add_right (lt_succ_self c) b)]

section
variable {g S : 𝔐.N → 𝔐.N → 𝔐.N} (hS : Fn fun v : Fin 2 → 𝔐.N => S (v 0) (v 1)) (eS : ∀ b, S b 0 = 0 ∧ ∀ c, S b (c + 1) = S b c + g b c)
include hS eS
theorem sum_le {b b' m : 𝔐.N} (h : ∀ c, c < m → g b' c ≤ g b c) : S b' m ≤ S b m := by
  have key : ∀ n, n ≤ m → S b' n ≤ S b n := by
    refine indF (P := fun n => n ≤ m → S b' n ≤ S b n) (by rdd [hS.app2]) (fun _ => by rw [(eS b).1, (eS b').1]) fun n ih hn => ?_
    have hn := (succ_le _ _).mp hn
    rw [(eS b).2, (eS b').2]; exact add_le_add (ih hn.le) (h n hn)
  exact key m le_rfl
theorem sum_lt {b b' m c : 𝔐.N} (h : ∀ c, c < m → g b' c ≤ g b c) (hc : c < m) (lt : g b' c < g b c) : S b' m < S b m := by
  have key : ∀ n, n ≤ m → c < n → S b' n < S b n := by
    refine indF (P := fun n => n ≤ m → c < n → S b' n < S b n) (by rdd [hS.app2]) (fun _ h => absurd h (not_lt_zero c)) fun n ih hn cn => ?_
    have hn := (succ_le _ _).mp hn
    rw [(eS b).2, (eS b').2]
    rcases (lt_succ _ _).mp cn with q | rfl
    · exact add_lt_add_of_lt_of_le (ih hn.le q) (h n hn)
    · exact add_lt_add_of_le_of_lt (sum_le hS eS fun i hi => h i (hi.trans hn)) lt
  exact key m le_rfl hc
end

/-! ### Conditions on one name -/

/-- The condition f on the name x: none if fst f = 0; else, for f = (_, (z, k)): x begins with z↾k, and all later exponents are below z_k. -/
def Cd (f x : 𝔐.N) : Prop := fst f = 0 ∨ (snd (snd f) ≤ len x ∧ (∀ i, i < snd (snd f) → ent x i = ent (fst (snd f)) i) ∧ ∀ i, i < len x → snd (snd f) ≤ i → ent x i < ent (fst (snd f)) (snd (snd f)))
/-- The bound z_k. -/
noncomputable def bo (f : 𝔐.N) : 𝔐.N := ent (fst (snd f)) (snd (snd f))
theorem fn_bo : Fn fun v : Fin 1 → 𝔐.N => bo (v 0) := by unfold bo; rdd
theorem cd_sig : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Cd (v 0) (v 1) := by unfold Cd; rdd

/-- **If y < x, both with the condition f, then y has a condition with a smaller bound, made from x.** -/
theorem cd_step {f x y : 𝔐.N} (hy : y ∈ Pw Set.univ (NLt 𝔐)) (cx : Cd f x) (cy : Cd f y) (q : LexS (NLt 𝔐) y x) :
    ∃ k, k < len x ∧ (fst f = 0 ∨ ent x k < bo f) ∧ Cd (pair 1 (pair x k)) y := by
  obtain ⟨k, k1, k2, k3, k4⟩ := q
  refine ⟨k, k1, ?_, .inr ?_⟩
  · by_cases f0 : fst f = 0
    · exact .inl f0
    obtain ⟨h1, h2, h3⟩ := cx.resolve_left f0
    obtain ⟨h1', h2', -⟩ := cy.resolve_left f0
    refine .inr (h3 k k1 (not_lt.mp fun c => ?_))
    rcases k4 with e | ⟨-, e⟩
    · exact absurd (c.trans_le h1') (e ▸ RCA0.irrefl _)
    · rw [h2 k c, h2' k c] at e; exact RCA0.irrefl _ (nlt.mp e)
  · rw [snd_pair, fst_pair, snd_pair]
    refine ⟨k2, k3, fun i hi ki => ?_⟩
    rcases k4 with e | ⟨h, e⟩
    · exact absurd (ki.trans_lt hi) (e ▸ RCA0.irrefl _)
    · refine lt_of_le_of_lt ?_ (nlt.mp e)
      rcases ki.eq_or_lt with rfl | ki
      · exact le_rfl
      · exact not_lt.mp fun q => hy.2.2 i hi k ki (nlt.mpr q)

/-! ### Good pairs -/

/-- **WO(ω^(ω²)) gives good pairs for m-tuples of names below ω^ω**, for every m of the model. -/
theorem good_all (W : WOq 𝔐) (m : 𝔐.N) : GoodP Set.univ (NLt 𝔐) m := by
  classical
  intro κ hκ h
  by_contra bad
  have bad (n k : 𝔐.N) (nk : n < k) : ∃ c, c < m ∧ LexS (NLt 𝔐) (ent (κ k) c) (ent (κ n) c) := by
    by_contra q; exact bad ⟨n, k, nk, fun c hc r => q ⟨c, hc, r⟩⟩
  -- the measure
  obtain ⟨U, hU, eU⟩ := sum_fn (𝔐 := 𝔐) (g := fun b c => if fst (ent b c) = 0 then 1 else 0) (by rdd)
  obtain ⟨S, hS, eS⟩ := sum_fn (𝔐 := 𝔐) (g := fun b c => if fst (ent b c) = 0 then 0 else bo (ent b c)) (by rdd [fn_bo.app1])
  let ch (b x j : 𝔐.N) : 𝔐.N := mkS m fun c => if c = fst j then pair 1 (pair (ent x (fst j)) (snd j)) else ent b c
  have hch : Fn fun v : Fin 3 → 𝔐.N => ch (v 0) (v 1) (v 2) := Fn.mkS (B := fun _ : Fin 3 → 𝔐.N => m) (g := fun v c => if c = fst (v 2) then pair 1 (pair (ent (v 1) (fst (v 2))) (snd (v 2))) else ent (v 0) c) (.const _) (by rdd)
  have chs (b x j : 𝔐.N) := mkS_spec (g := fun c => if c = fst j then pair 1 (pair (ent x (fst j)) (snd j)) else ent b c) (by rdd) m
  have ch1 (b x j : 𝔐.N) (hj : fst j < m) : ent (ch b x j) (fst j) = pair 1 (pair (ent x (fst j)) (snd j)) := by
    have := (chs b x j).2.2 _ hj; beta_reduce at this; rwa [if_pos rfl] at this
  have ch2 (b x j c : 𝔐.N) (hc : c < m) (n : ¬ c = fst j) : ent (ch b x j) c = ent b c := by
    have := (chs b x j).2.2 _ hc; beta_reduce at this; rwa [if_neg n] at this
  have one0 : ¬ (1 : 𝔐.N) = 0 := zero_lt_one'.ne'
  obtain ⟨a, a1, a2, a3⟩ := seq_fn (g := fun _ : 𝔐.N => (0 : 𝔐.N)) (.const _) m
  have f0 : fst (0 : 𝔐.N) = 0 := len_zero
  refine box_no (𝔐 := 𝔐) e2_lin (B := fun b => IsSeq b ∧ len b = m) (by bdd [Fn0.isSeq, Fn0.len]) (In := fun b x => ∀ c, c < m → Cd (ent b c) (ent x c)) (by rdd [cd_sig.ap2])
    (μ := fun b => pair (U b m) (S b m)) (by rdd [hU.app2, hS.app2]) (fun b _ => e2_pair _ _) (J := fun x => pair m x + 1) (by rdd)
    (Ok := fun b x j => (fst j < m ∧ snd j < len (ent x (fst j))) ∧ (fst (ent b (fst j)) = 0 ∨ ent (ent x (fst j)) (snd j) < bo (ent b (fst j)))) (by rdd [fn_bo.app1])
    (ch := ch) hch (fun b x j hb ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(chs b x j).1, (chs b x j).2.1⟩, l2_pair.mpr ?_⟩) W hκ (a := a) ⟨a1, a2⟩ (fun n c hc => .inl (by rw [a3 c hc]; exact f0)) fun n k b nk hb hn hk => ?_
  · -- the measure descends
    have b1 : bo (pair 1 (pair (ent x (fst j)) (snd j))) = ent (ent x (fst j)) (snd j) := by unfold bo; rw [snd_pair, fst_pair, snd_pair]
    by_cases f : fst (ent b (fst j)) = 0
    · refine .inl (sum_lt hU eU (c := fst j) (fun c hc => ?_) h1 ?_)
      · by_cases e : c = fst j
        · subst e; rw [ch1 b x j h1, fst_pair, if_neg one0]; exact _root_.zero_le
        · rw [ch2 b x j c hc e]
      · rw [ch1 b x j h1, fst_pair, if_neg one0, if_pos f]; exact zero_lt_one'
    · have h3 := h3.resolve_left f
      refine .inr ⟨le_antisymm (sum_le hU eU fun c hc => ?_) (sum_le hU eU fun c hc => ?_), sum_lt hS eS (c := fst j) (fun c hc => ?_) h1 ?_⟩
      · by_cases e : c = fst j
        · subst e; rw [ch1 b x j h1, fst_pair, if_neg one0]; exact _root_.zero_le
        · rw [ch2 b x j c hc e]
      · by_cases e : c = fst j
        · subst e; rw [if_neg f]; exact _root_.zero_le
        · rw [ch2 b x j c hc e]
      · by_cases e : c = fst j
        · subst e; rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact h3.le
        · rw [ch2 b x j c hc e]
      · rw [ch1 b x j h1, fst_pair, if_neg one0, if_neg f, b1]; exact h3
  · -- the later tuple is in one of the new boxes
    obtain ⟨c, hc, q⟩ := bad n k nk
    obtain ⟨i, i1, i2, i3⟩ := cd_step ((h k).2.2 c hc) (hn c hc) (hk c hc) q
    refine ⟨pair c i, (lt_succ_le _ _).mpr (pair_mono hc.le ?_), ⟨by rw [fst_pair, snd_pair]; exact ⟨hc, i1⟩, by rw [fst_pair, snd_pair]; exact i2⟩, fun d hd => ?_⟩
    · exact i1.le.trans ((len_le _).trans (ent_le _ _))
    · by_cases e : d = c
      · subst e
        have := ch1 b (κ n) (pair d i) (by rwa [fst_pair])
        rw [fst_pair, snd_pair] at this
        rw [this]; exact i3
      · rw [ch2 b (κ n) (pair c i) d hd (by rwa [fst_pair])]; exact hk d hd

/-- The same for m-tuples of names below ω^(ω·2): a name is cut in two, and gives two names below ω^ω. -/
theorem good_allM (W : WOq 𝔐) (m : 𝔐.N) : GoodP (FD Set.univ) (FL (NLt 𝔐)) m := by
  intro κ hκ h
  have hD := (pw_lin (sum_lin (nlt_lin (𝔐 := 𝔐)))).dom
  have hE := (pw_lin (nlt_lin (𝔐 := 𝔐))).dom
  obtain ⟨g, hg, gs⟩ := fn_ch (R := fun x z => x ∈ Pw (FD Set.univ) (FL (NLt 𝔐)) → (fst z ∈ Pw Set.univ (NLt 𝔐) ∧ snd z ∈ Pw Set.univ (NLt 𝔐)) ∧ Spl x (fst z) (snd z))
    (by unfold Spl; bdd [Fn0.memF hD, Fn0.memF hE, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) fun x => by
      by_cases hx : x ∈ Pw (FD Set.univ) (FL (NLt 𝔐))
      · obtain ⟨a, b, h⟩ := spl_ex hx; exact ⟨pair a b, fun _ => by rw [fst_pair, snd_pair]; exact h⟩
      · exact ⟨0, fun k => absurd k hx⟩
  classical
  let v (n c : 𝔐.N) : 𝔐.N := if c < m then fst (g (ent (κ n) c)) else snd (g (ent (κ n) (sb c m)))
  have hv : Fn fun w : Fin 2 → 𝔐.N => v (w 1) (w 0) := by simp only [v]; rdd [hg.app1, hκ.app1, fn_sb.app2]
  let V (n : 𝔐.N) : 𝔐.N := mkS (m + m) (v n)
  have hV : Fn fun w : Fin 1 → 𝔐.N => V (w 0) := Fn.mkS (B := fun _ : Fin 1 → 𝔐.N => m + m) (g := fun w c => v (w 0) c) (.const _) hv
  have Vs (n : 𝔐.N) := mkS_spec (g := v n) (hv.app2 (F := fun c x => v x c) (.var 0) (.const n)) (m + m)
  have G (n c : 𝔐.N) (hc : c < m) := gs _ ((h n).2.2 c hc)
  have V1 (n c : 𝔐.N) (hc : c < m) : ent (V n) c = fst (g (ent (κ n) c)) := ((Vs n).2.2 c (hc.trans_le le_self_add)).trans (if_pos hc)
  have V2 (n c : 𝔐.N) (hc : c < m) : ent (V n) (m + c) = snd (g (ent (κ n) c)) :=
    ((Vs n).2.2 _ (add_lt_add_right hc m)).trans ((if_neg (not_lt.mpr (le_self_add : m ≤ m + c))).trans (by rw [sb_left]))
  obtain ⟨i, j, ij, a⟩ := good_all W (m + m) V hV fun n => ⟨(Vs n).1, (Vs n).2.1, fun c hc => by
    rcases lt_or_ge c m with q | q
    · rw [V1 n c q]; exact (G n c q).1.1
    · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp q
      have hd := (add_lt_add_iff_left m).mp hc
      rw [V2 n d hd]; exact (G n d hd).1.2⟩
  refine ⟨i, j, ij, fun c hc q => ?_⟩
  rcases spl_lt (G i c hc).2 (G j c hc).2 q with q | q
  · exact a c (hc.trans_le le_self_add) (by rw [V1 i c hc, V1 j c hc]; exact q)
  · exact a (m + c) (add_lt_add_right hc m) (by rw [V2 i c hc, V2 j c hc]; exact q)

/-- **WO(ω^(ω²)) gives the restriction theorem for every number m of points of the model.** -/
theorem rea_up (W : WOq 𝔐) (m : 𝔐.N) : ResB 𝔐 m := res_of_good (good_all W m)
/-- The same for the level with ω·ξ. -/
theorem reaM_up (W : WOq 𝔐) (m : 𝔐.N) : ResM 𝔐 m := resM_of_good (good_allM W m)

end LogicUnity.CrossRepo.WeakBase.Rea
