import LogicUnity.CrossRepo.Wilken2021TSIsoMono
/-!
# W16 — Lemma 3.22 transported to the extended `ts` of Def. 3.24

`tsExt_strictMono_of` reduces strict lexicographic monotonicity of `ts : P → TS`
(Def. 3.24, all υ-segments) to the base Lemma 3.22 for each `tsτ`, on any class `Q`
containing every `ε^ω` (`ε ∈ E`). Two instances:
* `tsExt_strictMono_lex`: the full statement, from the full base Lemma 3.22 (`BaseLexMono`);
* `tsExt_strictMono_mult`: unconditional on `M`, from `lemma_3_22_mult`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {a g : TSOrd} {s u v : List TSOrd}

theorem SeqLexLT.append_left (r : List TSOrd) (h : SeqLexLT u v) : SeqLexLT (r ++ u) (r ++ v) := by
  unfold SeqLexLT at *
  induction r with
  | nil => exact h
  | cons a r ih => exact .cons ih

private theorem tsBase_max (t a : TSOrd) : tsBase (max t 1) a = tsBase t a := by
  simp only [tsBase, max_assoc, max_self]

/-- Def. 3.24 unfolded at a known υ-segment. -/
theorem tsExt_eq_seg {l : TSOrd} {m : ℕ} (e : upsilonSeg a = (l, m)) :
    tsExt a = if m = 0 then tsBase (upsilon l) a
      else if a = upsilon (l + m) then segPrefix l m
      else if a < upsilon (l + m) ^ ω then segPrefix l m ++ [a / upsilon (l + m)]
      else segPrefix l m ++ tsBase (upsilon (l + m)) a := by
  unfold tsExt; rw [e]

private theorem segPrefix_head (l : TSOrd) (n : ℕ) :
    ∃ w, segPrefix l (n+1) = upsilon (l + 1) :: w := by
  induction n with
  | zero => exact ⟨[], by simp [segPrefix]⟩
  | succ n ih =>
    obtain ⟨w, e⟩ := ih
    exact ⟨w ++ [upsilon (l + ↑(n+1) + 1)], by rw [segPrefix.eq_2, e]; rfl⟩

private theorem segPrefix_extend (l : TSOrd) (m k : ℕ) :
    ∃ w, segPrefix l (m + k + 1) = segPrefix l m ++ upsilon (l + m + 1) :: w := by
  induction k with
  | zero => exact ⟨[], by simp [segPrefix]⟩
  | succ k ih =>
    obtain ⟨w, e⟩ := ih
    refine ⟨w ++ [upsilon (l + ↑(m + k + 1) + 1)], ?_⟩
    rw [show m + (k+1) + 1 = (m + k + 1) + 1 by omega, segPrefix.eq_2, e]
    simp

private theorem segData {l : TSOrd} {m : ℕ} (e : upsilonSeg a = (l, m)) :
    (l = 0 ∨ Order.IsSuccLimit l) ∧ upsilon (l + m) ≤ a ∧ a < upsilon (l + m + 1) := by
  have h := upsilonSeg_spec a
  rw [e] at h
  exact h

private theorem add_nat_lt {l l' : TSOrd} (L : Order.IsSuccLimit l') (h : l < l') (k : ℕ) :
    l + k < l' := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact L.succ_lt ih

private theorem head_le_of_bounded {s : List TSOrd}
    (h : ∃ r z, s = r ++ [z] ∧ (∀ y ∈ r, y < a) ∧ z ≤ a) : ∃ y w, s = y :: w ∧ y ≤ a := by
  obtain ⟨r, z, rfl, B, zl⟩ := h
  cases r with
  | nil => exact ⟨z, [], rfl, zl⟩
  | cons y r => exact ⟨y, r ++ [z], rfl, (B y (by simp)).le⟩

/-- The relativizing base of a `0`-th υ-segment. -/
private theorem segBase {l : TSOrd} (pa : IsAddPrincipal a)
    (lo : upsilon l ≤ a) (hi : a < upsilon (l + 1)) :
    IsE1 (max (upsilon l) 1) ∧ max (upsilon l) 1 ≤ a ∧ a < infOp (max (upsilon l) 1) := by
  refine ⟨isE1_max (upsilon_zero_or_eps l), max_le lo (Order.one_le_iff_ne_zero.mpr pa.2), ?_⟩
  rw [← upsilon_add_one]; exact hi

private theorem tsExt_head (pa : IsAddPrincipal a) {l : TSOrd} {m : ℕ}
    (e : upsilonSeg a = (l, m)) : ∃ y w, tsExt a = y :: w ∧ upsilon l ≤ y ∧ y ≤ a := by
  obtain ⟨L, lo, hi⟩ := segData e
  rw [tsExt_eq_seg e]
  cases m with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at lo hi
    rw [if_pos rfl]
    obtain ⟨hτ, l1, u1⟩ := segBase pa lo hi
    obtain ⟨y, w, E, k⟩ := tsBase_head_ge hτ pa l1 u1
    obtain ⟨y', w', E', k'⟩ := head_le_of_bounded (tsBase_bounded hτ pa l1 u1)
    rw [tsBase_max] at E E'
    rw [E] at E'
    obtain ⟨rfl, rfl⟩ := List.cons.inj E'
    exact ⟨y, w, E, (le_max_left _ _).trans k, k'⟩
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n)]
    obtain ⟨w, E⟩ := segPrefix_head l n
    have le1 : upsilon (l+1) ≤ a :=
      (upsilon_strictMono.monotone (add_le_add (le_refl l)
        (Nat.one_le_cast.mpr (Nat.succ_pos n) : (1 : TSOrd) ≤ ((n+1 : ℕ) : TSOrd)))).trans lo
    have le0 : upsilon l ≤ upsilon (l+1) := upsilon_strictMono.monotone le_self_add
    split_ifs <;> (rw [E]; exact ⟨_, _, rfl, le0, le1⟩)

private theorem segG {l : TSOrd} (n : ℕ) :
    IsEps (upsilon (l + ↑(n+1))) ∧ infOp (upsilon (l + ↑(n+1))) = upsilon (l + ↑(n+1) + 1) := by
  have nz : l + ↑(n+1) ≠ 0 := by
    intro z
    have k : ((n+1 : ℕ) : TSOrd) ≤ l + ↑(n+1) := le_add_self
    rw [z] at k
    exact absurd (Nat.cast_eq_zero.mp (le_antisymm k zero_le)) (Nat.succ_ne_zero n)
  exact ⟨upsilon_eps _ nz, (upsilon_succ nz).symm⟩

private theorem tsExt_decomp (pa : IsAddPrincipal a) {l : TSOrd} {m : ℕ}
    (e : upsilonSeg a = (l, m)) :
    ∃ rest, tsExt a = segPrefix l m ++ rest ∧ (rest = [] ∨ ∃ y w, rest = y :: w ∧ y ≤ a) := by
  cases m with
  | zero =>
    obtain ⟨y, w, E, _, k⟩ := tsExt_head pa e
    exact ⟨y :: w, by rw [E]; rfl, .inr ⟨y, w, rfl, k⟩⟩
  | succ n =>
    obtain ⟨_, lo, hi⟩ := segData e
    obtain ⟨eG, iG⟩ := segG (l := l) n
    have pG : IsAddPrincipal (upsilon (l + ↑(n+1))) :=
      ⟨principal_of_eps eG, ne_of_gt (zero_lt_one.trans (one_lt_of_eps eG))⟩
    rw [tsExt_eq_seg e, if_neg (Nat.succ_ne_zero n)]
    split_ifs with h1 h2
    · exact ⟨[], by simp, .inl rfl⟩
    · exact ⟨_, rfl, .inr ⟨_, [], rfl, (principal_quotient pG pa (lo.lt_of_ne (Ne.symm h1))).2.2.2⟩⟩
    · have u : a < infOp (upsilon (l + ↑(n+1))) := by rw [iG]; exact hi
      exact ⟨_, rfl, .inr (head_le_of_bounded (tsBase_bounded (.inr eG) pa lo u))⟩

/-- `ε^ω = ω^ω^(ε+1)` is multiplicatively principal and lies above `ε`. -/
theorem powOmega_facts (e : IsEps g) :
    IsMultPrincipal (g ^ ω) ∧ IsAddPrincipal (g ^ ω) ∧ g < g ^ ω := by
  have E : g ^ ω = ω ^ ω ^ (g + 1) := by
    conv_lhs => rw [← (show ω ^ g = g from e)]
    rw [← opow_mul, opow_add, opow_one, show (ω : TSOrd) ^ g = g from e]
  have g1 := one_lt_of_eps e
  refine ⟨?_, ?_, ?_⟩
  · rw [E]
    exact ⟨isPrincipal_mul_omega0_opow_opow _, one_lt_opow.mpr ⟨one_lt_omega0,
      (opow_pos _ omega0_pos).ne'⟩⟩
  · rw [E]; exact ⟨isPrincipal_add_omega0_opow _, (opow_pos _ omega0_pos).ne'⟩
  · conv_lhs => rw [← opow_one g]
    exact (opow_lt_opow_iff_right g1).mpr one_lt_omega0

/-- The base Lemma 3.22, restricted to a class `Q` of arguments. -/
def BaseLexMono (Q : TSOrd → Prop) : Prop :=
  ∀ t x y, IsE1 t → Q x → Q y → IsAddPrincipal x → IsAddPrincipal y → t ≤ x → x < y →
    y < infOp t → SeqLexLT (tsBase t x) (tsBase t y)

/-- Lemma 3.22 for the extended `ts` of Def. 3.24, reduced to the base Lemma 3.22. -/
theorem tsExt_strictMono_of (Q : TSOrd → Prop) (hQ : ∀ G, IsEps G → Q (G ^ ω))
    (H : BaseLexMono Q) (qa : Q a) (qg : Q g) (pa : IsAddPrincipal a) (pg : IsAddPrincipal g)
    (d : a < g) : SeqLexLT (tsExt a) (tsExt g) := by
  obtain ⟨⟨l, m⟩, ea⟩ : ∃ p, upsilonSeg a = p := ⟨_, rfl⟩
  obtain ⟨⟨l', m'⟩, eg⟩ : ∃ p, upsilonSeg g = p := ⟨_, rfl⟩
  obtain ⟨L, lo, hi⟩ := segData ea
  obtain ⟨L', lo', hi'⟩ := segData eg
  have mono : l < l' ∨ l = l' ∧ m ≤ m' := by
    have k := upsilonSeg_mono d.le
    rw [ea, eg] at k
    exact Prod.Lex.toLex_le_toLex.mp k
  rcases mono with h | ⟨rfl, hm⟩
  · obtain ⟨y, w, E, _, yl⟩ := tsExt_head pa ea
    obtain ⟨y', w', E', yl', _⟩ := tsExt_head pg eg
    rw [E, E']
    apply SeqLexLT.cons_lt _ w w'
    have lim : Order.IsSuccLimit l' := L'.resolve_left (ne_of_gt (zero_le.trans_lt h))
    have k := add_nat_lt lim h (m+1)
    rw [Nat.cast_succ, ← add_assoc] at k
    exact (yl.trans_lt hi).trans_le ((upsilon_strictMono.monotone k.le).trans yl')
  rcases hm.lt_or_eq with hm | rfl
  · obtain ⟨k, rfl⟩ : ∃ k, m' = m + k + 1 := ⟨m' - m - 1, by omega⟩
    obtain ⟨w, W⟩ := segPrefix_extend l m k
    obtain ⟨rest, E, R⟩ := tsExt_decomp pa ea
    obtain ⟨rest', E'⟩ := tsExt_decomp pg eg
    rw [E, E'.1, W, List.append_assoc]
    rcases R with rfl | ⟨y, v, rfl, yl⟩
    · rw [List.append_nil]; exact SeqLexLT.of_prefix _ (by simp)
    · exact SeqLexLT.append_left _ (SeqLexLT.cons_lt (yl.trans_lt hi) _ _)
  cases m with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at lo hi lo' hi'
    obtain ⟨hτ, l1, _⟩ := segBase pa lo hi
    obtain ⟨_, _, u1⟩ := segBase pg lo' hi'
    rw [tsExt_eq_seg ea, tsExt_eq_seg eg, if_pos rfl, if_pos rfl, ← tsBase_max, ← tsBase_max (upsilon l) g]
    exact H _ a g hτ qa qg pa pg l1 d u1
  | succ n =>
    obtain ⟨eG, iG⟩ := segG (l := l) n
    have hG : IsE1 (upsilon (l + ↑(n+1))) := .inr eG
    have pG : IsAddPrincipal (upsilon (l + ↑(n+1))) :=
      ⟨principal_of_eps eG, ne_of_gt (zero_lt_one.trans (one_lt_of_eps eG))⟩
    have ug : g < infOp (upsilon (l + ↑(n+1))) := by rw [iG]; exact hi'
    obtain ⟨XM, XP, GX⟩ := powOmega_facts eG
    have Xu : upsilon (l + ↑(n+1)) ^ ω < infOp (upsilon (l + ↑(n+1))) :=
      pow_omega_lt_eps hG (opow_infOp hG) (lt_infOp hG)
    have TX := tsBase_mult_small hG XP XM GX le_rfl Xu
    rw [tsExt_eq_seg ea, tsExt_eq_seg eg, if_neg (Nat.succ_ne_zero n), if_neg (Nat.succ_ne_zero n)]
    have gne : g ≠ upsilon (l + ↑(n+1)) := ne_of_gt (lo.trans_lt d)
    rw [if_neg gne]
    by_cases ha : a = upsilon (l + ↑(n+1))
    · rw [if_pos ha]
      split_ifs
      · exact SeqLexLT.of_prefix _ (by simp)
      · obtain ⟨y, w, E, _⟩ := tsBase_head_ge hG pg (lo.trans d.le) ug
        rw [E]; exact SeqLexLT.of_prefix _ (by simp)
    rw [if_neg ha]
    have Ga := lo.lt_of_ne (Ne.symm ha)
    have Qa := principal_quotient pG pa Ga
    by_cases ax : a < upsilon (l + ↑(n+1)) ^ ω
    · rw [if_pos ax]
      by_cases gx : g < upsilon (l + ↑(n+1)) ^ ω
      · rw [if_pos gx]
        apply SeqLexLT.append_left _ (SeqLexLT.cons_lt _ _ _)
        have Qg := principal_quotient pG pg (Ga.trans d)
        by_contra k
        have k' := mul_le_mul_of_nonneg_left (le_of_not_gt k) (zero_le (a := upsilon (l + ↑(n+1))))
        rw [Qa.1, Qg.1] at k'
        exact k'.not_gt d
      · rw [if_neg gx]
        have lt1 : SeqLexLT (segPrefix l (n+1) ++ [a / upsilon (l + ↑(n+1))])
            (segPrefix l (n+1) ++ tsBase (upsilon (l + ↑(n+1))) (upsilon (l + ↑(n+1)) ^ ω)) := by
          rw [TX]; exact SeqLexLT.append_left _ (SeqLexLT.cons_lt (Qa.2.2.2.trans_lt ax) _ _)
        rcases (le_of_not_gt gx).eq_or_lt with e | e
        · rw [← e]; exact lt1
        · exact lt1.trans (SeqLexLT.append_left _ (H _ _ g hG (hQ _ eG) qg XP pg GX.le e ug))
    · rw [if_neg ax, if_neg (fun k => ax (d.trans k))]
      exact SeqLexLT.append_left _ (H _ a g hG qa qg pa pg lo d ug)

/-- **Lemma 3.22 for Def. 3.24**, from the base Lemma 3.22 for every `τ ∈ E₁`. -/
theorem tsExt_strictMono_lex (H : BaseLexMono fun _ => True) (pa : IsAddPrincipal a)
    (pg : IsAddPrincipal g) (d : a < g) : SeqLexLT (tsExt a) (tsExt g) :=
  tsExt_strictMono_of _ (fun _ _ => trivial) H trivial trivial pa pg d

/-- **Lemma 3.22 for Def. 3.24 on `M`**, unconditional. -/
theorem tsExt_strictMono_mult (pa : IsAddPrincipal a) (pg : IsAddPrincipal g)
    (ma : IsMultPrincipal a) (mg : IsMultPrincipal g) (d : a < g) :
    SeqLexLT (tsExt a) (tsExt g) :=
  tsExt_strictMono_of IsMultPrincipal (fun _ e => (powOmega_facts e).1)
    (fun _ _ _ ht qx qy px py l d u => lemma_3_22_mult ht px py qx qy l d u) ma mg pa pg d

#print axioms SeqLexLT.append_left
#print axioms tsExt_eq_seg
#print axioms powOmega_facts
#print axioms tsExt_strictMono_of
#print axioms tsExt_strictMono_lex
#print axioms tsExt_strictMono_mult
end LogicUnity.CrossRepo.Wilken2021
