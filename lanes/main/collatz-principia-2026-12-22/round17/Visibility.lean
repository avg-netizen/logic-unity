import Interval

/-! Equal visible endpoints on a nonempty path of the actual return map. -/
namespace TernaryReturn.Visibility

private def Section (x : ℕ) : Prop := ∃ k : ℕ, 3^k ≤ x ∧ x < 2*3^k

private theorem bounds (a : ℕ) (w : Word) :
    a*3^w.length ≤ read a w ∧ read a w < (a+1)*3^w.length := by
  induction w generalizing a with
  | nil => simp [read]
  | cons d w ih =>
    obtain ⟨lo,hi⟩ := ih (3*a+d.val)
    rw [List.length_cons, pow_succ', read]
    constructor
    · rw [← mul_assoc, Nat.mul_comm a 3]
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) lo
    · rw [← mul_assoc]
      exact lt_of_lt_of_le hi (Nat.mul_le_mul_right _ (by omega))

private theorem excluded {x : ℕ} (hx : Section x) (w : Word) : read 2 w ≠ x := by
  obtain ⟨k,lo,hi⟩ := hx
  obtain ⟨a,b⟩ := bounds 2 w
  intro e
  by_cases h : k ≤ w.length
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    omega
  · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show w.length+1 ≤ k by omega)
    rw [pow_succ'] at hh
    omega

private theorem represents {x k : ℕ} (lo : 3^k ≤ x) (hi : x < 2*3^k) :
    ∃ w : Word, N w = x ∧ w.length = k := by
  obtain ⟨w,e|e⟩ := ternary x (lt_of_lt_of_le (by positivity) lo)
  · refine ⟨w,e.symm,?_⟩
    obtain ⟨a,b⟩ := bounds 1 w
    rw [← e] at a b
    rcases lt_trichotomy w.length k with h|h|h
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) h
      rw [pow_succ'] at hh
      omega
    · exact h
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 3) h
      rw [pow_succ'] at hh
      omega
  · exact (excluded ⟨k,lo,hi⟩ w e.symm).elim

private theorem split_step (w : Word) (h : w ≠ []) :
    N (R w) = T (N w) ∨ (N (R w) = T (T (N w)) ∧ ¬ Section (T (N w))) := by
  cases w with
  | nil => contradiction
  | cons d w =>
    by_cases hd : d = 0
    · subst d
      exact Or.inl (scan_arithmetic 1 1 w)
    let c : Fin 2 := if d = 1 then 0 else 1
    have hc : 2 * 2 + c.val = 3 * 1 + d.val := by unfold c; split <;> omega
    have hs : read 2 (scan c w) = T (N (d :: w)) := by
      rw [scan_arithmetic, hc]
      rfl
    have hr : R (d :: w) = scan 0 (scan c w) := by simp [R, hd, c]
    refine Or.inr ⟨?_, fun e => excluded e _ hs⟩
    rw [hr, ← hs]
    exact scan_arithmetic 1 0 (scan c w)

private theorem growth (t x : ℕ) : T^[t] x ≤ 2^t * x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have single (z) : T z ≤ 2*z := by unfold T; split <;> omega
    exact le_trans (single _) (Nat.mul_le_mul_left _ ih)

/-- Nonempty sequence of R steps with each departure at least M. -/
inductive Trip (M : ℕ) : Word → Word → Prop where
  | one (a) (ha : M ≤ N a) : Trip M a (R a)
  | more {a b} (ha : M ≤ N a) (t : Trip M (R a) b) : Trip M a b

theorem Trip.decreases {A : Type*} [Preorder A] {f : Word → A}
    {M : ℕ} (h : ∀ a, M ≤ N a → f (R a) < f a) {a b : Word} (t : Trip M a b) :
    f b < f a := by
  induction t with
  | one a ha => exact h a ha
  | more ha _ ih => exact ih.trans (h _ ha)

private theorem lift {M y : ℕ} (hm : 2 ≤ M) (hy : Section y)
    (t : ℕ) (ht : 0 < t) (big : 2^t * M ≤ y) (w : Word) (endpt : T^[t] (N w) = y) :
    ∃ u : Word, N u = y ∧ Trip M w u := by
  induction t using Nat.strong_induction_on generalizing w with
  | h t ih =>
    have ge : M ≤ N w := Nat.le_of_mul_le_mul_left
      (big.trans (endpt ▸ growth t (N w) : y ≤ 2^t * N w)) (by positivity)
    have ne : w ≠ [] := by intro hw; rw [hw] at ge; change M ≤ 1 at ge; omega
    obtain ⟨k, hk, hn⟩ : ∃ k < t, T^[k] (N (R w)) = y := by
      cases t with
      | zero => omega
      | succ j =>
        rw [Function.iterate_succ_apply] at endpt
        rcases split_step w ne with e|⟨e,no⟩
        · exact ⟨j,by omega,by rw [e]; exact endpt⟩
        · cases j with
          | zero => exact (no ((show T (N w) = y from endpt).symm ▸ hy)).elim
          | succ i =>
            rw [Function.iterate_succ_apply] at endpt
            exact ⟨i,by omega,by rw [e]; exact endpt⟩
    by_cases h0 : k = 0
    · subst k
      exact ⟨R w, hn, Trip.one w ge⟩
    · have bd := le_trans (Nat.mul_le_mul_right M (Nat.pow_le_pow_right
        (by decide : 0 < 2) hk.le)) big
      obtain ⟨u,hu,e⟩ := ih k hk (by omega) bd (R w) hn
      exact ⟨u,hu,Trip.more ge e⟩

/-- All trits outside a middle gap, plus the c-bit prefix registers from
    the end of the gap through the suffix, agree. Positions are from the right. -/
structure SameView (h g b c p : ℕ) (w u : Word) : Prop where
  src_length : w.length = h+g+b
  dst_length : u.length = h+g+b
  src_top : N w / 3^(g+b) = p
  dst_top : N u / 3^(g+b) = p
  low : N w ≡ N u [MOD 3^b]
  carries : ∀ i ≤ b, N w / 3^i ≡ N u / 3^i [MOD 2^c]

private theorem leading {h g b p x : ℕ} (hp : 3^h ≤ p) (hp' : p < 2*3^h)
    (lo : p*3^(g+b) ≤ x) (hi : x < (p+1)*3^(g+b)) :
    (3^(h+g+b) ≤ x ∧ x < 2*3^(h+g+b)) ∧ x / 3^(g+b) = p := by
  rw [Nat.add_assoc h, pow_add 3 h]
  constructor
  · refine ⟨le_trans (Nat.mul_le_mul_right _ hp) lo, ?_⟩
    rw [← mul_assoc]
    exact lt_of_lt_of_le hi (Nat.mul_le_mul_right _ hp')
  · exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hi))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr lo)

/-- Uniform gap over all prefixes with h free trits, all suffix lengths b,
    and c bits of carry state. The leading 1 is implicit. -/
theorem invisible_block (h c : ℕ) :
    ∃ g : ℕ, 0 < g ∧ g ≤ (c+1)*(6*3^h)+c+2 ∧
    ∀ p : ℕ, 3^h ≤ p → p < 2*3^h → ∀ b : ℕ,
      ∃ w u : Word, w ≠ u ∧ Trip (2*3^b) w u ∧ SameView h g b c p w u := by
  obtain ⟨r,t,hr,hr',ht,H⟩ := arithmetic_collision h c
  refine ⟨r+c+2,by omega,by omega,?_⟩
  intro p hp hp' b
  obtain ⟨x,xlo,xhi,ylo,yhi,ne,low,hx,hy,big⟩ := H p hp hp' b
  obtain ⟨⟨xl,xh⟩,xt⟩ := leading hp hp' xlo xhi
  obtain ⟨⟨yl,yh⟩,yt⟩ := leading hp hp' ylo yhi
  obtain ⟨w,hw,lw⟩ := represents xl xh
  obtain ⟨u,hu,tr⟩ := lift (M := 2*3^b) (Nat.le_mul_of_pos_right _ (by positivity))
    ⟨_,yl,yh⟩ t (by omega) big w (by rw [hw])
  have lu : u.length = h+(r+c+2)+b := by
    have a := bounds 1 u
    change N u = _ at hu
    change 1 * 3^u.length ≤ N u ∧ N u < (1+1)*3^u.length at a
    rw [hu] at a
    rcases lt_trichotomy u.length (h+(r+c+2)+b) with hh|hh|hh
    · have k := Nat.pow_le_pow_right (by decide : 0 < 3) hh
      rw [pow_succ'] at k
      omega
    · exact hh
    · have k := Nat.pow_le_pow_right (by decide : 0 < 3) hh
      rw [pow_succ'] at k
      omega
  refine ⟨w,u,fun e => ne (hw.symm.trans ((congrArg N e).trans hu)),tr,
    lw,lu,by rw [hw]; exact xt, by rw [hu]; exact yt, by rw [hw,hu]; exact low, ?_⟩
  intro i hi
  rw [hw, hu]
  have h1 := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  have h2 := Nat.ModEq.add_right_cancel' 1 h1
  have h3 : x % 3^i = T^[t] x % 3^i := Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ hi) low
  apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 2 3).pow c i)
  apply Nat.ModEq.add_left_cancel' (x % 3^i)
  conv_rhs => rw [h3]
  rw [Nat.mod_add_div, Nat.mod_add_div]
  exact h2

/-- Every decreasing rank distinguishes two endpoints of the same view.
    A fixed input floor M is allowed. -/
theorem distinguish {A : Type*} [Preorder A] {f : Word → A} {M : ℕ}
    (hf : ∀ w, w ≠ [] → M ≤ N w → f (R w) < f w) (h c : ℕ) :
    ∃ g : ℕ, 0 < g ∧ g ≤ (c+1)*(6*3^h)+c+2 ∧
    ∀ p : ℕ, 3^h ≤ p → p < 2*3^h → ∀ b : ℕ, M ≤ 2*3^b →
      ∃ w u : Word, SameView h g b c p w u ∧ f u < f w := by
  obtain ⟨g,hg,hg',H⟩ := invisible_block h c
  refine ⟨g,hg,hg',?_⟩
  intro p hp hp' b hb
  obtain ⟨w,u,_,path,same⟩ := H p hp hp' b
  refine ⟨w,u,same,Trip.decreases ?_ path⟩
  intro a ha
  refine hf a ?_ (le_trans hb ha)
  intro e
  subst a
  change 2*3^b ≤ 1 at ha
  have hi : 0 < 3^b := by positivity
  omega

#print axioms invisible_block
#print axioms distinguish
end TernaryReturn.Visibility
