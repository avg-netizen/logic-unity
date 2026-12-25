import LogicUnity.CrossRepo.RoadCompensOneSums
import LogicUnity.CrossRepo.ConeWilkenCompareParameter

/-!
# The values `nn j b s` in Wilken's functions

`nn j b s = ϑ_j(Ω_{j+1} + b + max(s, P_j b) + 1)`, for `b` with terms in `[Ω_{j+1}, Ω_{j+2})`. `P_j b` is the greatest
parameter of `b` below `Ω_{j+1}` (`G j (P j b) b`). The rules used later:

* `nn_lt_of_lt`: `b₁ < b₂`, `s₁` and `P b₁` below `v = nn b₂ s₂`: then `nn b₁ s₁ < v`.
* `nn_mono`, `lt_of_nn_lt`: for the same `b` the order is that of `max(s, P b)`.
* `chain_le`: if `y` and `s` are built with letters `≥ b` only (`Ch`), then `y < nn b s` gives `y ≤ max(s, P b)`.
-/

namespace LogicUnity.CrossRepo.RoadCompensOne

open Ordinal Classical
open Wilken2021 (Ladder Hull C theta theta_principal Omega_le_theta theta_lt_theta theta_lt_of_mem theta_lt_of_lt theta_zero
  lt_theta lt_theta_iff self_mem T)
open ConeWilkenCompare (Frame Param param_parts param_invert)
open DotBuchholzWilken (sumL Desc Principal Heads head_le_sumL sumL_lt_of)

variable {F : Frame} {N i j : ℕ} {a b b₁ b₂ s s₁ s₂ v p q x y m : O} {Z : O → Prop}

lemma prin_Ω (F : Frame) (j : ℕ) : Principal (F.Ω j) := ⟨F.ladder.pos j, F.ladder.principal j⟩

lemma Ω_mono (F : Frame) (h : i ≤ j) : F.Ω i ≤ F.Ω j := F.ladder.strictMono.monotone h

lemma one_lt_Ω (F : Frame) (j : ℕ) : 1 < F.Ω (j + 1) := F.ladder.one_lt j

lemma prin_one : Principal (1 : O) := ⟨zero_lt_one, fun a b ha hb => by
  rw [Order.lt_one_iff.1 ha, Order.lt_one_iff.1 hb]; simp⟩

lemma add_one_lt' (h : Principal v) (h1 : 1 < v) (l : m < v) : m + 1 < v := h.2 l h1

lemma param_ls : Param F N i v x ↔ Ls (Param F N i v) x := by
  constructor
  · intro h
    obtain ⟨l, h1, h2, h3, h4⟩ := param_parts h
    unfold Ls; rw [pt_uniq h2 h3 h1]; exact h4
  · intro h
    rw [← pt_sum x]
    unfold Ls at h
    generalize pt x = l at h
    induction l with
    | nil => exact .lowΩ (F.ladder.pos i)
    | cons s l ih => exact .add (h s (by simp)) (ih fun t ht => h t (by simp [ht]))

lemma param_zero : Param F N i v 0 := .lowΩ (F.ladder.pos i)

lemma param_mono (l : v ≤ y) (h : Param F N i v x) : Param F N i y x := Hull.mono le_rfl l h

lemma param_Ω (h : i < j) (hj : j < N) : Param F N i v (F.Ω j) := by
  rw [← theta_zero hj F.ladder]; exact .high h hj (F.ladder.pos _) param_zero

/-- `p` is the greatest parameter of `b` at level `i`. -/
def G (F : Frame) (N i : ℕ) (p b : O) : Prop :=
  p < F.Ω (i + 1) ∧ (p = 0 ∨ (Principal p ∧ 1 < p)) ∧
    ∀ v, Principal v → 1 < v → v ≤ F.Ω (i + 1) → (Param F N i v b ↔ p < v)

lemma G.uniq (h : G F N i p b) (h' : G F N i q b) : p = q := by
  have key : ∀ {p q}, G F N i p b → G F N i q b → ¬ p < q := fun {p q} h h' l => by
    rcases h'.2.1 with rfl | ⟨h1, h2⟩
    · exact not_lt_zero l
    · exact ((h'.2.2 q h1 h2 h'.1.le).1 ((h.2.2 q h1 h2 h'.1.le).2 l)).false
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

noncomputable def P (F : Frame) (N i : ℕ) (b : O) : O := if h : ∃ p, G F N i p b then h.choose else 0

lemma P_eq (h : G F N i p b) : P F N i b = p := by
  have e : ∃ p, G F N i p b := ⟨p, h⟩
  rw [P, dif_pos e]; exact e.choose_spec.uniq h

lemma G_free (h : ∀ v, 1 < v → Param F N i v b) : G F N i 0 b :=
  ⟨F.ladder.pos _, .inl rfl, fun v hv h1 _ => ⟨fun _ => hv.1, fun _ => h v h1⟩⟩

lemma G_sum : ∀ {l : List O}, Desc l → Heads l → Z 0 → (∀ a ∈ l, ∃ q, Z q ∧ G F N i q a) → ∃ q, Z q ∧ G F N i q (sumL l)
  | [], _, _, z, _ => ⟨0, z, G_free fun _ _ => param_zero⟩
  | a :: l, hd, hl, z, h => by
    obtain ⟨q, hq, gq⟩ := h a (by simp)
    obtain ⟨r, hr, gr⟩ := G_sum (List.pairwise_cons.1 hd).2 (fun z hz => hl z (by simp [hz])) z fun a ha => h a (by simp [ha])
    refine ⟨max q r, by rcases max_choice q r with e | e <;> rw [e] <;> assumption, max_lt gq.1 gr.1, ?_, fun v hv h1 hw => ?_⟩
    · rcases max_choice q r with e | e <;> rw [e]
      · exact gq.2.1
      · exact gr.2.1
    · rw [max_lt_iff, ← gq.2.2 v hv h1 hw, ← gr.2.2 v hv h1 hw]
      refine ⟨fun h => ?_, fun h => .add h.1 h.2⟩
      rw [param_ls, Ls, pt_uniq hd hl rfl] at h
      refine ⟨h a (by simp), ?_⟩
      rw [param_ls, Ls, pt_uniq (List.pairwise_cons.1 hd).2 (fun z hz => hl z (by simp [hz])) rfl]
      exact fun z hz => h z (by simp [hz])

lemma G_hat {D : O → Prop} {f : O → O} (hf : Gd D f) (hx : Ls D x) (z : Z 0) (h : ∀ p ∈ pt x, ∃ q, Z q ∧ G F N i q (f p)) :
    ∃ q, Z q ∧ G F N i q (hat f x) :=
  G_sum (desc_map hf (pt_heads x) hx (pt_desc x)) (heads_map hf (pt_heads x) hx) z fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; exact h p hp

/-- The letters of level `j` have themselves as greatest parameter. -/
lemma G_self (hj : j < N) (h1 : 1 < theta F.Ω N j a) (l : theta F.Ω N j a < F.Ω (j + 1)) :
    G F N j (theta F.Ω N j a) (theta F.Ω N j a) :=
  ⟨l, .inr ⟨⟨zero_lt_one.trans h1, theta_principal hj F.ladder⟩, h1⟩, fun v _ _ hw =>
    ⟨fun h => (param_invert le_rfl hj hw l h).resolve_right fun h => h.1.false, fun h => .lowβ h⟩⟩

lemma G_theta (ij : i < j) (hj : j < N) (ha : a < F.Ω (j + 2)) (l : theta F.Ω N j a < F.Ω (j + 1)) (h : G F N i q a) :
    G F N i q (theta F.Ω N j a) := by
  refine ⟨h.1, h.2.1, fun v hv h1 hw => ?_⟩
  rw [← h.2.2 v hv h1 hw]
  refine ⟨fun h => ((param_invert ij.le hj hw l h).resolve_left fun h => ?_).2, fun h => .high ij hj ha h⟩
  exact (h.trans_le (hw.trans (Ω_mono F ij))).not_ge (Omega_le_theta hj F.ladder)

/-- `b` can be used in a letter of level `j`. -/
structure Cl (F : Frame) (N j : ℕ) (b : O) : Prop where
  big : Ls (F.Ω (j + 1) ≤ ·) b
  lt : b < F.Ω (j + 2)
  lev : j + 1 < N
  par : G F N j (P F N j b) b

/-- The argument. -/
noncomputable def ag (F : Frame) (N j : ℕ) (b s : O) : O := F.Ω (j + 1) + b + (max s (P F N j b) + 1)

noncomputable def nn (F : Frame) (N j : ℕ) (b s : O) : O := theta F.Ω N j (ag F N j b s)

lemma add_small {l m : List O} (y : O) (hy : y < p) : Desc l → Heads l → Desc m → Heads m →
    (∀ q ∈ m, p ≤ q) → sumL l < sumL m → sumL l + y < sumL m := by
  induction m generalizing l with
  | nil => intro _ _ _ _ _ h; exact absurd h not_lt_zero
  | cons q m ih =>
    intro hd hl he hm hp h
    have pq := hp q (by simp)
    cases l with
    | nil => simpa [sumL] using (hy.trans_le pq).trans_le (head_le_sumL (xs := q :: m) (x := q) (by simp))
    | cons r l =>
      have hq := hm q (by simp)
      rcases lt_trichotomy r q with rq | rfl | qr
      · refine (hq.2 (sumL_lt_of hq fun z hz => ?_) (hy.trans_le pq)).trans_le (head_le_sumL (by simp))
        rcases List.mem_cons.1 hz with rfl | hz
        · exact rq
        · exact ((List.pairwise_cons.1 hd).1 z hz).trans_lt rq
      · have := ih (List.pairwise_cons.1 hd).2 (fun z hz => hl z (by simp [hz])) (List.pairwise_cons.1 he).2
          (fun z hz => hm z (by simp [hz])) (fun z hz => hp z (by simp [hz])) ((add_lt_add_iff_left r).1 h)
        change r + sumL l + y < r + sumL m
        rw [add_assoc]; exact (add_lt_add_iff_left r).2 this
      · refine absurd h (not_lt.2 (le_of_lt ((sumL_lt_of (hl r (by simp)) fun z hz => ?_).trans_le (head_le_sumL (by simp)))))
        rcases List.mem_cons.1 hz with rfl | hz
        · exact qr
        · exact ((List.pairwise_cons.1 he).1 z hz).trans_lt qr

lemma add_small' (hb : Ls (p ≤ ·) b₂) (hy : y < p) (l : b₁ < b₂) : b₁ + y < b₂ := by
  have := add_small y hy (pt_desc b₁) (pt_heads b₁) (pt_desc b₂) (pt_heads b₂) hb (by rwa [pt_sum, pt_sum])
  rwa [pt_sum, pt_sum] at this

lemma pt_ag (h : Cl F N j b) (hm : m < F.Ω (j + 1)) : pt (F.Ω (j + 1) + b + (m + 1)) = pt (F.Ω (j + 1) + b) ++ pt (m + 1) := by
  refine pt_append fun p hp q hq => ?_
  have big : Ls (F.Ω (j + 1) ≤ ·) (F.Ω (j + 1) + b) := ((ls_prin (prin_Ω F _)).2 le_rfl).add h.big
  exact (pt_le hq).trans ((F.ladder.add_one_lt hm).le.trans (big p hp))

lemma pt_succ (m : O) : pt (m + 1) = pt m ++ pt 1 := pt_append fun p hp q hq => by
  rw [pt_prin prin_one, List.mem_singleton] at hq
  rw [hq]; exact Order.one_le_iff_pos.2 (pt_heads m p hp).1

namespace Cl
variable (h : Cl F N j b)
include h

lemma m_lt (hs : s < F.Ω (j + 1)) : max s (P F N j b) < F.Ω (j + 1) := max_lt hs h.par.1

lemma ag_lt (hs : s < F.Ω (j + 1)) : ag F N j b s < F.Ω (j + 2) :=
  (F.ladder.principal _) ((F.ladder.principal _) (F.ladder.lt_succ _) h.lt)
    ((F.ladder.add_one_lt (h.m_lt hs)).trans (F.ladder.lt_succ _))

/-- Which parameters the argument needs, at the levels up to `j`. -/
lemma param_ag (ij : i ≤ j) (hs : s < F.Ω (j + 1)) (h1 : 1 < v) :
    Param F N i v (ag F N j b s) ↔ Param F N i v b ∧ Param F N i v (max s (P F N j b)) := by
  constructor
  · intro hp
    rw [param_ls, Ls, ag, pt_ag h (h.m_lt hs)] at hp
    refine ⟨?_, ?_⟩
    · have : Ls (Param F N i v) (F.Ω (j + 1) + b) := fun z hz => hp z (List.mem_append_left _ hz)
      exact param_ls.2 this.right
    · rw [param_ls]
      exact fun z hz => hp z (List.mem_append_right _ (by rw [pt_succ]; exact List.mem_append_left _ hz))
  · rintro ⟨h2, h3⟩
    exact .add (.add (param_Ω (by omega) h.lev) h2) (.add h3 (.lowβ h1))

lemma nn_lt (hs : s < F.Ω (j + 1)) : nn F N j b s < F.Ω (j + 1) := by
  have hj : j < N := by have := h.lev; omega
  have hm := h.m_lt hs
  have hm1 := F.ladder.add_one_lt hm
  have l := lt_theta hj F.ladder hm1
  have w : 1 < theta F.Ω N j (max s (P F N j b) + 1) := (le_add_self).trans_lt l
  have w2 := theta_lt_of_lt (n := N) hj F.ladder hm1
  have l' := (Order.lt_add_one_iff.2 le_rfl).trans l
  refine theta_lt_of_mem hj F.ladder w2 (Hull.mono zero_le le_rfl ((h.param_ag le_rfl hs w).2 ⟨?_, .lowβ l'⟩))
  exact (h.par.2.2 _ ⟨zero_lt_one.trans w, theta_principal hj F.ladder⟩ w w2.le).2 ((le_max_right _ _).trans_lt l')

lemma nn_prin (s : O) : Principal (nn F N j b s) :=
  ⟨(F.ladder.pos j).trans_le (Omega_le_theta (by have := h.lev; omega) F.ladder), theta_principal (by have := h.lev; omega) F.ladder⟩

lemma le_nn (s : O) : F.Ω j ≤ nn F N j b s := Omega_le_theta (by have := h.lev; omega) F.ladder

/-- The argument lies in the parameter hull of the value. -/
lemma param_self (hs : s < F.Ω (j + 1)) : Param F N j (nn F N j b s) (ag F N j b s) := by
  have hj : j < N := by have := h.lev; omega
  have l := h.nn_lt hs
  have key : ∀ x, C F.Ω N j (ag F N j b s) (nn F N j b s) x → Param F N j (nn F N j b s) x := by
    intro x hx
    induction hx with
    | lowΩ h => exact .lowΩ h
    | lowβ h => exact .lowβ h
    | add _ _ h1 h2 => exact .add h1 h2
    | high h1 h2 h3 _ h4 => exact .high h1 h2 h3 h4
    | @self ξ h1 h2 _ =>
      rcases (Wilken2021.theta_le hj (Ω := F.Ω) (α := ξ)).lt_or_eq with e | e
      · exact .lowβ ((lt_theta_iff hj l).2 ⟨Hull.self h1 h2, e⟩)
      · rw [e]; exact param_Ω (by omega) h.lev
  exact key _ (self_mem hj l)

lemma one_lt_nn (hs : s < F.Ω (j + 1)) : 1 < nn F N j b s := by
  have hj : j < N := by have := h.lev; omega
  have l := h.nn_lt hs
  refine (lt_theta_iff hj l).2 ⟨?_, one_lt_Ω F j⟩
  have := self_mem hj l
  by_contra no
  have hle : nn F N j b s ≤ 1 := not_lt.1 fun h' => no (.lowβ h')
  have p := h.param_self hs
  rw [param_ls, Ls, ag, pt_ag h (h.m_lt hs), pt_succ, pt_prin prin_one] at p
  have p1 := p 1 (by simp)
  have : ∀ x, Param F N j (nn F N j b s) x → x < 1 ∨ F.Ω (j + 1) ≤ x ∨ (x < F.Ω j) := by
    intro x hx
    induction hx with
    | lowΩ h => exact .inr (.inr h)
    | lowβ h => exact .inl (h.trans_le hle)
    | @add a b _ _ h1 h2 =>
      rcases h1 with h1 | h1 | h1
      · rwa [Order.lt_one_iff.1 h1, zero_add]
      · exact .inr (.inl (h1.trans le_self_add))
      · rcases h2 with h2 | h2 | h2
        · rw [Order.lt_one_iff.1 h2, add_zero]; exact .inr (.inr h1)
        · exact .inr (.inl (h2.trans le_add_self))
        · exact .inr (.inr (F.ladder.principal j h1 h2))
    | high h1 h2 _ _ _ => exact .inr (.inl (Wilken2021.Omega_succ_le_theta_high F.ladder h1 h2 _))
    | self h _ _ => exact absurd h not_lt_zero
  rcases this 1 p1 with h1 | h1 | h1
  · exact h1.false
  · exact h1.not_gt (one_lt_Ω F j)
  · exact ((h.le_nn s).trans hle).not_gt h1

lemma m_lt_nn (hs : s < F.Ω (j + 1)) : max s (P F N j b) < nn F N j b s := by
  have hj : j < N := by have := h.lev; omega
  have l := h.nn_lt hs
  exact (lt_theta_iff hj l).2 ⟨Hull.mono zero_le le_rfl ((h.param_ag le_rfl hs (h.one_lt_nn hs)).1 (h.param_self hs)).2, h.m_lt hs⟩

lemma s_lt_nn (hs : s < F.Ω (j + 1)) : s < nn F N j b s := (le_max_left _ _).trans_lt (h.m_lt_nn hs)
lemma P_lt_nn (hs : s < F.Ω (j + 1)) : P F N j b < nn F N j b s := (le_max_right _ _).trans_lt (h.m_lt_nn hs)

end Cl

lemma nn_lt_aux (h₁ : Cl F N j b₁) (h₂ : Cl F N j b₂) (hs₁ : s₁ < F.Ω (j + 1)) (hs₂ : s₂ < F.Ω (j + 1))
    (l : ag F N j b₁ s₁ < ag F N j b₂ s₂) (l1 : s₁ < nn F N j b₂ s₂) (l2 : P F N j b₁ < nn F N j b₂ s₂) :
    nn F N j b₁ s₁ < nn F N j b₂ s₂ := by
  have hj : j < N := by have := h₁.lev; omega
  refine theta_lt_theta hj l (h₂.nn_lt hs₂) (Hull.mono zero_le le_rfl ((h₁.param_ag le_rfl hs₁ (h₂.one_lt_nn hs₂)).2
    ⟨(h₁.par.2.2 _ (h₂.nn_prin s₂) (h₂.one_lt_nn hs₂) (h₂.nn_lt hs₂).le).2 l2, .lowβ (max_lt l1 l2)⟩)) (h₁.nn_lt hs₁)

theorem nn_lt_of_lt (h₁ : Cl F N j b₁) (h₂ : Cl F N j b₂) (hs₁ : s₁ < F.Ω (j + 1)) (hs₂ : s₂ < F.Ω (j + 1))
    (l : b₁ < b₂) (l1 : s₁ < nn F N j b₂ s₂) (l2 : P F N j b₁ < nn F N j b₂ s₂) : nn F N j b₁ s₁ < nn F N j b₂ s₂ := by
  refine nn_lt_aux h₁ h₂ hs₁ hs₂ (lt_of_lt_of_le ?_ le_self_add) l1 l2
  rw [ag, add_assoc]
  exact (add_lt_add_iff_left _).2 (add_small' h₂.big (F.ladder.add_one_lt (h₁.m_lt hs₁)) l)

theorem nn_lt_same (h : Cl F N j b) (hs₁ : s₁ < F.Ω (j + 1)) (hs₂ : s₂ < F.Ω (j + 1))
    (l : max s₁ (P F N j b) < max s₂ (P F N j b)) : nn F N j b s₁ < nn F N j b s₂ :=
  nn_lt_aux h h hs₁ hs₂ ((add_lt_add_iff_left _).2 ((Order.add_one_le_of_lt l).trans_lt (Order.lt_add_one_iff.2 le_rfl)))
    ((le_max_left _ _).trans_lt (l.trans (h.m_lt_nn hs₂))) (h.P_lt_nn hs₂)

theorem nn_mono (h : Cl F N j b) (hs₁ : s₁ < F.Ω (j + 1)) (hs₂ : s₂ < F.Ω (j + 1))
    (l : s₁ ≤ max s₂ (P F N j b)) : nn F N j b s₁ ≤ nn F N j b s₂ := by
  rcases (max_le l (le_max_right _ _) : max s₁ (P F N j b) ≤ _).lt_or_eq with l | e
  · exact (nn_lt_same h hs₁ hs₂ l).le
  · rw [nn, nn, ag, ag, e]

theorem lt_of_nn_lt (h : Cl F N j b) (hs₁ : s₁ < F.Ω (j + 1)) (hs₂ : s₂ < F.Ω (j + 1))
    (l : nn F N j b s₁ < nn F N j b s₂) : s₁ < s₂ ∧ P F N j b < s₂ := by
  by_contra no
  refine (nn_mono h hs₂ hs₁ ?_).not_gt l
  by_contra h'
  rw [not_le, max_lt_iff] at h'
  exact no h'

theorem nn_inj (h₁ : Cl F N j b₁) (h₂ : Cl F N j b₂) (hs₁ : s₁ < F.Ω (j + 1)) (hs₂ : s₂ < F.Ω (j + 1))
    (e : nn F N j b₁ s₁ = nn F N j b₂ s₂) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with l | e' | l
  · exact absurd e (nn_lt_of_lt h₁ h₂ hs₁ hs₂ l (e ▸ h₁.s_lt_nn hs₁) (e ▸ h₁.P_lt_nn hs₁)).ne
  · exact e'
  · exact absurd e (nn_lt_of_lt h₂ h₁ hs₂ hs₁ l (e ▸ h₂.s_lt_nn hs₂) (e ▸ h₂.P_lt_nn hs₂)).ne'

/-- Zero, or a value with a letter `≥ b` whose lower bound is of the same kind. -/
inductive Ch (F : Frame) (N j : ℕ) : O → O → Prop
  | zero (b : O) : Ch F N j b 0
  | nn {b b' s : O} : b ≤ b' → Cl F N j b' → s < F.Ω (j + 1) → Ch F N j b' s → Ch F N j b (nn F N j b' s)

lemma Ch.anti (h : Ch F N j b₂ y) (l : b₁ ≤ b₂) : Ch F N j b₁ y := by
  cases h with
  | zero => exact .zero _
  | nn h1 h2 h3 h4 => exact .nn (l.trans h1) h2 h3 h4

theorem chain_le (hb : Cl F N j b) : ∀ y s, Ch F N j b y → Ch F N j b s → s < F.Ω (j + 1) → y < nn F N j b s →
    y ≤ max s (P F N j b) := by
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro s hy hs hs' l
    by_contra no
    rw [not_le, max_lt_iff] at no
    cases hy with
    | zero => exact not_lt_zero no.1
    | @nn _ b' y₁ h1 h2 h3 h4 =>
      rcases h1.lt_or_eq with h1 | rfl
      · exact (nn_lt_of_lt hb h2 hs' h3 h1 no.1 no.2).not_gt l
      obtain ⟨l1, l2⟩ := lt_of_nn_lt hb h3 hs' l
      cases hs with
      | zero => exact not_lt_zero l1
      | @nn _ b' s₁ g1 g2 g3 g4 =>
        rcases g1.lt_or_eq with g1 | rfl
        · exact (nn_lt_of_lt hb g2 h3 g3 g1 l1 l2).not_gt no.1
        · exact (ih _ no.1 y₁ (.nn le_rfl g2 g3 g4) h4 h3 no.1).not_gt (max_lt l1 l2)

#print axioms chain_le
#print axioms nn_lt_of_lt

end LogicUnity.CrossRepo.RoadCompensOne
