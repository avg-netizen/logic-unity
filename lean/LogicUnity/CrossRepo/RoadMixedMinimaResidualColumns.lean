import LogicUnity.CrossRepo.RoadMixedMinimaLeftover
import LogicUnity.CrossRepo.RealizeTapePointwiseTower

/-!
# Addresses 5 onward of the gain limit: lower bounds from Dougherty's columns

Every admitted chart [x0,…,x9] of the eight-row gain limit carries triples from x2 linking
the consecutive addresses x3, x4, …, x8, then one more point y strictly between x8 and x9,
and x9. This is a chain of the fourth column of the construction in Randall Dougherty,
*Critical points in an algebra of elementary embeddings* (Ann. Pure Appl. Logic 65 (1993);
arXiv math/9205202), §2, above the word x0 ↦ x1 ↦ x2 ↦ x3 of the second row. His Lemmas 2
to 5 are proved here in the vocabulary of triples, at finite levels, with no hypothesis on
the tables:

* `Chain.count` (Lemma 2): n triples c ↦ aᵢ ↦ aᵢ₊₁ put aₙ at or above c + 2^n.
* `double_chain` (Lemma 3): m triples e ↦ bᵢ ↦ bᵢ₊₁ above a triple c ↦ e ↦ b₀ give 2^m
  triples from c, ending at the same point.
* `QChain.column` (Lemma 4): n words c ↦ e ↦ dᵢ ↦ dᵢ₊₁ give `C2 n` triples from e, where
  `C2 0 = 0` and `C2 (n+1) = C2 n + 2^(C2 n)`.
* `quad_chain` (Lemma 5): n triples a ↦ εᵢ ↦ εᵢ₊₁ above a word c ↦ e ↦ a ↦ ε₀ give 2^n
  words c ↦ e ↦ δᵢ ↦ δᵢ₊₁.

Hence (`QChain.count`, `Chain.column_count`) the end of n column-3 words is at or above
c + 2^(2^(C2 n)), and the end of n column-4 triples at or above c + 2^(2^(C2 (2^n))).
The values are C2 = 0, 1, 3, 11, 2059, 2059 + 2^2059, …

Consequences. `chart_all'` is a second proof that every chart of the stem ends at 256 or
above. `four_far`: a triple 4 ↦ s ↦ t whose middle is the end of a triple 2 ↦ 4 ↦ s has
t ≥ 2^(2^2059). `gain_columns`, `gain_lower`: in every admitted chart of the gain limit,
256 ≤ x4, 2^(2^2059) ≤ x5, tower (C2 8) ≤ x6, tower (C2 16) ≤ x7, tower (C2 32) ≤ x8 and
tower (C2 128) ≤ x9. `gain_least_of_admitted`: if the chart `floorChart` of these bounds
is admitted, it is the least chart of the gain limit. It is not admitted: `floor_not_admitted` in `RoadMixedLeastSix`.

The column-3 statements `four_ge`, `four_orbit_ge`, `gain_quads`, `gain_counts` (2^2048 at
the fifth address) were found first; the column-4 statements are stronger and replace them.
-/

namespace LogicUnity.CrossRepo.RoadMixedMinima

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise
open BOPath.Above.Product (stem)

variable {c e a b d d' p p' n m N : ℕ}

/-! ## Chains of triples from one critical index (Dougherty's column 1 and column 2) -/

/-- `Chain c a n b`: n triples c ↦ aᵢ ↦ aᵢ₊₁ with a₀ = a and aₙ = b. -/
inductive Chain (c a : ℕ) : ℕ → ℕ → Prop
  | nil : c < a → Chain c a 0 a
  | snoc {n b d : ℕ} : Chain c a n b → b < d → Triple c b d → Chain c a (n+1) d

theorem Chain.lt (h : Chain c a n b) : c < a ∧ a ≤ b := by
  induction h with
  | nil l => exact ⟨l,le_rfl⟩
  | snoc _ l _ ih => exact ⟨ih.1,ih.2.trans l.le⟩

theorem Chain.append (h : Chain c a n b) (k : Chain c b m d) : Chain c a (n+m) d := by
  induction k with
  | nil _ => exact h
  | snoc _ l t ih => exact .snoc ih l t

/-- A chain is carried along by any word that keeps its end below the level. -/
theorem Chain.transport {f : LTerm} (h : Chain c a n b) (bN : b < N) (fb : actN N f b < N) :
    Chain (actN N f c) (actN N f a) n (actN N f b) := by
  induction h with
  | nil l => exact .nil (actN_strict_active l ((actN_mono N f l.le).trans_lt fb))
  | @snoc n b d h l t ih =>
    have fb' : actN N f b < N := (actN_mono N f l.le).trans_lt fb
    exact .snoc (ih (l.trans bN) fb') (actN_strict_active l fb')
      (t.transport (h.lt.1.trans_le h.lt.2) l bN fb)

/-- Dougherty's Lemma 2. -/
theorem Chain.count (h : Chain c a n b) : c + 2^n * (a - c) ≤ b := by
  induction h with
  | nil l => rw [pow_zero,Nat.one_mul]; omega
  | @snoc n b d h l t ih =>
    have g := RealizeTapeGaps.triple (h.lt.1.trans_le h.lt.2) t
    have x : 2^(n+1) * (a - c) = 2 * (2^n * (a - c)) := by rw [pow_succ]; ring
    rw [x]
    omega

/-- Dougherty's Lemma 3: a chain of triples from e, above one triple c ↦ e ↦ b₀, doubles
into a chain of triples from c. -/
theorem double_chain {b₀ : ℕ} (z : Triple c e b₀) (ce : c < e) (eb : e < b₀)
    (h : Chain e b₀ m b) : Chain c e (2^m) b := by
  induction h with
  | nil _ =>
    rw [pow_zero]
    exact .snoc (.nil ce) eb z
  | @snoc n b d h l t ih =>
    have lb := h.lt
    obtain ⟨w,s,w₀,w₁⟩ := (triple_iff (N:=d+1) (by omega) (by omega) (by omega)).mp t
    have fc : actN (d+1) w c = c := actN_fix (by rw [s]; exact ce)
    have tr := ih.transport (N:=d+1) (f:=w) (by omega) (by rw [w₁]; omega)
    rw [fc,w₀,w₁] at tr
    have ap := ih.append tr
    rw [pow_succ,Nat.mul_two]
    exact ap

/-! ## Words c ↦ e ↦ d ↦ d' (Dougherty's column 3) -/

/-- The counting function of column 2: 0, 1, 3, 11, 2059, … -/
def C2 : ℕ → ℕ
  | 0 => 0
  | n+1 => C2 n + 2^(C2 n)

/-- One word with critical index c and critical sequence c ↦ e ↦ d ↦ d'. -/
def Quad (c e d d' : ℕ) : Prop :=
  ∃ N w, d' < N ∧ sigN N w = c ∧ actN N w c = e ∧ actN N w e = d ∧ actN N w d = d'

/-- `QChain c e d₀ n d`: n words c ↦ e ↦ dᵢ ↦ dᵢ₊₁ with dₙ = d. -/
inductive QChain (c e d₀ : ℕ) : ℕ → ℕ → Prop
  | nil : QChain c e d₀ 0 d₀
  | snoc {n d d' : ℕ} : QChain c e d₀ n d → d < d' → Quad c e d d' → QChain c e d₀ (n+1) d'

/-- Dougherty's Lemma 4. -/
theorem QChain.column {d₀ : ℕ} (z : Triple c e d₀) (ce : c < e) (ed : e < d₀)
    (h : QChain c e d₀ n d) : Chain e d₀ (C2 n) d := by
  induction h with
  | nil => exact .nil ed
  | @snoc n d d' h l q ih =>
    obtain ⟨N,w,dN,s,w₀,w₁,w₂⟩ := q
    have col := double_chain z ce ed ih
    have tr := col.transport (N:=N) (f:=w) (l.trans dN) (by rw [w₂]; exact dN)
    rw [w₀,w₁,w₂] at tr
    show Chain e d₀ (C2 n + 2^(C2 n)) d'
    exact ih.append tr

/-- The end of n words c ↦ e ↦ dᵢ ↦ dᵢ₊₁ over a triple c ↦ e ↦ d₀ has at least
2^(2^(C2 n)) indices from c below it. -/
theorem QChain.count {d₀ : ℕ} (z : Triple c e d₀) (ce : c < e) (ed : e < d₀)
    (h : QChain c e d₀ n d) : c + tower (C2 n) ≤ d := by
  have k := (double_chain z ce ed (h.column z ce ed)).count
  have x : 2^(2^(C2 n)) ≤ 2^(2^(C2 n)) * (e - c) := Nat.le_mul_of_pos_right _ (by omega)
  exact (Nat.add_le_add_left x c).trans k

theorem C2_three : C2 3 = 11 := by decide
theorem C2_four : C2 4 = 2059 := by decide

/-- Applying a word that fixes c and e to a word c ↦ e ↦ p ↦ p'. -/
theorem quad_push {f g : LTerm} (fc : actN N f c = c) (fe : actN N f e = e)
    (s : sigN N g = c) (g₀ : actN N g c = e) (g₁ : actN N g e = p) (g₂ : actN N g p = p') :
    sigN N (.dot f g) = c ∧ actN N (.dot f g) c = e ∧
      actN N (.dot f g) e = actN N f p ∧ actN N (.dot f g) (actN N f p) = actN N f p' := by
  refine ⟨by rw [sigN_app,s,fc],?_,?_,?_⟩
  · have i := actN_app N f g c
    rwa [fc,g₀,fe] at i
  · have i := actN_app N f g e
    rwa [fe,g₁] at i
  · have i := actN_app N f g p
    rwa [g₂] at i

/-! ## The stem again -/

/-- The two column-3 words of a chart of the stem. -/
theorem stem_quads {x0 x1 x2 x3 x4 : ℕ} (h : Admitted stem [x0,x1,x2,x3,x4]) :
    Triple x0 x1 x2 ∧ x0 < x1 ∧ x1 < x2 ∧ QChain x0 x1 x2 2 x4 := by
  obtain ⟨N,hN⟩ : ∃ N, N = x4+1 := ⟨_,rfl⟩
  obtain ⟨l₀,l₁,l₂,l₃,⟨u,su,u₀,u₁,u₂⟩,⟨w,sw,w₀,w₁,w₂⟩⟩ := stem_words (N:=N) h (by omega)
  have z : Triple x0 x1 x2 := h.rows ([0,1,2],1) (by decide)
  have vs : sigN N (.dot w u) = x2 := by rw [sigN_app,su,w₀]
  have v₀ : actN N (.dot w u) x2 = x3 := by have i := actN_app N w u x0; rwa [w₀,u₀,w₁] at i
  have v₁ : actN N (.dot w u) x3 = x4 := by have i := actN_app N w u x1; rwa [w₁,u₁,w₂] at i
  have f₀ : actN N (.dot w u) x0 = x0 := actN_fix (by rw [vs]; omega)
  have f₁ : actN N (.dot w u) x1 = x1 := actN_fix (by rw [vs]; omega)
  obtain ⟨s₁,a₁,b₁,c₁⟩ := quad_push f₀ f₁ su u₀ u₁ u₂
  rw [v₀] at b₁ c₁
  rw [v₁] at c₁
  exact ⟨z,l₀,l₁,.snoc (.snoc .nil l₂ ⟨N,u,by omega,su,u₀,u₁,u₂⟩) l₃
    ⟨N,_,by omega,s₁,a₁,b₁,c₁⟩⟩

/-- A second proof of `chart_all`, from two column-3 words. -/
theorem chart_all' {x0 x1 x2 x3 x4 : ℕ} (h : Admitted stem [x0,x1,x2,x3,x4]) : 256 ≤ x4 := by
  obtain ⟨z,l₀,l₁,q⟩ := stem_quads h
  have k := q.count z l₀ l₁
  have t : tower (C2 2) = 256 := by decide
  omega

/-! ## A triple from 4 through the end of a triple from 2 through 4 -/

/-- The words of the base points: 0 ↦ 1 ↦ 2 ↦ 4, then 0 ↦ 1 ↦ 4 ↦ s from a triple 2 ↦ 4 ↦ s. -/
theorem base_quads {s : ℕ} (h : Triple 2 4 s) :
    Triple 0 1 2 ∧ QChain 0 1 2 2 s ∧
      ∃ N g, s < N ∧ sigN N g = 0 ∧ actN N g 0 = 1 ∧ actN N g 1 = 4 ∧ actN N g 4 = s := by
  have lt : 6 ≤ s := by have := RealizeTapeGaps.triple (by decide : 2 < 4) h; omega
  obtain ⟨N,hN⟩ : ∃ N, N = s+9 := ⟨_,rfl⟩
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small (show 9 ≤ N by omega)
  obtain ⟨v,vs,v₀,v₁⟩ := (triple_iff (N:=N) (by omega) (by omega) (by omega)).mp h
  have f₀ : actN N v 0 = 0 := actN_fix (by rw [vs]; decide)
  have f₁ : actN N v 1 = 1 := actN_fix (by rw [vs]; decide)
  have z : Triple 0 1 2 :=
    (triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr ⟨_,c,g₀,g₁⟩
  obtain ⟨s₁,a₁,b₁,c₁⟩ := quad_push f₀ f₁ c g₀ g₁ g₂
  rw [v₀] at b₁ c₁
  rw [v₁] at c₁
  exact ⟨z,.snoc (.snoc .nil (by decide) ⟨N,.gen,by omega,c,g₀,g₁,g₂⟩) (by omega)
    ⟨N,_,by omega,s₁,a₁,b₁,c₁⟩,N,_,by omega,s₁,a₁,b₁,c₁⟩

/-- A word 4 ↦ s ↦ t ↦ r over a triple 2 ↦ 4 ↦ s gives the column-3 chain 2, 4, s, t, r. -/
theorem four_quads {s t r M : ℕ} {w : LTerm} (h : Triple 2 4 s) (rM : r < M)
    (ws : sigN M w = 4) (w₀ : actN M w 4 = s) (w₁ : actN M w s = t) (w₂ : actN M w t = r) :
    Triple 0 1 2 ∧ QChain 0 1 2 3 t ∧ QChain 0 1 2 4 r := by
  obtain ⟨z,q,N₀,g,sN,gs,g₀,g₁,g₂⟩ := base_quads h
  have ls : 6 ≤ s := by have := RealizeTapeGaps.triple (by decide : 2 < 4) h; omega
  have st' : s ≤ t := by have := actN_mono M w (show 4 ≤ s by omega); rwa [w₀,w₁] at this
  have tr' : t ≤ r := by have := actN_mono M w st'; rwa [w₁,w₂] at this
  have st : s < t := by
    have := actN_strict_active (N:=M) (a:=w) (show 4 < s by omega) (by rw [w₀]; omega)
    rwa [w₀,w₁] at this
  have tr : t < r := by
    have := actN_strict_active (N:=M) (a:=w) st (by rw [w₁]; omega)
    rwa [w₁,w₂] at this
  obtain ⟨N,hN⟩ : ∃ N, N = M+N₀ := ⟨_,rfl⟩
  have up : ∀ i, actN M w i < M → actN N w i = actN M w i := fun i l => by
    have j := actN_project (show M ≤ N by omega) w i; omega
  have e₀ : actN N g 0 = 1 := by
    have i := actN_project (show N₀ ≤ N by omega) g 0; rw [g₀] at i; omega
  have e₁ : actN N g 1 = 4 := by
    have i := actN_project (show N₀ ≤ N by omega) g 1; rw [g₁] at i; omega
  have e₂ : actN N g 4 = s := by
    have i := actN_project (show N₀ ≤ N by omega) g 4; rw [g₂] at i; omega
  have es : sigN N g = 0 := by
    have i := sigN_project (show N₀ ≤ N by omega) g; rw [gs] at i; omega
  have vs : sigN N w = 4 := by
    have i := sigN_project (show M ≤ N by omega) w; rw [ws] at i; omega
  have v₀ : actN N w 4 = s := (up 4 (by rw [w₀]; omega)).trans w₀
  have v₁ : actN N w s = t := (up s (by rw [w₁]; omega)).trans w₁
  have v₂ : actN N w t = r := (up t (by rw [w₂]; omega)).trans w₂
  have f₀ : actN N w 0 = 0 := actN_fix (by rw [vs]; decide)
  have f₁ : actN N w 1 = 1 := actN_fix (by rw [vs]; decide)
  obtain ⟨s₁,a₁,b₁,c₁⟩ := quad_push f₀ f₁ es e₀ e₁ e₂
  rw [v₀] at b₁ c₁
  rw [v₁] at c₁
  obtain ⟨s₂,a₂,b₂,c₂⟩ := quad_push f₀ f₁ s₁ a₁ b₁ c₁
  rw [v₁] at b₂ c₂
  rw [v₂] at c₂
  have q₃ : QChain 0 1 2 3 t := .snoc q st ⟨N,_,by omega,s₁,a₁,b₁,c₁⟩
  exact ⟨z,q₃,.snoc q₃ tr ⟨N,_,by omega,s₂,a₂,b₂,c₂⟩⟩

theorem tower_eleven : tower 11 = 2^2048 :=
  show 2^(2^11) = 2^2048 from congrArg (fun k => 2^k) (by decide : 2^11 = 2048)

/-- A word 4 ↦ s ↦ t ↦ r over a triple 2 ↦ 4 ↦ s has t at or above 2^2048 and r at or above
2^(2^2059). -/
theorem four_orbit_ge {s t r M : ℕ} {w : LTerm} (h : Triple 2 4 s) (rM : r < M)
    (ws : sigN M w = 4) (w₀ : actN M w 4 = s) (w₁ : actN M w s = t) (w₂ : actN M w t = r) :
    2^2048 ≤ t ∧ 2^(2^2059) ≤ r := by
  obtain ⟨z,q₃,q₄⟩ := four_quads h rM ws w₀ w₁ w₂
  have k₃ := q₃.count z (by decide) (by decide)
  have k₄ := q₄.count z (by decide) (by decide)
  rw [C2_three,tower_eleven,Nat.zero_add] at k₃
  rw [C2_four,tower,Nat.zero_add] at k₄
  exact ⟨k₃,k₄⟩

/-- Every triple from 4 through the end of a triple 2 ↦ 4 ↦ s ends at or above 2^2048. -/
theorem four_ge {s t : ℕ} (h : Triple 2 4 s) (k : Triple 4 s t) : 2^2048 ≤ t := by
  have ls : 6 ≤ s := by have := RealizeTapeGaps.triple (by decide : 2 < 4) h; omega
  have lt : s < t := by have := RealizeTapeGaps.triple (by omega : 4 < s) k; omega
  obtain ⟨N,hN⟩ : ∃ N, N = t+2 := ⟨_,rfl⟩
  obtain ⟨w,ws,w₀,w₁⟩ := (triple_iff (N:=N) (by omega) (by omega) (by omega)).mp k
  have a : actN N w t < N ∨ actN N w t = N := (sigN_le N _).lt_or_eq
  obtain ⟨z,q,N₀,g,sN,gs,g₀,g₁,g₂⟩ := base_quads h
  obtain ⟨K,hK⟩ : ∃ K, K = N+N₀ := ⟨_,rfl⟩
  have up : ∀ i, actN N w i < N → actN K w i = actN N w i := fun i l => by
    have j := actN_project (show N ≤ K by omega) w i; omega
  have e₀ : actN K g 0 = 1 := by
    have i := actN_project (show N₀ ≤ K by omega) g 0; rw [g₀] at i; omega
  have e₁ : actN K g 1 = 4 := by
    have i := actN_project (show N₀ ≤ K by omega) g 1; rw [g₁] at i; omega
  have e₂ : actN K g 4 = s := by
    have i := actN_project (show N₀ ≤ K by omega) g 4; rw [g₂] at i; omega
  have es : sigN K g = 0 := by
    have i := sigN_project (show N₀ ≤ K by omega) g; rw [gs] at i; omega
  have vs : sigN K w = 4 := by
    have i := sigN_project (show N ≤ K by omega) w; rw [ws] at i; omega
  have v₀ : actN K w 4 = s := (up 4 (by rw [w₀]; omega)).trans w₀
  have v₁ : actN K w s = t := (up s (by rw [w₁]; omega)).trans w₁
  have f₀ : actN K w 0 = 0 := actN_fix (by rw [vs]; decide)
  have f₁ : actN K w 1 = 1 := actN_fix (by rw [vs]; decide)
  obtain ⟨s₁,a₁,b₁,c₁⟩ := quad_push f₀ f₁ es e₀ e₁ e₂
  rw [v₀] at b₁ c₁
  rw [v₁] at c₁
  have q₃ : QChain 0 1 2 3 t := .snoc q lt ⟨K,_,by omega,s₁,a₁,b₁,c₁⟩
  have k₃ := q₃.count z (by decide) (by decide)
  rw [C2_three,tower_eleven,Nat.zero_add] at k₃
  exact k₃

/-! ## The gain limit -/

theorem gain_rows : BOGainLimit.gainLimit =
    [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([0,1,2,3,4,5],3),([3,4,5,6],1),
      ([3,4,5,6,7],2),([5,6,7,8],1),([0,1,2,6,8,9],3)] := by decide

private theorem gain_sorted {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) :
    x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < x4 ∧ x4 < x5 ∧ x5 < x6 ∧ x6 < x7 ∧ x7 < x8 ∧ x8 < x9 := by
  have o := h.sorted
  simp at o
  omega

/-- The rows of an admitted chart of the gain limit used below, as words at one level. -/
theorem gain_words {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 N : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) (b : x9 < N) :
    Triple x0 x1 x2 ∧
    (∃ u, sigN N u = x0 ∧ actN N u x0 = x1 ∧ actN N u x1 = x2 ∧ actN N u x2 = x3) ∧
    (∃ w, sigN N w = x0 ∧ actN N w x0 = x2 ∧ actN N w x1 = x3 ∧ actN N w x2 = x4) ∧
    (∃ q, sigN N q = x3 ∧ actN N q x3 = x4 ∧ actN N q x4 = x5 ∧ actN N q x5 = x6) ∧
    (∃ s, sigN N s = x5 ∧ actN N s x5 = x6 ∧ actN N s x6 = x7 ∧ actN N s x7 = x8) ∧
    (∃ t, sigN N t = x0 ∧ actN N t x0 = x6 ∧ actN N t x1 = x8 ∧ actN N t x2 = x9) := by
  have o := gain_sorted h
  have r := h.rows
  rw [gain_rows] at r
  have z : Triple x0 x1 x2 := r ([0,1,2],1) (by simp)
  have gu : ∀ i ∈ [x0,x1,x2,x3], i < N := by simp; omega
  have gw : ∀ i ∈ [x0,x1,x2,x3,x4], i < N := by simp; omega
  have gq : ∀ i ∈ [x3,x4,x5,x6], i < N := by simp; omega
  have gs : ∀ i ∈ [x5,x6,x7,x8], i < N := by simp; omega
  have gt : ∀ i ∈ [x0,x1,x2,x6,x8,x9], i < N := by simp; omega
  obtain ⟨u,⟨_,su⟩,ru⟩ := (witness_at gu 1).mp (r ([0,1,2,3],1) (by simp))
  obtain ⟨w,⟨_,sw⟩,rww⟩ := (witness_at gw 2).mp (r ([0,1,2,3,4],2) (by simp))
  obtain ⟨q,⟨_,sq⟩,rq⟩ := (witness_at gq 1).mp (r ([3,4,5,6],1) (by simp))
  obtain ⟨s,⟨_,ss⟩,rs⟩ := (witness_at gs 1).mp (r ([5,6,7,8],1) (by simp))
  obtain ⟨t,⟨_,st⟩,rt⟩ := (witness_at gt 3).mp (r ([0,1,2,6,8,9],3) (by simp))
  exact ⟨z,⟨u,su,ru 0 (by simp),ru 1 (by simp),ru 2 (by simp)⟩,
    ⟨w,sw,rww 0 (by simp),rww 1 (by simp),rww 2 (by simp)⟩,
    ⟨q,sq,rq 0 (by simp),rq 1 (by simp),rq 2 (by simp)⟩,
    ⟨s,ss,rs 0 (by simp),rs 1 (by simp),rs 2 (by simp)⟩,
    ⟨t,st,rt 0 (by simp),rt 1 (by simp),rt 2 (by simp)⟩⟩

/-- One word c ↦ e ↦ p ↦ p' at a fixed level. -/
def QuadAt (N c e p p' : ℕ) : Prop :=
  ∃ g, sigN N g = c ∧ actN N g c = e ∧ actN N g e = p ∧ actN N g p = p'

theorem QuadAt.push {f : LTerm} {r r' : ℕ} (h : QuadAt N c e p p')
    (fc : actN N f c = c) (fe : actN N f e = e) (f₀ : actN N f p = r) (f₁ : actN N f p' = r') :
    QuadAt N c e r r' := by
  obtain ⟨g,s,g₀,g₁,g₂⟩ := h
  obtain ⟨A,B,C,D⟩ := quad_push fc fe s g₀ g₁ g₂
  rw [f₀] at C D
  rw [f₁] at D
  exact ⟨_,A,B,C,D⟩

theorem QuadAt.quad (h : QuadAt N c e p p') (b : p' < N) : Quad c e p p' := by
  obtain ⟨g,k⟩ := h
  exact ⟨N,g,b,k⟩

/-- The eight column-3 words of an admitted chart of the gain limit, at one level. -/
theorem gain_level {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 N : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) (b : x9 < N) :
    QuadAt N x0 x1 x2 x3 ∧ QuadAt N x0 x1 x3 x4 ∧ QuadAt N x0 x1 x4 x5 ∧
      QuadAt N x0 x1 x5 x6 ∧ QuadAt N x0 x1 x6 x7 ∧ QuadAt N x0 x1 x7 x8 ∧
      ∃ y, x8 < y ∧ y < x9 ∧ QuadAt N x0 x1 x8 y ∧ QuadAt N x0 x1 y x9 := by
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈⟩ := gain_sorted h
  obtain ⟨_,⟨u,su',u₀,u₁,u₂⟩,⟨w,_,w₀,w₁,w₂⟩,⟨q,sq',q₀,q₁,q₂⟩,⟨s,ss',s₀,s₁,s₂⟩,
    ⟨t,_,t₀,t₁,t₂⟩⟩ := gain_words h b
  have l02 : x0 < x2 := o₀.trans o₁
  have l03 : x0 < x3 := l02.trans o₂
  have l13 : x1 < x3 := o₁.trans o₂
  have l05 : x0 < x5 := l03.trans (o₃.trans o₄)
  have l15 : x1 < x5 := l13.trans (o₃.trans o₄)
  have l06 : x0 < x6 := l05.trans o₅
  have l16 : x1 < x6 := l15.trans o₅
  -- v = w·u : x2 ↦ x3 ↦ x4
  have vs : sigN N (.dot w u) = x2 := by rw [sigN_app,su',w₀]
  have v₀ : actN N (.dot w u) x2 = x3 := by have i := actN_app N w u x0; rwa [w₀,u₀,w₁] at i
  have v₁ : actN N (.dot w u) x3 = x4 := by have i := actN_app N w u x1; rwa [w₁,u₁,w₂] at i
  have vf₀ : actN N (.dot w u) x0 = x0 := actN_fix (by rw [vs]; exact l02)
  have vf₁ : actN N (.dot w u) x1 = x1 := actN_fix (by rw [vs]; exact o₁)
  -- g = t·u : x6 ↦ x8 ↦ x9
  have gg : sigN N (.dot t u) = x6 := by rw [sigN_app,su',t₀]
  have g₀ : actN N (.dot t u) x6 = x8 := by have i := actN_app N t u x0; rwa [t₀,u₀,t₁] at i
  have g₁ : actN N (.dot t u) x8 = x9 := by have i := actN_app N t u x1; rwa [t₁,u₁,t₂] at i
  have gf₀ : actN N (.dot t u) x0 = x0 := actN_fix (by rw [gg]; exact l06)
  have gf₁ : actN N (.dot t u) x1 = x1 := actN_fix (by rw [gg]; exact l16)
  have qf₀ : actN N q x0 = x0 := actN_fix (by rw [sq']; exact l03)
  have qf₁ : actN N q x1 = x1 := actN_fix (by rw [sq']; exact l13)
  have sf₀ : actN N s x0 = x0 := actN_fix (by rw [ss']; exact l05)
  have sf₁ : actN N s x1 = x1 := actN_fix (by rw [ss']; exact l15)
  -- the point between x8 and x9
  have y₀ : x8 < actN N (.dot t u) x7 := by
    have := actN_strict_active (N:=N) (a:=.dot t u) o₆ (by rw [g₀]; exact o₈.trans b)
    rwa [g₀] at this
  have y₁ : actN N (.dot t u) x7 < x9 := by
    have m := actN_mono N (.dot t u) o₇.le
    rw [g₁] at m
    have := actN_strict_active (N:=N) (a:=.dot t u) o₇ (m.trans_lt b)
    rwa [g₁] at this
  have E₀ : QuadAt N x0 x1 x2 x3 := ⟨u,su',u₀,u₁,u₂⟩
  have E₁ := E₀.push vf₀ vf₁ v₀ v₁
  have E₂ := E₁.push qf₀ qf₁ q₀ q₁
  have E₃ := E₂.push qf₀ qf₁ q₁ q₂
  have E₄ := E₃.push sf₀ sf₁ s₀ s₁
  have E₅ := E₄.push sf₀ sf₁ s₁ s₂
  have E₆ := E₄.push gf₀ gf₁ g₀ rfl
  have E₇ := E₅.push gf₀ gf₁ rfl g₁
  exact ⟨E₀,E₁,E₂,E₃,E₄,E₅,_,y₀,y₁,E₆,E₇⟩

/-- The column-3 chain of an admitted chart of the gain limit: its addresses 2 to 8, one more
point, and address 9. -/
theorem gain_quads {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) :
    Triple x0 x1 x2 ∧ x0 < x1 ∧ x1 < x2 ∧ QChain x0 x1 x2 1 x3 ∧
      QChain x0 x1 x2 2 x4 ∧ QChain x0 x1 x2 3 x5 ∧ QChain x0 x1 x2 4 x6 ∧
      QChain x0 x1 x2 5 x7 ∧ QChain x0 x1 x2 6 x8 ∧ QChain x0 x1 x2 8 x9 := by
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈⟩ := gain_sorted h
  have b : x9 < x9+1 := Nat.lt_succ_self _
  obtain ⟨z,_⟩ := gain_words h b
  obtain ⟨E₀,E₁,E₂,E₃,E₄,E₅,y,y₀,y₁,E₆,E₇⟩ := gain_level h b
  have c₁ : QChain x0 x1 x2 1 x3 := .snoc .nil o₂ (E₀.quad (by omega))
  have c₂ : QChain x0 x1 x2 2 x4 := .snoc c₁ o₃ (E₁.quad (by omega))
  have c₃ : QChain x0 x1 x2 3 x5 := .snoc c₂ o₄ (E₂.quad (by omega))
  have c₄ : QChain x0 x1 x2 4 x6 := .snoc c₃ o₅ (E₃.quad (by omega))
  have c₅ : QChain x0 x1 x2 5 x7 := .snoc c₄ o₆ (E₄.quad (by omega))
  have c₆ : QChain x0 x1 x2 6 x8 := .snoc c₅ o₇ (E₅.quad (by omega))
  have c₇ : QChain x0 x1 x2 7 y := .snoc c₆ y₀ (E₆.quad (by omega))
  have c₈ : QChain x0 x1 x2 8 x9 := .snoc c₇ y₁ (E₇.quad b)
  exact ⟨z,o₀,o₁,c₁,c₂,c₃,c₄,c₅,c₆,c₈⟩

/-- Lower bounds for every address of every admitted chart of the gain limit. -/
theorem gain_counts {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) :
    x0 < x1 ∧ x0 + tower (C2 0) ≤ x2 ∧ x0 + tower (C2 1) ≤ x3 ∧ x0 + tower (C2 2) ≤ x4 ∧
      x0 + tower (C2 3) ≤ x5 ∧ x0 + tower (C2 4) ≤ x6 ∧ x0 + tower (C2 5) ≤ x7 ∧
      x0 + tower (C2 6) ≤ x8 ∧ x0 + tower (C2 8) ≤ x9 := by
  obtain ⟨z,l₀,l₁,c₁,c₂,c₃,c₄,c₅,c₆,c₈⟩ := gain_quads h
  exact ⟨l₀,(QChain.nil (c:=x0) (e:=x1) (d₀:=x2)).count z l₀ l₁,c₁.count z l₀ l₁,
    c₂.count z l₀ l₁,c₃.count z l₀ l₁,c₄.count z l₀ l₁,c₅.count z l₀ l₁,c₆.count z l₀ l₁,
    c₈.count z l₀ l₁⟩

/-! ## Column 4: triples from the third address (Dougherty's Lemma 5) -/

/-- A word of a column-3 step can be read at every level above its last point. -/
theorem Quad.level {K : ℕ} (h : Quad c e p p') (b : p' < K) : QuadAt K c e p p' := by
  obtain ⟨N,w,pN,s,w₀,w₁,w₂⟩ := h
  have cN : c < N := by
    by_contra hc
    have e₁ : actN N w c = N := actN_sat (by omega) w
    have e₂ : actN N w e = N := actN_sat (by omega) w
    have e₃ : actN N w p = N := actN_sat (by omega) w
    omega
  have ce : c < e := by
    have := actN_moves (N:=N) (a:=w) (by rw [s]; exact cN)
    rwa [s,w₀] at this
  have ep : e ≤ p := by have := actN_mono N w ce.le; rwa [w₀,w₁] at this
  have pp : p ≤ p' := by have := actN_mono N w ep; rwa [w₁,w₂] at this
  refine ⟨w,?_,?_,?_,?_⟩
  · rcases le_total K N with l|l
    · have i := sigN_project l w; omega
    · have i := sigN_project l w; omega
  · rcases le_total K N with l|l
    · have i := actN_project l w c; omega
    · have i := actN_project l w c; omega
  · rcases le_total K N with l|l
    · have i := actN_project l w e; omega
    · have i := actN_project l w e; omega
  · rcases le_total K N with l|l
    · have i := actN_project l w p; omega
    · have i := actN_project l w p; omega

theorem QChain.append {d₀ : ℕ} (h : QChain c e d₀ n d) (k : QChain c e d m d') :
    QChain c e d₀ (n+m) d' := by
  induction k with
  | nil => exact h
  | snoc _ l q ih => exact .snoc ih l q

/-- A column-3 chain is carried along by a word that fixes its two base points. -/
theorem QChain.shift {d₀ : ℕ} {f : LTerm} (h : QChain c e d₀ n d)
    (fc : actN N f c = c) (fe : actN N f e = e) (dN : d < N) (fd : actN N f d < N) :
    QChain c e (actN N f d₀) n (actN N f d) := by
  induction h with
  | nil => exact .nil
  | @snoc n d d' h l q ih =>
    have fd' : actN N f d < N := (actN_mono N f l.le).trans_lt fd
    exact .snoc (ih (l.trans dN) fd') (actN_strict_active l fd')
      (((q.level dN).push fc fe rfl rfl).quad fd)

/-- Dougherty's Lemma 5: n triples a ↦ εᵢ ↦ εᵢ₊₁ above one word c ↦ e ↦ a ↦ ε₀ give 2^n
words c ↦ e ↦ δᵢ ↦ δᵢ₊₁ from δ₀ = a to the same end. -/
theorem quad_chain {ε₀ ε : ℕ} (z : Quad c e a ε₀) (ce : c < e) (ea : e < a) (aε : a < ε₀)
    (h : Chain a ε₀ n ε) : QChain c e a (2^n) ε := by
  induction h with
  | nil _ =>
    rw [pow_zero]
    exact .snoc .nil aε z
  | @snoc n b d h l t ih =>
    have lb := h.lt
    obtain ⟨w,s,w₀,w₁⟩ := (triple_iff (N:=d+1) (by omega) (by omega) (by omega)).mp t
    have fc : actN (d+1) w c = c := actN_fix (by rw [s]; omega)
    have fe : actN (d+1) w e = e := actN_fix (by rw [s]; omega)
    have tr := ih.shift (N:=d+1) (f:=w) fc fe (by omega) (by rw [w₁]; omega)
    rw [w₀,w₁] at tr
    have ap := ih.append tr
    rw [pow_succ,Nat.mul_two]
    exact ap

/-- The end of n triples a ↦ εᵢ ↦ εᵢ₊₁ above c ↦ e ↦ a ↦ ε₀ is at or above
c + 2^(2^(C2 (2^n))). -/
theorem Chain.column_count {ε₀ ε : ℕ} (t : Triple c e a) (z : Quad c e a ε₀)
    (ce : c < e) (ea : e < a) (aε : a < ε₀) (h : Chain a ε₀ n ε) :
    c + tower (C2 (2^n)) ≤ ε :=
  (quad_chain z ce ea aε h).count t ce ea

/-- One triple at a fixed level. -/
def TripleAt (N a b b' : ℕ) : Prop := ∃ g, sigN N g = a ∧ actN N g a = b ∧ actN N g b = b'

theorem TripleAt.push {f : LTerm} {r r' : ℕ} (h : TripleAt N a b d) (fa : actN N f a = a)
    (f₀ : actN N f b = r) (f₁ : actN N f d = r') : TripleAt N a r r' := by
  obtain ⟨g,s,g₀,g₁⟩ := h
  refine ⟨.dot f g,by rw [sigN_app,s,fa],?_,?_⟩
  · have i := actN_app N f g a
    rwa [fa,g₀,f₀] at i
  · have i := actN_app N f g b
    rwa [f₀,g₁,f₁] at i

theorem TripleAt.triple (h : TripleAt N a b d) (ab : a < b) (bd : b < d) (dN : d < N) :
    Triple a b d :=
  (triple_iff (ab.trans (bd.trans dN)) (bd.trans dN) dN).mpr h

/-- Every triple from 4 through the end of a triple 2 ↦ 4 ↦ s ends at or above 2^(2^2059). -/
theorem four_far {s t : ℕ} (h : Triple 2 4 s) (k : Triple 4 s t) : 2^(2^2059) ≤ t := by
  have ls : 6 ≤ s := by have := RealizeTapeGaps.triple (by decide : 2 < 4) h; omega
  have lt : s < t := by have := RealizeTapeGaps.triple (by omega : 4 < s) k; omega
  obtain ⟨N,hN⟩ : ∃ N, N = t+9 := ⟨_,rfl⟩
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small (show 9 ≤ N by omega)
  obtain ⟨v,vs,v₀,v₁⟩ := (triple_iff (N:=N) (by omega) (by omega) (by omega)).mp h
  obtain ⟨q,qs,q₀,q₁⟩ := (triple_iff (N:=N) (by omega) (by omega) (by omega)).mp k
  have z : Triple 0 1 2 :=
    (triple_iff (N:=N) (by omega) (by omega) (by omega)).mpr ⟨_,c,g₀,g₁⟩
  have E₀ : TripleAt N 2 4 s := ⟨v,vs,v₀,v₁⟩
  have E₁ := E₀.push (actN_fix (by rw [qs]; decide)) q₀ q₁
  have ch : Chain 2 4 2 t :=
    .snoc (.snoc (.nil (by decide)) (by omega) h) lt (E₁.triple (by omega) lt (by omega))
  have cnt := ch.column_count z ⟨N,.gen,by omega,c,g₀,g₁,g₂⟩ (by decide) (by decide)
    (by decide)
  have x : C2 (2^2) = 2059 := by decide
  rw [x,tower,Nat.zero_add] at cnt
  exact cnt

/-- The column-4 chain of an admitted chart of the gain limit, at one level. -/
theorem gain_level_four {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 N : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) (b : x9 < N) :
    TripleAt N x2 x3 x4 ∧ TripleAt N x2 x4 x5 ∧ TripleAt N x2 x5 x6 ∧ TripleAt N x2 x6 x7 ∧
      TripleAt N x2 x7 x8 ∧ ∃ y, x8 < y ∧ y < x9 ∧ TripleAt N x2 x8 y ∧ TripleAt N x2 y x9 := by
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈⟩ := gain_sorted h
  obtain ⟨_,⟨u,su',u₀,u₁,u₂⟩,⟨w,_,w₀,w₁,w₂⟩,⟨q,sq',q₀,q₁,q₂⟩,⟨s,ss',s₀,s₁,s₂⟩,
    ⟨t,_,t₀,t₁,t₂⟩⟩ := gain_words h b
  have l25 : x2 < x5 := o₂.trans (o₃.trans o₄)
  have vs : sigN N (.dot w u) = x2 := by rw [sigN_app,su',w₀]
  have v₀ : actN N (.dot w u) x2 = x3 := by have i := actN_app N w u x0; rwa [w₀,u₀,w₁] at i
  have v₁ : actN N (.dot w u) x3 = x4 := by have i := actN_app N w u x1; rwa [w₁,u₁,w₂] at i
  have gg : sigN N (.dot t u) = x6 := by rw [sigN_app,su',t₀]
  have g₀ : actN N (.dot t u) x6 = x8 := by have i := actN_app N t u x0; rwa [t₀,u₀,t₁] at i
  have g₁ : actN N (.dot t u) x8 = x9 := by have i := actN_app N t u x1; rwa [t₁,u₁,t₂] at i
  have gf : actN N (.dot t u) x2 = x2 := actN_fix (by rw [gg]; exact l25.trans o₅)
  have qf : actN N q x2 = x2 := actN_fix (by rw [sq']; exact o₂)
  have sf : actN N s x2 = x2 := actN_fix (by rw [ss']; exact l25)
  have y₀ : x8 < actN N (.dot t u) x7 := by
    have := actN_strict_active (N:=N) (a:=.dot t u) o₆ (by rw [g₀]; exact o₈.trans b)
    rwa [g₀] at this
  have y₁ : actN N (.dot t u) x7 < x9 := by
    have m := actN_mono N (.dot t u) o₇.le
    rw [g₁] at m
    have := actN_strict_active (N:=N) (a:=.dot t u) o₇ (m.trans_lt b)
    rwa [g₁] at this
  have E₀ : TripleAt N x2 x3 x4 := ⟨_,vs,v₀,v₁⟩
  have E₁ := E₀.push qf q₀ q₁
  have E₂ := E₁.push qf q₁ q₂
  have E₃ := E₂.push sf s₀ s₁
  have E₄ := E₃.push sf s₁ s₂
  have E₅ := E₃.push gf g₀ rfl
  have E₆ := E₄.push gf rfl g₁
  exact ⟨E₀,E₁,E₂,E₃,E₄,_,y₀,y₁,E₅,E₆⟩

/-- Lower bounds for the addresses of every admitted chart of the gain limit, from its
column-4 chain: addresses 3 to 8 and 9 are column-3 points number 1, 2, 4, 8, 16, 32 and
128 over the first two addresses. -/
theorem gain_columns {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) :
    x0 < x1 ∧ x0 + tower (C2 0) ≤ x2 ∧ x0 + tower (C2 (2^0)) ≤ x3 ∧
      x0 + tower (C2 (2^1)) ≤ x4 ∧ x0 + tower (C2 (2^2)) ≤ x5 ∧ x0 + tower (C2 (2^3)) ≤ x6 ∧
      x0 + tower (C2 (2^4)) ≤ x7 ∧ x0 + tower (C2 (2^5)) ≤ x8 ∧ x0 + tower (C2 (2^7)) ≤ x9 := by
  obtain ⟨o₀,o₁,o₂,o₃,o₄,o₅,o₆,o₇,o₈⟩ := gain_sorted h
  have b : x9 < x9+1 := Nat.lt_succ_self _
  obtain ⟨z,⟨u,su',u₀,u₁,u₂⟩,_⟩ := gain_words h b
  obtain ⟨E₀,E₁,E₂,E₃,E₄,y,y₀,y₁,E₅,E₆⟩ := gain_level_four h b
  have Z : Quad x0 x1 x2 x3 := ⟨x9+1,u,by omega,su',u₀,u₁,u₂⟩
  have c₀ : Chain x2 x3 0 x3 := .nil o₂
  have c₁ : Chain x2 x3 1 x4 := .snoc c₀ o₃ (E₀.triple o₂ o₃ (by omega))
  have c₂ : Chain x2 x3 2 x5 := .snoc c₁ o₄ (E₁.triple (by omega) o₄ (by omega))
  have c₃ : Chain x2 x3 3 x6 := .snoc c₂ o₅ (E₂.triple (by omega) o₅ (by omega))
  have c₄ : Chain x2 x3 4 x7 := .snoc c₃ o₆ (E₃.triple (by omega) o₆ (by omega))
  have c₅ : Chain x2 x3 5 x8 := .snoc c₄ o₇ (E₄.triple (by omega) o₇ (by omega))
  have c₆ : Chain x2 x3 6 y := .snoc c₅ y₀ (E₅.triple (by omega) y₀ (by omega))
  have c₇ : Chain x2 x3 7 x9 := .snoc c₆ y₁ (E₆.triple (by omega) y₁ b)
  exact ⟨o₀,(QChain.nil (c:=x0) (e:=x1) (d₀:=x2)).count z o₀ o₁,
    c₀.column_count z Z o₀ o₁ o₂,c₁.column_count z Z o₀ o₁ o₂,c₂.column_count z Z o₀ o₁ o₂,
    c₃.column_count z Z o₀ o₁ o₂,c₄.column_count z Z o₀ o₁ o₂,c₅.column_count z Z o₀ o₁ o₂,
    c₇.column_count z Z o₀ o₁ o₂⟩

/-- In numbers: every admitted chart of the gain limit has 256 ≤ x4 and 2^(2^2059) ≤ x5. -/
theorem gain_lower {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]) :
    256 ≤ x4 ∧ 2^(2^2059) ≤ x5 := by
  obtain ⟨_,_,_,k₁,k₂,_⟩ := gain_columns h
  have t₁ : tower (C2 (2^1)) = 256 := by decide
  have r₁ : 256 ≤ x4 := by omega
  have x : C2 (2^2) = 2059 := by decide
  rw [x,tower] at k₂
  exact ⟨r₁,(Nat.le_add_left _ _).trans k₂⟩

/-- The chart of the lower bounds of `gain_columns`. -/
def floorChart : List ℕ :=
  [0,1,tower (C2 0),tower (C2 (2^0)),tower (C2 (2^1)),tower (C2 (2^2)),tower (C2 (2^3)),
    tower (C2 (2^4)),tower (C2 (2^5)),tower (C2 (2^7))]

/-- Every admitted chart of the gain limit lies pointwise at or above `floorChart`. -/
theorem gain_floor {ys : List ℕ} (a : Admitted BOGainLimit.gainLimit ys) :
    List.Forall₂ (· ≤ ·) floorChart ys := by
  have len : ys.length = 10 := a.length
  rcases ys with _|⟨y0,_|⟨y1,_|⟨y2,_|⟨y3,_|⟨y4,_|⟨y5,_|⟨y6,_|⟨y7,_|⟨y8,_|⟨y9,_|⟨y10,ys⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at len
  obtain ⟨l,k₀,k₁,k₂,k₃,k₄,k₅,k₆,k₈⟩ := gain_columns a
  unfold floorChart
  exact .cons (Nat.zero_le _) (.cons (by omega) (.cons ((Nat.le_add_left _ _).trans k₀)
    (.cons ((Nat.le_add_left _ _).trans k₁) (.cons ((Nat.le_add_left _ _).trans k₂)
    (.cons ((Nat.le_add_left _ _).trans k₃) (.cons ((Nat.le_add_left _ _).trans k₄)
    (.cons ((Nat.le_add_left _ _).trans k₅) (.cons ((Nat.le_add_left _ _).trans k₆)
    (.cons ((Nat.le_add_left _ _).trans k₈) .nil)))))))))

/-- If the chart of the lower bounds is admitted, it is the least chart of the gain limit.
It is not admitted (`floor_not_admitted` in `RoadMixedLeastSix`), so the hypothesis is false. -/
theorem gain_least_of_admitted (h : Admitted BOGainLimit.gainLimit floorChart) :
    Least BOGainLimit.gainLimit floorChart :=
  ⟨h,fun _ a => gain_floor a⟩

end LogicUnity.CrossRepo.RoadMixedMinima

#print axioms LogicUnity.CrossRepo.RoadMixedMinima.Chain.count
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.double_chain
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.QChain.column
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.QChain.count
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.chart_all'
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.four_ge
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.four_orbit_ge
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.gain_quads
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.gain_counts
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.quad_chain
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.Chain.column_count
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.four_far
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.gain_columns
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.gain_lower
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.gain_floor
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.gain_least_of_admitted
