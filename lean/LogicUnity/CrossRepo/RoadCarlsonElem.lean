import LogicUnity.CrossRepo.RoadCarlsonDef
import LogicUnity.CrossRepo.RoadPatMatAddChain

/-!
# The elementary relations satisfy Carlson's Definition 5.3

`S` presents `≤₁, ≤₂` by `Σ₁`- and `Σ₂`-elementarity, with the graph of addition.

* **`inf₁_of_row`, `inf₂_of_row`**: `a ≤ₖ b` implies `a ∞ₖ b`, `k = 1, 2`.
* **`hyp_of_presents`**: with the laws, sums, and chains of every finite length these are the hypotheses of the categoricity theorem of
  T. J. Carlson, *Categoricity for patterns of order 2* (arXiv 1104.1686), which he states for this `S` in Corollary 0.9.
The converse, `a ∞₂ b` implies `a ≤₂ b`, is not proved here.
-/

namespace LogicUnity.CrossRepo.RoadCarlson

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore RoadWallsAddTwo
open PatMat.Add (lead lead_pos lead_le lead_principal lead_of_principal lt_lead principal_of_row target_principal)

variable {S T : Rows} {X Y Z U : Finset O} {a b : O} {h : O → O}

/-! ### Two facts on the relations -/

/-- `≤₁` is closed at limits. -/
theorem rowOne_of_cofinal {A : ℕ → Prop} {ad : Bool} (hR : presents A ad S) (h1 : A 1) {p L : O} (pL : p < L)
    (h : ∀ y < L, ∃ z, y < z ∧ z < L ∧ S 1 p z) : S 1 p L := by
  have L0 : (0 : O) < L := (zero_le : (0 : O) ≤ p).trans_lt pL
  refine (hR.2 1 one_pos h1 p L).2 ⟨pL.le, fun bs hbs r q hq v hv => ?_⟩
  match bs with
  | [] => simp [sigma]
  | [k₁] =>
    constructor
    · rintro ⟨a, ha, s⟩
      exact ⟨a, fun i => (ha i).trans pL, s⟩
    · rintro ⟨a, ha, s⟩
      obtain ⟨z, z1, -, r2⟩ := h (Finset.univ.sup a) ((Finset.sup_lt_iff L0).2 fun i _ => ha i)
      exact (((hR.2 1 one_pos h1 p z).1 r2).2 [k₁] hbs r q hq v hv).2
        ⟨a, fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans_lt z1, s⟩
  | _ :: _ :: _ => simp at hbs

lemma lead_mono {x y : O} (h : x ≤ y) : lead x ≤ lead y := opow_le_opow_right omega0_pos (log_mono_right ω h)

lemma lead_ind {x : O} (h : Ind x) : lead x = x := lead_of_principal h.1 h.2

/-- An indecomposable `q` at or below a sum is at or below the sum of the first terms. -/
lemma le_sum_lead {ι : Type} (g : ι → O) {q : O} (hq : Ind q) : ∀ L : List ι, q ≤ (L.map g).sum → q ≤ (L.map fun i => lead (g i)).sum := by
  intro L hL
  by_contra no
  have small : ∀ t ∈ L, g t < q := fun t ht => by
    by_contra c
    have h1 := lead_mono (not_lt.1 c)
    rw [lead_ind hq] at h1
    refine no (h1.trans ?_)
    clear hL no
    induction L with
    | nil => cases ht
    | cons s L ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 ht with rfl | ht
      · exact le_self_add
      · exact (ih ht).trans le_add_self
  have : ∀ M : List ι, (∀ t ∈ M, g t < q) → (M.map g).sum < q := fun M => by
    induction M with
    | nil => intro _; simpa using pos_iff_ne_zero.2 hq.1
    | cons t M ih =>
      intro hM
      rw [List.map_cons, List.sum_cons]
      exact hq.2 (hM t (by simp)) (ih fun s hs => hM s (by simp [hs]))
  exact (this L small).not_ge hL

section Frame
variable {ι : Type} [LinearOrder ι] [Fintype ι] {η : ι → O} {tm : ι → List ι} {g : ι → O}

/-! ### From places to a covering -/

/-- Places `g` for the indecomposable points, which absorb and keep the relations, give a covering, after `g` is replaced by first terms. -/
theorem build (hS : presents (· ≤ 2) true S) (F : Frame Z η tm) (hg : Ab (fun i => Ind (η i)) g)
    (hT : ∀ i x k, 1 ≤ k → k ≤ 2 → T k (η i) (η x) → i ≤ x ∧ (i < x → Ind (η i) ∧ (k = 2 → Ind (η x))))
    (row : ∀ i x k, i < x → 1 ≤ k → k ≤ 2 → T k (η i) (η x) → S k (g i) (hat tm g x)) :
    ∃ h, ACov S 0 Z h ∧ (∀ x ∈ Z, ∀ y ∈ Z, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → S k (h x) (h y)) ∧
      ∀ i, h (η i) = hat tm (fun i => lead (g i)) i := by
  let G : ι → O := fun i => lead (g i)
  have hG : Ab (fun i => Ind (η i)) G := fun i hi => ⟨lead_pos _, fun j hj ij => by
    have l : lead (g i) < lead (g j) := (lead_le (hg i hi).1.ne').trans_lt (lt_lead (hg j hj).1.ne' ((hg i hi).2 j hj ij))
    exact ind_lead.absorb l⟩
  let h : O → O := fun x => if q : ∃ i, η i = x then hat tm G q.choose else x
  have eh : ∀ i, h (η i) = hat tm G i := fun i => by
    have q : ∃ j, η j = η i := ⟨i, rfl⟩
    simp only [h, q, dif_pos]
    exact congrArg (hat tm G) (F.inc.injective q.choose_spec)
  have hl : ∀ i x, i < x → hat tm G i < hat tm G x := fun i x ix => F.hat_lt (fun _ h => h) hG (F.ind i) (F.ind x) ix
  have hl' : ∀ i x, i < x → hat tm g i < hat tm g x := fun i x ix => F.hat_lt (fun _ h => h) hg (F.ind i) (F.ind x) ix
  have Gle : ∀ x, hat tm G x ≤ hat tm g x := fun x => hat_le_hat fun t ht => lead_le (hg t (F.ind x t ht)).1.ne'
  refine ⟨h, ⟨?_, fun h0 => ?_, ?_, ?_, fun _ _ _ _ k h1 h2 => by omega⟩, ?_, eh⟩
  · intro x hx y hy xy
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    rw [eh, eh]; exact hl i j (F.inc.lt_iff_lt.1 xy)
  · obtain ⟨i, hi⟩ := (F.rng 0).1 h0
    have : tm i = [] := by
      by_contra ne
      have := F.ab.pos (F.ind i) ne
      rw [F.sum, hi] at this; exact this.false
    rw [← hi, eh, hat, this]; simp [hi]
  · intro x hx y hy z hz e
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    obtain ⟨l, rfl⟩ := (F.rng z).1 hz
    rw [eh, eh, eh]; exact F.hat_add hG e
  · intro x hx hi
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    rw [eh, F.hat_ind hi]; exact ind_lead
  · intro x hx y hy k k1 k2 r
    obtain ⟨i, rfl⟩ := (F.rng x).1 hx
    obtain ⟨j, rfl⟩ := (F.rng y).1 hy
    rw [eh, eh]
    obtain ⟨ij, q⟩ := hT i j k k1 k2 r
    rcases ij.eq_or_lt with rfl | ij
    · exact RnHardWall.rows_refl_of_allowed hS k1 k2 _
    obtain ⟨hi, q⟩ := q ij
    have s := row i j k ij k1 k2 r
    have l := hl i j ij
    have l' := hl' i j ij
    rw [F.hat_ind hi] at l l' ⊢
    have pi : Ind (g i) := principal_of_row hS (by norm_num) (presented_row_down hS (by norm_num) k2 k1 s) l'
    have ei : G i = g i := lead_ind pi
    rcases k1.lt_or_eq with k3 | rfl
    · obtain rfl : k = 2 := by omega
      have hj := q rfl
      rw [F.hat_ind hj] at s l' ⊢
      have pj : Ind (g j) := ⟨(zero_le.trans_lt l').ne', target_principal hS (by norm_num) le_rfl k2 s l'⟩
      show S 2 (G i) (G j)
      rw [ei, show G j = g j from lead_ind pj]; exact s
    · rw [ei] at l ⊢; exact rowOne_between hS (by norm_num) l.le (Gle j) s

omit [Fintype ι] in
/-- The conditions on `T` in `build`, from one covering. -/
lemma cond (hS : presents (· ≤ 2) true S) (F : Frame Z η tm) (c : ACov S 0 Z h)
    (r : ∀ x ∈ Z, ∀ y ∈ Z, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → S k (h x) (h y)) :
    ∀ i x k, 1 ≤ k → k ≤ 2 → T k (η i) (η x) → i ≤ x ∧ (i < x → Ind (η i) ∧ (k = 2 → Ind (η x))) := by
  have back : ∀ i, Ind (h (η i)) → Ind (η i) := fun i hi => by
    by_contra no
    have h0 : η i ≠ 0 := fun e => hi.1 ((zero_iff F.cl c (F.mem i)).2 e)
    obtain ⟨p, hp, q, hq, l1, l2, e⟩ := F.cl _ (F.mem i) (split h0 no)
    exact Ind.not_split hi (c.mono _ hp _ (F.mem i) l1) (c.mono _ hq _ (F.mem i) l2) (c.add _ hp _ hq _ (F.mem i) e)
  intro i x k k1 k2 t
  have s := r _ (F.mem i) _ (F.mem x) k k1 k2 t
  refine ⟨?_, fun ix => ?_⟩
  · by_contra l
    exact (c.mono _ (F.mem x) _ (F.mem i) (F.inc (not_le.1 l))).not_ge (presented_row_le hS k2 s)
  · have l := c.mono _ (F.mem i) _ (F.mem x) (F.inc ix)
    refine ⟨back i (principal_of_row hS (by norm_num) (presented_row_down hS (by norm_num) k2 k1 s) l), ?_⟩
    rintro rfl
    exact back x ⟨(zero_le.trans_lt l).ne', target_principal hS (by norm_num) le_rfl k2 s l⟩

/-! ### The statement "there are places" -/

/-- `g` gives places below `β`, those outside `P` with their sums above `u`. -/
def GT (S T : Rows) (η : ι → O) (tm : ι → List ι) (P : ι → Prop) (u β : O) (g : ι → O) : Prop :=
  Ab (fun i => Ind (η i)) g ∧ ∀ x, hat tm g x < β ∧ ((¬ P x → u < hat tm g x) ∧
    ∀ i, Ind (η i) ∧ i < x → ∀ k : Fin 2, T (k.val + 1) (η i) (η x) → S (k.val + 1) (g i) (hat tm g x))

lemma sg_GT {n' : Type} (P : ι → Prop) (e : ι → n') (d : n') :
    Sg S 2 1 n' fun β v => GT S T η tm P (v d) β fun i => v (e i) := by
  refine (sg_ab _ _).up.and (Sg.all fun x => ?_)
  refine (Sg.sum ((tm x).map e) (F := fun _ v => (¬ P x → v (.inl d) < v (.inr ())) ∧ ∀ i, Ind (η i) ∧ i < x → ∀ k : Fin 2,
    T (k.val + 1) (η i) (η x) → S (k.val + 1) (v (.inl (e i))) (v (.inr ()))) ?_).congr fun β v _ _ => ?_
  · exact ((Sg.imp _ fun _ => Sg.lt _ _).and (Sg.all fun i => Sg.imp _ fun _ => Sg.all fun k => Sg.imp _ fun _ =>
      Sg.row (by omega) _ _)).up
  · simp only [hat, List.map_map]; exact Iff.rfl

/-- Given places on `P`, others elsewhere. -/
noncomputable def mx (P : ι → Prop) (v w : ι → O) (i : ι) : O := if P i then v i else w i

omit [LinearOrder ι] [Fintype ι] in
lemma mx_eq (P : ι → Prop) {n' : Type} (v : n' → O) (e e' : ι → n') :
    (fun i => v (if P i then e i else e' i)) = mx P (fun i => v (e i)) fun i => v (e' i) := by
  funext i; unfold mx; split <;> rfl

lemma sg_ex (P : ι → Prop) : Sg S 2 1 (ι ⊕ Unit) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
    GT S T η tm P (v (.inr ())) β (mx P (fun i => v (.inl i)) w) := by
  refine (Sg.ex (κ := ι) (F := fun β v => GT S T η tm P (v (.inl (.inr ()))) β
    (mx P (fun i => v (.inl (.inl i))) fun i => v (.inr i))) ?_).congr fun β v _ _ => Iff.rfl
  have := sg_GT (S := S) (T := T) (η := η) (tm := tm) P (fun i => if P i then (.inl (.inl i) : (ι ⊕ Unit) ⊕ ι) else .inr i) (.inl (.inr ()))
  simpa only [mx_eq] using this

lemma sg_ex_mark (P lk : ι → Prop) : Sg S 2 2 (ι ⊕ Unit) fun β v => ∃ w : ι → O, (∀ j, w j < β) ∧
    (GT S T η tm P (v (.inr ())) β (mx P (fun i => v (.inl i)) w) ∧
      ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < β) → w i < z () → S 1 (w i) (z ())) := by
  refine (Sg.ex (κ := ι) (F := fun β v => GT S T η tm P (v (.inl (.inr ()))) β
    (mx P (fun i => v (.inl (.inl i))) fun i => v (.inr i)) ∧
      ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < β) → v (.inr i) < z () → S 1 (v (.inr i)) (z ())) ?_).congr fun β v _ _ => Iff.rfl
  have := sg_GT (S := S) (T := T) (η := η) (tm := tm) P (fun i => if P i then (.inl (.inl i) : (ι ⊕ Unit) ⊕ ι) else .inr i) (.inl (.inr ()))
  refine Sg.and (Sg.up ?_) (Sg.of_pg (pg_link (by norm_num) lk Sum.inr))
  simpa only [mx_eq] using this

end Frame

/-! ### Clause 1 -/

/-- Copies downwards; with the marks `y ≤₁ b` if `a ≤₂ b`. -/
theorem rf_of_row (hS : presents (· ≤ 2) true S) {m : Prop} (s1 : S 1 a b) (s2 : m → S 2 a b) : Rf m S a b := by
  have ab := presented_row_le hS (show 1 ≤ 2 by norm_num) s1
  refine ⟨ab, fun X Y hX hY hc => ?_⟩
  rcases ab.eq_or_lt with rfl | ab
  · exact ⟨id, cov_id _, fun _ _ => rfl, fun y hy => absurd (hY y hy).2 (hY y hy).1.not_gt⟩
  have a0 : 0 < a := pos_iff_ne_zero.2 (principal_of_row hS (by norm_num) s1 ab).1
  have la : Order.IsSuccLimit a := strict_row_source_isLimit hS one_pos (by norm_num) ab s1
  obtain ⟨η, tm, F⟩ := exists_fin_frame hc
  let P : Fin (X ∪ Y).card → Prop := fun i => η i < a
  let v : Fin (X ∪ Y).card ⊕ Unit → O := Sum.elim (fun i => if η i < a then η i else 0) fun _ => 0
  let lk : Fin (X ∪ Y).card → Prop := fun i => m ∧ a ≤ η i ∧ S 1 (η i) b
  have hv : ∀ i, v i < a := by
    rintro (i | i)
    · simp only [v, Sum.elim_inl]; split <;> assumption
    · exact a0
  have lb : ∀ i, η i < b := fun i => by
    rcases Finset.mem_union.1 (F.mem i) with q | q
    · exact (hX _ q).trans ab
    · exact (hY _ q).2
  have emx : mx P (fun i => v (.inl i)) η = η := by
    funext i; by_cases q : η i < a <;> simp [mx, P, v, q]
  have top : GT S S η tm P (v (.inr ())) b (mx P (fun i => v (.inl i)) η) := by
    rw [emx]
    have e : ∀ x, hat tm η x = η x := F.sum
    refine ⟨F.ab, fun x => ⟨by rw [e]; exact lb x, fun q => by rw [e]; exact a0.trans_le (not_lt.1 q), fun i _ k r => by rw [e]; exact r⟩⟩
  have down : ∃ w : Fin (X ∪ Y).card → O, (∀ j, w j < a) ∧ (GT S S η tm P (v (.inr ())) a (mx P (fun i => v (.inl i)) w) ∧
      ∀ i, lk i → ∀ z : Unit → O, (∀ j, z j < a) → w i < z () → S 1 (w i) (z ())) := by
    by_cases hm : m
    · refine (Sg.transfer hS (by norm_num) le_rfl (sg_ex_mark (S := S) (T := S) (η := η) (tm := tm) P lk) a0 (s2 hm) hv).2
        ⟨η, lb, top, fun i hi z hz l => rowOne_between hS (by norm_num) l.le (hz ()).le hi.2.2⟩
    · obtain ⟨w, h1, h2⟩ := (Sg.transfer hS le_rfl (by norm_num) (sg_ex (S := S) (T := S) (η := η) (tm := tm) P) a0 s1 hv).2 ⟨η, lb, top⟩
      exact ⟨w, h1, h2, fun i hi => absurd hi.1 hm⟩
  obtain ⟨w, hw, g, mk⟩ := down
  set G := mx P (fun i => v (.inl i)) w with hGd
  have GP : ∀ i, η i < a → G i = η i := fun i q => by simp [hGd, mx, P, v, q]
  have GN : ∀ i, ¬ η i < a → G i = w i := fun i q => by simp [hGd, mx, P, q]
  have cd := cond hS F (T := S) (acov_zero (cov_id _)) (fun _ _ _ _ _ _ _ r => r)
  obtain ⟨h, c, r, eh⟩ := build hS F (T := S) g.1 cd fun i x k ix k1 k2 r => by
    have := (g.2 x).2.2 i ⟨((cd i x k k1 k2 r).2 ix).1, ix⟩ ⟨k - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega] at this
    exact this r
  have hle : ∀ i, h (η i) < a := fun i => by
    rw [eh]; exact (hat_le_hat fun t ht => lead_le (g.1 t (F.ind i t ht)).1.ne').trans_lt (g.2 i).1
  have hid : ∀ i, η i < a → h (η i) = η i := fun i q => by
    rw [eh, ← F.sum i]; unfold hat; congr 1
    refine List.map_congr_left fun t ht => ?_
    have qt : η t < a := (F.inc.monotone (F.tm_le ht)).trans_lt q
    rw [GP t qt]; exact lead_ind (F.ind i t ht)
  have hidX : ∀ x ∈ X, h x = x := fun x hx => by
    obtain ⟨i, rfl⟩ := (F.rng x).1 (Finset.mem_union_left _ hx)
    exact hid i (hX _ hx)
  refine ⟨h, acov_two c r, hidX, fun y hy => ⟨fun x hx => ?_, ?_, fun hm s => ?_⟩⟩
  · have := c.mono x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy) ((hX x hx).trans_le (hY y hy).1)
    rwa [hidX x hx] at this
  · obtain ⟨i, rfl⟩ := (F.rng y).1 (Finset.mem_union_right _ hy)
    exact hle i
  · obtain ⟨i, rfl⟩ := (F.rng y).1 (Finset.mem_union_right _ hy)
    have ia := (hY _ hy).1
    have pi : Ind (η i) := principal_of_row hS (by norm_num) s (hY _ hy).2
    have s' : S 1 (w i) a := rowOne_of_cofinal hS (by norm_num) (hw i) fun z hz =>
      ⟨Order.succ (max z (w i)), (le_max_left _ _).trans_lt (Order.lt_succ _), la.succ_lt (max_lt hz (hw i)),
        mk i ⟨hm, ia, s⟩ (fun _ => Order.succ (max z (w i))) (fun _ => la.succ_lt (max_lt hz (hw i)))
          ((le_max_right _ _).trans_lt (Order.lt_succ _))⟩
    rw [eh, F.hat_ind pi, GN i ia.not_gt, lead_ind (principal_of_row hS (by norm_num) s' (hw i))]
    exact s'

/-! ### Clause 2 -/

/-- Between `δ < b` and `b` there is an indecomposable point, if `a <₂ b`. -/
lemma exists_ind (hS : presents (· ≤ 2) true S) (s2 : S 2 a b) (ab : a < b) : ∀ δ < b, ∃ q, δ < q ∧ q < b ∧ Ind q := by
  have s1 : S 1 a b := presented_row_down hS (by norm_num) (by norm_num) one_le_two s2
  have pa : Ind a := principal_of_row hS (by norm_num) s1 ab
  have a0 : 0 < a := pos_iff_ne_zero.2 pa.1
  let E : Stmt Unit := fun β v => ∃ p : Unit → O, (∀ j, p j < β) ∧ (v () + p () = p () ∧ ¬ p () + p () = p ())
  have sE : Sg S 2 1 Unit E := by
    refine (Sg.ex (κ := Unit) (F := fun _ v => v (.inl ()) + v (.inr ()) = v (.inr ()) ∧ ¬ v (.inr ()) + v (.inr ()) = v (.inr ()))
      ?_).congr fun β v _ _ => Iff.rfl
    exact ((Sg.add _ _ _).and (Sg.add _ _ _).zero_not).up
  have low : ∀ v : Unit → O, (∀ j, v j < a) → E a v := fun v hv =>
    (Sg.transfer hS le_rfl (by norm_num) sE a0 s1 hv).2 ⟨fun _ => a, fun _ => ab, pa.absorb (hv ()), by simpa using pa.1⟩
  have pg : Pg S 2 2 Empty fun β _ => ∀ u : Unit → O, (∀ j, u j < β) → E β u := by
    refine (Pg.all_of_sg (κ := Unit) (F := fun β v => E β (v ∘ Sum.inr)) (sE.reindex Sum.inr)).congr fun β v _ _ => Iff.rfl
  have up := (Pg.transfer hS (by norm_num) le_rfl pg a0 s2 (v := Empty.elim) (fun j => j.elim)).1 low
  intro δ hδ
  obtain ⟨p, hp, e, n0⟩ := up (fun _ => δ) (fun _ => hδ)
  have p0 : p () ≠ 0 := fun e => n0 (by rw [e]; simp)
  exact ⟨lead (p ()), lt_lead p0 e, (lead_le p0).trans_lt (hp ()), ind_lead⟩

/-- Copies upwards. -/
theorem up_of_row (hS : presents (· ≤ 2) true S) (s2 : S 2 a b) : Up S a b := by
  intro X Z T hX hZ cof
  rcases (presented_row_le hS le_rfl s2).eq_or_lt with rfl | ab
  · exact cof
  have s1 : S 1 a b := presented_row_down hS (by norm_num) (by norm_num) one_le_two s2
  have a0 : 0 < a := pos_iff_ne_zero.2 (principal_of_row hS (by norm_num) s1 ab).1
  obtain ⟨η, tm, F⟩ := exists_fin_frame hZ
  -- coverings with the points outside `X` above `δ`
  let Good : O → (O → O) → Prop := fun δ h => ACov S 0 Z h ∧ (∀ x ∈ Z, ∀ y ∈ Z, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → S k (h x) (h y)) ∧
    (∀ z ∈ Z, h z < a) ∧ (∀ z ∈ Z, h z ∉ X → δ < h z) ∧ ∀ x ∈ X, ∃ z ∈ Z, h z = x
  have good : ∀ δ < a, ∃ h, Good δ h := fun δ hδ => by
    obtain ⟨Y, h1, h2, h3⟩ := cof δ hδ
    obtain ⟨h, c, e, r⟩ := (covers_iff hZ).1 ⟨h2, h3⟩
    have mem : ∀ z ∈ Z, h z ∈ X ∪ Y := fun z hz => e ▸ Finset.mem_image_of_mem h hz
    refine ⟨h, c, r, fun z hz => ?_, fun z hz hn => (h1 _ ((Finset.mem_union.1 (mem z hz)).resolve_left hn)).1, fun x hx => ?_⟩
    · rcases Finset.mem_union.1 (mem z hz) with q | q
      · exact hX _ q
      · exact (h1 _ q).2
    · have : x ∈ Z.image h := e ▸ Finset.mem_union_left _ hx
      obtain ⟨z, hz, ez⟩ := Finset.mem_image.1 this
      exact ⟨z, hz, ez⟩
  -- one trace on `X` occurs above every `δ`
  let tr : (O → O) → Fin Z.card → Option X := fun h i => if q : h (η i) ∈ X then some ⟨_, q⟩ else none
  have tr1 : ∀ {h h' i}, tr h = tr h' → (h (η i) ∈ X ↔ h' (η i) ∈ X) ∧ (h (η i) ∈ X → h (η i) = h' (η i)) := fun {h h' i} e => by
    have e := congrFun e i
    by_cases q : h (η i) ∈ X <;> by_cases q' : h' (η i) ∈ X <;> simp only [tr, q, q', dif_pos, dif_neg, not_false_eq_true] at e
    · exact ⟨by simp [q, q'], fun _ => congrArg Subtype.val (Option.some.inj e)⟩
    · cases e
    · cases e
    · exact ⟨by simp [q, q'], fun h => absurd h q⟩
  obtain ⟨t, ht⟩ : ∃ t, ∀ δ < a, ∃ h, Good δ h ∧ tr h = t := by
    by_contra no
    push Not at no
    choose d d1 d2 using no
    obtain ⟨h, gh⟩ := good (Finset.univ.sup d) ((Finset.sup_lt_iff a0).2 fun t _ => d1 t)
    refine d2 (tr h) h ⟨gh.1, gh.2.1, gh.2.2.1, fun z hz hn => ?_, gh.2.2.2.2⟩ rfl
    exact (Finset.le_sup (f := d) (Finset.mem_univ _)).trans_lt (gh.2.2.2.1 z hz hn)
  have hs : X.sup id < a := (Finset.sup_lt_iff a0).2 hX
  obtain ⟨h₀, ⟨c₀, r₀, l₀, u₀, o₀⟩, t₀⟩ := ht _ hs
  let P : Fin Z.card → Prop := fun i => h₀ (η i) ∈ X
  have Pdown : ∀ i j, i ≤ j → P j → P i := fun i j ij pj => by
    by_contra pi
    have h1 := u₀ _ (F.mem i) pi
    have h2 : h₀ (η j) ≤ X.sup id := Finset.le_sup (f := id) pj
    have h3 : h₀ (η i) ≤ h₀ (η j) := by
      rcases ij.eq_or_lt with rfl | ij
      · exact le_rfl
      · exact (c₀.mono _ (F.mem i) _ (F.mem j) (F.inc ij)).le
    exact (h1.trans_le (h3.trans h2)).false
  let v : Fin Z.card → O := fun i => if P i then h₀ (η i) else 0
  have hv : ∀ i, v i < a := fun i => by
    dsimp only [v]; split
    · exact hX _ ‹_›
    · exact a0
  let E : Stmt (Fin Z.card ⊕ Unit) := fun β v => ∃ w : Fin Z.card → O, (∀ j, w j < β) ∧
    GT S T η tm P (v (.inr ())) β (mx P (fun i => v (.inl i)) w)
  have low : ∀ u : Unit → O, (∀ j, u j < a) → E a (Sum.elim v u) := fun u hu => by
    obtain ⟨h, ⟨c, r, l, ub, -⟩, th⟩ := ht (u ()) (hu ())
    have e : mx P v (fun i => h (η i)) = fun i => h (η i) := by
      funext i; unfold mx; split
      · rename_i q
        have := (tr1 (i := i) (t₀.trans th.symm)).2 q
        simp only [v, if_pos q]; exact this
      · rfl
    refine ⟨fun i => h (η i), fun i => l _ (F.mem i), ?_⟩
    show GT S T η tm P (u ()) a (mx P v fun i => h (η i))
    rw [e]
    refine ⟨F.cov_ab c, fun x => ?_⟩
    rw [← F.cov_eq c x]
    exact ⟨l _ (F.mem x), fun q => ub _ (F.mem x) fun q' => q ((tr1 (i := x) (t₀.trans th.symm)).1.2 q'),
      fun i _ k t => r _ (F.mem i) _ (F.mem x) _ (by omega) (by omega) t⟩
  have pg : Pg S 2 2 (Fin Z.card) fun β v => ∀ u : Unit → O, (∀ j, u j < β) → E β (Sum.elim v u) :=
    Pg.all_of_sg (sg_ex P)
  have up := (Pg.transfer hS (by norm_num) le_rfl pg a0 s2 hv).1 low
  intro δ hδ
  obtain ⟨q, q1, q2, hq⟩ := exists_ind hS s2 ab δ hδ
  obtain ⟨w, hw, g⟩ := up (fun _ => q) (fun _ => q2)
  change GT S T η tm P q b (mx P v w) at g
  have cd := cond hS F c₀ r₀
  obtain ⟨h, c, r, eh⟩ := build hS F g.1 cd fun i x k ix k1 k2 r => by
    have := (g.2 x).2.2 i ⟨((cd i x k k1 k2 r).2 ix).1, ix⟩ ⟨k - 1, by omega⟩
    simp only [show k - 1 + 1 = k by omega] at this
    exact this r
  have hP : ∀ i, P i → h (η i) = h₀ (η i) := fun i pi => by
    rw [eh, F.cov_eq c₀ i]; unfold hat; congr 1
    refine List.map_congr_left fun t ht => ?_
    have pt := Pdown t i (F.tm_le ht) pi
    simp only [mx, if_pos pt, v]
    exact lead_ind (c₀.ind _ (F.mem t) (F.ind i t ht))
  have hN : ∀ i, ¬ P i → δ < h (η i) ∧ h (η i) < b := fun i pi => by
    rw [eh]
    exact ⟨q1.trans_le (le_sum_lead _ hq _ ((g.2 i).2.1 pi).le),
      (hat_le_hat fun t ht => lead_le (g.1 t (F.ind i t ht)).1.ne').trans_lt (g.2 i).1⟩
  let Y : Finset O := (Finset.univ.filter fun i => ¬ P i).image fun i => h (η i)
  have e : Z.image h = X ∪ Y := by
    ext z
    simp only [Finset.mem_image, Finset.mem_union, Y, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, rfl⟩ := (F.rng x).1 hx
      by_cases pi : P i
      · left; rw [hP i pi]; exact pi
      · exact .inr ⟨i, pi, rfl⟩
    · rintro (hz | ⟨i, -, rfl⟩)
      · obtain ⟨x, hx, rfl⟩ := o₀ z hz
        obtain ⟨i, rfl⟩ := (F.rng x).1 hx
        exact ⟨_, hx, hP i hz⟩
      · exact ⟨_, F.mem i, rfl⟩
  refine ⟨Y, fun y hy => ?_, (covers_iff hZ).2 ⟨h, c, e, r⟩⟩
  simp only [Finset.mem_image, Y, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  obtain ⟨i, pi, rfl⟩ := hy
  exact hN i pi

/-! ### The hypotheses of the categoricity theorem -/

/-- **`a ≤₁ b` implies `a ∞₁ b`.** -/
theorem inf₁_of_row (hS : presents (· ≤ 2) true S) (s : S 1 a b) : Inf₁ S a b := inf₁_iff.2 (rf_of_row hS s False.elim)

/-- **`a ≤₂ b` implies `a ∞₂ b`.** -/
theorem inf₂_of_row (hS : presents (· ≤ 2) true S) (s : S 2 a b) : Inf₂ S a b :=
  inf₂_iff.2 ⟨rf_of_row hS (presented_row_down hS (by norm_num) (by norm_num) one_le_two s) fun _ => s, up_of_row hS s⟩

/-- Hypotheses (a) to (c) of the categoricity theorem and long chains (Corollary 0.8). Hypothesis (d), that the arithmetic part is an initial segment
of the ordinals with their sums, holds because `S` is a pair of relations on the ordinals. -/
structure Hyp (S : Rows) : Prop where
  inf₁ : ∀ a b, S 1 a b → Inf₁ S a b
  inf₂ : ∀ a b, S 2 a b → Inf₂ S a b
  sub₂ : ∀ a b, S 2 a b → S 1 a b
  sub₁ : ∀ a b, S 1 a b → a ≤ b
  rfl' : ∀ k, 1 ≤ k → k ≤ 2 → ∀ a, S k a a
  trans' : ∀ k, 1 ≤ k → k ≤ 2 → ∀ a b c, S k a b → S k b c → S k a c
  resp₁ : ∀ a b c, a ≤ b → b ≤ c → S 1 a c → S 1 a b
  resp₂ : ∀ a b c, S 1 a b → S 1 b c → S 2 a c → S 2 a b
  chains : ∀ L : ℕ, ∃ g : ℕ → O, ∀ i j, i < j → j ≤ L → g i < g j ∧ S 2 (g i) (g j)

/-- **The elementary relations satisfy the hypotheses of the categoricity theorem.** -/
theorem hyp_of_presents (hS : presents (· ≤ 2) true S) : Hyp S where
  inf₁ _ _ := inf₁_of_row hS
  inf₂ _ _ := inf₂_of_row hS
  sub₂ _ _ := presented_row_down hS (by norm_num) (by norm_num) one_le_two
  sub₁ _ _ := presented_row_le hS (by norm_num)
  rfl' _ h1 h2 a := RnHardWall.rows_refl_of_allowed hS h1 h2 a
  trans' _ _ h2 _ _ _ := presented_row_trans hS h2
  resp₁ _ _ _ := rowOne_between hS (by norm_num)
  resp₂ _ _ _ h1 h2 h := row_respects_previous hS (by norm_num) (by norm_num) (presented_row_le hS (by norm_num) h1) h h2
  chains L := by
    obtain ⟨g, hg⟩ := PatMat.Add.exists_chain hS L
    exact ⟨g, fun i j ij jL => ⟨(hg i j ij jL).1, (hg i j ij jL).2 2 one_le_two le_rfl⟩⟩

/-- The case of `canonicalCoreType 2 true`. -/
theorem hyp_canon : Hyp (Proofs.N27.canon (· ≤ 2) true) := hyp_of_presents (Proofs.N27.presents_canon _ _)

#print axioms hyp_canon

end LogicUnity.CrossRepo.RoadCarlson
