import LogicUnity.CrossRepo.RoadMixedRowsCopy

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 9: the theorems for the canonical codes

**`read_code`** (Lemma S): the reader finds in a canonical code the forest of its expression. **`not_before`** (Theorem 1): U ⊑ V excludes V ≺ U. **`rcov_wqo`** (Theorem 2): the canonical codes
are well-quasi-ordered by ⊑. No hypothesis is left; everything is on ℕ.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRows
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.TapeText
open Diagram (fill)
open Frt

section
variable {La : Pat} {o d : ℕ} {R : ℕ → Pat}
theorem app_split : ∀ (u : Word) (xs : List ℕ), ∃ ys : List ℕ, ys.length = u.length ∧ ys.sum = (TapeText.app La o d R xs u).length ∧
    ∀ v, TapeText.app La o d R xs (u ++ v) = TapeText.app La o d R xs u ++ TapeText.app La o d R (xs ++ ys) v
  | [], xs => ⟨[], rfl, rfl, fun v => by simp [TapeText.app]⟩
  | i :: u, xs => by
    generalize hr : (if i < d then up o xs.sum (TapeText.dbl (R i) La o) else [node (o + (xs.take (i - d)).sum) (o + xs.sum)]) = r
    have e : ∀ w, TapeText.app La o d R xs (i :: w) = r ++ TapeText.app La o d R (xs ++ [r.length]) w := fun w => by rw [TapeText.app, hr]
    obtain ⟨ys, a, b, c⟩ := app_split u (xs ++ [r.length])
    exact ⟨r.length :: ys, by simp [a], by rw [e]; simp [b], fun v => by rw [List.cons_append, e, e, c]; simp⟩
/-- The rows of the links of a block. -/
theorem abs_links (xs : List ℕ) (r : ℕ) : ∀ (z : Word) (k : ℕ), (∀ i (h : i < z.length), z[i] < 3 + k + i) →
    abs (o + xs.sum + r + k) (TapeText.app La o d R (xs ++ [r] ++ List.replicate k 1) (z.map fun p => sh d xs.length (target d p))) = lw (o + xs.sum) (o + xs.sum + r) z
  | [], _, _ => rfl
  | p :: z, k, h => by
    have hp : p < 3 + k := h 0 (by simp)
    have ih := abs_links xs r z (k+1) (fun i l => by have := h (i+1) (by simpa using l); simp only [List.getElem_cons_succ] at this; omega)
    have l : ¬ sh d xs.length (target d p) < d := by unfold sh target; split_ifs <;> omega
    rw [List.map_cons, TapeText.app]
    simp only [if_neg l]
    rw [List.cons_append, List.nil_append, abs_node, List.length_singleton, List.append_assoc (xs ++ [r]), ← List.replicate_succ']
    rw [show o + xs.sum + r + k + 1 = o + xs.sum + r + (k+1) by omega, ih, lw, lw, List.map_cons]
    congr 3
    unfold sh target
    by_cases c : p < 3
    · rw [if_pos c, if_pos c, if_neg (by omega), show d + xs.length - d = xs.length by omega, List.append_assoc, List.take_left']
      rfl
    · obtain ⟨t, rfl⟩ : ∃ t, p = 3 + t := ⟨p - 3, by omega⟩
      rw [if_neg c, if_neg c, if_neg (by omega), show d + 1 + (3 + t - 3) + xs.length - d = (xs ++ [r]).length + t by simp; omega, List.take_length_add_append, List.take_replicate, show min t k = t by omega]
      simp; omega

variable {P Q : Pat} {a b : Expr} (hP : Is P a) (hQ : Is Q b) {j : ℕ} (hLa : La = L (T j) P Q o) (ho : 4 < o)
include hP hQ hLa ho
/-- The rows of a block up to its links. -/
theorem abs_block {V : Pat} {u : Expr} (hV : Is V u) (W : ℕ) : abs (o + W) (up o W (TapeText.dbl V La o)) =
    (((.k, 4, 3) :: pk (ct a) (ct b) (sz a) 3 (o+W) j) ++ (.n, o+W, 0) :: ct u (o+W) (o+W+(8 + 6 * j + sz a + sz b)) : List Tr).map ab := by
  have H := hm_up (o := o) (W := W) (by omega)
  have l : La.length = 8 + 6 * j + sz a + sz b := by rw [hLa, L_len hP hQ]
  have c := hV.copy (l := .n) (hm_rel (c := o - 3) (d := o - 4 + La.length)) rfl
  rw [rel_3 (by omega) (by omega) rfl, show 4 + (o - 4 + La.length) = o + La.length by omega] at c
  have e : abs o (TapeText.dbl V La o) = (((.k, 4, 3) :: pk (ct a) (ct b) (sz a) 3 o j) ++ (.n, o, 0) :: ct u o (o + (8 + 6 * j + sz a + sz b)) : List Tr).map ab := by
    rw [TapeText.dbl, abs_app, c, l, List.map_append, hLa, abs_L hP hQ ho j (l := .k) rfl]
  show abs (o + W) (ren (fun x => if x < o then x else x + W) _) = _
  rw [abs_ren H _ o le_rfl, e, mp_ab]
  congr 1
  simp only [List.map_append, List.map_cons, mt_pk H (mt_ct H a) (mt_ct H b) _ 3 o j le_rfl, mt_ct H u o (o + (8 + 6 * j + sz a + sz b)) (by omega), mt, if_pos (show 3 < o by omega), if_pos ho,
    if_neg (show ¬ o < o by omega), if_pos (show 0 < o by omega), show o + (8 + 6 * j + sz a + sz b) + W = o + W + (8 + 6 * j + sz a + sz b) by omega]
theorem abs_blocks {k : ℕ} : ∀ (s : Cnf) (i : ℕ) (xs : List ℕ), PrintableSum k s → i + s.length ≤ d → (∀ t u f, s[t]? = some (some u, f) → Is (R (i+t)) u) →
    abs (o + xs.sum) (TapeText.app La o d R xs ((digits d i s).map (sh d xs.length))) = (bk (ct a) (ct b) (sz a) (8 + 6 * j + sz a + sz b) j s 3 4 (o + xs.sum)).map ab
  | [], _, _, _, _, _ => by simp [digits, TapeText.app, abs, bk]
  | (none, _) :: _, _, _, hp, _, _ => by simp [PrintableSum] at hp
  | (some u, f) :: s, i, xs, hp, hi, hR => by
    simp only [PrintableSum] at hp
    simp only [List.length_cons] at hi
    have hu := hR 0 u f rfl
    rw [Nat.add_zero] at hu
    have w : (digits d i ((some u, f) :: s)).map (sh d xs.length) = i :: ((powerWord f.val).map (fun p => sh d xs.length (target d p)) ++ (digits d (i+1) s).map (sh d (xs.length + (1 + fsz (lk f.val))))) := by
      have l : (powerWord f.val).length = fsz (lk f.val) := by rw [← wd_lk, wd_len]
      simp only [digits, plus, digit, term, List.map_append, List.map_cons, List.map_map, List.cons_append, List.length_cons, List.length_map, l]
      refine congrArg₂ _ (by simp [sh]; omega) (congrArg₂ _ rfl ?_)
      apply List.map_congr_left; intro x _
      simp only [Function.comp, sh]; split_ifs <;> omega
    have B := abs_block hP hQ hLa ho hu xs.sum
    have Bl := congrArg List.length B
    simp only [abs_len, List.length_map, List.length_append, List.length_cons, ct_len, pk_len (ct_len a) (ct_len b)] at Bl
    have K := abs_links (La := La) (o := o) (d := d) (R := R) xs (up o xs.sum (TapeText.dbl (R i) La o)).length (powerWord f.val) 0 (fun t h => by
      have := (powerWord_val f.val).ok t h; omega)
    simp only [List.replicate_zero, List.append_nil, Nat.add_zero] at K
    have Kl := congrArg List.length K
    rw [abs_len] at Kl
    simp only [lw, List.length_map] at Kl
    obtain ⟨ys, y₁, y₂, y₃⟩ := app_split (La := La) (o := o) (d := d) (R := R) ((powerWord f.val).map (fun p => sh d xs.length (target d p))) (xs ++ [(up o xs.sum (TapeText.dbl (R i) La o)).length])
    have l : (powerWord f.val).length = fsz (lk f.val) := by rw [← wd_lk, wd_len]
    rw [Kl, l] at y₂
    rw [List.length_map, l] at y₁
    have ih := abs_blocks s (i+1) (xs ++ [(up o xs.sum (TapeText.dbl (R i) La o)).length] ++ ys) hp.2 (by omega) (fun t u f h => by
      have := hR (t+1) u f (by simpa using h); rwa [show i + 1 + t = i + (t+1) by omega])
    simp only [List.length_append, List.length_singleton, List.sum_append, List.sum_singleton, y₁, y₂] at ih
    rw [w, TapeText.app]
    simp only [if_pos (show i < d by omega)]
    rw [y₃, abs_app, abs_app, B, K, Kl, l, Bl, ← wd_lk, lw_wd]
    rw [show xs.length + (1 + fsz (lk f.val)) = xs.length + 1 + fsz (lk f.val) by omega]
    rw [Bl] at ih
    rw [show o + xs.sum + ((7 + 6 * j + sz a + sz b + 1) + (sz u + 1)) + fsz (lk f.val) = o + (xs.sum + (7 + 6 * j + sz a + sz b + 1 + (sz u + 1)) + fsz (lk f.val)) by omega, ih]
    simp only [bk, List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rw [show o + (xs.sum + (7 + 6 * j + sz a + sz b + 1 + (sz u + 1)) + fsz (lk f.val)) = o + xs.sum + (8 + 6 * j + sz a + sz b + (1 + sz u + fsz (lk f.val))) by omega,
      show o + xs.sum + (7 + 6 * j + sz a + sz b + 1 + (sz u + 1)) = o + xs.sum + (8 + 6 * j + sz a + sz b) + 1 + sz u by omega]
end

theorem raises_rows (p : Mixed) : ∀ (m k : ℕ), (raises p m).rows (itr k) = p.rows (itr (k+m))
  | 0, _ => rfl
  | m+1, k => by
    rw [raises, (rows_t (itr k) p p (raises p m) 0 (fun _ => p) []).2.1]
    show (raises p m).rows (itr (k+1)) = _
    rw [raises_rows p m (k+1), show k + 1 + m = k + (m+1) by omega]
theorem itr_T (j : ℕ) (p : Mixed) : p.rows (itr j) = p.rows (T j) := rows_agree _ _ (fun i h => T_t j i (by omega)) p
mutual
  /-- **The rows of a printed expression are the described ones.** -/
  theorem rows_abs : ∀ (e : Expr) (k : ℕ), Printable k e → Is ((realize k e).rows (itr k)) e
    | .seed, k, _ => by
      rw [realize, (rows_t (itr k) .seed .seed .seed 0 (fun _ => .seed) []).1, F_t]
      simp [Is, abs, shp, fe, nam, ct, ab, shl]
    | .move j a b s, k, hp => by
      simp only [Printable] at hp
      have hP := rows_abs a j hp.2.1
      have hQ := rows_abs b j hp.2.2.1
      have hK := rows_kid s j hp.2.2.2
      rw [itr_T] at hP hQ
      rw [realize, raises_rows, show k + (j - k) = j by omega, itr_T, (rows_t (T j) (realize j a) (realize j b) .seed s.length (fun k => realizeKid j s k.val) (digits s.length 0 s)).2.2]
      generalize hP' : (realize j a).rows (T j) = P at hP
      generalize hQ' : (realize j b).rows (T j) = Q at hQ
      simp only [slot_t, List.length_append, hP.len, L_len hP hQ]
      have A := abs_L hP hQ (m := 1 + sz a + 4) (by omega) j (l := .a) rfl
      have B := abs_blocks (j := j) (d := s.length) (R := fill [] (fun i : Fin s.length => (realizeKid j s i.val).rows (T j))) hP hQ (o := 1 + sz a + (8 + 6 * j + sz a + sz b) + 4) rfl (by omega) s 0 [] hp.2.2.2 (by omega) (by
        intro t u f h
        have l : t < s.length := by by_contra c; rw [List.getElem?_eq_none (by omega)] at h; cases h
        have := hK t u f h
        rw [itr_T] at this
        simpa [fill, l] using this)
      simp only [List.length_nil, List.sum_nil, Nat.add_zero, show sh s.length 0 = id by funext x; simp [sh], List.map_id] at B
      rw [Is, abs_app, abs_app, hP.len, List.length_append, hP.len, L_len hP hQ, show 4 + (1 + sz a) = 1 + sz a + 4 by omega, A,
        show 4 + (1 + sz a + (8 + 6 * j + sz a + sz b)) = 1 + sz a + (8 + 6 * j + sz a + sz b) + 4 by omega, B, hP]
      simp only [ct, List.map_append, List.map_cons, List.cons_append, List.append_assoc, show 4 + 1 + sz a = 1 + sz a + 4 by omega, show 1 + sz a + 4 + (8 + 6 * j + sz a + sz b) = 1 + sz a + (8 + 6 * j + sz a + sz b) + 4 by omega]
  theorem rows_kid : ∀ (s : Cnf) (j : ℕ), PrintableSum j s → ∀ t u f, s[t]? = some (some u, f) → Is ((realizeKid j s t).rows (itr j)) u
    | [], _, _, _, _, _, h => by simp at h
    | (none, _) :: _, _, hp, _, _, _, _ => by simp [PrintableSum] at hp
    | (some v, g) :: s, j, hp, t, u, f, h => by
      simp only [PrintableSum] at hp
      cases t with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        rw [realizeKid]; exact rows_abs v j hp.1
      | succ t => rw [realizeKid]; exact rows_kid s j hp.2 t u f (by simpa using h)
end

/-! ### Canonical codes -/

/-- The expression of a canonical code. -/
def ex (u : QiCode) : Expr := form (Parse.source (epsStep 5) u.val)
theorem code_legal (u : QiCode) : (Parse.source (epsStep 5) u.val).legal := by
  obtain ⟨p, e, _⟩ := (code_t u.val).mp u.property
  exact LogicUnity.CrossRepo.RoadFiniteProof.Aud.source_legal_free (by unfold RoadFiniteProof.Reduce.Recognized; rw [e]; rfl)
theorem ex_printable (u : QiCode) : Printable 0 (ex u) := form_printable (code_legal u)
theorem ex_sorted (u : QiCode) : GeminiFiniteProofL2.HereditarilySorted (ex u) := GeminiFiniteProofL2.tidy_hsorted L1 (GeminiFiniteProofL2.toExpr_hsorted L1 _ 0)
theorem ex_good (u : QiCode) : Good (ex u) := good_of (ex_printable u) (ex_sorted u) (RoadFiniteProof.Aud.tidy_red _)
theorem before_ex (u v : QiCode) : before u v ↔ cmpExpr (ex u) (ex v) = .lt := by
  have e : ∀ u : QiCode, (unpack u).toExpr 0 = ex u := fun u =>
    RoadFiniteProof.Aud.realize_toExpr_free (ex_printable u) (GeminiFiniteProofWired.hsorted_to_heredPairwise (ex_sorted u))
  show cmpExpr ((unpack u).toExpr 0) ((unpack v).toExpr 0) = .lt ↔ _
  rw [e, e]
/-- **Lemma S.** The kept rows of a canonical code are the forest of its expression. -/
theorem read_code (u : QiCode) : read u.val = fl 0 (.cons .n (cE (ex u)) .nil) := by
  refine read_of (ex_printable u) ?_
  have h : u.val = stem ++ (realize 0 (ex u)).rows (T 0) := by rw [← RoadFiniteProof.Aud.code_eq u, print_t]; rfl
  have k := rows_abs (ex u) 0 (ex_printable u)
  rw [itr_T] at k
  rw [h, show (stem ++ (realize 0 (ex u)).rows (T 0)).drop 3 = (realize 0 (ex u)).rows (T 0) from rfl]
  exact k
/-- ⊑ on canonical codes is the inclusion of the forests. -/
theorem rcov_iff (u v : QiCode) : RCov u.val v.val ↔ Inc true (.cons .n (cE (ex u)) .nil) (.cons .n (cE (ex v)) .nil) := by
  unfold RCov; rw [read_code, read_code]; exact map_iff

/-- **Theorem 1.** For canonical codes U ⊑ V excludes V ≺ U. -/
theorem not_before {u v : QiCode} (h : RCov u.val v.val) : ¬ before v u := by
  rw [before_ex]; intro k
  have : cmpExpr (ex u) (ex v) ≠ .gt := by
    rcases Inc.one ((rcov_iff u v).mp h) with ⟨_, h⟩ | h | h
    · exact le_of_inc (ex_good u) (ex_good v) h
    · rw [(main ((ex v).wt + 1) (ex v) (Nat.lt_succ_self _) (ex_good v)).2 _ _ (ex_good u) h]; simp
    · exact (Inc.not_nil h).elim
  exact this (by rw [L1.skew, k]; rfl)
/-- **Theorem 2.** The canonical codes are well-quasi-ordered by ⊑. -/
theorem rcov_wqo : WellQuasiOrdered fun u v : QiCode => RCov u.val v.val := by
  intro f
  obtain ⟨i, j, l, h⟩ := inc_wqo (fun n => ex (f n)) fun n => ex_printable _
  exact ⟨i, j, l, (rcov_iff _ _).mpr (.mat (by simp [Lab.dir]) h (.nil _ _))⟩
/-- Codes that cover each other are equal. -/
theorem rcov_antisymm {u v : QiCode} (h : RCov u.val v.val) (k : RCov v.val u.val) : u = v := by
  rcases RoadFiniteProof.Aud.before_tri u v with a | a | a
  · exact (not_before k a).elim
  · exact a
  · exact (not_before h a).elim
/-- A cover is an equation or a step upwards. -/
theorem le_of_rcov {u v : QiCode} (h : RCov u.val v.val) : u = v ∨ before u v := by
  rcases RoadFiniteProof.Aud.before_tri u v with a | a | a
  · exact .inr a
  · exact .inl a
  · exact (not_before h a).elim
/-- No sequence of canonical codes descends. -/
theorem no_descent (f : ℕ → QiCode) : ¬ ∀ n, before (f (n+1)) (f n) := by
  intro h
  obtain ⟨i, j, l, k⟩ := rcov_wqo f
  have go : ∀ m, before (f (i+m+1)) (f i) := by
    intro m
    induction m with
    | zero => exact h i
    | succ m ih => exact RoadFiniteProof.Aud.before_trans_free _ _ _ (h (i+m+1)) ih
  obtain ⟨m, rfl⟩ : ∃ m, j = i + m + 1 := ⟨j - i - 1, by omega⟩
  exact not_before k (go m)

end LogicUnity.CrossRepo.MixedRows
