import LogicUnity.CrossRepo.RoadMixedRowsLabel

/-!
# Covering of canonical Mixed tapes by a map of row positions, part 8: the rows of a canonical source are the described ones

`Hm h n δ`: h is strictly monotone, h 0 = 0, and h x = x + δ from n on. All maps in the definition of the rows (`rel`, `up`) are of this kind, so shape, name and first entry of a copied row are the
images (`abs_ren`). **`rows_abs`**: the rows of `realize k e` at the level k have the data of `ct e 3 4`.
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

structure Hm (h : ℕ → ℕ) (n δ : ℕ) : Prop where
  mono : StrictMono h
  zero : h 0 = 0
  far : ∀ x, n ≤ x → h x = x + δ

theorem Hm.weak {h : ℕ → ℕ} {n δ n' : ℕ} (H : Hm h n δ) (l : n ≤ n') : Hm h n' δ := ⟨H.mono, H.zero, fun x a => H.far x (l.trans a)⟩
theorem hm_rel {c d : ℕ} : Hm (rel c d) 4 d := by
  refine ⟨strictMono_nat_of_lt_succ fun n => ?_, by simp [rel], fun x h => ?_⟩
  · unfold rel; split_ifs <;> omega
  · unfold rel; split_ifs <;> omega
theorem hm_up {o W : ℕ} (h : 0 < o) : Hm (fun x => if x < o then x else x + W) o W := by
  refine ⟨strictMono_nat_of_lt_succ fun n => ?_, by simp [h], fun x h => ?_⟩
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem max_map {h : ℕ → ℕ} {n δ a : ℕ} (H : Hm h n δ) (ha : h a = a + δ) : ∀ l : List ℕ,
    ((l.map h).filter (· < a + δ)).foldr max 0 = h ((l.filter (· < a)).foldr max 0)
  | [] => H.zero.symm
  | x :: l => by
    have e : (h x < a + δ) ↔ x < a := by rw [← ha]; exact H.mono.lt_iff_lt
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    by_cases c : x < a
    · rw [if_pos (by simpa using e.mpr c), if_pos (by simpa using c), List.foldr_cons, List.foldr_cons, max_map H ha l]
      exact (H.mono.monotone.map_max).symm
    · rw [if_neg (by simpa using fun d => c (e.mp d)), if_neg (by simpa using c)]
      exact max_map H ha l
section
variable {h : ℕ → ℕ} {n δ : ℕ} (H : Hm h n δ)
include H
theorem fe_ren (r : Row × ℕ) : fe (r.1.map h, r.2) = h (fe r) := by
  unfold fe; rcases r with ⟨_ | ⟨x, l⟩, m⟩
  · exact H.zero.symm
  · rfl
theorem fe_zero (r : Row × ℕ) : fe (r.1.map h, r.2) = 0 ↔ fe r = 0 := by
  rw [fe_ren H]
  constructor
  · intro e; exact H.mono.injective (e.trans H.zero.symm)
  · intro e; rw [e, H.zero]
theorem shp_ren (r : Row × ℕ) : shp (r.1.map h, r.2) = shp r := by
  unfold shp; simp only [fe_zero H, List.length_map]
theorem nam_ren {a : ℕ} (ha : n ≤ a) (r : Row × ℕ) : nam (a + δ) (r.1.map h, r.2) = h (nam a r) := by
  unfold nam; simp only [fe_zero H]
  split
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases r.1[3]? with
    | none => exact H.zero.symm
    | some x => rfl
  · rw [← List.map_take]; exact max_map H (H.far a ha) _
def mp (h : ℕ → ℕ) (r : Shp × ℕ × ℕ) : Shp × ℕ × ℕ := (r.1, h r.2.1, h r.2.2)
theorem abs_ren : ∀ (V : Pat) (a : ℕ), n ≤ a → abs (a + δ) (ren h V) = (abs a V).map (mp h)
  | [], _, _ => rfl
  | r :: V, a, ha => by
    simp only [ren, List.map_cons, abs]
    rw [shp_ren H, nam_ren H ha, fe_ren H]
    have := abs_ren V (a+1) (by omega)
    rw [ren, Nat.add_right_comm] at this
    rw [this]; rfl
end
theorem abs_app : ∀ (V W : Pat) (n : ℕ), abs n (V ++ W) = abs n V ++ abs (n + V.length) W
  | [], _, _ => rfl
  | r :: V, W, n => by simp only [List.cons_append, abs, abs_app V W (n+1), List.length_cons, show n + 1 + V.length = n + (V.length + 1) by omega]
theorem abs_len : ∀ (V : Pat) (n : ℕ), (abs n V).length = V.length
  | [], _ => rfl
  | r :: V, n => by simp [abs, abs_len V]

/-! ### Copies of described rows -/

def mt (h : ℕ → ℕ) (r : Tr) : Tr := (r.1, h r.2.1, h r.2.2)
theorem mp_ab (h : ℕ → ℕ) (L : List Tr) : (L.map ab).map (mp h) = (L.map (mt h)).map ab := by simp [List.map_map, Function.comp_def, mp, ab, mt]
section
variable {h : ℕ → ℕ} {n δ : ℕ} (H : Hm h n δ)
include H
theorem mt_lr : ∀ (F : Frt) (p m : ℕ), n ≤ m → (lr p m F).map (mt h) = lr (h p) (m+δ) F
  | .nil, _, _, _ => rfl
  | .cons _ k r, p, m, l => by
    simp only [lr, List.map_cons, List.map_append, List.cons_append, mt_lr k m (m+1) (by omega), mt_lr r p _ (show n ≤ m+1+fsz k by omega), H.far m l, mt, H.zero,
      show m + 1 + δ = m + δ + 1 by omega, show m + 1 + fsz k + δ = m + δ + 1 + fsz k by omega]
theorem mt_pd (m c : ℕ) : ∀ j, (pd m c j).map (mt h) = pd (h m) (h c) j
  | 0 => by simp [pd, mt, H.zero]
  | j+1 => by simp [pd, mt, H.zero, mt_pd m c j]
/-- What is to be shown for a content: A c m has its rows from the place m+1. -/
def Mt (h : ℕ → ℕ) (n δ : ℕ) (A : ℕ → ℕ → List Tr) : Prop := ∀ c m, n ≤ m → (A c m).map (mt h) = A (h c) (m+δ)
theorem mt_pk {A B : ℕ → ℕ → List Tr} (hA : Mt h n δ A) (hB : Mt h n δ B) (na c m j : ℕ) (l : n ≤ m) : (pk A B na c m j).map (mt h) = pk A B na (h c) (m+δ) j := by
  simp only [pk, List.map_append, List.map_cons, mt_pd H, hA _ (m+6+6*j) (by omega), hB _ (m+7+6*j+na) (by omega), H.far m l, H.far (m+4+6*j) (by omega), H.far (m+2+6*j) (by omega), mt, H.zero,
    show m+4+6*j+δ = m+δ+4+6*j by omega, show m+2+6*j+δ = m+δ+2+6*j by omega, show m+6+6*j+δ = m+δ+6+6*j by omega, show m+7+6*j+na+δ = m+δ+7+6*j+na by omega]
mutual
  theorem mt_ct : ∀ e : Expr, Mt h n δ (ct e)
    | .seed => fun c m l => by
      simp only [ct, List.map_cons, List.map_nil, mt, H.far m l, H.far (m+1) (by omega), H.far (m+2) (by omega), H.zero, show m+1+δ = m+δ+1 by omega, show m+2+δ = m+δ+2 by omega]
    | .move j a b s => fun c m l => by
      have ha := mt_ct a
      have hb := mt_ct b
      simp only [ct, List.map_append, List.map_cons, ha c m l, mt_pk H ha hb _ c (m+1+sz a) j (by omega), mt_bk ha hb _ _ j s c m _ (show n ≤ m+1+sz a+(8 + 6 * j + sz a + sz b) by omega), mt, H.far m l,
        show m+1+sz a+δ = m+δ+1+sz a by omega, show m+1+sz a+(8 + 6 * j + sz a + sz b)+δ = m+δ+1+sz a+(8 + 6 * j + sz a + sz b) by omega]
  theorem mt_bk {A B : ℕ → ℕ → List Tr} (hA : Mt h n δ A) (hB : Mt h n δ B) (na w j : ℕ) : ∀ (s : Cnf) (c m q : ℕ), n ≤ q → (bk A B na w j s c m q).map (mt h) = bk A B na w j s (h c) (h m) (q+δ)
    | [], _, _, _, _ => by simp [bk]
    | (none, _) :: s, c, m, q, l => by simp only [bk]; exact mt_bk hA hB na w j s c m q l
    | (some u, f) :: s, c, m, q, l => by
      have hu := mt_ct u
      simp only [bk, List.map_append, List.map_cons, mt_pk H hA hB na c q j l, hu q (q+w) (by omega), mt_lr H _ q (q+w+1+sz u) (by omega),
        mt_bk hA hB na w j s c m (q + (w + (1 + sz u + fsz (lk f.val)))) (by omega), mt, H.zero, H.far q l,
        show q+w+δ = q+δ+w by omega, show q+w+1+sz u+δ = q+δ+w+1+sz u by omega, show q + (w + (1 + sz u + fsz (lk f.val)))+δ = q+δ + (w + (1 + sz u + fsz (lk f.val))) by omega]
end
end

/-- The rows V are those of the content of e, with the row before it, at the place 4. -/
def Is (V : Pat) (e : Expr) : Prop := abs 4 V = ((.n, 3, 0) :: ct e 3 4 : List Tr).map ab
theorem Is.len {V : Pat} {e : Expr} (h : Is V e) : V.length = 1 + sz e := by
  have := congrArg List.length h
  simp only [abs_len, List.length_map, List.length_cons, ct_len] at this; omega
/-- A copy of these rows; the outer place 3 goes to c. -/
theorem Is.copy {V : Pat} {e : Expr} (h : Is V e) {g : ℕ → ℕ} {δ : ℕ} (H : Hm g 4 δ) {l : Lab} (hl : shl l = .n) : abs (4+δ) (ren g V) = ((l, g 3, 0) :: ct e (g 3) (4+δ) : List Tr).map ab := by
  rw [abs_ren H V 4 le_rfl, h, mp_ab, List.map_cons, mt_ct H e 3 4 le_rfl]
  simp only [List.map_cons, ab, mt, H.zero, hl]; rfl

/-! ### One piece -/

theorem nam_n (a j k : ℕ) : nam a (node j k) = j := rfl
theorem abs_node (a j k : ℕ) (V : Pat) : abs a (node j k :: V) = (.n, j, 0) :: abs (a+1) V := rfl
theorem abs_c {a j k x y : ℕ} {i : ℕ} (h : 4 < j) (h' : j < a) (V : Pat) : abs a (([3,4,j,k,x,y], i) :: V) = (.c, j, 3) :: abs (a+1) V := by
  simp [abs, shp, fe, nam, show 3 < a by omega, show 4 < a by omega, h']; omega
theorem abs_b {a j k x : ℕ} {i : ℕ} (h : 4 < j) (h' : j < a) (V : Pat) : abs a (([3,4,j,k,x], i) :: V) = (.b, j, 3) :: abs (a+1) V := by
  simp [abs, shp, fe, nam, show 3 < a by omega, show 4 < a by omega, h']; omega
theorem abs_Bl {P : Pat} {a : Expr} (hP : Is P a) {m k : ℕ} (h : 4 < m) (h' : m < k) :
    abs k (Bl P m k) = ([(.b, m, 3), (.n, m, 0), (.c, m, 3), (.n, m, 0)] ++ (.nc, k+2, 0) :: ct a (k+2) (k+4) : List Tr).map ab := by
  have := hP.copy (l := .nc) (hm_rel (c := k-1) (d := k)) rfl
  rw [show rel (k-1) k 3 = k+2 by simp [rel]; omega, Nat.add_comm 4 k] at this
  rw [Bl, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append, abs_b h h', abs_node, abs_c h (by omega), abs_node, this]
  simp [ab, shl]
theorem abs_Bl0 {m k : ℕ} (h : 4 < m) (h' : m < k) : abs k (Bl [] m k) = ([(.b, m, 3), (.n, m, 0), (.c, m, 3), (.n, m, 0)] : List Tr).map ab := by
  rw [Bl, show ren (rel (k-1) k) [] = [] from rfl, List.append_nil, abs_b h h', abs_node, abs_c h (by omega), abs_node]
  simp [ab, shl, abs]
/-- The rows of a base, after the first one. -/
def tp (m : ℕ) : ℕ → List Tr | 0 => [(.n, m, 0)] | j+1 => tp m j ++ [(.b, m, 3), (.n, m, 0), (.c, m, 3), (.n, m, 0), (.c, m, 3), (.n, m, 0)]
theorem tp_pd (m : ℕ) : ∀ j, tp m j ++ [(.b, m, 3), (.n, m, 0), (.c, m, 3), (.n, m, 0)] = pd m 3 j
  | 0 => rfl
  | j+1 => by rw [tp, pd, ← tp_pd m j]; simp
theorem T_len (m : ℕ) : ∀ j, (T j m).length = 2 + 6 * j
  | 0 => rfl
  | j+1 => by simp only [T, List.length_append, T_len m j]; simp [Bl, ren]; omega
theorem abs_T {m : ℕ} (h : 4 < m) : ∀ j, abs m (T j m) = ((.a, 4, 3) :: tp m j : List Tr).map ab
  | 0 => by
    have e : T 0 m = [([3,4,m,m+1],1), node m (m+1)] := by
      simp only [T, ren, node, List.map_cons, List.map_nil]
      simp; omega
    rw [e]
    simp [abs, shp, fe, nam, node, tp, ab, shl, show 3 < m by omega, h]
  | j+1 => by
    have l := T_len m j
    simp only [T, abs_app, List.length_append]
    rw [abs_T h j, abs_Bl0 h (by omega), abs_c h (by omega), abs_node]
    simp [tp, ab, shl, abs]
theorem rel_3 {j k d : ℕ} (h : 3 ≤ j) (h' : j ≤ d + 3) (e : k = j - 3) : rel k d 3 = j := by simp [rel]; omega
/-- The rows of the piece at m, without the first one, are the ones described in `pk`. -/
theorem abs_L {P Q : Pat} {a b : Expr} (hP : Is P a) (hQ : Is Q b) {m : ℕ} (h : 4 < m) (j : ℕ) {l : Lab} (hl : shl l = .a) :
    abs m (L (T j) P Q m) = ((l, 4, 3) :: pk (ct a) (ct b) (sz a) 3 m j : List Tr).map ab := by
  have t := T_len m j
  have p := hP.len
  have bl : (Bl P m (m + (T j m).length)).length = 5 + sz a := by simp [Bl, ren, p]; omega
  have c := hQ.copy (l := .nb) (hm_rel (c := m + (T j m).length - 3) (d := m + (T j m).length - 4 + (Bl P m (m + (T j m).length)).length)) rfl
  rw [rel_3 (j := m + (T j m).length) (by omega) (by omega) rfl] at c
  rw [L, TapeText.dbl, abs_app, abs_app, abs_T h, abs_Bl hP h (by omega)]
  rw [show 4 + (m + (T j m).length - 4 + (Bl P m (m + (T j m).length)).length) = m + (T j m).length + (Bl P m (m + (T j m).length)).length by omega] at c
  rw [c, bl, t, pk, ← tp_pd]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, show m + (2 + 6 * j) = m+2+6*j by omega, show m+2+6*j+2 = m+4+6*j by omega,
    show m+2+6*j+4 = m+6+6*j by omega, show m+2+6*j+(5+sz a) = m+7+6*j+sz a by omega, ab, hl]
  rfl
theorem L_len {P Q : Pat} {a b : Expr} (hP : Is P a) (hQ : Is Q b) (m j : ℕ) : (L (T j) P Q m).length = 8 + 6 * j + sz a + sz b := by
  simp only [L, TapeText.dbl, List.length_append, T_len, Bl, ren, List.length_map, hP.len, hQ.len, List.length_cons, List.length_nil]; omega

/-! ### The word of the links -/

/-- The word of a forest: 0 for a root, 3+i for a child of the row i. -/
def wd : Frt → Word | .nil => [] | .cons _ k r => PointerCover.join (0 :: rise 4 (wd k)) (wd r)
theorem join_nil (w : Word) : PointerCover.join w [] = w := by simp [PointerCover.join]
theorem join_assoc' (u v w : Word) : PointerCover.join (PointerCover.join u v) w = PointerCover.join u (PointerCover.join v w) := by
  simp only [PointerCover.join, List.map_append, List.append_assoc, List.map_map, List.length_append, List.length_map]
  congr 2
  apply List.map_congr_left; intro x _
  simp only [Function.comp, sh]; split_ifs <;> omega
theorem wd_app : ∀ F G : Frt, wd (F ++ G) = PointerCover.join (wd F) (wd G)
  | .nil, G => by
    simp only [nil_app, wd, PointerCover.join, List.nil_append, List.length_nil]
    rw [show sh 3 0 = id by funext x; simp [sh]]; simp
  | .cons _ k r, G => by rw [cons_app, wd, wd, wd_app r G, join_assoc']
theorem rep_comm (F : Frt) : ∀ n, rep F n ++ F = F ++ rep F n | 0 => by simp [rep] | n+1 => by rw [rep, app_assoc, rep_comm F n]
theorem wd_lk : ∀ o : ONote, wd (lk o) = powerWord o
  | .zero => rfl
  | .oadd a n b => by
    rw [lk, wd_app, powerWord, wd_lk b]
    congr 1
    have : ∀ m : ℕ, wd (rep (.cons .n (lk a) .nil) m) = copies (0 :: rise 4 (powerWord a)) m := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [rep, ← rep_comm, wd_app, ih, wd, wd, join_nil, wd_lk a]; rfl
    exact this n
/-- Shape, name and first entry of the links: q the place of the block, q' that of the first link. -/
def lw (q q' : ℕ) (w : Word) : List (Shp × ℕ × ℕ) := w.map fun p => (.n, if p < 3 then q else q' + (p - 3), 0)
theorem wd_mem : ∀ (F : Frt), ∀ p ∈ wd F, p = 0 ∨ 3 ≤ p
  | .nil, p, h => by simp [wd] at h
  | .cons _ k r, p, h => by
    simp only [wd, PointerCover.join, List.mem_append, List.mem_cons, rise, List.mem_map] at h
    rcases h with (rfl | ⟨x, _, rfl⟩) | ⟨x, m, rfl⟩
    · exact .inl rfl
    · right; unfold high; split_ifs <;> omega
    · have := wd_mem r x m; unfold sh; split_ifs <;> omega
theorem wd_len : ∀ F : Frt, (wd F).length = fsz F
  | .nil => rfl
  | .cons _ k r => by simp [wd, PointerCover.join, fsz, rise, wd_len k, wd_len r]; omega
theorem lw_wd : ∀ (F : Frt) (q q' : ℕ), lw q q' (wd F) = (lr q q' F).map ab
  | .nil, _, _ => rfl
  | .cons _ k r, q, q' => by
    simp only [wd, PointerCover.join, lr, List.map_append, List.map_cons, List.cons_append]
    rw [← lw_wd k, ← lw_wd r]
    simp only [lw, List.map_append, List.map_cons, List.cons_append, List.map_map, rise, List.length_cons, List.length_map, wd_len]
    refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
    · apply List.map_congr_left; intro p h
      rcases wd_mem k p h with rfl | h
      · simp [high]
      · simp only [Function.comp, high]
        rw [if_neg (show ¬ p = 0 by omega), if_neg (by omega), if_neg (by omega)]
        simp only [Prod.mk.injEq, and_true, true_and]; omega
    · apply List.map_congr_left; intro p h
      rcases wd_mem r p h with rfl | h
      · simp [sh]
      · simp only [Function.comp, sh]
        rw [if_neg (show ¬ p < 3 by omega), if_neg (by omega), if_neg (by omega)]
        simp only [Prod.mk.injEq, and_true, true_and]; omega

end LogicUnity.CrossRepo.MixedRows
