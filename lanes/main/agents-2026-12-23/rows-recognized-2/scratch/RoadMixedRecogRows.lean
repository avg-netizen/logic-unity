import RoadMixedRecogRead
import LogicUnity.CrossRepo.RoadMixedRowsCopy

/-!
# Recognized Mixed tapes, part 10: the rows of a legal source, described by label, named place and first entry

As `RoadMixedRowsCopy` for canonical sources, now for all sources and all words. `cr p j c n`: the described rows of the content of p at the level j after a row at the place n that names c; `sr p j`: their number.
`er' … xs w`: the rows of the events of the word w, after events of the sizes xs. **`rows_cr`**: the rows of p over the base `T j` are of this kind.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA.Raw (Pat Row)
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.TapeText (T L ren rel up dbl node app rows_t slot_t F_t)
open LogicUnity.CrossRepo.MixedRows (Lab Tr shl ab pk pd pd_len pk_len pk_ge Hm Mt mt_pk mp mp_ab abs_ren abs_app abs_len abs_node abs_b abs_c abs_T abs_Bl0 T_len tp tp_pd rel_3 hm_rel hm_up shp fe nam)
open Diagram (fill)

/-- The size of an event: W + 1 + the size of the content for a kid, 1 for a link. -/
def esz (W d : ℕ) (s : Fin d → ℕ) (i : ℕ) : ℕ := if h : i < d then W + 1 + s ⟨i, h⟩ else 1
def er' (A B : ℕ → ℕ → List Tr) (na W j d : ℕ) (C : Fin d → ℕ → ℕ → List Tr) (s : Fin d → ℕ) (c n o : ℕ) : List ℕ → List ℕ → List Tr
  | _, [] => []
  | xs, i :: w =>
    (if h : i < d then (.k, n, c) :: pk A B na c (o + xs.sum) j ++ (.n, o + xs.sum, 0) :: C ⟨i, h⟩ (o + xs.sum) (o + xs.sum + W) else [(.n, o + (xs.take (i-d)).sum, 0)]) ++
      er' A B na W j d C s c n o (xs ++ [esz W d s i]) w
/-- The width of a piece. -/
def wi (j na nb : ℕ) : ℕ := 8 + 6 * j + na + nb
def sr : Mixed → ℕ → ℕ
  | .seed, _ => 4
  | .raise t, j => sr t (j+1)
  | .move a b d K w, j => sr a j + wi j (sr a j) (sr b j) + (w.map (esz (wi j (sr a j) (sr b j)) d fun i => sr (K i) j)).sum
def cr : Mixed → ℕ → ℕ → ℕ → List Tr
  | .seed, _ => fun c n => [(.a, n, c), (.b, n+1, c), (.g, n+2, n+1), (.nb, n+2, 0)]
  | .raise t, j => cr t (j+1)
  | .move a b d K w, j => fun c n => cr a j c n ++ ((.a, n, c) :: pk (cr a j) (cr b j) (sr a j) c (n+1+sr a j) j) ++
      er' (cr a j) (cr b j) (sr a j) (wi j (sr a j) (sr b j)) j d (fun i => cr (K i) j) (fun i => sr (K i) j) c n (n+1+sr a j+wi j (sr a j) (sr b j)) [] w

/-- Size, names, copies. -/
structure Cn (A : ℕ → ℕ → List Tr) (na : ℕ) : Prop where
  len : ∀ c n, (A c n).length = na
  ge : ∀ c n, ∀ r ∈ A c n, n ≤ r.2.1
  mt : ∀ {h : ℕ → ℕ} {n δ : ℕ}, Hm h n δ → Mt h n δ A

section
variable {A B : ℕ → ℕ → List Tr} {na nb j d : ℕ} {C : Fin d → ℕ → ℕ → List Tr} {s : Fin d → ℕ} (hA : Cn A na) (hB : Cn B nb) (hC : ∀ i, Cn (C i) (s i))
include hA hB hC
theorem er_len {c n o : ℕ} : ∀ (w xs : List ℕ), (er' A B na (wi j na nb) j d C s c n o xs w).length = (w.map (esz (wi j na nb) d s)).sum
  | [], _ => rfl
  | i :: w, xs => by
    rw [er', List.length_append, er_len w, List.map_cons, List.sum_cons]
    congr 1
    unfold esz
    split_ifs with h
    · simp [pk_len hA.len hB.len, (hC ⟨i, h⟩).len, wi]; omega
    · rfl
theorem er_ge {c n o W : ℕ} (hn : n ≤ o) : ∀ (w xs : List ℕ), ∀ r ∈ er' A B na W j d C s c n o xs w, n ≤ r.2.1
  | [], _, _, h => by simp [er'] at h
  | i :: w, xs, r, h => by
    rw [er', List.mem_append] at h
    rcases h with h | h
    · split_ifs at h with q
      · simp only [List.cons_append, List.mem_cons, List.mem_append] at h
        rcases h with rfl | h | rfl | h
        · exact le_rfl
        · have := pk_ge hA.ge hB.ge _ _ _ _ r h; omega
        · show n ≤ o + _; omega
        · have := (hC _).ge _ _ r h; omega
      · simp only [List.mem_singleton] at h
        subst h; show n ≤ o + _; omega
    · exact er_ge hn w _ r h
theorem er_mt {h : ℕ → ℕ} {n₀ δ : ℕ} (H : Hm h n₀ δ) {c n o W : ℕ} (l : n₀ ≤ o) : ∀ (w xs : List ℕ), (er' A B na W j d C s c n o xs w).map (MixedRows.mt h) = er' A B na W j d C s (h c) (h n) (o+δ) xs w
  | [], _ => rfl
  | i :: w, xs => by
    rw [er', er', List.map_append, er_mt H l w]
    congr 1
    split_ifs with q
    · simp only [List.cons_append, List.map_cons, List.map_append, mt_pk H (hA.mt H) (hB.mt H) na c (o+xs.sum) j (by omega), (hC ⟨i, q⟩).mt H (o+xs.sum) (o+xs.sum+W) (by omega), MixedRows.mt, H.zero, H.far (o+xs.sum) (by omega),
        show o + xs.sum + δ = o + δ + xs.sum by omega, show o + xs.sum + W + δ = o + δ + xs.sum + W by omega]
    · simp only [List.map_cons, List.map_nil, MixedRows.mt, H.zero, H.far (o + (xs.take (i-d)).sum) (by omega), show o + (xs.take (i-d)).sum + δ = o + δ + (xs.take (i-d)).sum by omega]
end
theorem cn : ∀ (p : Mixed) (j : ℕ), Cn (cr p j) (sr p j)
  | .seed, _ => by
    refine ⟨fun _ _ => rfl, fun c n r h => ?_, fun H c m l => ?_⟩
    · simp [cr] at h; rcases h with rfl | rfl | rfl | rfl <;> simp
    · rename_i n δ
      simp only [cr, List.map_cons, List.map_nil, MixedRows.mt, H.far m l, H.far (m+1) (by omega), H.far (m+2) (by omega), H.zero, show m+1+δ = m+δ+1 by omega, show m+2+δ = m+δ+2 by omega]
  | .raise t, j => cn t (j+1)
  | .move a b d K w, j => by
    have ha := cn a j
    have hb := cn b j
    have hK := fun i => cn (K i) j
    refine ⟨fun c n => ?_, fun c n r h => ?_, fun H c m l => ?_⟩
    · simp only [cr, List.length_append, List.length_cons, ha.len, pk_len ha.len hb.len, er_len ha hb hK, sr]; simp only [wi]; omega
    · simp only [cr, List.mem_append, List.mem_cons] at h
      rcases h with (h | rfl | h) | h
      · exact ha.ge c n r h
      · exact le_rfl
      · have := pk_ge ha.ge hb.ge _ _ _ _ r h; omega
      · exact er_ge ha hb hK (by omega) w _ r h
    · rename_i n δ
      simp only [cr, List.map_append, List.map_cons, ha.mt H c m l, mt_pk H (ha.mt H) (hb.mt H) _ c (m+1+sr a j) j (by omega), er_mt ha hb hK H (show n ≤ m+1+sr a j+wi j (sr a j) (sr b j) by omega), MixedRows.mt, H.far m l,
        show m+1+sr a j+δ = m+δ+1+sr a j by omega, show m+1+sr a j+wi j (sr a j) (sr b j)+δ = m+δ+1+sr a j+wi j (sr a j) (sr b j) by omega]

/-! ### The rows -/

/-- The rows V, from the place 4, are a source row and the content A. -/
def Ir (V : Pat) (A : ℕ → ℕ → List Tr) : Prop := MixedRows.abs 4 V = ((.n, 3, 0) :: A 3 4 : List Tr).map ab
section
variable {P Q : Pat} {A B : ℕ → ℕ → List Tr} {na nb : ℕ}
theorem Ir.len (h : Ir P A) (hA : Cn A na) : P.length = 1 + na := by
  have := congrArg List.length h
  simp only [abs_len, List.length_map, List.length_cons, hA.len] at this; omega
theorem Ir.copy (h : Ir P A) (hA : Cn A na) {g : ℕ → ℕ} {δ : ℕ} (H : Hm g 4 δ) {l : Lab} (hl : shl l = .n) : MixedRows.abs (4+δ) (ren g P) = ((l, g 3, 0) :: A (g 3) (4+δ) : List Tr).map ab := by
  rw [abs_ren H P 4 le_rfl, h, mp_ab, List.map_cons, hA.mt H 3 4 le_rfl]
  simp only [List.map_cons, ab, MixedRows.mt, H.zero, hl]; rfl
variable (hP : Ir P A) (hA : Cn A na) (hQ : Ir Q B) (hB : Cn B nb)
include hP hA
theorem ir_Bl {m k : ℕ} (h : 4 < m) (h' : m < k) :
    MixedRows.abs k (TapeText.Bl P m k) = ([(.b, m, 3), (.n, m, 0), (.c, m, 3), (.n, m, 0)] ++ (.nc, k+2, 0) :: A (k+2) (k+4) : List Tr).map ab := by
  have := hP.copy hA (l := .nc) (hm_rel (c := k-1) (d := k)) rfl
  rw [show rel (k-1) k 3 = k+2 by simp [rel]; omega, Nat.add_comm 4 k] at this
  rw [TapeText.Bl, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append, abs_b h h', abs_node, abs_c h (by omega), abs_node, this]
  simp [ab, shl]
include hQ hB
theorem ir_L {m : ℕ} (h : 4 < m) (j : ℕ) {l : Lab} (hl : shl l = .a) : MixedRows.abs m (L (T j) P Q m) = ((l, 4, 3) :: pk A B na 3 m j : List Tr).map ab := by
  have t := T_len m j
  have p := hP.len hA
  have bl : (TapeText.Bl P m (m + (T j m).length)).length = 5 + na := by simp [TapeText.Bl, ren, p]; omega
  have c := hQ.copy hB (l := .nb) (hm_rel (c := m + (T j m).length - 3) (d := m + (T j m).length - 4 + (TapeText.Bl P m (m + (T j m).length)).length)) rfl
  rw [rel_3 (j := m + (T j m).length) (by omega) (by omega) rfl] at c
  rw [L, dbl, abs_app, abs_app, abs_T h, ir_Bl hP hA h (by omega)]
  rw [show 4 + (m + (T j m).length - 4 + (TapeText.Bl P m (m + (T j m).length)).length) = m + (T j m).length + (TapeText.Bl P m (m + (T j m).length)).length by omega] at c
  rw [c, bl, t, pk, ← tp_pd]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append, show m + (2 + 6 * j) = m+2+6*j by omega, show m+2+6*j+2 = m+4+6*j by omega,
    show m+2+6*j+4 = m+6+6*j by omega, show m+2+6*j+(5+na) = m+7+6*j+na by omega, ab, hl]
  rfl
theorem ir_Llen (m j : ℕ) : (L (T j) P Q m).length = wi j na nb := by
  simp only [L, dbl, List.length_append, T_len, TapeText.Bl, ren, List.length_map, hP.len hA, hQ.len hB, List.length_cons, List.length_nil, wi]; omega
/-- The rows of a kid block. -/
theorem ir_block {o j : ℕ} (ho : 4 < o) {V : Pat} {C : ℕ → ℕ → List Tr} {nc : ℕ} (hV : Ir V C) (hC : Cn C nc) (W : ℕ) : MixedRows.abs (o + W) (up o W (dbl V (L (T j) P Q o) o)) =
    (((.k, 4, 3) :: pk A B na 3 (o+W) j) ++ (.n, o+W, 0) :: C (o+W) (o+W+wi j na nb) : List Tr).map ab := by
  have H := hm_up (o := o) (W := W) (by omega)
  have l := ir_Llen hP hA hQ hB o j
  have w8 : 8 ≤ wi j na nb := by unfold wi; omega
  have c := hV.copy hC (l := .n) (hm_rel (c := o - 3) (d := o - 4 + (L (T j) P Q o).length)) rfl
  rw [rel_3 (by omega) (by omega) rfl, show 4 + (o - 4 + (L (T j) P Q o).length) = o + (L (T j) P Q o).length by omega] at c
  have e : MixedRows.abs o (dbl V (L (T j) P Q o) o) = (((.k, 4, 3) :: pk A B na 3 o j) ++ (.n, o, 0) :: C o (o + wi j na nb) : List Tr).map ab := by
    rw [dbl, abs_app, c, l, List.map_append, ir_L hP hA hQ hB ho j (l := .k) rfl]
  show MixedRows.abs (o + W) (ren (fun x => if x < o then x else x + W) _) = _
  rw [abs_ren H _ o le_rfl, e, mp_ab]
  congr 1
  simp only [List.map_append, List.map_cons, mt_pk H (hA.mt H) (hB.mt H) _ 3 o j le_rfl, hC.mt H o (o + wi j na nb) (by omega), MixedRows.mt, if_pos (show 3 < o by omega), if_pos ho,
    if_neg (show ¬ o < o by omega), if_pos (show 0 < o by omega), show o + wi j na nb + W = o + W + wi j na nb by omega]
/-- The rows of the events. -/
theorem ir_app {o j d : ℕ} (ho : 4 < o) {R : ℕ → Pat} {C : Fin d → ℕ → ℕ → List Tr} {s : Fin d → ℕ} (hR : ∀ i : Fin d, Ir (R i) (C i)) (hC : ∀ i, Cn (C i) (s i)) : ∀ (w xs : List ℕ),
    MixedRows.abs (o + xs.sum) (app (L (T j) P Q o) o d R xs w) = (er' A B na (wi j na nb) j d C s 3 4 o xs w).map ab
  | [], _ => rfl
  | i :: w, xs => by
    rw [app, er']
    by_cases h : i < d
    · have b := ir_block hP hA hQ hB (j := j) ho (hR ⟨i, h⟩) (hC ⟨i, h⟩) xs.sum
      have bl := congrArg List.length b
      simp only [abs_len, List.length_map, List.length_append, List.length_cons, pk_len hA.len hB.len, (hC ⟨i, h⟩).len] at bl
      have bl : (up o xs.sum (dbl (R i) (L (T j) P Q o) o)).length = esz (wi j na nb) d s i := by rw [bl, esz, dif_pos h, wi]; omega
      simp only [if_pos h, dif_pos h]
      rw [abs_app, b, bl]
      refine Eq.trans ?_ List.map_append.symm
      rw [← ir_app ho hR hC w (xs ++ [esz (wi j na nb) d s i])]
      simp [Nat.add_assoc]
    · have bl : esz (wi j na nb) d s i = 1 := dif_neg h
      simp only [if_neg h, dif_neg h]
      rw [abs_app]
      refine Eq.trans ?_ List.map_append.symm
      rw [← ir_app ho hR hC w (xs ++ [esz (wi j na nb) d s i]), bl]
      simp only [List.length_singleton, List.sum_append, List.sum_singleton, Nat.add_assoc]
      rfl
end
theorem rows_T (p : Mixed) (j : ℕ) : p.rows (largeRows (T j)) = p.rows (T (j+1)) := TapeText.rows_agree _ _ (fun i h => TapeText.Tnext_t _ i (by omega)) p
/-- **The rows of a source are the described ones.** -/
theorem rows_cr : ∀ (p : Mixed) (j : ℕ), Ir (p.rows (T j)) (cr p j)
  | .seed, j => by
    rw [(rows_t (T j) .seed .seed .seed 0 (fun _ => .seed) []).1, F_t]
    simp [Ir, MixedRows.abs, shp, fe, nam, cr, ab, shl]
  | .raise t, j => by
    rw [(rows_t (T j) t t t 0 (fun _ => t) []).2.1, rows_T]; exact rows_cr t (j+1)
  | .move a b d K w, j => by
    have ha := rows_cr a j
    have hb := rows_cr b j
    have hK := fun i => rows_cr (K i) j
    have ca := cn a j
    have cb := cn b j
    rw [(rows_t (T j) a b .seed d K w).2.2]
    generalize a.rows (T j) = P at ha
    generalize b.rows (T j) = Q at hb
    simp only [slot_t, List.length_append, ha.len ca, ir_Llen ha ca hb cb]
    have X := ir_L ha ca hb cb (m := 1 + sr a j + 4) (by omega) j (l := .a) rfl
    have Y := ir_app ha ca hb cb (o := 1 + sr a j + wi j (sr a j) (sr b j) + 4) (j := j) (d := d) (R := fill [] (fun i => (K i).rows (T j))) (C := fun i => cr (K i) j) (s := fun i => sr (K i) j) (by omega)
      (fun i => by simpa [fill] using hK i) (fun i => cn (K i) j) w []
    simp only [List.sum_nil, Nat.add_zero] at Y
    rw [Ir, abs_app, abs_app, ha.len ca, List.length_append, ha.len ca, ir_Llen ha ca hb cb, show 4 + (1 + sr a j) = 1 + sr a j + 4 by omega, X,
      show 4 + (1 + sr a j + wi j (sr a j) (sr b j)) = 1 + sr a j + wi j (sr a j) (sr b j) + 4 by omega, Y, ha]
    simp only [cr, List.map_append, List.map_cons, List.cons_append, List.append_assoc, show 4 + 1 + sr a j = 1 + sr a j + 4 by omega,
      show 1 + sr a j + 4 + wi j (sr a j) (sr b j) = 1 + sr a j + wi j (sr a j) (sr b j) + 4 by omega]
#print axioms rows_cr
end LogicUnity.CrossRepo.MixedRecog
