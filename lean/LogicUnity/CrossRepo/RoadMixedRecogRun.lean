import LogicUnity.CrossRepo.RoadMixedRecogRows

/-!
# Recognized Mixed tapes, part 11: the machine of the reader on the described rows

`runT`: the machine `runS` on described rows. `rw' p j n`: the forest that it reads, with the events of each piece side by side (`evR`). **`run_cr`**: it reads this forest.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA.Raw (Pat Row)
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.MixedRows (Lab Shp Ent Tr shl ab pk pd pd_len pk_len Ld sg Bd Fit Fe Oks ld_app Oks.app Oks.one ok_mk sg_of bd_of ok_pd pd_get pd_one shp fe nam look lab isKid nxt kid_nxt any_fe drop_all ld_getD)

/-! ### The machine on described rows -/

def runT : ℕ → List Ent → List Tr → Rs
  | _, _, [] => []
  | n, st, (l, x, _) :: Z =>
    let s := stp n l x (st.dropWhile fun e => x < e.pl)
    s.1 ++ runT (n+1) s.2 Z
def fR (d : ℕ) : RF → Rs | .nil => [] | .cons l a x k r => ((d, l, a, x) :: fR (d+1) k) ++ fR d r
namespace RF
def app : RF → RF → RF | nil, G => G | cons l a x k r, G => cons l a x k (r.app G)
instance : Append RF := ⟨app⟩
@[simp] theorem nil_app (G : RF) : nil ++ G = G := rfl
@[simp] theorem cons_app (l : Lab) (a x : ℕ) (k r G : RF) : cons l a x k r ++ G = cons l a x k (r ++ G) := rfl
end RF
theorem fR_app (d : ℕ) : ∀ F G : RF, fR d (F ++ G) = fR d F ++ fR d G
  | .nil, _ => rfl
  | .cons l a x k r, G => by rw [RF.cons_app, fR, fR, fR_app d r G, List.append_assoc]
/-- A row that is no event. -/
abbrev pn (l : Lab) (k r : RF) : RF := .cons l 0 0 k r
def padR : ℕ → RF
  | 0 => pn .n .nil (pn .b .nil (pn .n .nil (pn .c .nil (pn .n .nil .nil))))
  | j+1 => padR j ++ pn .c .nil (pn .n .nil (pn .b .nil (pn .n .nil (pn .c .nil (pn .n .nil .nil)))))
def evR (W j d : ℕ) (C : Fin d → ℕ → RF) (s : Fin d → ℕ) (o : ℕ) : List ℕ → List ℕ → RF
  | _, [] => .nil
  | xs, i :: w =>
    if h : i < d then .cons .k (o + xs.sum) 0 (padR j ++ pn .n (C ⟨i, h⟩ (o + xs.sum + W)) .nil) (evR W j d C s o (xs ++ [esz W d s i]) w)
    else .cons .n (o + xs.sum) (o + (xs.take (i-d)).sum) .nil (evR W j d C s o (xs ++ [esz W d s i]) w)
def rw' : Mixed → ℕ → ℕ → RF
  | .seed, _ => fun _ => pn .a (pn .b (pn .g .nil (pn .nb .nil .nil)) .nil) .nil
  | .raise t, j => rw' t (j+1)
  | .move a b d K w, j => fun n => rw' a j n ++ pn .a (padR j ++ pn .nc (rw' a j (n+1+sr a j+6+6*j)) (pn .nb (rw' b j (n+1+sr a j+7+6*j+sr a j))
      (evR (wi j (sr a j) (sr b j)) j d (fun i => rw' (K i) j) (fun i => sr (K i) j) (n+1+sr a j+wi j (sr a j) (sr b j)) [] w))) .nil

/-- The rows L from the place n lie in the open section P, and Out is what is read. lo, hi as in `Ch` of `RoadMixedRowsRun`. -/
def Cg (P : Ent) (n lo : ℕ) (L : List Tr) (Out : Rs) (hi : ℕ) : Prop :=
  ∀ (X : List Ent) (Z : List Tr) (st : List Ent), (∀ e ∈ X, lo < e.pl) → ∃ X' : List Ent, (∀ e ∈ X', hi ≤ e.pl) ∧ runT n (X ++ P :: st) (L ++ Z) = Out ++ runT (n + L.length) (X' ++ P :: st) Z
section
variable {P : Ent} {n lo hi : ℕ} {L L' : List Tr} {O O' : Rs}
theorem Cg.nil : Cg P n lo [] [] (lo+1) := fun X Z st h => ⟨X, fun e m => h e m, rfl⟩
theorem Cg.mono (h : Cg P n lo L O hi) {hi' : ℕ} (l : hi' ≤ hi) : Cg P n lo L O hi' := fun X Z st a => by
  obtain ⟨X', b, c⟩ := h X Z st a
  exact ⟨X', fun e m => l.trans (b e m), c⟩
theorem Cg.app (h : Cg P n lo L O hi) {lo' hi' : ℕ} (k : Cg P (n + L.length) lo' L' O' hi') (l : lo' < hi) : Cg P n lo (L ++ L') (O ++ O') hi' := fun X Z st a => by
  obtain ⟨X', b, c⟩ := h X (L' ++ Z) st a
  obtain ⟨X'', b', c'⟩ := k X' Z st fun e m => l.trans_le (b e m)
  exact ⟨X'', b', by rw [List.append_assoc, c, c', List.append_assoc, List.length_append, Nat.add_assoc]⟩
/-- One step: the open sections above P are closed first. -/
theorem runT_step {l : Lab} {x f : ℕ} {X st : List Ent} {Z : List Tr} (hP : P.pl ≤ x) (hX : ∀ e ∈ X, x < e.pl) :
    runT n (X ++ P :: st) ((l, x, f) :: Z) = (stp n l x (P :: st)).1 ++ runT (n+1) (stp n l x (P :: st)).2 Z := by
  rw [runT, drop_all hP X hX]
theorem stp_nd {l : Lab} {x a : ℕ} {st : List Ent} (h : P.st = 0 ∨ P.st = 1) (hl : l ≠ .k) (h' : P.st = 1 → l ≠ .nc ∧ l ≠ .nb) (hn : l = .n → x = P.pl) :
    stp a l x (P :: st) = ([(P.dep+1, l, 0, 0)], ⟨a, P.dep+1, 0⟩ :: P :: st) := by
  have h₁ : ¬ (P.st = 1 ∧ l = .nc) := fun q => (h' q.1).1 q.2
  have h₂ : ¬ (P.st = 1 ∧ l = .nb) := fun q => (h' q.1).2 q.2
  have h₃ : ¬ (l = .n ∧ x ≠ P.pl) := fun q => q.2 (hn q.1)
  rw [stp, if_neg (by omega), if_neg h₁, if_neg h₂, if_neg (by omega), if_neg (by omega), if_neg h₃, if_neg hl]
/-- A row with children that is no event. -/
theorem Cg.nd {l : Lab} {x f lo' hi' : ℕ} (h : P.st = 0 ∨ P.st = 1) (hl : l ≠ .k) (h' : P.st = 1 → l ≠ .nc ∧ l ≠ .nb) (hn : l = .n → x = P.pl) (hP : P.pl ≤ x) (hx : x ≤ lo)
    (k : Cg ⟨n, P.dep+1, 0⟩ (n+1) lo' L O hi') (h₁ : hi ≤ n) (h₂ : hi ≤ hi') : Cg P n lo ((l, x, f) :: L) ((P.dep+1, l, 0, 0) :: O) hi := fun X Z st a => by
  obtain ⟨X', b, c⟩ := k [] Z (P :: st) (by simp)
  refine ⟨X' ++ [⟨n, P.dep+1, 0⟩], fun e m => ?_, ?_⟩
  · rcases List.mem_append.mp m with m | m
    · exact h₂.trans (b e m)
    · rw [List.mem_singleton.mp m]; exact h₁
  · rw [List.cons_append, runT_step hP fun e m => hx.trans_lt (a e m), stp_nd h hl h' hn]
    simp only [List.nil_append] at c
    simp only [c]
    simp [Nat.add_assoc, Nat.add_comm 1]
theorem Cg.leaf {l : Lab} {x f : ℕ} (h : P.st = 0 ∨ P.st = 1) (hl : l ≠ .k) (h' : P.st = 1 → l ≠ .nc ∧ l ≠ .nb) (hn : l = .n → x = P.pl) (hP : P.pl ≤ x) (hx : x ≤ lo) :
    Cg P n lo [(l, x, f)] [(P.dep+1, l, 0, 0)] n := Cg.nd h hl h' hn hP hx (Cg.nil (lo := n)) le_rfl (Nat.le_succ n)
theorem run_padR (h : P.st = 0 ∨ P.st = 1) {m c : ℕ} (hm : P.pl = m) : ∀ (j n : ℕ), m < n → Cg P n m (pd m c j) (fR (P.dep+1) (padR j)) (n+4+6*j) := by
  have go : ∀ {l : Lab} {f n : ℕ}, l ≠ .k → l ≠ .nc → l ≠ .nb → Cg P n m [(l, m, f)] [(P.dep+1, l, 0, 0)] n := fun a b c => .leaf h a (fun _ => ⟨b, c⟩) (fun _ => hm.symm) hm.le le_rfl
  intro j
  induction j with
  | zero =>
    intro n l
    exact ((((go (l := .n) (f := 0) (n := n) (by simp) (by simp) (by simp)).app (go (l := .b) (f := c) (by simp) (by simp) (by simp)) l).app
      (go (l := .n) (f := 0) (by simp) (by simp) (by simp)) (by simp; omega)).app (go (l := .c) (f := c) (by simp) (by simp) (by simp)) (by simp; omega)).app
      (go (l := .n) (f := 0) (by simp) (by simp) (by simp)) (by simp; omega)
  | succ j ih =>
    intro n l
    have := ((((((ih n l).app (go (l := .c) (f := c) (by simp) (by simp) (by simp)) (by omega)).app
      (go (l := .n) (f := 0) (by simp) (by simp) (by simp)) (by omega)).app (go (l := .b) (f := c) (by simp) (by simp) (by simp)) (by simp; omega)).app
      (go (l := .n) (f := 0) (by simp) (by simp) (by simp)) (by simp; omega)).app (go (l := .c) (f := c) (by simp) (by simp) (by simp)) (by simp; omega)).app
      (go (l := .n) (f := 0) (by simp) (by simp) (by simp)) (by simp; omega)
    have := this.mono (hi' := n+4+6*(j+1)) (by simp [pd_len]; omega)
    simpa [pd, padR, fR_app, fR] using this
end
/-- Rows in a copied section are left out. -/
theorem runT_out {R : Ent} (hR : R.st = 2) : ∀ (L Z : List Tr) (n : ℕ) (X st : List Ent), R.pl ≤ n → (∀ r ∈ L, R.pl ≤ r.2.1) → (∀ e ∈ X, e.st = 2 ∧ R.pl ≤ e.pl) →
    ∃ X' : List Ent, (∀ e ∈ X', e.st = 2 ∧ R.pl ≤ e.pl) ∧ runT n (X ++ R :: st) (L ++ Z) = runT (n + L.length) (X' ++ R :: st) Z
  | [], Z, n, X, st, _, _, hX => ⟨X, hX, rfl⟩
  | (l, x, f) :: L, Z, n, X, st, hn, hL, hX => by
    have hx : R.pl ≤ x := hL _ List.mem_cons_self
    obtain ⟨Y, hY, e⟩ : ∃ Y : List Ent, (∀ e ∈ Y, e.st = 2 ∧ R.pl ≤ e.pl) ∧ (X ++ R :: st).dropWhile (fun e => decide (x < e.pl)) = Y ++ R :: st := by
      clear hL
      induction X with
      | nil => exact ⟨[], by simp, by simp [List.dropWhile, Nat.not_lt.mpr hx]⟩
      | cons y X ih =>
        by_cases c : x < y.pl
        · rw [List.cons_append, List.dropWhile_cons_of_pos (by simpa using c)]
          exact ih fun e m => hX e (List.mem_cons_of_mem _ m)
        · rw [List.cons_append, List.dropWhile_cons_of_neg (by simpa using c)]
          exact ⟨y :: X, hX, rfl⟩
    have h2 : stp n l x (Y ++ R :: st) = ([], ⟨n, 0, 2⟩ :: (Y ++ R :: st)) := by
      cases Y with
      | nil => rw [List.nil_append, stp, if_pos hR]
      | cons y Y => rw [List.cons_append, stp, if_pos (hY y List.mem_cons_self).1]
    obtain ⟨X', a, b⟩ := runT_out hR L Z (n+1) (⟨n, 0, 2⟩ :: Y) st (by omega) (fun r m => hL r (List.mem_cons_of_mem _ m)) (by
      intro e m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨rfl, hn⟩
      · exact hY e m)
    refine ⟨X', a, ?_⟩
    rw [List.cons_append, runT, e, h2, List.nil_append]
    rw [List.cons_append] at b
    rw [b]; simp [Nat.add_assoc, Nat.add_comm 1]

/-! ### The parts of a content -/

/-- What is to be shown for a content. -/
def Rg (A : ℕ → ℕ → List Tr) (F : ℕ → RF) : Prop := ∀ (P : Ent) (c : ℕ), P.st = 0 → Cg P (P.pl+1) P.pl (A c P.pl) (fR (P.dep+1) (F P.pl)) (P.pl+1)
section
variable {A B : ℕ → ℕ → List Tr} {na nb : ℕ} {FA FB : ℕ → RF} (hA : Cn A na) (hB : Cn B nb)
include hA hB
theorem run_pkR (ha : Rg A FA) (hb : Rg B FB) (P : Ent) (c j : ℕ) (h : P.st = 0) :
    Cg P (P.pl+1) P.pl (pk A B na c P.pl j) (fR (P.dep+1) (padR j ++ pn .nc (FA (P.pl+6+6*j)) (pn .nb (FB (P.pl+7+6*j+na)) .nil))) (P.pl+1) := by
  have p := run_padR (.inl h) (m := P.pl) (c := c) rfl j (P.pl+1) (Nat.lt_succ_self _)
  have A' := ha ⟨P.pl+6+6*j, P.dep+1, 0⟩ (P.pl+4+6*j) rfl
  have B' := hb ⟨P.pl+7+6*j+na, P.dep+1, 0⟩ (P.pl+2+6*j) rfl
  have A' := Cg.nd (P := P) (l := .nc) (x := P.pl+4+6*j) (f := 0) (lo := P.pl+4+6*j) (hi := P.pl+6+6*j) (.inl h) (by simp) (by simp [h]) (by simp) (by omega) le_rfl A' le_rfl (Nat.le_succ _)
  have B' := Cg.nd (P := P) (l := .nb) (x := P.pl+2+6*j) (f := 0) (lo := P.pl+2+6*j) (hi := P.pl+1) (.inl h) (by simp) (by simp [h]) (by simp) (by omega) le_rfl B' (by omega) (by simp; omega)
  have l₁ : P.pl+1 + (pd P.pl c j).length = P.pl+6+6*j := by rw [pd_len]; omega
  have r₁ := p.app (by rw [l₁]; exact A') (by omega)
  have r₂ := r₁.app (L' := (.nb, P.pl+2+6*j, 0) :: B (P.pl+2+6*j) (P.pl+7+6*j+na)) (by
    rw [show P.pl+1 + (pd P.pl c j ++ (Lab.nc, P.pl+4+6*j, 0) :: A (P.pl+4+6*j) (P.pl+6+6*j)).length = P.pl+7+6*j+na by simp [pd_len, hA.len]; omega]; exact B') (by omega)
  simpa [pk, fR_app, fR] using r₂
/-- A kid block; its row stays open, in the state 3. -/
theorem run_kid {C : ℕ → ℕ → List Tr} {FC : ℕ → RF} (hc : Rg C FC) {P : Ent} (h : P.st = 0) {c q j : ℕ} (_hq : P.pl < q) {X st : List Ent} {Z : List Tr} (hX : ∀ e ∈ X, P.pl < e.pl) :
    ∃ Y : List Ent, (∀ e ∈ Y, q < e.pl) ∧ runT q (X ++ P :: st) (((.k, P.pl, c) :: pk A B na c q j ++ (.n, q, 0) :: C q (q + wi j na nb)) ++ Z) =
      ((P.dep+2, .k, q, 0) :: fR (P.dep+3) (padR j ++ pn .n (FC (q + wi j na nb)) .nil)) ++
        runT (q + ((.k, P.pl, c) :: pk A B na c q j ++ (.n, q, 0) :: C q (q + wi j na nb) : List Tr).length) (Y ++ ⟨q, P.dep+2, 3⟩ :: P :: st) Z := by
  have s₁ : stp q .k P.pl (P :: st) = ([(P.dep+2, .k, q, 0)], ⟨q, P.dep+2, 1⟩ :: P :: st) := by simp [stp, h]
  obtain ⟨X₁, b₁, e₁⟩ := run_padR (P := ⟨q, P.dep+2, 1⟩) (.inr rfl) (m := q) (c := c) rfl j (q+1) (Nat.lt_succ_self _) [] ((.nc, q+4+6*j, 0) :: (A (q+4+6*j) (q+6+6*j) ++ ((.nb, q+2+6*j, 0) :: (B (q+2+6*j) (q+7+6*j+na) ++
    ((.n, q, 0) :: (C q (q + wi j na nb) ++ Z)))))) (P :: st) (by simp)
  have s₂ : ∀ a x, stp a .nc x (⟨q, P.dep+2, 1⟩ :: P :: st) = ([], ⟨a, 0, 2⟩ :: ⟨q, P.dep+2, 1⟩ :: P :: st) := fun a x => by simp [stp]
  have s₃ : ∀ a x, stp a .nb x (⟨q, P.dep+2, 1⟩ :: P :: st) = ([], ⟨a, 0, 2⟩ :: ⟨q, P.dep+2, 4⟩ :: P :: st) := fun a x => by simp [stp]
  have s₄ : ∀ a, stp a .n q (⟨q, P.dep+2, 4⟩ :: P :: st) = ([(P.dep+3, .n, 0, 0)], ⟨a, P.dep+3, 0⟩ :: ⟨q, P.dep+2, 3⟩ :: P :: st) := fun a => by simp [stp]
  obtain ⟨X₂, b₂, e₂⟩ := runT_out (R := ⟨q+6+6*j, 0, 2⟩) rfl (A (q+4+6*j) (q+6+6*j)) ((.nb, q+2+6*j, 0) :: (B (q+2+6*j) (q+7+6*j+na) ++ ((.n, q, 0) :: (C q (q + wi j na nb) ++ Z)))) (q+6+6*j+1) []
    (⟨q, P.dep+2, 1⟩ :: P :: st) (by simp) (hA.ge _ _) (by simp)
  obtain ⟨X₃, b₃, e₃⟩ := runT_out (R := ⟨q+7+6*j+na, 0, 2⟩) rfl (B (q+2+6*j) (q+7+6*j+na)) ((.n, q, 0) :: (C q (q + wi j na nb) ++ Z)) (q+7+6*j+na+1) []
    (⟨q, P.dep+2, 4⟩ :: P :: st) (by simp) (hB.ge _ _) (by simp)
  obtain ⟨X₄, b₄, e₄⟩ := hc ⟨q + wi j na nb, P.dep+3, 0⟩ q rfl [] Z (⟨q, P.dep+2, 3⟩ :: P :: st) (by simp)
  simp only [List.nil_append] at e₁ e₂ e₃ e₄
  rw [hA.len] at e₂
  rw [hB.len] at e₃
  refine ⟨X₄ ++ [⟨q + wi j na nb, P.dep+3, 0⟩], fun e m => ?_, ?_⟩
  · rcases List.mem_append.mp m with m | m
    · have := b₄ e m; simp only [wi] at this; omega
    · rw [List.mem_singleton.mp m]; simp only [wi]; omega
  · have L : (((.k, P.pl, c) :: pk A B na c q j ++ (.n, q, 0) :: C q (q + wi j na nb)) ++ Z : List Tr) = (.k, P.pl, c) :: (pd q c j ++ (.nc, q+4+6*j, 0) :: (A (q+4+6*j) (q+6+6*j) ++ ((.nb, q+2+6*j, 0) ::
        (B (q+2+6*j) (q+7+6*j+na) ++ ((.n, q, 0) :: (C q (q + wi j na nb) ++ Z)))))) := by simp [pk]
    rw [L, runT_step le_rfl hX, s₁]
    simp only [e₁]
    rw [pd_len, show q + 1 + (5 + 6 * j) = q+6+6*j by omega, runT_step (by simp; omega) (fun e m => by have := b₁ e m; omega), s₂]
    simp only [List.nil_append]
    rw [e₂, show X₂ ++ ⟨q+6+6*j, 0, 2⟩ :: ⟨q, P.dep+2, 1⟩ :: P :: st = (X₂ ++ [⟨q+6+6*j, 0, 2⟩]) ++ ⟨q, P.dep+2, 1⟩ :: P :: st by simp,
      show q + 6 + 6 * j + 1 + na = q+7+6*j+na by omega, runT_step (by simp; omega) (fun e m => by
        rcases List.mem_append.mp m with m | m
        · have := (b₂ e m).2; simp only at this; omega
        · rw [List.mem_singleton.mp m]; simp only; omega), s₃]
    simp only [List.nil_append]
    rw [e₃, show X₃ ++ ⟨q+7+6*j+na, 0, 2⟩ :: ⟨q, P.dep+2, 4⟩ :: P :: st = (X₃ ++ [⟨q+7+6*j+na, 0, 2⟩]) ++ ⟨q, P.dep+2, 4⟩ :: P :: st by simp,
      show q+7+6*j+na+1+nb = q + wi j na nb by simp only [wi]; omega, runT_step le_rfl (fun e m => by
        rcases List.mem_append.mp m with m | m
        · have := (b₃ e m).2; simp only at this ⊢; omega
        · rw [List.mem_singleton.mp m]; simp only; omega), s₄]
    simp only [e₄]
    rw [show q + ((.k, P.pl, c) :: pk A B na c q j ++ (.n, q, 0) :: C q (q + wi j na nb) : List Tr).length = q + wi j na nb + 1 + (C q (q + wi j na nb)).length by simp [pk_len hA.len hB.len, wi]; omega]
    simp [fR_app, fR]

/-- What may be open above P, after events of the sizes xs: nothing, or the last kid that is still open, and above it only what this kid has left open. -/
def Iv (P : Ent) (o : ℕ) (xs : List ℕ) (X : List Ent) : Prop :=
  (∀ e ∈ X, P.pl < e.pl) ∧ (xs = [] ∨ X = [] ∨ ∃ Y q, X = Y ++ [⟨q, P.dep+2, 3⟩] ∧ (∀ e ∈ Y, q < e.pl) ∧ (Y = [] ∨ ∀ t, t < xs.length → o + (xs.take t).sum ≤ q))
theorem run_ev {d j : ℕ} {C : Fin d → ℕ → ℕ → List Tr} {FC : Fin d → ℕ → RF} {s : Fin d → ℕ} (hC : ∀ i, Cn (C i) (s i)) (hc : ∀ i, Rg (C i) (FC i)) {P : Ent} (h : P.st = 0) {c o : ℕ} (ho : P.pl < o) {st : List Ent} {Z : List Tr} :
    ∀ (w xs : List ℕ) (X : List Ent), Iv P o xs X → (∀ t (l : t < w.length), w[t] < d + xs.length + t) →
      ∃ X' : List Ent, (∀ e ∈ X', P.pl+1 ≤ e.pl) ∧ runT (o + xs.sum) (X ++ P :: st) (er' A B na (wi j na nb) j d C s c P.pl o xs w ++ Z) =
        fR (P.dep+2) (evR (wi j na nb) j d FC s o xs w) ++ runT (o + xs.sum + (er' A B na (wi j na nb) j d C s c P.pl o xs w).length) (X' ++ P :: st) Z
  | [], xs, X, iv, _ => ⟨X, iv.1, rfl⟩
  | i :: w, xs, X, iv, lg => by
    have lg' : ∀ t (l : t < w.length), w[t] < d + (xs ++ [esz (wi j na nb) d s i]).length + t := fun t l => by
      have := lg (t+1) (by simpa using l); simp only [List.getElem_cons_succ] at this; simp; omega
    rw [er', evR, List.append_assoc, List.length_append]
    by_cases k : i < d
    · simp only [dif_pos k]
      obtain ⟨Y, hY, e⟩ := run_kid hA hB (hc ⟨i, k⟩) h (c := c) (q := o + xs.sum) (j := j) (by omega) (st := st) (Z := er' A B na (wi j na nb) j d C s c P.pl o (xs ++ [esz (wi j na nb) d s i]) w ++ Z) iv.1
      have len : ((.k, P.pl, c) :: pk A B na c (o + xs.sum) j ++ (.n, o + xs.sum, 0) :: C ⟨i, k⟩ (o + xs.sum) (o + xs.sum + wi j na nb) : List Tr).length = esz (wi j na nb) d s i := by
        rw [esz, dif_pos k]; simp [pk_len hA.len hB.len, (hC ⟨i, k⟩).len, wi]; omega
      have mono : ∀ (l : List ℕ) (t : ℕ), (l.take t).sum ≤ l.sum := fun l t => by
        have := congrArg List.sum (List.take_append_drop t l); rw [List.sum_append] at this; omega
      obtain ⟨X', b, e'⟩ := run_ev hC hc h ho (st := st) (Z := Z) w (xs ++ [esz (wi j na nb) d s i]) (Y ++ [⟨o + xs.sum, P.dep+2, 3⟩]) ⟨fun e m => by
          rcases List.mem_append.mp m with m | m
          · have := hY e m; omega
          · rw [List.mem_singleton.mp m]; simp only; omega, .inr (.inr ⟨Y, _, rfl, hY, .inr fun t l => by
          have : t ≤ xs.length := by simp at l; omega
          rw [List.take_append_of_le_length this]
          have := mono xs t; omega⟩)⟩ lg'
      refine ⟨X', b, ?_⟩
      rw [e, len]
      simp only [List.sum_append, List.sum_singleton, ← Nat.add_assoc] at e'
      rw [show Y ++ ⟨o + xs.sum, P.dep+2, 3⟩ :: P :: st = Y ++ [⟨o + xs.sum, P.dep+2, 3⟩] ++ P :: st by simp, e', fR, List.append_assoc]
      simp [Nat.add_assoc]
    · simp only [dif_neg k]
      have ht : i - d < xs.length := by have := lg 0 (by simp); simp only [List.getElem_cons_zero] at this; omega
      have one : esz (wi j na nb) d s i = 1 := dif_neg k
      -- the row that is open when the link is read
      obtain ⟨X₁, iv₁, e⟩ : ∃ X₁, Iv P o (xs ++ [1]) X₁ ∧ runT (o + xs.sum) (X ++ P :: st) ((.n, o + (xs.take (i-d)).sum, 0) :: (er' A B na (wi j na nb) j d C s c P.pl o (xs ++ [1]) w ++ Z)) =
          (P.dep+2, .n, o + xs.sum, o + (xs.take (i-d)).sum) :: runT (o + xs.sum + 1) (X₁ ++ P :: st) (er' A B na (wi j na nb) j d C s c P.pl o (xs ++ [1]) w ++ Z) := by
        have sP : stp (o + xs.sum) .n (o + (xs.take (i-d)).sum) (P :: st) = ([(P.dep+2, .n, o + xs.sum, o + (xs.take (i-d)).sum)], P :: st) := by
          have : o + (xs.take (i-d)).sum ≠ P.pl := by omega
          simp [stp, h, this]
        have closed : (∀ e ∈ X, o + (xs.take (i-d)).sum < e.pl) → ∃ X₁, Iv P o (xs ++ [1]) X₁ ∧ runT (o + xs.sum) (X ++ P :: st) ((.n, o + (xs.take (i-d)).sum, 0) :: (er' A B na (wi j na nb) j d C s c P.pl o (xs ++ [1]) w ++ Z)) =
            (P.dep+2, .n, o + xs.sum, o + (xs.take (i-d)).sum) :: runT (o + xs.sum + 1) (X₁ ++ P :: st) (er' A B na (wi j na nb) j d C s c P.pl o (xs ++ [1]) w ++ Z) := fun hX =>
          ⟨[], ⟨by simp, .inr (.inl rfl)⟩, by rw [runT_step (by omega) hX, sP]; rfl⟩
        rcases iv.2 with rfl | rfl | ⟨Y, q, rfl, hY, hq⟩
        · simp at ht
        · exact closed (by simp)
        · rcases lt_or_ge (o + (xs.take (i-d)).sum) q with a | a
          · exact closed fun e m => by
              rcases List.mem_append.mp m with m | m
              · exact a.trans (hY e m)
              · rw [List.mem_singleton.mp m]; exact a
          · have hY' : ∀ e ∈ Y, o + (xs.take (i-d)).sum < e.pl := by
              rcases hq with rfl | hq
              · simp
              · intro e m; have := hq _ ht; have := hY e m; omega
            refine ⟨[⟨q, P.dep+2, 3⟩], ⟨fun e m => iv.1 e (List.mem_append_right _ m), .inr (.inr ⟨[], q, rfl, by simp, .inl rfl⟩)⟩, ?_⟩
            rw [List.append_assoc, List.singleton_append, runT_step (P := ⟨q, P.dep+2, 3⟩) a hY']
            simp [stp]
      rw [one]
      rw [one] at lg'
      obtain ⟨X', b, e'⟩ := run_ev hC hc h ho (st := st) (Z := Z) w (xs ++ [1]) X₁ iv₁ lg'
      refine ⟨X', b, ?_⟩
      rw [List.singleton_append, e]
      simp only [List.sum_append, List.sum_singleton, ← Nat.add_assoc] at e'
      rw [e', fR, List.length_singleton]
      simp [fR, Nat.add_assoc]
end
/-- **The machine reads the forest `rw'`.** -/
theorem run_cr : ∀ (p : Mixed) (j : ℕ), p.legal → Rg (cr p j) (rw' p j)
  | .seed, _, _, P, c, h => by
    have x₁ := Cg.leaf (P := ⟨P.pl+2, P.dep+2, 0⟩) (n := P.pl+3) (lo := P.pl+2) (l := .g) (x := P.pl+2) (f := P.pl+1) (.inl rfl) (by simp) (by simp) (by simp) le_rfl le_rfl
    have x₂ := Cg.leaf (P := ⟨P.pl+2, P.dep+2, 0⟩) (n := P.pl+4) (lo := P.pl+2) (l := .nb) (x := P.pl+2) (f := 0) (.inl rfl) (by simp) (by simp) (by simp) le_rfl le_rfl
    have y := Cg.nd (P := ⟨P.pl+1, P.dep+1, 0⟩) (n := P.pl+2) (l := .b) (x := P.pl+1) (f := c) (lo := P.pl+1) (hi := P.pl+2) (.inl rfl) (by simp) (by simp) (by simp) le_rfl le_rfl (x₁.app x₂ (by simp)) le_rfl (by simp)
    have z := Cg.nd (P := P) (n := P.pl+1) (l := .a) (x := P.pl) (f := c) (lo := P.pl) (hi := P.pl+1) (.inl h) (by simp) (by simp) (by simp) le_rfl le_rfl y le_rfl (by simp)
    simpa [cr, rw', fR] using z
  | .raise t, j, l, P, c, h => run_cr t (j+1) l P c h
  | .move a b d K w, j, l, P, c, h => by
    obtain ⟨la, lb, lK, lw⟩ := (TapeText.legal_t d a b .seed K w).2.2.mp l
    have ha := run_cr a j la
    have hb := run_cr b j lb
    have hK := fun i => run_cr (K i) j (lK i)
    have ca := cn a j
    have cb := cn b j
    have k := run_pkR ca cb ha hb ⟨P.pl+1+sr a j, P.dep+1, 0⟩ c j rfl
    have k := Cg.nd (P := P) (n := P.pl+1+sr a j) (l := .a) (x := P.pl) (f := c) (lo := P.pl) (hi := P.pl+1) (.inl h) (by simp) (by simp) (by simp) le_rfl le_rfl k (by omega) (by simp; omega)
    have r₁ := (ha P c h).app (by rw [ca.len]; exact k) (Nat.lt_succ_self _)
    have E : Cg P (P.pl+1+sr a j+wi j (sr a j) (sr b j)) P.pl (er' (cr a j) (cr b j) (sr a j) (wi j (sr a j) (sr b j)) j d (fun i => cr (K i) j) (fun i => sr (K i) j) c P.pl (P.pl+1+sr a j+wi j (sr a j) (sr b j)) [] w)
        (fR (P.dep+2) (evR (wi j (sr a j) (sr b j)) j d (fun i => rw' (K i) j) (fun i => sr (K i) j) (P.pl+1+sr a j+wi j (sr a j) (sr b j)) [] w)) (P.pl+1) := fun X Z st hX => by
      have := run_ev ca cb (j := j) (fun i => cn (K i) j) hK h (c := c) (o := P.pl+1+sr a j+wi j (sr a j) (sr b j)) (by omega) (st := st) (Z := Z) w [] X ⟨hX, .inl rfl⟩ (by simpa using lw)
      simpa using this
    have r₂ := r₁.app (L' := er' (cr a j) (cr b j) (sr a j) (wi j (sr a j) (sr b j)) j d (fun i => cr (K i) j) (fun i => sr (K i) j) c P.pl (P.pl+1+sr a j+wi j (sr a j) (sr b j)) [] w) (by
      rw [show P.pl + 1 + (cr a j c P.pl ++ (Lab.a, P.pl, c) :: pk (cr a j) (cr b j) (sr a j) c (P.pl+1+sr a j) j).length = P.pl+1+sr a j+wi j (sr a j) (sr b j) by simp [ca.len, pk_len ca.len cb.len, wi]; omega]
      exact E) (Nat.lt_succ_self _)
    simpa [cr, rw', fR_app, fR] using r₂
end LogicUnity.CrossRepo.MixedRecog
