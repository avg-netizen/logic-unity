import LogicUnity.CrossRepo.RoadMixedRecogMain

/-!
# Recognized Mixed tapes, part 13: on canonical tapes F* is the old forest

In the word of a canonical source each event names its kid, or the event above it in the tree of the exponent. So in its term each part outside the exponents is one event with its exponents
(`On`, `Gd`), and no content item occurs. `cM e`: the forest of `RoadMixedRowsValue` with all links marked as exponent items. **`ct_cM`**: it is the forest F* of the source of a canonical code.
**`readS_can`**: for each canonical code U, `readS U` without the marks is `read U`. **`rcov_of_rscov`**: on canonical codes ⊑* is contained in ⊑;
**`rcov_not_rscov`**: two canonical codes with U ⊑ V and not U ⊑* V.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawPointerWords LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Words LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.PointerCover LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.MixedRows (Lab Frt lk cE bl ex wd wd_len wd_lk wd_mem fsz fl read RCov Pure pure_lk code_legal ex_printable)
open Tm

/-! ### Terms with one event at each place of the base -/

theorem sel_dead (i : ℕ) : ∀ {t : Tm}, t.lv = false → (t.sel i).lv = false
  | .nil, _ => rfl
  | .ev _ _, h => by cases h
  | .sq s t, h => by simp only [lv, Bool.or_eq_false_iff] at h; simp [Tm.sel, lv, sel_dead i h.1, sel_dead i h.2]
  | .ex s _, h => sel_dead i (t := s) h
  | .dr s _, h => sel_dead i (t := s) h
theorem rst_dead' (i : ℕ) : ∀ {t : Tm}, t.lv = false → (t.rst i).lv = false
  | .nil, _ => rfl
  | .ev _ _, h => by cases h
  | .sq s t, h => by simp only [lv, Bool.or_eq_false_iff] at h; simp [Tm.rst, lv, rst_dead' i h.1, rst_dead' i h.2]
  | .ex s a, h => by have := sel_dead i (t := s) h; rw [Tm.rst, this]; exact h
  | .dr s _, h => rst_dead' i (t := s) h
section
variable {j d : ℕ} {C : Fin d → FF}
theorem fo_dead : ∀ {t : Tm}, t.lv = false → fo j d C t = .nil
  | .nil, _ => rfl
  | .ev _ _, h => by cases h
  | .sq s t, h => by simp only [lv, Bool.or_eq_false_iff] at h; rw [fo, fo_dead h.1, fo_dead h.2]; rfl
  | .ex s _, h => by rw [fo, fo_dead (t := s) h]; rfl
  | .dr s _, h => by rw [fo, fo_dead (t := s) h]
/-- The links F, all marked. -/
def mm : Frt → FF | .nil => .nil | .cons l κ r => .cons l true (mm κ) (mm r)
theorem er_mm : ∀ F : Frt, er (mm F) = F | .nil => rfl | .cons _ κ r => by rw [mm, er, er_mm κ, er_mm r]
theorem mark_app : ∀ F G : FF, FF.mark (F ++ G) = FF.mark F ++ FF.mark G | .nil, _ => rfl | .cons l x k r, G => by rw [FF.cons_app, FF.mark, FF.mark, mark_app r G]; rfl

variable (j d C) in
/-- The tree of an event with the letter p and the items κ. -/
def tr' (p : ℕ) (κ : FF) : FF := if h : p < d then .cons .k false (pad j ++ .cons .n false (C ⟨p, h⟩) κ) .nil else .cons .n false κ .nil
variable (j d C) in
/-- The term is one event with the letter p; its exponents have the forest κ. -/
inductive On (p : ℕ) : Tm → FF → Prop
  | ev (m : ℕ) : On p (.ev m p) .nil
  | ex {s a : Tm} {κ : FF} : On p s κ → On p (.ex s a) (κ ++ FF.mark (fo j d C a))
  | em {s e : Tm} {κ : FF} : On p s κ → e.lv = false → On p (.sq s e) κ
theorem On.fo {p : ℕ} {t : Tm} {κ : FF} (h : On j d C p t κ) : fo j d C t = tr' j d C p κ := by
  induction h with
  | ev m => rw [MixedRecog.fo, tr']; split_ifs <;> rfl
  | ex _ i => rw [MixedRecog.fo, i]; unfold tr'; split_ifs <;> simp [put]
  | em _ e i => rw [MixedRecog.fo, fo_dead e, i, FF.app_nil]
theorem On.lv {p : ℕ} {t : Tm} {κ : FF} (h : On j d C p t κ) : t.lv = true := by
  induction h with
  | ev => rfl
  | ex _ i => exact i
  | em _ _ i => simp [Tm.lv, i]
theorem On.sel {p : ℕ} {t : Tm} {κ : FF} (h : On j d C p t κ) : On j d C p (t.sel p) κ := by
  induction h with
  | ev m => rw [Tm.sel, if_pos rfl]; exact .ev m
  | ex _ i => exact .ex i
  | em _ e i => exact .em i (sel_dead _ e)
theorem On.rst {p : ℕ} {t : Tm} {κ : FF} (h : On j d C p t κ) : (t.rst p).lv = false := by
  induction h with
  | ev m => rw [Tm.rst, if_pos rfl]; rfl
  | ex h i => rw [Tm.rst, h.sel.lv]; exact i
  | em _ e i => simp [Tm.rst, Tm.lv, i, rst_dead' _ e]
theorem On.sel_ne {p i : ℕ} (n : p ≠ i) {t : Tm} {κ : FF} (h : On j d C p t κ) : (t.sel i).lv = false := by
  induction h with
  | ev m => rw [Tm.sel, if_neg n]; rfl
  | ex _ i => exact i
  | em _ e i => simp [Tm.sel, Tm.lv, i, sel_dead _ e]

variable (j d C) in
/-- The base of the term is a list of such events. -/
inductive Gd : Tm → List (ℕ × FF) → Prop
  | dead {e : Tm} : e.lv = false → Gd e []
  | one {p : ℕ} {t : Tm} {κ : FF} : On j d C p t κ → Gd t [(p, κ)]
  | sq {s t : Tm} {L M : List (ℕ × FF)} : Gd s L → Gd t M → Gd (.sq s t) (L ++ M)
variable (j d C) in
def tre : List (ℕ × FF) → FF | [] => .nil | x :: L => tr' j d C x.1 x.2 ++ tre L
theorem tre_app : ∀ L M : List (ℕ × FF), tre j d C (L ++ M) = tre j d C L ++ tre j d C M
  | [], _ => rfl
  | _ :: L, M => by rw [List.cons_append, tre, tre, tre_app L M, FF.app_assoc]
theorem Gd.fo {t : Tm} {L : List (ℕ × FF)} (h : Gd j d C t L) : fo j d C t = tre j d C L := by
  induction h with
  | dead h => rw [fo_dead h]; rfl
  | one h => rw [h.fo, tre, tre]; simp
  | sq _ _ i i' => rw [MixedRecog.fo, i, i', tre_app]
theorem Gd.em {t e : Tm} {L : List (ℕ × FF)} (h : Gd j d C t L) (he : e.lv = false) : Gd j d C (.sq t e) L := by simpa using h.sq (.dead he)
/-- A term without events changes nothing. -/
theorem jn_dead {P : Tm → Prop} (hP : ∀ x e : Tm, P x → e.lv = false → P (.sq x e)) (i : ℕ) : ∀ {e : Tm}, e.lv = false → ∀ {x : Tm}, P x → P (.jn i x e)
  | .nil, _, _, h => h
  | .ev _ _, h, _, _ => by cases h
  | .sq s t, h, x, hx => by simp only [lv, Bool.or_eq_false_iff] at h; exact jn_dead hP i h.2 (jn_dead hP i h.1 hx)
  | .ex s a, h, x, hx => by rw [jn, if_neg (by rw [sel_dead i (t := s) h]; simp)]; exact hP _ _ hx h
  | .dr s a, h, x, hx => by rw [jn, if_neg (by rw [sel_dead i (t := s) h]; simp)]; exact hP _ _ hx h
theorem On.jn_ne {i p : ℕ} {t : Tm} {κ : FF} (h : On j d C p t κ) (n : p ≠ i) {x : Tm} {M : List (ℕ × FF)} (hx : Gd j d C x M) : Gd j d C (.jn i x t) (M ++ [(p, κ)]) := by
  induction h generalizing x with
  | ev m => rw [jn, if_neg n]; exact .sq hx (.one (.ev m))
  | ex h => rw [jn, if_neg (by rw [h.sel_ne n]; simp)]; exact .sq hx (.one (.ex h))
  | em _ e i => rw [jn]; exact jn_dead (P := fun t => Gd j d C t _) (fun _ _ h e => h.em e) _ e (i hx)
theorem On.jn_eq {i q : ℕ} {t : Tm} {κ : FF} (h : On j d C i t κ) {x : Tm} {L : FF} (hx : On j d C q x L) : On j d C q (.jn i x t) (L ++ FF.mark (tr' j d C i κ)) := by
  induction h generalizing x with
  | ev m => rw [jn, if_pos rfl, ← (On.ev (p := i) m).fo]; exact hx.ex
  | ex h => rw [jn, if_pos h.sel.lv, ← (On.ex h.sel).fo]; exact (hx.em h.rst).ex
  | em _ e i => rw [jn]; exact jn_dead (P := fun t => On j d C q t _) (fun _ _ h e => h.em e) _ e (i hx)
/-- The letter i does not occur at the base of t. -/
theorem Gd.jn_ne {i : ℕ} {t : Tm} {L : List (ℕ × FF)} (h : Gd j d C t L) : (∀ x ∈ L, x.1 ≠ i) → ∀ {x : Tm} {M : List (ℕ × FF)}, Gd j d C x M → Gd j d C (.jn i x t) (M ++ L) := by
  induction h with
  | dead e => intro _ x M hx; rw [List.append_nil]; exact jn_dead (P := fun t => Gd j d C t _) (fun _ _ h e => h.em e) _ e hx
  | one h => intro n x M hx; exact h.jn_ne (n _ List.mem_cons_self) hx
  | sq _ _ a b =>
    intro n x M hx
    rw [jn, ← List.append_assoc]
    exact b (fun y m => n y (List.mem_append_right _ m)) (a (fun y m => n y (List.mem_append_left _ m)) hx)
/-- All events of the base have the letter i. -/
theorem Gd.jn_all {i q : ℕ} {t : Tm} {L : List (ℕ × FF)} (h : Gd j d C t L) : (∀ x ∈ L, x.1 = i) → ∀ {x : Tm} {κ : FF}, On j d C q x κ → On j d C q (.jn i x t) (κ ++ FF.mark (tre j d C L)) := by
  induction h with
  | dead e => intro _ x κ hx; rw [tre, FF.mark, FF.app_nil]; exact jn_dead (P := fun t => On j d C q t _) (fun _ _ h e => h.em e) _ e hx
  | @one p t κ' h =>
    intro n x κ hx
    obtain rfl : p = i := n _ List.mem_cons_self
    rw [tre, tre, FF.app_nil]; exact h.jn_eq hx
  | sq _ _ a b =>
    intro n x κ hx
    rw [jn, tre_app, mark_app, ← FF.app_assoc]
    exact b (fun y m => n y (List.mem_append_right _ m)) (a (fun y m => n y (List.mem_append_left _ m)) hx)
/-- The first events of the base have the letter i, the others not. -/
theorem Gd.jn_eq {i q : ℕ} {t : Tm} {N : List (ℕ × FF)} (h : Gd j d C t N) : ∀ {L M : List (ℕ × FF)}, N = L ++ M → (∀ x ∈ L, x.1 = i) → (∀ x ∈ M, x.1 ≠ i) →
    ∀ {x : Tm} {κ : FF}, On j d C q x κ → Gd j d C (.jn i x t) ((q, κ ++ FF.mark (tre j d C L)) :: M) := by
  induction h with
  | dead e =>
    intro L M h _ _ x κ hx
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact .one ((Gd.dead e).jn_all (by simp) hx)
  | @one p t κ' h =>
    intro L M e hL hM x κ hx
    cases L with
    | nil =>
      rw [List.nil_append] at e; subst e
      rw [tre, FF.mark, FF.app_nil]
      exact h.jn_ne (hM _ List.mem_cons_self) (.one hx)
    | cons y L =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, e⟩ := e
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
      exact .one ((Gd.one h).jn_all hL hx)
  | @sq s t A B hs ht a b =>
    intro L M e hL hM x κ hx
    rw [jn]
    rcases List.append_eq_append_iff.mp e with ⟨N, rfl, rfl⟩ | ⟨N, rfl, rfl⟩
    · have u := hs.jn_all (fun y m => hL y (List.mem_append_left _ m)) hx
      rw [tre_app, mark_app, ← FF.app_assoc]
      exact b rfl (fun y m => hL y (List.mem_append_right _ m)) hM u
    · have u := a (L := L) (M := N) rfl hL (fun y m => hM y (List.mem_append_left _ m)) hx
      exact ht.jn_ne (fun y m => hM y (List.mem_append_right _ m)) u

/-! ### The words of links -/

/-- The letters of the links F: q for the roots, d + n for a child of the event n; the first link is the event k. -/
def aw (d q : ℕ) : ℕ → Frt → List ℕ | _, .nil => [] | k, .cons _ κ r => q :: aw d (d+k) (k+1) κ ++ aw d q (k+1+fsz κ) r
/-- The roots with their letters. -/
def rts (q : ℕ) : Frt → List (ℕ × FF) | .nil => [] | .cons _ κ r => (q, mm κ) :: rts q r
theorem rts_mem {q : ℕ} : ∀ {F : Frt}, ∀ x ∈ rts q F, x.1 = q
  | .nil, _, h => by simp [rts] at h
  | .cons _ _ r, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · rfl
    · exact rts_mem x h
theorem tre_rts {q : ℕ} (h : d ≤ q) : ∀ {F : Frt}, Pure F → FF.mark (tre j d C (rts q F)) = mm F
  | .nil, _ => rfl
  | .cons l κ r, p => by obtain ⟨rfl, _, p⟩ := p; rw [rts, tre, mark_app, tre_rts h p, tr', dif_neg (by omega)]; rfl
/-- **The term of a word that begins with links.** -/
theorem gd_aw : ∀ (F : Frt) (q k : ℕ) (L : List (ℕ × FF)) (v : List ℕ), Pure F → d ≤ q → q < d + k → (∀ x ∈ L, x.1 < d + k) → Gd j d C (.tm d (k + fsz F) v) L →
    Gd j d C (.tm d k (aw d q k F ++ v)) (rts q F ++ L)
  | .nil, _, _, _, _, _, _, _, _, h => h
  | .cons l κ r, q, k, L, v, p, hq, hk, hL, h => by
    obtain ⟨rfl, p, p'⟩ := p
    have a := gd_aw r q (k+1+fsz κ) L v p' hq (by omega) (fun x m => by have := hL x m; omega) (by convert h using 2; simp only [fsz]; omega)
    have low : ∀ x ∈ rts q r ++ L, x.1 < d + k := fun x m => by
      rcases List.mem_append.mp m with m | m
      · rw [rts_mem x m]; exact hk
      · exact hL x m
    have b := gd_aw κ (d+k) (k+1) (rts q r ++ L) (aw d q (k+1+fsz κ) r ++ v) p (by omega) (by omega) (fun x m => by have := low x m; omega) a
    have c := b.jn_eq rfl rts_mem (fun x m => (low x m).ne) (On.ev (j := j) (d := d) (C := C) (p := q) k)
    rw [tre_rts (by omega) p, FF.nil_app] at c
    simp only [aw, List.cons_append, List.append_assoc]
    exact c

/-! ### The word of a sum -/

/-- The letters of a power word, in absolute numbers. -/
theorem aw_wd {q : ℕ} : ∀ (F : Frt) (k : ℕ), (wd F).map (fun p => if p < 3 then q else d + k + (p-3)) = aw d q k F
  | .nil, _ => rfl
  | .cons _ κ r, k => by
    simp only [wd, PointerCover.join, aw, List.map_append, List.map_cons, List.cons_append, rise]
    rw [← aw_wd κ, ← aw_wd r]
    simp only [List.map_map, List.length_cons, List.length_map, wd_len]
    refine congrArg₂ _ rfl (congrArg₂ _ ?_ ?_)
    · apply List.map_congr_left; intro p h
      rcases wd_mem κ p h with rfl | h
      · simp [high]
      · simp only [Function.comp, high]
        rw [if_neg (show ¬ p = 0 by omega), if_neg (by omega), if_neg (by omega)]; omega
    · apply List.map_congr_left; intro p h
      rcases wd_mem r p h with rfl | h
      · simp [sh]
      · simp only [Function.comp, sh]
        rw [if_neg (show ¬ p < 3 by omega), if_neg (by omega), if_neg (by omega)]; omega
theorem dig_word {i k : ℕ} (hi : i < d) (z : Option Expr) (f : NONote) (s : Cnf) : (digits d i ((z, f) :: s)).map (sh d k) =
    i :: (aw d (d+k) (k+1) (lk f.val) ++ (digits d (i+1) s).map (sh d (k+1+fsz (lk f.val)))) := by
  have l : (powerWord f.val).length = fsz (lk f.val) := by rw [← wd_lk, wd_len]
  simp only [digits, plus, digit, term, List.map_append, List.map_cons, List.map_map, List.cons_append, List.length_cons, List.length_map, l]
  refine congrArg₂ _ (by simp [sh, hi]) (congrArg₂ _ ?_ ?_)
  · rw [← aw_wd, wd_lk]
    apply List.map_congr_left; intro p _
    simp only [Function.comp, sh, target]; split_ifs <;> omega
  · apply List.map_congr_left; intro p _
    simp only [Function.comp, sh]; split_ifs <;> omega
/-- The kids i, i+1, … with their exponents. -/
def kds : ℕ → Cnf → List (ℕ × FF) | _, [] => [] | i, (_, f) :: s => (i, mm (lk f.val)) :: kds (i+1) s
theorem kds_mem : ∀ {s : Cnf} {i : ℕ}, ∀ x ∈ kds i s, x.1 < i + s.length
  | [], _, _, h => by simp [kds] at h
  | (_, _) :: s, i, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := kds_mem x h; simp; omega
/-- **The term of the word of a sum.** -/
theorem gd_dig : ∀ (s : Cnf) (i k : ℕ), i + s.length ≤ d → Gd j d C (.tm d k ((digits d i s).map (sh d k))) (kds i s)
  | [], _, _, _ => .dead rfl
  | (z, f) :: s, i, k, h => by
    simp only [List.length_cons] at h
    rw [dig_word (by omega), tm]
    have a := gd_dig s (i+1) (k+1+fsz (lk f.val)) (by omega)
    have low : ∀ x ∈ kds (i+1) s, x.1 < d + k := fun x m => by have := kds_mem x m; omega
    have b := gd_aw (lk f.val) (d+k) (k+1) _ _ (pure_lk _) (by omega) (by omega) (fun x m => by have := low x m; omega) a
    have c := b.jn_eq rfl rts_mem (fun x m => (low x m).ne) (On.ev (j := j) (d := d) (C := C) (p := i) k)
    rwa [tre_rts (by omega) (pure_lk _), FF.nil_app] at c
theorem er_pad : ∀ j, er (pad j) = MixedRows.pad j
  | 0 => rfl
  | j+1 => by rw [pad, er_app, er_pad j]; rfl
end

/-! ### The forest of a canonical source -/

mutual
  /-- The forest `MixedRows.pc e` with all links marked. -/
  def pM : Expr → FF
    | .seed => .nil
    | .move j a b s => pM a ++ .cons .a false (pad j ++ .cons .nc false (fp ++ pM a) (.cons .nb false (fp ++ pM b) (bM j s))) .nil
  def bM (j : ℕ) : Cnf → FF
    | [] => .nil
    | (none, f) :: s => .cons .k false (pad j ++ .cons .n false (fp ++ .nil) (mm (lk f.val))) (bM j s)
    | (some u, f) :: s => .cons .k false (pad j ++ .cons .n false (fp ++ pM u) (mm (lk f.val))) (bM j s)
end
def cM (e : Expr) : FF := fp ++ pM e
theorem er_fp : er fp = MixedRows.fp := rfl
mutual
  theorem er_pM : ∀ e : Expr, er (pM e) = MixedRows.pc e
    | .seed => by simp only [pM, MixedRows.pc, er]
    | .move j a b s => by simp only [pM, MixedRows.pc, er_app, er, er_pad, er_fp, er_pM a, er_pM b, er_bM j s]
  theorem er_bM (j : ℕ) : ∀ s : Cnf, er (bM j s) = bl j s
    | [] => by simp only [bM, bl, er]
    | (none, f) :: s => by simp only [bM, bl, er_app, er, er_pad, er_fp, er_mm, er_bM j s]
    | (some u, f) :: s => by simp only [bM, bl, er_app, er, er_pad, er_fp, er_mm, er_pM u, er_bM j s]
end
/-- Without the marks it is the forest of `RoadMixedRowsValue`. -/
theorem er_cM (e : Expr) : er (cM e) = cE e := by rw [cM, er_app, er_pM]; rfl
theorem tre_kds {j d : ℕ} {C : Fin d → FF} : ∀ (s : Cnf) (i : ℕ), PrintableSum j s → i + s.length ≤ d → (∀ t u f, s[t]? = some (some u, f) → ∀ h : i + t < d, C ⟨i+t, h⟩ = cM u) → tre j d C (kds i s) = bM j s
  | [], _, _, _, _ => by simp only [kds, tre, bM]
  | (none, _) :: _, _, h, _, _ => by simp [PrintableSum] at h
  | (some u, f) :: s, i, p, l, h => by
    simp only [PrintableSum] at p
    simp only [List.length_cons] at l
    rw [kds, tre, tre_kds s (i+1) p.2 (by omega) (fun t u f a b => by
      have := h (t+1) u f (by simpa using a) (by omega)
      simpa only [show i + (t+1) = i+1+t by omega] using this), bM, tr', dif_pos (show i < d by omega)]
    have := h 0 u f rfl (by omega)
    simp only [Nat.add_zero] at this
    simp only [this]; rfl
theorem ct_raises (p : Mixed) : ∀ m k : ℕ, ct (raises p m) k = ct p (k+m)
  | 0, _ => rfl
  | m+1, k => by rw [raises, ct_raise, ct_raises p m]; congr 1; omega
theorem fp_inj {F G : FF} (h : fp ++ F = fp ++ G) : F = G := by simpa [fp] using h
mutual
  /-- **The forest F\* of the source of an expression is the old one, with all links as exponent items.** -/
  theorem ct_cM : ∀ (e : Expr) (k : ℕ), Printable k e → ct (realize k e) k = cM e
    | .seed, _, _ => by simp only [realize, ct, pc, cM, pM]
    | .move j a b s, k, hp => by
      simp only [Printable] at hp
      have ha := ct_cM a j hp.2.1
      have hb := ct_cM b j hp.2.2.1
      have hK := ct_kid s j hp.2.2.2
      rw [realize, ct_raises, show k + (j - k) = j by omega, ct_move]
      have w := gd_dig (j := j) (d := s.length) (C := fun i => ct (realizeKid j s i.val) j) s 0 0 (by omega)
      rw [show sh s.length 0 = id by funext x; simp [sh], List.map_id] at w
      have w := w.fo.trans (tre_kds s 0 hp.2.2.2 (by omega) fun t u f a h => by simpa using hK t u f a)
      rw [fp_inj ha, KA, ha, hb, it, w]
      simp only [cM, pM]
  theorem ct_kid : ∀ (s : Cnf) (j : ℕ), PrintableSum j s → ∀ t u f, s[t]? = some (some u, f) → ct (realizeKid j s t) j = cM u
    | [], _, _, _, _, _, h => by simp at h
    | (none, _) :: _, _, hp, _, _, _, _ => by simp [PrintableSum] at hp
    | (some v, g) :: s, j, hp, t, u, f, h => by
      simp only [PrintableSum] at hp
      cases t with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, _⟩ := h
        rw [realizeKid]; exact ct_cM v j hp.1
      | succ t => rw [realizeKid]; exact ct_kid s j hp.2 t u f (by simpa using h)
end

/-! ### Canonical codes -/

/-- A canonical code is the tape of a legal source, printed from its expression. -/
theorem tp_code (u : QiCode) : (realize 0 (ex u)).legal ∧ tp (realize 0 (ex u)) = u.val := by
  refine ⟨(realize_spec epsilon_jump (ex_printable u)).1, ?_⟩
  rw [← RoadFiniteProof.Aud.code_eq u, TapeText.print_t]
  rfl
theorem rec_code (u : QiCode) : Rec u.val := by
  obtain ⟨p, e, _⟩ := (TapeText.code_t u.val).mp u.property
  unfold Rec; rw [e]; rfl
/-- **The new reader on a canonical code**: the rows of the old forest, with the links marked; there is no content item. -/
theorem readS_code (u : QiCode) : readS u.val = fs 0 (.cons .n false (cM (ex u)) .nil) := by
  obtain ⟨l, e⟩ := tp_code u
  conv_lhs => rw [← e]
  rw [readS_tp l, fr, ct_cM _ _ (ex_printable u)]
/-- **On canonical codes the new reader finds the old forest**: the rows, depths and labels are those of `read`. -/
theorem readS_can (u : QiCode) : pl (readS u.val) = read u.val := by rw [MixedRows.read_code, readS_code, pl_fs, er, er_cM, er]
/-- **On canonical codes ⊑\* is contained in ⊑.** -/
theorem rcov_of_rscov {u v : QiCode} (h : RSCov u.val v.val) : RCov u.val v.val := by
  obtain ⟨f, h⟩ := h
  have := h.map
  rw [readS_can, readS_can] at this
  exact ⟨f, this⟩

/-! ### The inclusion is strict -/

/-- The kid of X, with the exponent 1, and of the kid of Y, with the exponent 0. -/
def kB : Mixed := .move .seed .seed 0 Fin.elim0 []
def kX : Mixed := .move .seed .seed 1 (fun _ => kB) [0, 1]
def kY : Mixed := .move .seed .seed 1 (fun _ => .move .seed .seed 2 (fun i => if i.1 = 0 then kB else .seed) [0, 1, 3]) [0]
theorem kX_legal : kX.legal ∧ kY.legal := by
  have l : ∀ (d : ℕ) (K : Fin d → Mixed) (w : List ℕ), (Mixed.move .seed .seed d K w).legal ↔ (∀ i, (K i).legal) ∧ ∀ k (h : k < w.length), w[k] < d + k := fun d K w => by
    have := (TapeText.legal_t d .seed .seed .seed K w).2.2
    simpa [(TapeText.legal_t d .seed .seed .seed K w).1] using this
  have b : kB.legal := (l _ _ _).mpr ⟨fun i => i.elim0, by simp⟩
  have s : (Mixed.seed).legal := (TapeText.legal_t 0 .seed .seed .seed Fin.elim0 []).1
  refine ⟨(l _ _ _).mpr ⟨fun _ => b, by decide⟩, (l _ _ _).mpr ⟨fun _ => (l _ _ _).mpr ⟨fun i => by split_ifs <;> assumption, by decide⟩, by decide⟩⟩
theorem kX_code : ∃ u v : QiCode, u.val = tp kX ∧ v.val = tp kY :=
  ⟨⟨_, standard_emit epsilon_jump kX_legal.1⟩, ⟨_, standard_emit epsilon_jump kX_legal.2⟩, by decide +kernel, by decide +kernel⟩
/-- **⊑ does not imply ⊑\*, also on canonical codes**: the exponent of the kid goes to that of a kid inside the kid. -/
theorem rcov_not_rscov : ∃ u v : QiCode, RCov u.val v.val ∧ ¬ RSCov u.val v.val := by
  obtain ⟨u, v, hu, hv⟩ := kX_code
  refine ⟨u, v, (MixedRows.rcovB_iff u v).mp ?_, fun h => ?_⟩
  · rw [hu, hv]; decide +kernel
  · have := (rscovB_iff (rec_code u) (rec_code v)).mpr h
    rw [hu, hv] at this
    exact absurd this (by decide +kernel)
#print axioms readS_code
#print axioms rcov_not_rscov
#print axioms readS_can
#print axioms rcov_of_rscov
end LogicUnity.CrossRepo.MixedRecog
