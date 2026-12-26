import LogicUnity.CrossRepo.RnDilatorIteratedCollapse
import LogicUnity.CrossRepo.RoadFootLevels

/-!
# Buchholz's terms, and an upper bound for words by them

`Bz m X`: X is ordered like Buchholz's terms D_k τ, where τ is a falling list of such terms (a sum), all levels k ≤ m are there, and D_k τ is in
X just if all σ in G_k τ lie below τ. `RnDilatorIteratedCollapse` has such orders: the ν-collapses of X ↦ ω^X of Freund and Rathjen.
Here: if no level is greater than m, the sums form a tower of m + 1 levels (`lvB : Lv m (CNF X)`). So the word 0 (m + 2) has at most the size of
the terms D_0 τ (`start_le`).
-/

namespace LogicUnity.CrossRepo.RoadFootBuchholz
open Ordinal Set
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)
open RoadFootLevels

variable {X : Type} [LinearOrder X]
/-- σ ∈ G_k τ. -/
inductive Gi (lv : X → ℕ) (arg : X → CNF X) (k : ℕ) : CNF X → CNF X → Prop
  | mk {τ y} : y ∈ τ.1 → k ≤ lv y → Gi lv arg k τ (arg y)
  | go {τ y σ} : y ∈ τ.1 → k ≤ lv y → Gi lv arg k (arg y) σ → Gi lv arg k τ σ
/-- Buchholz's terms with all levels up to m, perhaps more. -/
structure Bz (m : ℕ) (X : Type) [LinearOrder X] where
  lv : X → ℕ
  arg : X → CNF X
  lt_iff : ∀ x y, x < y ↔ lv x < lv y ∨ lv x = lv y ∧ arg x < arg y
  nf : ∀ x σ, Gi lv arg (lv x) (arg x) σ → σ < arg x
  ex : ∀ k ≤ m, ∀ τ, (∀ σ, Gi lv arg k τ σ → σ < τ) → ∃ x, lv x = k ∧ arg x = τ
  wf : WellFounded fun y x => y ∈ (arg x).1

namespace Gi
variable {lv : X → ℕ} {arg : X → CNF X} {j k : ℕ} {τ σ ρ : CNF X}
theorem anti (h : j ≤ k) (g : Gi lv arg k τ σ) : Gi lv arg j τ σ := by
  induction g with
  | mk a b => exact .mk a (h.trans b)
  | go a b _ ih => exact .go a (h.trans b) ih
theorem trans (g : Gi lv arg k τ σ) (h : Gi lv arg k σ ρ) : Gi lv arg k τ ρ := by
  induction g with
  | mk a b => exact .go a b h
  | go a b _ ih => exact .go a b (ih h)
theorem sub {τ'} (h : ∀ y ∈ τ.1, y ∈ τ'.1) (g : Gi lv arg k τ σ) : Gi lv arg k τ' σ := by
  cases g with
  | mk a b => exact .mk (h _ a) b
  | go a b c => exact .go (h _ a) b c
end Gi

/-! ### Lists -/
def nl : CNF X := ⟨[], List.Pairwise.nil⟩
def sg (x : X) : CNF X := ⟨[x], List.pairwise_singleton _ _⟩
theorem sg_lt {x y : X} (h : x < y) : sg x < sg y := (cnf_lt_iff _ _).2 (.rel h)
theorem sg_mono : StrictMono (sg : X → CNF X) := fun _ _ => sg_lt
theorem nl_lt_sg (x : X) : nl < sg x := (cnf_lt_iff _ _).2 .nil
theorem nl_le (τ : CNF X) : nl ≤ τ := by
  obtain ⟨l, h⟩ := τ
  cases l with
  | nil => exact le_rfl
  | cons a l => exact le_of_lt ((cnf_lt_iff _ _).2 .nil)
theorem sg_le {y : X} {τ : CNF X} (h : y ∈ τ.1) : sg y ≤ τ := by
  obtain ⟨l, hl⟩ := τ
  cases l with
  | nil => cases h
  | cons a l =>
    rcases List.mem_cons.1 h with rfl | h
    · cases l with
      | nil => exact le_rfl
      | cons b l => exact le_of_lt ((cnf_lt_iff _ _).2 (.cons .nil))
    · rcases ((List.pairwise_cons.1 hl).1 _ h : y ≤ a).lt_or_eq with q | rfl
      · exact le_of_lt ((cnf_lt_iff _ _).2 (.rel q))
      · cases l with
        | nil => exact le_rfl
        | cons b l => exact le_of_lt ((cnf_lt_iff _ _).2 (.cons .nil))
theorem lex_self {g : X → X} {t : X} (h : ∀ p, p ≤ g p) : ∀ l : List X, List.Lex (· < ·) l (l.map g ++ [t])
  | [] => .nil
  | p :: l => by
    rcases (h p).lt_or_eq with q | q
    · exact .rel q
    · have := lex_self (t := t) h l
      rw [List.map_cons, List.cons_append, ← q]; exact .cons this
theorem lex_map {g : X → X} {t : X} (hg : StrictMono g) (ht : ∀ p, t ≤ g p) : ∀ {l l' : List X}, List.Lex (· < ·) l l' → List.Lex (· < ·) (l.map g ++ [t]) (l'.map g ++ [t])
  | [], p :: r, .nil => by
    rcases (ht p).lt_or_eq with q | q
    · exact .rel q
    · change List.Lex (· < ·) (t :: []) (g p :: (r.map g ++ [t]))
      rw [← q]
      refine .cons ?_
      cases r <;> exact .nil
  | _, _, .rel h => .rel (hg h)
  | _, _, .cons h => .cons (lex_map hg ht h)
theorem lex_fix {g : X → X} {t : X} {l v : List X} (h : ∀ p ∈ v, (∀ p' < p, g p' < p) ∧ g p = p ∧ t < p) (q : List.Lex (· < ·) l v) : List.Lex (· < ·) (l.map g ++ [t]) v := by
  induction q with
  | nil => exact .rel (h _ List.mem_cons_self).2.2
  | rel q => exact .rel ((h _ List.mem_cons_self).1 _ q)
  | cons q ih =>
    have := ih fun p' hp => h p' (List.mem_cons_of_mem _ hp)
    rw [List.map_cons, List.cons_append, (h _ List.mem_cons_self).2.1]; exact .cons this

/-! ### Values -/
section val
variable [WellFoundedLT X]
noncomputable def pw (x : X) : Ordinal := ω ^ typein (α := X) (· < ·) x
noncomputable def osl : List X → Ordinal
  | [] => 0
  | x :: l => pw x + osl l
noncomputable def os (τ : CNF X) : Ordinal := osl τ.1
theorem pw_lt {x y : X} (h : x < y) : pw x < pw y := (opow_lt_opow_iff_right one_lt_omega0).2 ((typein_lt_typein _).2 h)
theorem pw_pos (x : X) : 0 < pw x := opow_pos _ omega0_pos
theorem pw_add {x : X} {a b : Ordinal} (ha : a < pw x) (hb : b < pw x) : a + b < pw x := isPrincipal_add_omega0_opow _ ha hb
theorem pw_abs {x : X} {a b : Ordinal} (ha : a < pw x) (hb : pw x ≤ b) : a + b = b := add_of_omega0_opow_le ha hb
theorem osl_lt {y : X} : ∀ l : List X, (∀ x ∈ l, x < y) → osl l < pw y
  | [], _ => pw_pos y
  | x :: l, h => pw_add (pw_lt (h x (by simp))) (osl_lt l fun z hz => h z (by simp [hz]))
theorem osl_mono {l l' : List X} (h : l.Pairwise (· ≥ ·)) (q : List.Lex (· < ·) l l') : osl l < osl l' := by
  induction q with
  | nil => exact (pw_pos _).trans_le le_self_add
  | rel q => exact (osl_lt _ fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact q
      · exact lt_of_le_of_lt ((List.pairwise_cons.1 h).1 _ hx) q).trans_le le_self_add
  | cons q ih => exact (add_lt_add_iff_left _).2 (ih (List.pairwise_cons.1 h).2)
theorem os_mono : StrictMono (os : CNF X → Ordinal) := fun a _ h => osl_mono a.2 ((cnf_lt_iff _ _).1 h)
theorem os_sg (x : X) : os (sg x) = pw x := add_zero _
theorem ex_pl (b : CNF X) : ∀ l : List X, ∃ s : CNF X, os s = osl l + os b ∧ (∀ x ∈ s.1, x ∈ l ∨ x ∈ b.1) ∧ ∀ x ∈ b.1, x ∈ s.1
  | [] => ⟨b, (zero_add _).symm, fun x h => .inr h, fun x h => h⟩
  | x :: l => by
    obtain ⟨s, h1, h2, h3⟩ := ex_pl b l
    by_cases h : ∀ y ∈ s.1, y ≤ x
    · refine ⟨⟨x :: s.1, List.pairwise_cons.2 ⟨h, s.2⟩⟩, ?_, fun y hy => ?_, fun y hy => List.mem_cons_of_mem _ (h3 y hy)⟩
      · change pw x + os s = pw x + osl l + os b
        rw [h1, add_assoc]
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl (by simp)
        · exact (h2 y hy).imp_left (List.mem_cons_of_mem _)
    · push Not at h
      obtain ⟨y, hy, l'⟩ := h
      refine ⟨s, ?_, fun y hy => (h2 y hy).imp_left (List.mem_cons_of_mem _), h3⟩
      change os s = pw x + osl l + os b
      rw [add_assoc, ← h1, pw_abs (pw_lt l')]
      rw [← os_sg]; exact os_mono.monotone (sg_le hy)
/-- The sum of two sums. -/
noncomputable def pl (a b : CNF X) : CNF X := (ex_pl b a.1).choose
theorem os_pl (a b : CNF X) : os (pl a b) = os a + os b := (ex_pl b a.1).choose_spec.1
theorem mem_pl {a b : CNF X} : ∀ x ∈ (pl a b).1, x ∈ a.1 ∨ x ∈ b.1 := (ex_pl b a.1).choose_spec.2.1
theorem mem_pl' {a b : CNF X} : ∀ x ∈ b.1, x ∈ (pl a b).1 := (ex_pl b a.1).choose_spec.2.2
theorem le_pl (a b : CNF X) : b ≤ pl a b := os_mono.le_iff_le.1 (by rw [os_pl]; exact le_add_self)
theorem le_pl' (a b : CNF X) : a ≤ pl a b := os_mono.le_iff_le.1 (by rw [os_pl]; exact le_self_add)
theorem pl_lt {a b b' : CNF X} : pl a b < pl a b' ↔ b < b' := by rw [← os_mono.lt_iff_lt, os_pl, os_pl, add_lt_add_iff_left, os_mono.lt_iff_lt]
theorem lt_pl (a : CNF X) (x) : a < pl a (sg x) := os_mono.lt_iff_lt.1 (by rw [os_pl, os_sg]; exact lt_add_of_pos_right _ (pw_pos x))
theorem pl_sg_lt {a a' : CNF X} {x y : X} (h : a < pl a' (sg y)) (l : x < y) : pl a (sg x) < pl a' (sg y) := by
  rw [← os_mono.lt_iff_lt, os_pl, os_sg] at *
  rw [os_pl, os_sg]
  rcases lt_or_ge (os a) (os a') with q | q
  · exact (add_le_add_left q.le _).trans_lt ((add_lt_add_iff_left _).2 (pw_lt l))
  · obtain ⟨δ, e⟩ := exists_add_of_le q
    rw [e] at h ⊢
    rw [add_assoc, add_lt_add_iff_left]
    exact pw_add ((add_lt_add_iff_left _).1 h) (pw_lt l)
theorem abs_lt {x y : X} (l : x < y) {ζ r : Ordinal} (h : ζ < pw y + r) : pw x + ζ < pw y + r := by
  rcases lt_or_ge ζ (pw y) with q | q
  · exact (pw_add (pw_lt l) q).trans_le le_self_add
  · rwa [pw_abs (pw_lt l) q]
end val

namespace Bz
variable {m : ℕ} (B : Bz m X)
/-- x is seen in q as a point of level j: on the way only levels above j are opened. -/
inductive Vis (j : ℕ) (x : X) : CNF X → Prop
  | pt {q} : x ∈ q.1 → B.lv x ≤ j → Vis j x q
  | go {y q} : y ∈ q.1 → j < B.lv y → Vis j x (B.arg y) → Vis j x q
variable {B}
section vis
variable {j k : ℕ} {x y : X} {q σ : CNF X}
theorem Vis.lev (h : B.Vis j x q) : B.lv x ≤ j := by
  induction h with
  | pt _ h => exact h
  | go _ _ _ ih => exact ih
theorem Vis.sub {q'} (h : ∀ y ∈ q.1, y ∈ q'.1) (g : B.Vis j x q) : B.Vis j x q' := by
  cases g with
  | pt a b => exact .pt (h _ a) b
  | go a b c => exact .go (h _ a) b c
theorem vis_iff : B.Vis j x q ↔ ∃ y ∈ q.1, B.Vis j x (sg y) := by
  constructor
  · intro g
    cases g with
    | pt a b => exact ⟨x, a, .pt (by simp [sg]) b⟩
    | go a b c => exact ⟨_, a, .go (by simp [sg]) b c⟩
  · rintro ⟨y, h, g⟩; exact g.sub fun z hz => by rw [List.mem_singleton.1 hz]; exact h
theorem not_vis_nl : ¬ B.Vis j x nl := fun h => by cases h with | pt a => cases a | go a => cases a
theorem vis_low (h : B.lv y ≤ j) : B.Vis j x (sg y) ↔ x = y := by
  constructor
  · intro g
    cases g with
    | pt a b => exact List.mem_singleton.1 a
    | go a b c => rw [List.mem_singleton.1 a] at b; omega
  · rintro rfl; exact .pt (by simp [sg]) h
theorem vis_high (h : j < B.lv y) : B.Vis j x (sg y) ↔ B.Vis j x (B.arg y) := by
  constructor
  · intro g
    cases g with
    | pt a b => rw [List.mem_singleton.1 a] at b; omega
    | go a b c => rwa [List.mem_singleton.1 a] at c
  · intro g; exact .go (by simp [sg]) h g
theorem Vis.gi (g : B.Vis j x q) (h : B.lv x = j) : Gi B.lv B.arg j q (B.arg x) := by
  induction g with
  | pt a b => exact .mk a h.ge
  | go a b _ ih => exact .go a b.le ih
theorem Vis.of_gi (g : Gi B.lv B.arg k q σ) (h : j < k) (v : B.Vis j x σ) : B.Vis j x q := by
  induction g with
  | mk a b => exact .go a (h.trans_le b) v
  | go a b _ ih => exact .go a (h.trans_le b) (ih v)
/-- Each argument that counts lies below one that is seen. -/
theorem ex_vis (g : Gi B.lv B.arg k q σ) : ∃ x, k ≤ B.lv x ∧ B.Vis (B.lv x) x q ∧ σ ≤ B.arg x := by
  induction g with
  | mk a b => exact ⟨_, b, .pt a le_rfl, le_rfl⟩
  | @go τ y σ a b _ ih =>
    obtain ⟨x, h1, h2, h3⟩ := ih
    rcases lt_or_ge (B.lv x) (B.lv y) with l | l
    · exact ⟨x, h1, .go a l h2, h3⟩
    · exact ⟨y, b, .pt a le_rfl, h3.trans (B.nf _ _ ((h2.gi rfl).anti l)).le⟩
theorem gi_fin (k) : ∀ q : CNF X, {σ | Gi B.lv B.arg k q σ}.Finite := by
  have key : ∀ x, {σ | Gi B.lv B.arg k (B.arg x) σ}.Finite → True := fun _ _ => trivial
  have st : ∀ q : CNF X, (∀ y ∈ q.1, {σ | Gi B.lv B.arg k (B.arg y) σ}.Finite) → {σ | Gi B.lv B.arg k q σ}.Finite := fun q h => by
    refine ((List.finite_toSet q.1).biUnion (t := fun y => insert (B.arg y) {σ | Gi B.lv B.arg k (B.arg y) σ}) fun y hy => (h y hy).insert _).subset fun σ g => ?_
    simp only [mem_iUnion]
    cases (g : Gi B.lv B.arg k q σ) with
    | mk a b => exact ⟨_, a, .inl rfl⟩
    | go a b c => exact ⟨_, a, .inr c⟩
  exact fun q => st q fun y _ => B.wf.induction (C := fun y => {σ | Gi B.lv B.arg k (B.arg y) σ}.Finite) y fun x ih => st _ ih
theorem ex_max (B : Bz m X) (k q) : ∃ s : CNF X, (s = nl ∨ Gi B.lv B.arg k q s) ∧ ∀ σ, Gi B.lv B.arg k q σ → σ ≤ s := by
  rcases {σ | Gi B.lv B.arg k q σ}.eq_empty_or_nonempty with h | h
  · exact ⟨nl, .inl rfl, fun σ g => absurd (h ▸ g : σ ∈ (∅ : Set _)) (notMem_empty _)⟩
  · obtain ⟨s, h1, h2⟩ := exists_max_image _ id (gi_fin (B := B) k q) h
    exact ⟨s, .inr h1, h2⟩
end vis

/-! ### The tower -/
section tower
variable [WellFoundedLT X] (B) (hB : ∀ x, B.lv x ≤ m)
/-- The greatest σ in G_k q, or 0. -/
noncomputable def mx (k : ℕ) (q : CNF X) : CNF X := (B.ex_max k q).choose
omit [WellFoundedLT X] in
theorem mx_or (k q) : B.mx k q = nl ∨ Gi B.lv B.arg k q (B.mx k q) := (B.ex_max k q).choose_spec.1
omit [WellFoundedLT X] in
theorem le_mx {k q σ} (h : Gi B.lv B.arg k q σ) : σ ≤ B.mx k q := (B.ex_max k q).choose_spec.2 σ h
omit [WellFoundedLT X] in
theorem mx_anti {j k q} (h : j ≤ k) : B.mx k q ≤ B.mx j q := by
  rcases B.mx_or k q with e | g
  · rw [e]; exact nl_le _
  · exact B.le_mx (g.anti h)
include hB
omit [WellFoundedLT X] in
theorem arg_lt : ∀ y, B.lv y = m → B.arg y < sg y := fun y => B.wf.induction (C := fun y => B.lv y = m → B.arg y < sg y) y fun y ih h => by
  rcases e : B.arg y with ⟨l, hl⟩
  cases l with
  | nil => exact nl_lt_sg y
  | cons a l =>
    refine (cnf_lt_iff _ _).2 (.rel ((B.lt_iff _ _).2 ?_))
    rcases (hB a).lt_or_eq with q | q
    · exact .inl (by omega)
    · have ha : a ∈ (B.arg y).1 := by rw [e]; simp
      exact .inr ⟨q.trans h.symm, (ih a ha q).trans_le (sg_le ha)⟩
theorem ex_top (q : CNF X) : ∃ x, B.lv x = m ∧ B.arg x = q := B.ex m le_rfl q fun σ g => by
  cases g with
  | mk a b => exact (B.arg_lt hB _ (le_antisymm (hB _) b)).trans_le (sg_le a)
  | @go _ y _ a b c =>
    have e := le_antisymm (hB y) b
    exact (B.nf y _ (by rw [e]; exact c)).trans ((B.arg_lt hB _ e).trans_le (sg_le a))
/-- D_m q: at the top level nothing is lost. -/
noncomputable def tp (q : CNF X) : X := (B.ex_top hB q).choose
theorem lv_tp (q) : B.lv (B.tp hB q) = m := (B.ex_top hB q).choose_spec.1
theorem arg_tp (q) : B.arg (B.tp hB q) = q := (B.ex_top hB q).choose_spec.2
theorem tp_lt {q q'} : B.tp hB q < B.tp hB q' ↔ q < q' := by
  rw [B.lt_iff, lv_tp, lv_tp, arg_tp, arg_tp]; simp
theorem tp_mono : StrictMono (B.tp hB) := fun _ _ h => (B.tp_lt hB).2 h
theorem lt_tp (q) : q < sg (B.tp hB q) := by have := B.arg_lt hB _ (B.lv_tp hB q); rwa [arg_tp] at this
theorem ex_nm {k} (hk : k ≤ m) (q : CNF X) : ∃ x, B.lv x = k ∧ B.arg x = pl (B.mx k q) (sg (B.tp hB q)) := B.ex k hk _ fun σ g => by
  have key : ∀ σ, Gi B.lv B.arg k q σ → σ < pl (B.mx k q) (sg (B.tp hB q)) := fun σ g => (B.le_mx g).trans_lt (lt_pl _ _)
  have g' : Gi B.lv B.arg k (B.mx k q) σ ∨ Gi B.lv B.arg k (sg (B.tp hB q)) σ := by
    cases g with
    | mk a b => exact (mem_pl _ a).imp (fun a => .mk a b) fun a => .mk a b
    | go a b c => exact (mem_pl _ a).imp (fun a => .go a b c) fun a => .go a b c
  rcases g' with g | g
  · rcases B.mx_or k q with e | h
    · rw [e] at g; cases g with | mk a => cases a | go a => cases a
    · exact key _ (h.trans g)
  · cases g with
    | mk a b => rw [List.mem_singleton.1 a, arg_tp]; exact (B.lt_tp hB q).trans_le (le_pl _ _)
    | go a b c => rw [List.mem_singleton.1 a, arg_tp] at c; exact key _ c
/-- The collapse of q to level k, for any q. -/
noncomputable def nm (k : ℕ) (q : CNF X) : X := if h : k ≤ m then (B.ex_nm hB h q).choose else B.tp hB q
theorem lv_nm {k} (hk : k ≤ m) (q) : B.lv (B.nm hB k q) = k := by rw [nm, dif_pos hk]; exact (B.ex_nm hB hk q).choose_spec.1
theorem arg_nm {k} (hk : k ≤ m) (q) : B.arg (B.nm hB k q) = pl (B.mx k q) (sg (B.tp hB q)) := by rw [nm, dif_pos hk]; exact (B.ex_nm hB hk q).choose_spec.2

/-- The exponent of a term, seen from the top. -/
noncomputable def xp (p : X) : CNF X := if B.lv p = m then pl (sg (B.tp hB nl)) (B.arg p) else sg p
theorem xp_mono : StrictMono (B.xp hB) := fun p p' h => by
  unfold xp
  have h' := (B.lt_iff _ _).1 h
  have h1 := hB p; have h2 := hB p'
  split_ifs with a b b
  · exact pl_lt.2 (h'.resolve_left (by omega)).2
  · omega
  · exact (sg_lt ((B.lt_iff _ _).2 (.inl (by rw [lv_tp]; omega)))).trans_le (le_pl' _ _)
  · exact sg_lt h
theorem xp_tp (a) : B.xp hB (B.tp hB a) = pl (sg (B.tp hB nl)) a := by rw [xp, if_pos (B.lv_tp hB a), arg_tp]
noncomputable def mu (x : CNF X) (p : X) : X := B.tp hB (pl (sg (B.tp hB x)) (B.xp hB p))
noncomputable def tt (x : CNF X) : X := B.tp hB (sg (B.tp hB x))
theorem mu_mono (x) : StrictMono (B.mu hB x) := fun _ _ h => (B.tp_lt hB).2 (pl_lt.2 (B.xp_mono hB h))
theorem tt_le (x p) : B.tt hB x ≤ B.mu hB x p := (B.tp_mono hB).monotone (le_pl' _ _)
theorem le_mu (x p) : p ≤ B.mu hB x p := not_lt.1 fun l => by
  have h := (B.lt_iff _ _).1 l
  rw [mu, lv_tp, arg_tp] at h
  rcases h with h | ⟨h, h'⟩
  · exact absurd (hB p) (by omega)
  · rw [xp, if_pos h.symm] at h'
    exact absurd h' (not_lt.2 ((le_pl _ _).trans (le_pl _ _)))
/-- It counts like ω^(ω^x) · (z + 1), and keeps all parts of x and z. -/
noncomputable def cc (x z : CNF X) : CNF X := ⟨z.1.map (B.mu hB x) ++ [B.tt hB x], by
  rw [List.pairwise_append]
  refine ⟨z.2.map _ fun a b h => (B.mu_mono hB x).monotone h, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_singleton.1 hb]; exact B.tt_le hB x p⟩
theorem tt_mem (x z) : B.tt hB x ∈ (B.cc hB x z).1 := by simp [cc]
theorem lt_cc (x z) : z < B.cc hB x z := (cnf_lt_iff _ _).2 (lex_self (B.le_mu hB x) _)
theorem cc_lt {x z y w} (l : x < y ∨ x = y ∧ z < w) (h : z < B.cc hB y w) : B.cc hB x z < B.cc hB y w := by
  rcases l with l | ⟨rfl, l⟩
  · refine (cnf_lt_iff _ _).2 (lex_fix (fun p hp => ?_) ((cnf_lt_iff _ _).1 h))
    have hxy : B.tp hB x < B.tp hB y := (B.tp_lt hB).2 l
    have h0y : B.tp hB nl < B.tp hB y := (B.tp_lt hB).2 ((nl_le x).trans_lt l)
    obtain ⟨a, r, rfl, ha⟩ : ∃ a r, p = B.tp hB a ∧ os a = pw (B.tp hB y) + r := by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
        exact ⟨_, _, rfl, by rw [os_pl, os_sg]⟩
      · rw [List.mem_singleton.1 hp]; exact ⟨_, 0, rfl, by rw [os_sg, add_zero]⟩
    have hx : os (B.xp hB (B.tp hB a)) = pw (B.tp hB y) + r := by
      rw [xp_tp, os_pl, os_sg, ha, pw_abs (pw_lt h0y) le_self_add]
    refine ⟨fun p' hp' => (B.tp_lt hB).2 (os_mono.lt_iff_lt.1 ?_), congrArg (B.tp hB) (os_mono.injective ?_), (B.tp_lt hB).2 (os_mono.lt_iff_lt.1 ?_)⟩
    · rw [os_pl, os_sg, ha]
      exact abs_lt hxy (hx ▸ os_mono (B.xp_mono hB hp'))
    · rw [os_pl, os_sg, hx, ha, pw_abs (pw_lt hxy) le_self_add]
    · rw [os_sg, ha]; exact (pw_lt hxy).trans_le le_self_add
  · exact (cnf_lt_iff _ _).2 (lex_map (B.mu_mono hB x) (B.tt_le hB x) ((cnf_lt_iff _ _).1 l))

omit hB in
theorem vis_pl {j x a b} (h : B.Vis j x (pl a b)) : B.Vis j x a ∨ B.Vis j x b := by
  cases h with
  | pt a b => exact (mem_pl _ a).imp (fun a => .pt a b) fun a => .pt a b
  | go a b c => exact (mem_pl _ a).imp (fun a => .go a b c) fun a => .go a b c
theorem vis_tp {j x q} (hj : j < m) : B.Vis j x (sg (B.tp hB q)) ↔ B.Vis j x q := by
  rw [vis_high (by rw [lv_tp]; exact hj), arg_tp]
theorem vis_xp {j x p} (hj : j < m) : B.Vis j x (B.xp hB p) ↔ B.Vis j x (sg p) := by
  unfold xp
  split_ifs with e
  · rw [vis_high (y := p) (by omega)]
    exact ⟨fun h => (B.vis_pl h).resolve_left fun h => not_vis_nl ((B.vis_tp hB hj).1 h), fun h => h.sub mem_pl'⟩
  · rfl
theorem vis_cc {j e x z} (hj : j < m) : B.Vis j e (B.cc hB x z) ↔ B.Vis j e x ∨ B.Vis j e z := by
  rw [vis_iff, vis_iff (q := z)]
  constructor
  · rintro ⟨y, hy, h⟩
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      rcases B.vis_pl ((B.vis_tp hB hj).1 h) with h | h
      · exact .inl ((B.vis_tp hB hj).1 h)
      · exact .inr ⟨p, hp, (B.vis_xp hB hj).1 h⟩
    · rw [List.mem_singleton.1 hy] at h
      exact .inl ((B.vis_tp hB hj).1 ((B.vis_tp hB hj).1 h))
  · rintro (h | ⟨p, hp, h⟩)
    · exact ⟨_, B.tt_mem hB x z, (B.vis_tp hB hj).2 ((B.vis_tp hB hj).2 h)⟩
    · exact ⟨B.mu hB x p, List.mem_append_left _ (List.mem_map_of_mem hp), (B.vis_tp hB hj).2 (((B.vis_xp hB hj).2 h).sub mem_pl')⟩

/-- **Buchholz's sums with levels ≤ m form a tower of m + 1 levels.** -/
theorem ex_lvB : ∃ N : Lv m (CNF X), ∀ q, N.d 0 q = if 0 < m then sg (B.nm hB 0 q) else q := by
  obtain ⟨u, hu, au⟩ := B.ex 0 (Nat.zero_le _) nl fun σ g => by cases g with | mk a => cases a | go a => cases a
  obtain ⟨v, hv, av⟩ := B.ex 0 (Nat.zero_le _) (sg u) fun σ g => by
    cases g with
    | mk a b => rw [List.mem_singleton.1 a, au]; exact nl_lt_sg u
    | go a b c => rw [List.mem_singleton.1 a, au] at c; cases c with | mk a => cases a | go a => cases a
  have nl_nm : ∀ k ≤ m, ∀ q, nl < B.arg (B.nm hB k q) := fun k hk q => by rw [arg_nm B hB hk]; exact (nl_le _).trans_lt (lt_pl _ _)
  have low : ∀ {y x z}, B.lv y < m → sg y < B.cc hB x z := fun {y x z} h =>
    (sg_lt ((B.lt_iff y (B.tt hB x)).2 (.inl (by rw [tt, lv_tp]; exact h)))).trans_le (sg_le (B.tt_mem hB x z))
  refine ⟨{
    c := fun x z _ => B.cc hB x z
    lt_c := fun _ => B.lt_cc hB _ _
    c_lt := fun _ _ => B.cc_lt hB
    o := sg u
    o1 := sg v
    o_lt := sg_lt ((B.lt_iff _ _).2 (.inr ⟨hu.trans hv.symm, by rw [au, av]; exact nl_lt_sg u⟩))
    d := fun k q => if k < m then sg (B.nm hB k q) else q
    P := fun j e q => ∃ x, B.Vis j x q ∧ e = sg x
    dm := fun q => if_neg (lt_irrefl _)
    A1 := ?_, A2 := ?_, A3 := ?_, A4 := ?_, A4' := ?_, A5 := ?_, B4 := ?_, B5 := ?_ }, fun q => rfl⟩
  · rintro j e q hj ⟨x, h, rfl⟩
    rw [if_pos hj]
    refine sg_lt ((B.lt_iff _ _).2 ?_)
    rw [lv_nm B hB hj.le, arg_nm B hB hj.le]
    exact h.lev.lt_or_eq.imp_right fun e => ⟨e, (B.le_mx (h.gi e)).trans_lt (lt_pl _ _)⟩
  · intro k q q' hk l h
    rcases hk.lt_or_eq with hk' | rfl
    · rw [if_pos hk', if_pos hk']
      refine sg_lt ((B.lt_iff _ _).2 (.inr ⟨by rw [lv_nm B hB hk, lv_nm B hB hk], ?_⟩))
      rw [arg_nm B hB hk, arg_nm B hB hk]
      refine pl_sg_lt ?_ ((B.tp_lt hB).2 l)
      rcases B.mx_or k q with e | g
      · rw [e]; exact (nl_le _).trans_lt (lt_pl _ _)
      · obtain ⟨x, h1, h2, h3⟩ := ex_vis g
        refine h3.trans_lt ?_
        rcases (hB x).lt_or_eq with q1 | q1
        · have := h _ h1 q1 _ ⟨x, h2, rfl⟩
          rw [if_pos q1] at this
          have := (B.lt_iff _ _).1 (sg_mono.lt_iff_lt.1 this)
          rw [lv_nm B hB q1.le, arg_nm B hB q1.le] at this
          refine (this.resolve_left (lt_irrefl _)).2.trans_le (os_mono.le_iff_le.1 ?_)
          rw [os_pl, os_pl]; exact add_le_add_left (os_mono.monotone (B.mx_anti h1)) _
        · have hx : x ∈ q.1 := by
            cases h2 with
            | pt a => exact a
            | @go y _ a b => have := hB y; omega
          exact ((B.arg_lt hB x q1).trans_le (sg_le hx)).trans (l.trans ((B.lt_tp hB q').trans_le (le_pl _ _)))
    · rwa [if_neg (lt_irrefl _), if_neg (lt_irrefl _)]
  · intro j k q x z _ l hk
    rw [if_pos (l.trans_le hk)]
    have e := lv_nm B hB (l.le.trans hk) q
    split_ifs with h
    · exact sg_lt ((B.lt_iff _ _).2 (.inl (by rw [e, lv_nm B hB hk]; exact l)))
    · exact low (by omega)
  · intro j k e q l hj
    rw [if_pos (l.trans_lt hj)]
    have h : B.lv (B.nm hB k q) ≤ j := by rw [lv_nm B hB (l.trans hj.le)]; exact l
    constructor
    · rintro ⟨x, h', rfl⟩; rw [(vis_low h).1 h']
    · rintro rfl; exact ⟨_, (vis_low h).2 rfl, rfl⟩
  · intro j k e q l hk
    split_ifs with hk'
    · refine exists_congr fun x => and_congr_left fun _ => ?_
      rw [vis_high (by rw [lv_nm B hB hk]; exact l), arg_nm B hB hk]
      constructor
      · intro h
        rcases B.vis_pl h with h | h
        · rcases B.mx_or k q with e | g
          · rw [e] at h; exact absurd h not_vis_nl
          · exact h.of_gi g l
        · exact (B.vis_tp hB (l.trans hk')).1 h
      · intro h; exact ((B.vis_tp hB (l.trans hk')).2 h).sub mem_pl'
    · rfl
  · intro j e x z _ hj
    constructor
    · rintro ⟨y, h, rfl⟩; exact ((B.vis_cc hB hj).1 h).imp (fun h => ⟨y, h, rfl⟩) fun h => ⟨y, h, rfl⟩
    · rintro (⟨y, h, rfl⟩ | ⟨y, h, rfl⟩); exacts [⟨y, (B.vis_cc hB hj).2 (.inl h), rfl⟩, ⟨y, (B.vis_cc hB hj).2 (.inr h), rfl⟩]
  · intro k x z _ hk
    split_ifs with h
    · refine sg_lt ((B.lt_iff _ _).2 ?_)
      rw [hu, au, lv_nm B hB hk]
      exact (Nat.zero_le k).lt_or_eq.imp_right fun e => ⟨e, nl_nm k hk _⟩
    · refine (sg_lt ((B.lt_iff _ _).2 ?_)).trans_le (sg_le (B.tt_mem hB x z))
      rw [hu, au, tt, lv_tp, arg_tp]
      exact (Nat.zero_le m).lt_or_eq.imp_right fun e => ⟨e, nl_lt_sg _⟩
  · intro j e _
    have h : B.lv u ≤ j := by omega
    constructor
    · rintro ⟨x, h', rfl⟩; rw [(vis_low h).1 h']
    · rintro rfl; exact ⟨_, (vis_low h).2 rfl, rfl⟩

/-- **The word 0 (m + 2) has at most the size of the terms D_0 τ with levels ≤ m.** -/
theorem start_le : (RoadFootReachEnds.ends (RoadFootTwoAll.start m)).rank ≤ typeLT {x : X // B.lv x = 0} := by
  obtain ⟨N, hN⟩ := B.ex_lvB hB
  rcases Nat.eq_zero_or_pos m with e | e
  · refine start_le_of N (fun q => ⟨B.tp hB q, (B.lv_tp hB q).trans e⟩) fun q q' h => ?_
    rw [hN, hN, if_neg (by omega), if_neg (by omega)] at h
    exact (B.tp_lt hB).2 h
  · refine start_le_of N (fun q => ⟨B.nm hB 0 q, lv_nm B hB e.le q⟩) fun q q' h => ?_
    rw [hN, hN, if_pos e, if_pos e] at h
    exact (sg_mono (X := X)).lt_iff_lt.1 (show sg (B.nm hB 0 q) < sg (B.nm hB 0 q') from h)
end tower
end Bz
end LogicUnity.CrossRepo.RoadFootBuchholz
