import LogicUnity.CrossRepo.RoadRankBDecide

/-!
# RANK (c): the forest law

After the six tail rows `tail j q` of the Mixed base change, put the rows `enc x q (q+6)` of
an ordered forest `x` whose roots have the first tail row `q` as parent (limit rows only).

* `cut n x`: the `n`-th term of the forest's own fundamental sequence (drop the last leaf,
  take `n` copies of the subtree of its parent).
* `fn x`: the change of the function, by recursion along these fundamental sequences:
  `fn nil = largeOn`; `fn (x + leaf) G` enumerates the common fixed points of the finite
  iterates `(fn x)^[n] G`; for a limit forest `fn x G` enumerates the common fixed points of
  the `fn (cut n x) G`.
* `forest x`: the tail change with rows `tail j q ++ enc x q (q+6)` and function `fn x`.
* `forest_sound`: **every forest gives a sound tail change.**
* `fn_anti`, `fn_congr`, `fn_fixes`: over a supported base the function depends only on the
  ordinal `x.o < ε₀` of the forest, and the values of a larger forest are fixed points of
  every smaller one.  So `fn x` is the `x.o`-th iterate of the diagonal.
* `next_lt`, `rank_strict`: the first values are strictly increasing in `x.o`.
-/

namespace LogicUnity.CrossRepo.RoadRankC
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open BOPath.Projection (stableSup)
open Order (IsNormal)
open RoadRankA RoadRankB
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {G : O → O} {z : O} {n k m : ℕ} {β : O}

/-! ### The fundamental sequence of a forest -/

/-- Drop the last leaf and take `n` copies of the subtree of its parent.  On a forest whose
last tree is a single node: remove that node. -/
def cut (n : ℕ) : F → F
  | .nil => .nil
  | .snoc i c =>
    match c with
    | .nil => i
    | .snoc c' d =>
      match d with
      | .nil => F.rep n i c'
      | .snoc _ _ => .snoc i (cut n c)

theorem cut_leaf (n : ℕ) (i c' : F) : cut n (.snoc i (.snoc c' .nil)) = F.rep n i c' := rfl

theorem cut_deep (n : ℕ) (i c' d e : F) :
    cut n (.snoc i (.snoc c' (.snoc d e))) = .snoc i (cut n (.snoc c' (.snoc d e))) := rfl

/-- The terms are smaller, increasing, and their supremum is the forest. -/
theorem cut_facts : ∀ (k : F), k ≠ .nil → ∀ (i : F),
    (∀ n, (cut n (.snoc i k)).o < (F.snoc i k).o) ∧
    (∀ n, (cut n (.snoc i k)).o < (cut (n+1) (.snoc i k)).o) ∧
      ⨆ n : ℕ, (cut n (.snoc i k)).o = (F.snoc i k).o
  | .nil, h, _ => absurd rfl h
  | .snoc c' .nil, _, i => by
    have hlt : ∀ n : ℕ, i.o + ω ^ c'.o * (n : Ordinal) < i.o + ω ^ (c'.o + 1) := by
      intro n
      rw [← Order.succ_eq_add_one c'.o, opow_succ]
      exact (add_lt_add_iff_left _).2
        (mul_lt_mul_of_pos_left (natCast_lt_omega0 n) (F.omega_opow_pos _))
    have ho : (F.snoc i (.snoc c' .nil)).o = i.o + ω ^ (c'.o + 1) := by simp [F.o]
    refine ⟨fun n => ?_, fun n => ?_, ?_⟩
    · rw [cut_leaf, F.o_rep, ho]
      exact hlt _
    · rw [cut_leaf, cut_leaf]
      change (F.rep n i c').o < (F.rep n i c').o + ω ^ c'.o
      exact lt_add_of_pos_right _ (F.omega_opow_pos _)
    · rw [ho]
      apply le_antisymm
      · apply Ordinal.iSup_le
        intro n
        rw [cut_leaf, F.o_rep]
        exact (hlt _).le
      · rw [← Order.succ_eq_add_one c'.o, opow_succ, ← iSup_mul_natCast, Ordinal.add_iSup]
        apply Ordinal.iSup_le
        intro n
        calc i.o + ω ^ c'.o * (n : Ordinal)
            = (cut n (.snoc i (.snoc c' .nil))).o := by rw [cut_leaf, F.o_rep]
          _ ≤ _ := Ordinal.le_iSup (fun m => (cut m (.snoc i (.snoc c' .nil))).o) n
  | .snoc c' (.snoc d e), _, i => by
    obtain ⟨ih1, ih2, ih3⟩ := cut_facts (.snoc d e) (by simp) c'
    refine ⟨fun n => ?_, fun n => ?_, ?_⟩
    · rw [cut_deep]
      exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (ih1 n))
    · rw [cut_deep, cut_deep]
      exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (ih2 n))
    · have h1 : ∀ n, (cut n (.snoc i (.snoc c' (.snoc d e)))).o
          = i.o + ω ^ (cut n (.snoc c' (.snoc d e))).o := fun n => by rw [cut_deep]; rfl
      simp only [h1]
      have h2 : (F.snoc i (.snoc c' (.snoc d e))).o = i.o + ω ^ (F.snoc c' (.snoc d e)).o := rfl
      rw [h2, ← ih3, (isNormal_opow one_lt_omega0).map_iSup (Ordinal.bddAbove_of_small),
        (isNormal_add_right i.o).map_iSup (Ordinal.bddAbove_of_small)]

theorem o_eq_zero : ∀ x : F, x.o = 0 → x = .nil
  | .nil, _ => rfl
  | .snoc i c, h => by
    have p := F.omega_opow_pos c.o
    have : (0 : O) < i.o + ω ^ c.o := p.trans_le le_add_self
    exact absurd h this.ne'

/-- A forest whose last tree has a child is not of successor value. -/
theorem lim_ne_succ (i c d : F) (a : O) : (F.snoc i (.snoc c d)).o ≠ a+1 := by
  intro e
  obtain ⟨f1, _, f3⟩ := cut_facts (.snoc c d) (by simp) i
  have l : a < ⨆ n : ℕ, (cut n (.snoc i (.snoc c d))).o := by
    rw [f3, e]; exact lt_add_one a
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp l
  have := f1 n
  rw [e] at this
  exact (hn.trans_le (Order.lt_add_one_iff.mp this)).false

/-! ### The function, by recursion along the fundamental sequences -/

/-- The change of the function for a forest. -/
noncomputable def fn : F → (O → O) → O → O
  | .nil => largeOn
  | .snoc i .nil => fun G => derivFamily fun n : ℕ => (fn i)^[n] G
  | .snoc i (.snoc c d) => fun G =>
      derivFamily fun n : ℕ => fn (cut n (.snoc i (.snoc c d))) G
termination_by x => x.o
decreasing_by
  · simp [F.o]
  · exact (cut_facts _ (by simp) i).1 n

theorem fn_nil : fn .nil = largeOn := by rw [fn]

theorem fn_succ (i : F) :
    fn (.snoc i .nil) = fun G => derivFamily fun n : ℕ => (fn i)^[n] G := by rw [fn]

theorem fn_lim (i c d : F) : fn (.snoc i (.snoc c d)) =
    fun G => derivFamily fun n : ℕ => fn (cut n (.snoc i (.snoc c d))) G := by rw [fn]

/-- The tail change of a forest: the six tail rows, then the forest under the first of them. -/
noncomputable def forest (x : F) : TailOp where
  rows j q := tail j q ++ enc x q (q+6)
  len := 6 + size x
  on := fn x

/-! ### Rows -/

theorem enc_lift : ∀ (c : F) {s d p i : ℕ}, 3 ≤ s → 3 ≤ p → s ≤ i →
    liftAt s d (enc c p i) = enc c (sh s d p) (i+d)
  | .nil, _, _, _, _, _, _, _ => rfl
  | .snoc a k, s, d, p, i, hs, hp, hi => by
    have e : sh s d (i+size a) = i+d+size a := by rw [sh, if_neg (by omega)]; omega
    have r := lift_row (d:=d) hs hp (show s ≤ i+size a by omega)
    have k' := enc_lift k (d:=d) hs (show 3 ≤ i+size a by omega)
      (show s ≤ i+size a+1 by omega)
    rw [e] at k'
    change liftAt s d (enc a p i ++ ([nodeRow p (i+size a)] ++
        enc k (i+size a) (i+size a+1))) =
      enc a (sh s d p) (i+d) ++ ([nodeRow (sh s d p) (i+d+size a)] ++
        enc k (i+d+size a) (i+d+size a+1))
    rw [lift_append, lift_append, enc_lift a hs hp hi, r, k',
      show i+size a+d = i+d+size a by omega, show i+size a+1+d = i+d+size a+1 by omega]

theorem size_rep (n : ℕ) (i c : F) : size (F.rep n i c) = size i + (size c+1)*n := by
  induction n with
  | zero => simp [F.rep]
  | succ n ih =>
    change size (F.rep n i c) + size c + 1 = _
    rw [ih, Nat.mul_succ]; omega

/-- The Qi copy of a tree is the next sibling. -/
theorem unit_lift (c : F) {p u : ℕ} (d : ℕ) (hp : 3 ≤ p) (l : p < u) :
    liftAt u d (nodeRow p u :: enc c u (u+1)) = nodeRow p (u+d) :: enc c (u+d) (u+d+1) := by
  have a : sh u d p = p := if_pos l
  have b : sh u d u = u+d := if_neg (lt_irrefl u)
  have r := lift_row (s:=u) (d:=d) (i:=p) (j:=u) (by omega) hp le_rfl
  have k := enc_lift c (s:=u) (d:=d) (p:=u) (i:=u+1) (by omega) (by omega) (by omega)
  rw [a] at r
  rw [b] at k
  change liftAt u d ([nodeRow p u] ++ enc c u (u+1)) =
    [nodeRow p (u+d)] ++ enc c (u+d) (u+d+1)
  rw [lift_append, r, k, show u+1+d = u+d+1 by omega]

theorem copies_succ (a : ℕ) (B : Pat) (k : ℕ) :
    RawTransientClosure.copies a B (k+1) =
      RawTransientClosure.copies a B k ++ liftAt a (B.length*k) B := rfl

theorem enc_rep (i c : F) {p s : ℕ} (hp : 3 ≤ p) (l : p < s) (n : ℕ) :
    enc (F.rep n i c) p s = enc i p s ++ RawTransientClosure.copies (s+size i)
      (nodeRow p (s+size i) :: enc c (s+size i) (s+size i+1)) n := by
  induction n with
  | zero => exact (List.append_nil _).symm
  | succ n ih =>
    have len : (nodeRow p (s+size i) :: enc c (s+size i) (s+size i+1)).length = size c+1 := by
      rw [List.length_cons, length_enc]
    have u := unit_lift c ((size c+1)*n) hp (show p < s+size i by omega)
    rw [copies_succ, len, u, ← List.append_assoc, ← ih]
    change enc (F.rep n i c) p s ++ nodeRow p (s+size (F.rep n i c)) ::
        enc c (s+size (F.rep n i c)) (s+size (F.rep n i c)+1) = _
    rw [size_rep, show s+(size i+(size c+1)*n) = s+size i+(size c+1)*n by omega]

/-- The rows before the unit of a limit forest. -/
def hd : F → ℕ → ℕ → Pat
  | .nil, _, _ => []
  | .snoc i c, p, s =>
    match c with
    | .nil => enc i p s
    | .snoc _ d =>
      match d with
      | .nil => enc i p s
      | .snoc _ _ => enc i p s ++ nodeRow p (s+size i) :: hd c (s+size i) (s+size i+1)

/-- The unit of a limit forest: the subtree of the parent of the last leaf, without it. -/
def un : F → ℕ → ℕ → Pat
  | .nil, _, _ => []
  | .snoc i c, p, s =>
    match c with
    | .nil => []
    | .snoc c' d =>
      match d with
      | .nil => nodeRow p (s+size i) :: enc c' (s+size i) (s+size i+1)
      | .snoc _ _ => un c (s+size i) (s+size i+1)

def hl : F → ℕ
  | .nil => 0
  | .snoc i c =>
    match c with
    | .nil => size i
    | .snoc _ d =>
      match d with
      | .nil => size i
      | .snoc _ _ => size i + 1 + hl c

def ul : F → ℕ
  | .nil => 0
  | .snoc _ c =>
    match c with
    | .nil => 0
    | .snoc c' d =>
      match d with
      | .nil => size c' + 1
      | .snoc _ _ => ul c

/-- A limit forest is head, unit and one limit row whose parent is the first unit row; the
terms of its fundamental sequence are head and copies of the unit. -/
theorem split : ∀ (k : F), k ≠ .nil → ∀ (i : F) (p s : ℕ),
    (hd (.snoc i k) p s).length = hl (.snoc i k) ∧
    (un (.snoc i k) p s).length = ul (.snoc i k) ∧
    0 < ul (.snoc i k) ∧
    enc (.snoc i k) p s = hd (.snoc i k) p s ++ un (.snoc i k) p s ++
      [nodeRow (s+hl (.snoc i k)) (s+hl (.snoc i k)+ul (.snoc i k))] ∧
    (3 ≤ p → p < s → ∀ n, enc (cut n (.snoc i k)) p s = hd (.snoc i k) p s ++
      RawTransientClosure.copies (s+hl (.snoc i k)) (un (.snoc i k) p s) n)
  | .nil, h, _, _, _ => absurd rfl h
  | .snoc c' .nil, _, i, p, s => by
    refine ⟨length_enc i p s, ?_, Nat.succ_pos _, ?_, fun hp l n => enc_rep i c' hp l n⟩
    · change (nodeRow p (s+size i) :: enc c' (s+size i) (s+size i+1)).length = size c'+1
      rw [List.length_cons, length_enc]
    · change enc i p s ++ nodeRow p (s+size i) :: (enc c' (s+size i) (s+size i+1) ++
          [nodeRow (s+size i) (s+size i+1+size c')]) =
        enc i p s ++ (nodeRow p (s+size i) :: enc c' (s+size i) (s+size i+1)) ++
          [nodeRow (s+size i) (s+size i+(size c'+1))]
      rw [List.append_assoc, List.cons_append,
        show s+size i+1+size c' = s+size i+(size c'+1) by omega]
  | .snoc c' (.snoc d e), _, i, p, s => by
    obtain ⟨a1, a2, a3, a4, a5⟩ := split (.snoc d e) (by simp) c' (s+size i) (s+size i+1)
    refine ⟨?_, a2, a3, ?_, fun hp l n => ?_⟩
    · change (enc i p s ++ nodeRow p (s+size i) ::
        hd (.snoc c' (.snoc d e)) (s+size i) (s+size i+1)).length =
          size i + 1 + hl (.snoc c' (.snoc d e))
      rw [List.length_append, List.length_cons, length_enc, a1]; omega
    · change enc i p s ++ nodeRow p (s+size i) ::
          enc (.snoc c' (.snoc d e)) (s+size i) (s+size i+1) =
        (enc i p s ++ nodeRow p (s+size i) ::
          hd (.snoc c' (.snoc d e)) (s+size i) (s+size i+1)) ++
          un (.snoc c' (.snoc d e)) (s+size i) (s+size i+1) ++
          [nodeRow (s+(size i+1+hl (.snoc c' (.snoc d e))))
            (s+(size i+1+hl (.snoc c' (.snoc d e)))+ul (.snoc c' (.snoc d e)))]
      rw [a4, show s+(size i+1+hl (.snoc c' (.snoc d e))) =
        s+size i+1+hl (.snoc c' (.snoc d e)) by omega]
      simp only [List.append_assoc, List.cons_append]
    · change enc i p s ++ nodeRow p (s+size i) ::
          enc (cut n (.snoc c' (.snoc d e))) (s+size i) (s+size i+1) =
        (enc i p s ++ nodeRow p (s+size i) ::
          hd (.snoc c' (.snoc d e)) (s+size i) (s+size i+1)) ++
          RawTransientClosure.copies (s+(size i+1+hl (.snoc c' (.snoc d e))))
            (un (.snoc c' (.snoc d e)) (s+size i) (s+size i+1)) n
      rw [a5 (by omega) (by omega) n, show s+(size i+1+hl (.snoc c' (.snoc d e))) =
        s+size i+1+hl (.snoc c' (.snoc d e)) by omega]
      simp only [List.append_assoc, List.cons_append]

theorem size_split (i c d : F) :
    size (.snoc i (.snoc c d)) = hl (.snoc i (.snoc c d)) + ul (.snoc i (.snoc c d)) + 1 := by
  obtain ⟨a1, a2, _, a4, _⟩ := split (.snoc c d) (by simp) i 0 0
  have := congrArg List.length a4
  rw [length_enc, List.length_append, List.length_append, a1, a2] at this
  simpa using this

/-! ### The three cases as tail changes -/

theorem forest_nil : forest .nil = large := by
  have e : fn .nil = largeOn := fn_nil
  unfold forest large
  rw [e]
  rfl

theorem forest_succ (i : F) : forest (.snoc i .nil) = (forest i).diag := by
  unfold forest TailOp.diag
  rw [fn_succ]
  congr 1
  funext j q
  change tail j q ++ (enc i q (q+6) ++ [nodeRow q (q+6+size i)]) =
    tail j q ++ enc i q (q+6) ++ [nodeRow q (q+(6+size i))]
  rw [List.append_assoc, Nat.add_assoc]

theorem forest_lim (i c d : F) : forest (.snoc i (.snoc c d)) =
    TailOp.limit (fun n => forest (cut n (.snoc i (.snoc c d))))
      (fun j q => tail j q ++ hd (.snoc i (.snoc c d)) q (q+6))
      (fun _ q => un (.snoc i (.snoc c d)) q (q+6))
      (6+hl (.snoc i (.snoc c d))) (ul (.snoc i (.snoc c d))) := by
  unfold forest TailOp.limit
  rw [fn_lim, size_split]
  congr 1
  · funext j q
    rw [(split (.snoc c d) (by simp) i q (q+6)).2.2.2.1]
    simp only [List.append_assoc, Nat.add_assoc]
  · omega

/-! ### The induction -/

/-- What is known below a level. -/
structure Below (β : O) : Prop where
  sound : ∀ w : F, w.o < β → (forest w).Sound
  anti : ∀ y x : F, y.o < β → x.o ≤ y.o → ∀ {T : ℕ → Pat} {G : O → O}, Jumps T G →
    Set.range (fn y G) ⊆ Set.range (fn x G)

theorem succ_fixed {x : F} (nor : IsNormal (fn x G)) {a : O}
    (h : a ∈ Set.range (fn (.snoc x .nil) G)) : fn x G a = a := by
  rw [fn_succ] at h
  obtain ⟨w, rfl⟩ := h
  exact derivFamily_fp (f := fun n : ℕ => (fn x)^[n] G) (i := 1) nor w

theorem lim_range {i c d : F} (nor : IsNormal (fn (cut n (.snoc i (.snoc c d))) G)) :
    Set.range (fn (.snoc i (.snoc c d)) G) ⊆
      Set.range (fn (cut n (.snoc i (.snoc c d))) G) := by
  rw [fn_lim]
  rintro _ ⟨w, rfl⟩
  exact ⟨_, derivFamily_fp (f := fun n : ℕ => fn (cut n (.snoc i (.snoc c d))) G) (i := n)
    nor w⟩

theorem o_succ (x : F) : (F.snoc x .nil).o = x.o+1 := by simp [F.o]

namespace Below
variable {x y w : F}

theorem normal (h : Below β) (l : w.o < β) (g : Jumps T G) : IsNormal (fn w G) :=
  ((h.sound w l).jumps g).normal

theorem fixes (h : Below β) (ly : y.o < β) (l : x.o < y.o) (g : Jumps T G) (a : O) :
    fn x G (fn y G a) = fn y G a :=
  succ_fixed (h.normal (l.trans ly) g)
    (h.anti y (.snoc x .nil) ly (by rw [o_succ]; exact Order.add_one_le_of_lt l) g ⟨a, rfl⟩)

theorem chain (h : Below β) (i c d : F) (e : (F.snoc i (.snoc c d)).o = β) :
    TailOp.Chain (fun n => forest (cut n (.snoc i (.snoc c d))))
      (fun j q => tail j q ++ hd (.snoc i (.snoc c d)) q (q+6))
      (fun _ q => un (.snoc i (.snoc c d)) q (q+6))
      (6+hl (.snoc i (.snoc c d))) (ul (.snoc i (.snoc c d))) where
  sound n := h.sound _ (by rw [← e]; exact (cut_facts _ (by simp) i).1 n)
  headLen j q := by
    rw [List.length_append, (split (.snoc c d) (by simp) i q (q+6)).1]; rfl
  unitLen j q := (split (.snoc c d) (by simp) i q (q+6)).2.1
  pos := (split (.snoc c d) (by simp) i 0 0).2.2.1
  rows n j q g l := by
    change tail j q ++ enc (cut n (.snoc i (.snoc c d))) q (q+6) = _
    rw [(split (.snoc c d) (by simp) i q (q+6)).2.2.2.2 (by omega) (by omega) n,
      List.append_assoc, Nat.add_assoc]
  nested {T G} g n a :=
    h.fixes (by rw [← e]; exact (cut_facts _ (by simp) i).1 (n+1))
      ((cut_facts _ (by simp) i).2.1 n) g a

/-- **Soundness at the level.** -/
theorem step (h : Below β) : ∀ y : F, y.o = β → (forest y).Sound
  | .nil, _ => by rw [forest_nil]; exact large_sound
  | .snoc i .nil, e => by
    rw [forest_succ]
    exact (h.sound i (by rw [← e, o_succ]; exact lt_add_one _)).diag
  | .snoc i (.snoc c d), e => by
    rw [forest_lim]
    exact (h.chain i c d e).limit_sound

/-- The ranges at the level are inside the ranges of everything below the level. -/
theorem lt_case (h : Below β) : ∀ (y x : F), y.o = β → x.o < β → Jumps T G →
    Set.range (fn y G) ⊆ Set.range (fn x G)
  | .nil, x, e, l, _ => by
    rw [← e] at l
    exact absurd l (not_lt_of_ge zero_le)
  | .snoc i .nil, x, e, l, g => by
    rw [← e, o_succ] at l
    have li : i.o < β := by rw [← e, o_succ]; exact lt_add_one _
    intro a m
    exact h.anti i x li (Order.lt_add_one_iff.mp l) g ⟨a, succ_fixed (h.normal li g) m⟩
  | .snoc i (.snoc c d), x, e, l, g => by
    obtain ⟨f1, _, f3⟩ := cut_facts (.snoc c d) (by simp) i
    rw [← e, ← f3] at l
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp l
    have ln : (cut n (.snoc i (.snoc c d))).o < β := by rw [← e]; exact f1 n
    exact (lim_range (h.normal ln g)).trans (h.anti _ x ln hn.le g)

theorem iter_eq {i i' : F} (s : (forest i).Sound)
    (q : ∀ {T : ℕ → Pat} {H : O → O}, Jumps T H → fn i H = fn i' H) (g : Jumps T G) (n : ℕ) :
    (fn i)^[n] G = (fn i')^[n] G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact q (s.support g n)

/-- Forests of the same value at the level have the same range. -/
theorem eq_case (h : Below β) : ∀ (x y : F), y.o = β → x.o = β → Jumps T G →
    Set.range (fn y G) ⊆ Set.range (fn x G)
  | .nil, y, e, l, _ => by
    rw [← l] at e
    rw [o_eq_zero y e]
  | .snoc i' .nil, y, e, l, g => by
    rw [o_succ] at l
    match y, e with
    | .nil, e =>
      rw [← l] at e
      exact absurd e.symm (Order.succ_ne_bot (a := i'.o))
    | .snoc i (.snoc c d), e =>
      exact absurd (e.trans l.symm) (lim_ne_succ i c d _)
    | .snoc i .nil, e =>
      rw [o_succ] at e
      have ee : i.o+1 = i'.o+1 := e.trans l.symm
      have ii : i.o = i'.o := le_antisymm
        (Order.lt_add_one_iff.mp (by rw [← ee]; exact lt_add_one _))
        (Order.lt_add_one_iff.mp (by rw [ee]; exact lt_add_one _))
      have li : i.o < β := by rw [← e]; exact lt_add_one _
      have li' : i'.o < β := by rw [← l]; exact lt_add_one _
      have q : ∀ {T : ℕ → Pat} {H : O → O}, Jumps T H → fn i H = fn i' H := by
        intro T H g'
        exact (StrictMono.range_inj (h.normal li g').strictMono
          (h.normal li' g').strictMono).mp
          (le_antisymm (h.anti i i' li ii.ge g') (h.anti i' i li' ii.le g'))
      have : fn (.snoc i .nil) G = fn (.snoc i' .nil) G := by
        rw [fn_succ, fn_succ]
        change (derivFamily fun n : ℕ => (fn i)^[n] G) = derivFamily fun n : ℕ => (fn i')^[n] G
        congr 1
        funext n
        exact iter_eq (h.sound i li) q g n
      rw [this]
  | .snoc i' (.snoc c' d'), y, e, l, g => by
    obtain ⟨f1, f2, _⟩ := cut_facts (.snoc c' d') (by simp) i'
    have lm (m : ℕ) : (cut m (.snoc i' (.snoc c' d'))).o < β := by rw [← l]; exact f1 m
    have nor : ∀ m : ℕ, IsNormal (fn (cut m (.snoc i' (.snoc c' d'))) G) :=
      fun m => h.normal (lm m) g
    intro a ha
    rw [fn_lim]
    apply (mem_range_derivFamily nor).mpr
    intro m
    refine succ_fixed (nor m) (h.lt_case y _ e ?_ g ha)
    rw [o_succ]
    exact (Order.add_one_le_of_lt (f2 m)).trans_lt (lm (m+1))

end Below

theorem all (β : O) : (∀ w : F, w.o = β → (forest w).Sound) ∧
    ∀ y x : F, y.o = β → x.o ≤ β → ∀ {T : ℕ → Pat} {G : O → O}, Jumps T G →
      Set.range (fn y G) ⊆ Set.range (fn x G) := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    have h : Below β :=
      ⟨fun w l => (ih _ l).1 w rfl, fun y x l le _ _ g => (ih _ l).2 y x rfl le g⟩
    refine ⟨h.step, fun y x e le _ _ g => ?_⟩
    rcases le.lt_or_eq with l | l
    · exact h.lt_case y x e l g
    · exact h.eq_case x y e l g

/-! ### The forest law -/

variable {x y : F}

/-- **The forest law.**  Every forest of limit rows after the tail is a sound tail change. -/
theorem forest_sound (x : F) : (forest x).Sound := (all x.o).1 x rfl

theorem forest_jumps (x : F) (g : Jumps T G) : Jumps ((forest x).op T) (fn x G) :=
  (forest_sound x).jumps g

theorem fn_normal (x : F) (g : Jumps T G) : IsNormal (fn x G) := (forest_jumps x g).normal

/-- The values of a forest lie among the values of every forest of smaller or equal value. -/
theorem fn_anti (le : x.o ≤ y.o) (g : Jumps T G) :
    Set.range (fn y G) ⊆ Set.range (fn x G) := (all y.o).2 y x rfl le g

/-- **The function depends only on the ordinal of the forest.** -/
theorem fn_congr (e : x.o = y.o) (g : Jumps T G) : fn x G = fn y G :=
  (StrictMono.range_inj (fn_normal x g).strictMono (fn_normal y g).strictMono).mp
    (le_antisymm (fn_anti e.ge g) (fn_anti e.le g))

/-- **The values of a forest are fixed points of every forest of smaller value.** -/
theorem fn_fixes (l : x.o < y.o) (g : Jumps T G) (a : O) : fn x G (fn y G a) = fn y G a :=
  succ_fixed (fn_normal x g)
    (fn_anti (x := .snoc x .nil) (by rw [o_succ]; exact Order.add_one_le_of_lt l) g ⟨a, rfl⟩)

/-- The first value of a normal function with epsilon values is not one of its fixed
points: any normal function whose values are such fixed points starts strictly later. -/
theorem next_lt {G H : O → O} (nG : IsNormal G) (eG : EpsilonRange G) (nH : IsNormal H)
    (fx : ∀ a, G (H a) = H a) (z : O) : nextOf G z < nextOf H z := by
  have a := next_spec nG z
  have b := next_spec nH z
  obtain ⟨w, hw⟩ := b.1.2
  have le : nextOf G z ≤ nextOf H z := a.2 ⟨b.1.1, _, hw ▸ fx w⟩
  refine le.lt_of_ne fun e => ?_
  obtain ⟨c, hc⟩ := a.1.2
  have fc : G c = c := by
    apply nG.strictMono.injective
    rw [hc, e, ← hw, fx]
  have zc : z < c := by rw [← fc, hc]; exact a.1.1
  have pc : (ω:O)^c = c := by rw [← fc]; exact eG c
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [opow_zero] at pc
    exact one_ne_zero pc
  have one : (1:O) < c := by
    rw [← pc]
    exact (one_lt_omega0).trans_le (left_le_opow _ (lt_of_le_of_ne zero_le c0.symm))
  have pr := isPrincipal_add_omega0_opow c
  rw [pc] at pr
  have lt : z+1 < c := pr zc one
  have mem : G (z+1) ∈ {x | z < x ∧ x ∈ Set.range G} :=
    ⟨(lt_add_one z).trans_le nG.strictMono.le_apply, _, rfl⟩
  have := a.2 mem
  rw [← hc] at this
  exact (nG.strictMono lt).not_ge this

/-- **Strictness.**  Over a supported base the first value above any point is strictly
increasing in the ordinal of the forest. -/
theorem rank_strict (l : x.o < y.o) (g : Jumps T G) (z : O) :
    nextOf (fn x G) z < nextOf (fn y G) z :=
  next_lt (fn_normal x g) (forest_jumps x g).eps (fn_normal y g) (fn_fixes l g) z

theorem rank_mono (le : x.o ≤ y.o) (g : Jumps T G) (z : O) :
    nextOf (fn x G) z ≤ nextOf (fn y G) z := by
  rcases le.lt_or_eq with l | e
  · exact (rank_strict l g z).le
  · rw [fn_congr e g]

/-- The successor step of the recursion on first values. -/
theorem rank_succ (x : F) (g : Jumps T G) (z : O) :
    nextOf (fn (.snoc x .nil) G) z = ⨆ n : ℕ, nextOf ((fn x)^[n] G) z := by
  rw [fn_succ]
  exact (forest_sound x).next_diag g z

/-- The limit step of the recursion on first values. -/
theorem rank_lim (i c d : F) (g : Jumps T G) (z : O) :
    nextOf (fn (.snoc i (.snoc c d)) G) z =
      ⨆ n : ℕ, nextOf (fn (cut n (.snoc i (.snoc c d))) G) z := by
  rw [fn_lim]
  exact family_next (fun n => fn_normal _ g)
    (fun n a => fn_fixes ((cut_facts _ (by simp) i).2.1 n) g a) z

/-- The tape of a forest over the seed block. -/
theorem forest_block (x : F) (g : Jumps T G) :
    Block (factorRows++(forest x).op T (slot factorRows)) (nextOf (fn x G) coreBound) :=
  (forest_jumps x g).step factor_block core_power (by decide)

end LogicUnity.CrossRepo.RoadRankC

#print axioms LogicUnity.CrossRepo.RoadRankC.forest_sound
#print axioms LogicUnity.CrossRepo.RoadRankC.fn_congr
#print axioms LogicUnity.CrossRepo.RoadRankC.fn_fixes
#print axioms LogicUnity.CrossRepo.RoadRankC.rank_strict
#print axioms LogicUnity.CrossRepo.RoadRankC.rank_succ
#print axioms LogicUnity.CrossRepo.RoadRankC.rank_lim
#print axioms LogicUnity.CrossRepo.RoadRankC.forest_block
