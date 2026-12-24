import LogicUnity.CrossRepo.RoadCrossRootMainMeasFrlRep

/-!
# The maps that carry copies to copies, without the relation "closed letter"

* `kp h u`: the map of the letters that sends the seed i to the letter with the seed h i and the exponents u i, and keeps the later exponents and the letters without seeds.
  On points: κ_i ↦ κ_(h i)^(ω^(u i)).
* `move_iff`: **a map between two iterates carries the true facts x + y = z, x·y = z and x^m = y if and only if it is given by a strictly increasing h and an arbitrary
  u.** Nothing about order, indecomposable points or ω has to be assumed. `move_exists`: every such pair gives a map. `move_relf`: it keeps all seven relations, true and
  false. `move_unique`: h and the values of u are determined by the map.
* `cl_moves_iff`: the same for the maps that carry copies of finite sets that are closed in the sense of `MainMeasPcl`, with the relations of `MainMeasPcl` except "closed".
* `no_least` (`RoadCrossRootMainMeasFrlLeast`): with these relations the closed set {0, 1, ω, κ, κ'} has **no least copy**, in any world.
* `not_closed_copy` (`RoadCrossRootMainMeasFrlLeast`): the closed set {0, 1, ω, κ} has the copy {0, 1, ω, κ^ω}, which is not closed in the sense of `MainMeasPcl`.
-/

namespace LogicUnity.CrossRepo.MainMeasFrl
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nf_iff nlt norm norm_dec norm_of_dec val val_norm)
open LogicUnity.CrossRepo.MainMeasSum (Tm val_append)
open LogicUnity.CrossRepo.MainMeasPrd hiding sub_le
open LogicUnity.CrossRepo.MainMeasExp (mj mj_iff)
open LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasPcl hiding Iso Is

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {I : Type v} {J : Type w}

/-- **The map of letters.** -/
def kp (h : I → J) (u : I → List ℕ) (t : Nm I) : Nm J := match t.1 with
  | none => (none, t.2)
  | some i => (some (h i), u i ++ t.2)

theorem pwn_iff {K : Type w} [LinearOrder K] (x m y : Nm K) : Pwn x m y ↔ ∃ j, nf m = fn j ∧ y.1 = x.1 ∧ norm y.2 = norm (x.2 ++ [j]) := by
  have e (j : ℕ) : mj j (nf x) = mj j x := by
    refine (MainMeasExp.mj_iff (t := x) (t' := mj j (nf x)) (nf_idem _)).mpr ⟨rfl, ?_⟩
    refine Eq.trans ?_ ((mj_iff (t := nf x) (t' := mj j (nf x)) (nf_idem _)).mp rfl).2
    congr 1
    exact (val_norm x.2).symm
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [e]; exact Prod.ext_iff

variable {h : I → J} {u : I → List ℕ}

theorem norm_left (a : List ℕ) (b c : List ℕ) : norm (a ++ b) = norm (a ++ c) ↔ norm b = norm c := by
  rw [← val_eq_iff.{0}, ← val_eq_iff.{0}, val_append, val_append, add_right_inj]

/-- Whether a letter is normal depends only on its exponents. -/
theorem nf_sw {K : Type v} {K' : Type w} {o : Option K} (o' : Option K') {l : List ℕ} (n : nf ((o, l) : Nm K) = (o, l)) : nf ((o', l) : Nm K') = (o', l) := by
  have e : norm l = l := congrArg (fun p : Nm K => p.2) n
  exact Prod.ext rfl e

theorem kp_mark (t : Nm I) (j : ℕ) : nf (kp h u t) = fn j ↔ nf t = fn j := by
  obtain ⟨_ | i, l⟩ := t
  · exact Prod.ext_iff.trans (Iff.trans (and_iff_right rfl) (Iff.symm (Prod.ext_iff.trans (and_iff_right rfl))))
  · exact iff_of_false (fun e => Option.some_ne_none _ (congrArg Prod.fst e)) fun e => Option.some_ne_none _ (congrArg Prod.fst e)

variable [LinearOrder I] [LinearOrder J]

theorem kp_pwn (H : Function.Injective h) (x m y : Nm I) : Pwn (kp h u x) (kp h u m) (kp h u y) ↔ Pwn x m y := by
  rw [pwn_iff, pwn_iff]
  refine exists_congr fun j => and_congr (kp_mark m j) ?_
  obtain ⟨_ | i, l⟩ := x <;> obtain ⟨_ | i', l'⟩ := y
  · exact and_congr (iff_of_true rfl rfl) Iff.rfl
  · exact iff_of_false (fun e => Option.some_ne_none _ e.1) fun e => Option.some_ne_none _ e.1
  · exact iff_of_false (fun e => Option.some_ne_none _ e.1.symm) fun e => Option.some_ne_none _ e.1.symm
  · change some (h i') = some (h i) ∧ norm (u i' ++ l') = norm ((u i ++ l) ++ [j]) ↔ some i' = some i ∧ norm l' = norm (l ++ [j])
    rw [Option.some_inj, Option.some_inj, H.eq_iff, List.append_assoc]
    refine and_congr_right fun e => ?_
    rw [e, norm_left]

theorem kp_nlt (H : StrictMono h) (a b : Nm I) : nlt (kp h u a) (kp h u b) = true ↔ nlt a b = true := by
  rw [MainMeasExp.nlt_iff, MainMeasExp.nlt_iff]
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | i', l'⟩ := b
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · change h i < h i' ∨ (h i = h i' ∧ val.{0} (u i ++ l) < val (u i' ++ l')) ↔ i < i' ∨ (i = i' ∧ val.{0} l < val l')
    rw [H.lt_iff_lt, H.injective.eq_iff]
    refine or_congr_right (and_congr_right fun e => ?_)
    rw [e, val_append, val_append, add_lt_add_iff_left]

theorem kp_tsf (H : StrictMono h) (k : ℕ) (A B C : Tx I) : tsf k (gx (kp h u) A) (gx (kp h u) B) (gx (kp h u) C) ↔ tsf k A B C :=
  tsf_gx (S := fun _ => True) (fun a b _ _ => kp_nlt H a b) (fun a _ => kp_mark a 0) (fun a b c _ _ _ => kp_pwn H.injective a b c) k (fun _ _ => trivial) (fun _ _ => trivial)
    fun _ _ => trivial

theorem nlt_mj (t : Nm I) (j : ℕ) : nlt t (mj j t) = true := by
  rw [nlt_lex]
  refine .inr ⟨rfl, ?_⟩
  rw [← ((mj_iff (t := t) (t' := mj j t) (nf_idem _)).mp rfl).2]
  exact lt_add_of_pos_right _ (W_pos j)

end

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ') {I : Type v} {J : Type w} [LinearOrder I] [LinearOrder J]

/-- **The maps**: the seeds go to letters with increasing seeds, the rest follows. -/
def Move (g : (times r h).Iter I → (times r' h').Iter J) : Prop :=
  ∃ (e : I → J) (u : I → List ℕ), StrictMono e ∧ ∀ N, g (ptx r h N) = ptx r' h' (gx (kp e u) N)

/-- The map keeps the true facts of the three relations. -/
def Three (g : (times r h).Iter I → (times r' h').Iter J) : Prop :=
  (∀ p q t, Add r h p q t → Add r' h' (g p) (g q) (g t)) ∧ (∀ p q t, Mul r h p q t → Mul r' h' (g p) (g q) (g t)) ∧ ∀ p q t, PwT r h p q t → PwT r' h' (g p) (g q) (g t)

/-- **Every choice of increasing seeds and exponents gives a map.** -/
theorem move_exists {e : I → J} (H : StrictMono e) (u : I → List ℕ) :
    ∃ g : (times r h).Iter I → (times r' h').Iter J, ∀ N, g (ptx r h N) = ptx r' h' (gx (kp e u) N) := by
  choose nm hnm using ptx_onto r h (I := I)
  refine ⟨fun p => ptx r' h' (gx (kp e u) (nm p)), fun N => ?_⟩
  have : tsf 1 [] (nm (ptx r h N)) N := (eqx_iff r h _ _).mpr (hnm _)
  exact (eqx_iff r' h' _ _).mp ((kp_tsf (u := u) H 1 [] (nm (ptx r h N)) N).mpr this)

/-- **Such a map keeps all seven relations, true and false.** -/
theorem move_relf {g : (times r h).Iter I → (times r' h').Iter J} (H : Move r h r' h' g) (k : ℕ) (p q t : (times r h).Iter I) :
    relf r' h' k (g p) (g q) (g t) ↔ relf r h k p q t := by
  obtain ⟨e, u, m, H⟩ := H
  obtain ⟨A, rfl⟩ := ptx_onto r h p
  obtain ⟨B, rfl⟩ := ptx_onto r h q
  obtain ⟨C, rfl⟩ := ptx_onto r h t
  rw [H, H, H, relf_tsf, relf_tsf]; exact kp_tsf m k A B C

/-- Letters go to letters in this way. -/
theorem three_letters {g : (times r h).Iter I → (times r' h').Iter J} (H : Three r h r' h' g) :
    ∃ (e : I → J) (u : I → List ℕ), StrictMono e ∧ ∀ τ, g (ptx r h [[τ]]) = ptx r' h' [[kp e u τ]] := by
  obtain ⟨hA, hM, hP⟩ := H
  have ex (τ : Nm I) : ∃ ρ : Nm J, nf ρ = ρ ∧ g (ptx r h [[τ]]) = ptx r' h' [[ρ]] := by
    obtain ⟨ρ, j, e, -, -⟩ := hP (ptx r h [[τ]]) (ptx r h [[fn 0]]) (ptx r h [[mj 0 τ]]) ⟨τ, 0, rfl, rfl, rfl⟩
    exact ⟨nf ρ, nf_idem ρ, e.trans (ptx_nf r' h' ρ)⟩
  choose G nG eG using ex
  have em (τ : Nm I) (j : ℕ) : Em (G τ) (G (fn j)) (G (mj j τ)) := by
    have := hP (ptx r h [[τ]]) (ptx r h [[fn j]]) (ptx r h [[mj j τ]]) ⟨τ, j, rfl, rfl, rfl⟩
    rwa [eG, eG, eG, let_pw r' h' (nG _) (nG _) (nG _)] at this
  have G0 : G (fn 0) = fn 0 := by
    obtain ⟨j, e1, e2⟩ := em (fn 0) 0
    obtain ⟨k, e3, -⟩ := em (fn 0) 1
    rw [mj_zero, e1] at e2
    rw [show (fn (0+1) : Nm I) = fn 1 from rfl, e3] at e2
    rw [e1, (mj_fin e2).1]
  have Gmj {τ : Nm I} {j : ℕ} (ej : G (fn j) = fn j) : G (mj j τ) = mj j (G τ) := by
    obtain ⟨i, e1, e2⟩ := em τ j
    rw [e2, ← fn_inj (ej.symm.trans e1)]
  have Gfn (j : ℕ) : G (fn j) = fn j := by
    induction j with
    | zero => exact G0
    | succ j ih => rw [← mj_zero, Gmj G0, ih, mj_zero]
  have Glt {τ τ' : Nm I} (l : nlt τ τ' = true) : nlt (G τ) (G τ') = true := by
    have := hM _ _ _ ((let_abs r h τ τ').mpr l)
    rw [eG, eG] at this
    exact (let_abs r' h' _ _).mp this
  -- the letters above a given one
  have Gapp (o : Option I) (o' : Option J) (l0 : List ℕ) (e0 : G (o, []) = (o', l0)) (l : List ℕ) : nf ((o, l) : Nm I) = (o, l) → G (o, l) = nf (o', l0 ++ l) := by
    induction l using List.reverseRecOn with
    | nil => intro _; rw [List.append_nil, ← e0, nG]
    | append_singleton l k ih =>
      intro n
      have n' : nf ((o, l) : Nm I) = (o, l) := (nf_iff _).mpr (List.pairwise_append.mp ((nf_iff _).mp n)).1
      have e : mj k ((o, l) : Nm I) = (o, l ++ [k]) := n
      rw [← e, Gmj (Gfn k), ih n']
      refine ((mj_iff (t := nf (o', l0 ++ l)) (t' := nf (o', l0 ++ (l ++ [k]))) (nf_idem _)).mpr ⟨rfl, ?_⟩).symm
      change val.{0} (norm (l0 ++ l)) + W k = val (norm (l0 ++ (l ++ [k])))
      rw [val_norm, val_norm, ← List.append_assoc, val_snoc]
  have Gnone (l : List ℕ) (n : nf ((none, l) : Nm I) = (none, l)) : G (none, l) = (none, l) := by
    have := Gapp none none [] G0 l n
    rw [this]; exact nf_sw none n
  have sd (i : I) : ∃ (j : J) (l : List ℕ), G (some i, []) = (some j, l) := by
    have key := fun (l : List ℕ) (n : nf ((none, l) : Nm I) = (none, l)) => Glt (τ := (none, l)) (τ' := (some i, [])) rfl
    have ng := nG (some i, [])
    generalize hρ : G (some i, []) = ρ at *
    obtain ⟨_ | j, l⟩ := ρ
    swap
    · exact ⟨j, l, rfl⟩
    exfalso
    have n1 : nf ((none, l) : Nm I) = (none, l) := nf_sw none ng
    have := key l n1
    rw [Gnone l n1, nlt_irrefl] at this
    exact Bool.false_ne_true this
  choose e u hu using sd
  refine ⟨e, u, fun i i' l => ?_, fun τ => ?_⟩
  · -- the exponents of one seed do not reach the next one
    have nu : nf ((some i, u i') : Nm I) = (some i, u i') := by
      have q := nG (some i', [])
      rw [hu i'] at q
      exact nf_sw _ q
    have := Glt (τ := (some i, u i')) (τ' := (some i', [])) ((MainMeasExp.nlt_iff _ _).mpr (.inl l))
    rw [Gapp (some i) (some (e i)) (u i) (hu i) (u i') nu, hu i', MainMeasExp.nlt_iff] at this
    rcases this with c | ⟨-, c⟩
    · exact c
    · change val.{0} (norm (u i ++ u i')) < val (u i') at c
      rw [val_norm, val_append] at c
      exact absurd c (not_lt.mpr le_add_self)
  · rw [ptx_nf r h τ, eG, ptx_nf r' h' (kp e u τ)]
    congr 3
    obtain ⟨_ | i, l⟩ := τ
    · exact Gnone _ (nf_idem (none, l))
    · refine (Gapp (some i) (some (e i)) (u i) (hu i) (norm l) (nf_idem (some i, l))).trans (Prod.ext rfl ?_)
      change norm (u i ++ norm l) = norm (u i ++ l)
      rw [norm_left]; exact norm_of_dec (norm_dec l)

/-- **Sums, products and powers by marks determine the maps**: a map keeps the true facts of these three relations iff it is given by a strictly increasing map of the seeds and
exponents for each seed. -/
theorem move_iff (g : (times r h).Iter I → (times r' h').Iter J) : Three r h r' h' g ↔ Move r h r' h' g := by
  constructor
  · intro H
    obtain ⟨e, u, m, Gn⟩ := three_letters r h r' h' H
    obtain ⟨hA, hM, -⟩ := H
    have g0 : g (ptx r h []) = ptx r' h' [] := add_self r' h' (hA _ _ _ ((addx_iff r h _ _ _).mpr rfl))
    have g1 : g (ptx r h [[]]) = ptx r' h' [[]] := by
      have q1 := hM (ptx r h [[]]) (ptx r h [[]]) (ptx r h [[]]) ((mulx_iff r h _ _ _).mpr (mul_one_word r h [] []))
      have q2 := hM (ptx r h [[]]) (ptx r h [[fn 0]]) (ptx r h [[fn 0]]) ((mulx_iff r h _ _ _).mpr (mul_one_word r h [] [fn 0]))
      rw [Gn (fn 0)] at q2
      exact one_of r' h' q1 q2
    have gL (L : Tm I) : g (ptx r h [L]) = ptx r' h' [L.map (kp e u)] := by
      induction L with
      | nil => exact g1
      | cons t L ih =>
        have := hM (ptx r h [[t]]) (ptx r h [L]) (ptx r h [t :: L]) ((mulx_iff r h _ _ _).mpr (mul_one_word r h [t] L))
        rw [Gn t, ih] at this
        exact mul_eq r' h' (A := [kp e u t]) (B := L.map (kp e u)) this
    refine ⟨e, u, m, fun N => ?_⟩
    induction N with
    | nil => exact g0
    | cons L N ih =>
      have := hA (ptx r h [L]) (ptx r h N) (ptx r h (L :: N)) ((addx_iff r h _ _ _).mpr rfl)
      rw [gL L, ih] at this
      exact add_eq r' h' (A := [L.map (kp e u)]) (B := gx (kp e u) N) this
  · intro H
    exact ⟨fun p q t => (move_relf r h r' h' H 1 p q t).mpr, fun p q t => (move_relf r h r' h' H 2 p q t).mpr, fun p q t => (move_relf r h r' h' H 6 p q t).mpr⟩

/-- The map determines the seeds and the values of the exponents. -/
theorem move_unique {g : (times r h).Iter I → (times r' h').Iter J} {e e' : I → J} {u u' : I → List ℕ} (H : ∀ N, g (ptx r h N) = ptx r' h' (gx (kp e u) N))
    (H' : ∀ N, g (ptx r h N) = ptx r' h' (gx (kp e' u') N)) (i : I) : e i = e' i ∧ norm (u i) = norm (u' i) := by
  have : ptx r' h' [[((some (e i), u i ++ []) : Nm J)]] = ptx r' h' [[(some (e' i), u' i ++ [])]] := (H [[(some i, [])]]).symm.trans (H' [[(some i, [])]])
  rw [ptx_nf r' h' (some (e i), u i ++ []), ptx_nf r' h' (some (e' i), u' i ++ []), let_eq r' h' (nf_idem _) (nf_idem _), List.append_nil, List.append_nil] at this
  exact ⟨Option.some_inj.mp (congrArg Prod.fst this), congrArg Prod.snd this⟩

/-- Renamings of the seeds are the maps with u = 0. -/
theorem shift_move {σ : I → J} (H : StrictMono σ) {g : (times r h).Iter I → (times r' h').Iter J} (e : ∀ N, g (ptx r h N) = ptx r' h' (rnx σ N)) : Move r h r' h' g := by
  refine ⟨σ, fun _ => [], H, fun N => ?_⟩
  rw [e]; congr 1
  refine List.map_congr_left fun L _ => List.map_congr_left fun t _ => ?_
  obtain ⟨_ | i, l⟩ := t <;> rfl

/-! ### The patterns of `MainMeasPcl` without "closed" -/

/-- The tuples have the same facts of the relations of `MainMeasPcl` other than "closed letter". -/
def Same6 {n : ℕ} (x : Fin n → (times r h).Iter I) (y : Fin n → (times r' h').Iter J) : Prop :=
  ∀ k < 7, k ≠ 5 → ∀ a b c, rel r h k (x a) (x b) (x c) ↔ rel r' h' k (y a) (y b) (y c)

theorem rel_relf {k : ℕ} (k5 : k ≠ 5) (p q t : (times r h).Iter I) : rel r h k p q t ↔ relf r h k p q t := by unfold relf; rw [if_neg k5]

/-- **The maps that carry copies of finite closed sets (`Cl`) to copies, if "closed letter" is left out**: exactly the maps `Move`. -/
theorem cl_moves_iff (g : (times r h).Iter I → (times r' h').Iter J) :
    (∀ (n : ℕ) (x : Fin n → (times r h).Iter I), Cl r h (range x) → ∀ x' : Fin n → (times r h).Iter I, Same6 r h r h x x' → Same6 r h r' h' x (g ∘ x')) ↔ Move r h r' h' g := by
  constructor
  · intro H
    have key (k : ℕ) (hk : k < 7) (k5 : k ≠ 5) (p q t : (times r h).Iter I) : rel r h k p q t ↔ rel r' h' k (g p) (g q) (g t) := by
      obtain ⟨V, -, f, C, s, -⟩ := exists_hull r h {p, q, t} (by simp)
      obtain ⟨n, x, e⟩ : ∃ (n : ℕ) (x : Fin n → (times r h).Iter I), range x = ptS r h (hull V) := by
        obtain ⟨n, x, -, e⟩ := f.fin_param
        exact ⟨n, x, e⟩
      rw [← e] at C s
      obtain ⟨a, rfl⟩ := s (show p ∈ _ by simp)
      obtain ⟨b, rfl⟩ := s (show q ∈ _ by simp)
      obtain ⟨c, rfl⟩ := s (show t ∈ _ by simp)
      exact H n x C x (fun _ _ _ _ _ _ => Iff.rfl) k hk k5 a b c
    exact (move_iff r h r' h' g).mp ⟨fun p q t => (key 1 (by norm_num) (by norm_num) p q t).mp, fun p q t => (key 2 (by norm_num) (by norm_num) p q t).mp,
      fun p q t => (key 6 (by norm_num) (by norm_num) p q t).mp⟩
  · intro H n x _ x' S k hk k5 a b c
    refine (S k hk k5 a b c).trans ?_
    rw [rel_relf r h k5, rel_relf r' h' k5]
    exact (move_relf r h r' h' H k _ _ _).symm

end

end LogicUnity.CrossRepo.MainMeasFrl
