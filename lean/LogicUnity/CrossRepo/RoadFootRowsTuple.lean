import LogicUnity.CrossRepo.RoadFootDiag
import LogicUnity.CrossRepo.RnDilatorIteratedCollapse

/-!
# Points that keep several rows of contents

An example for `RoadFootDiag`. A point 0 holds a row of points; each of these has a type `τ < s` and keeps `M τ ≥ 1` rows, and these are rows of points 0 again.
The last leaf acts:
* `succ`: a point of type 0 with empty rows falls away, and its point 0 is copied;
* `typ`: a point of type `τ + 1` with empty rows gets the type `τ`; it looks for the first point 0 below, and a raised copy of that point stands in its first
  row, again and again;
* `cop`: a leaf 0 at the end of the last row goes, and the point is copied, any number of times;
* `nxt`: a leaf 0 at the end of an earlier row `i`, all later rows empty, goes; it looks for the first point 0 below, and a raised copy of that point stands
  in row `i + 1`, again and again;
* `inn`: any other leaf acts inside its row.

`Q M`: falling rows of tuples of countable ordinals, first the type counts, then the first component. So `Q M` is the set of sums of `ω ^ x`,
`x < Ω ^ M 0 + Ω ^ M 1 + … + Ω ^ M (s-1)`.
* `cond`: the conditions of `RoadFootDiag` hold.
* `rank_word`: **a point 0 with contents `w` has the rank `ω ^ t`, `t` the order type of the normal elements of `Q M` below the value of `w`**.
* `rank_start`: so the leaf of type `τ` in a point 0 has the size of the whole collapse over the types below `τ`.
* `onto`: every normal element is the value of such contents.
-/

noncomputable section
namespace LogicUnity.CrossRepo.RoadFootRowsTuple
open Ordinal RoadFootDiag
open RnDilatorIteratedCollapse (CNF cnf_lt_iff)

/-- Contents of a point 0: a row of points, the last one first, each with a type and rows of points 0, the last one first. -/
inductive R {s : ℕ} (M : Fin s → ℕ) | mk (l : List (Σ τ : Fin s, Fin (M τ) → List (R M)))
abbrev Om : Type := (ω_ 1 : Ordinal.{0}).ToType
abbrev Yt (m : ℕ) : Type := Lex (Fin m → Om)
variable {s : ℕ} {M : Fin s → ℕ} {m : ℕ}
abbrev Y (M : Fin s → ℕ) : Type := Σₗ τ : Fin s, Yt (M τ)
abbrev Q (M : Fin s → ℕ) : Type := CNF (Y M)
/-- A point with a type and its rows. -/
abbrev Pt (M : Fin s → ℕ) : Type := Σ τ : Fin s, Fin (M τ) → List (R M)
def inn (τ : Fin s) (A : Yt (M τ)) : Y M := toLex ⟨τ, A⟩
def of (o : Om) : Ordinal.{0} := (ToType.mk.symm o).1
/-- The parts: all components. -/
def pY (y : Y M) : Set Ordinal.{0} := Set.range fun k : Fin (M (ofLex y).1) => of (ofLex (ofLex y).2 k)
def pa (q : Q M) : Set Ordinal.{0} := {x | ∃ y ∈ q.1, x ∈ pY y}
def j (x : Ordinal.{0}) : Om := if h : x < ω_ 1 then ToType.mk ⟨x, h⟩ else ToType.mk ⟨0, omega_pos _⟩
theorem mk_of (o : Om) : j (of o) = o := by
  unfold j of; rw [dif_pos (show (ToType.mk.symm o).1 < ω_ 1 from (ToType.mk.symm o).2)]; exact ToType.mk.apply_symm_apply o
theorem of_j {x} (h : x < ω_ 1) : of (j x) = x := by unfold j of; rw [dif_pos h, OrderIso.symm_apply_apply]
theorem of_lt {o o' : Om} : of o < of o' ↔ o < o' := ToType.mk.symm.lt_iff_lt
theorem of_le {o o' : Om} : of o ≤ of o' ↔ o ≤ o' := ToType.mk.symm.le_iff_le
theorem of_c (o : Om) : of o < ω_ 1 := (ToType.mk.symm o).2
theorem bot_le' (o : Om) : j 0 ≤ o := of_le.1 (by rw [of_j (omega_pos _)]; exact zero_le)

section val
variable (c : Q M → Ordinal.{0})
open Classical in
def mkq (l : List (Y M)) : Q M := if h : l.Pairwise (· ≥ ·) then ⟨l, h⟩ else ⟨[], .nil⟩
mutual
/-- The values; `c` is the collapse. -/
def val : R M → Q M | .mk l => mkq (vl l)
def vl : List (Σ τ : Fin s, Fin (M τ) → List (R M)) → List (Y M) | [] => [] | ⟨τ, a⟩ :: l => vl l ++ [toLex ⟨τ, toLex fun k => gv (a k)⟩]
def gv : List (R M) → Om | [] => j 0 | w :: P => j (of (gv P) + ω ^ c (val w))
end
def tt {m} (a : Fin m → List (R M)) : Yt m := toLex fun k => gv c (a k)
def tp (b : Pt M) : Y M := inn b.1 (tt c b.2)
theorem vl_cons (b P) : vl c (b :: P) = vl c P ++ [tp c b] := by obtain ⟨τ, a⟩ := b; rw [vl]; rfl
theorem vl_rep (b P) (n : ℕ) : vl c (List.replicate n b ++ P) = vl c P ++ List.replicate n (tp c b) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.cons_append, vl_cons, ih, List.append_assoc, List.replicate_succ']
theorem val_eq {l} (h : (vl c l).Pairwise (· ≥ ·)) : (val c (.mk l)).1 = vl c l := by rw [val, mkq, dif_pos h]
theorem tt_upd {m} (a : Fin m → List (R M)) (i r) : tt c (Function.update a i r) = toLex (Function.update (ofLex (tt c a)) i (gv c r)) := by
  unfold tt; congr 1; funext k
  by_cases h : k = i
  · subst h; simp
  · simp [Function.update_of_ne h]
end val

/-! ## Rows and tuples -/
section lists
variable {A B : Y M} {l V t t' : List (Y M)}
abbrev Lx (l l' : List (Y M)) : Prop := List.Lex (· < ·) l l'
theorem lx_app (h : Lx l V) : Lx l (V ++ t) := by
  induction h with
  | nil => exact .nil
  | rel h => exact .rel h
  | cons _ ih => exact .cons ih
theorem lx_ext (V) (B) (t : List (Y M)) : Lx V (V ++ B :: t) := by
  induction V with
  | nil => exact .nil
  | cons v V ih => exact .cons ih
theorem lx_pre (V) (h : Lx t t') : Lx (V ++ t) (V ++ t') := by
  induction V with
  | nil => exact h
  | cons v V ih => exact .cons ih
/-- What lies below a row with the last member `A`. -/
theorem lx_inv : ∀ {V l}, Lx l (V ++ [A]) → (Lx l V ∨ l = V) ∨ ∃ B r, l = V ++ B :: r ∧ B < A
  | [], [], _ => .inl (.inr rfl)
  | [], b :: l, h => by
    cases h with
    | rel h => exact .inr ⟨b, l, rfl, h⟩
    | cons h => cases h
  | v :: V, [], _ => .inl (.inl .nil)
  | v :: V, b :: l, h => by
    cases h with
    | rel h => exact .inl (.inl (.rel h))
    | cons h =>
      rcases lx_inv h with (q | q) | ⟨B, r, q, qB⟩
      exacts [.inl (.inl (.cons q)), .inl (.inr (by rw [q])), .inr ⟨B, r, by rw [q]; rfl, qB⟩]
theorem lx_rep (h : ∀ b ∈ l, b ≤ A) : Lx l (List.replicate (l.length + 1) A) := by
  induction l with
  | nil => exact .nil
  | cons b l ih =>
    rw [List.length_cons, List.replicate_succ]
    rcases (h b (by simp)).lt_or_eq with q | rfl
    · exact .rel q
    · exact .cons (ih fun c hc => h c (by simp [hc]))
theorem lx_nil : ¬ Lx l [] := fun h => by cases h
end lists
section tuples
variable {A B : Yt m}
theorem tl : A < B ↔ ∃ i, (∀ k < i, ofLex A k = ofLex B k) ∧ ofLex A i < ofLex B i := Iff.rfl
/-- `A` with zeros behind place `i`, there something smaller: what lies between. -/
theorem below {i : Fin m} (hz : ∀ k, i < k → ofLex A k = j 0) (h : B < A) :
    (∀ x, B < toLex (Function.update (ofLex A) i x)) ∨ (∀ k < i, ofLex B k = ofLex A k) ∧ ofLex B i < ofLex A i := by
  obtain ⟨k, h1, h2⟩ := tl.1 h
  rcases lt_trichotomy k i with q | rfl | q
  · refine .inl fun x => tl.2 ⟨k, fun l hl => ?_, ?_⟩
    · rw [ofLex_toLex, Function.update_of_ne (hl.trans q).ne]; exact h1 l hl
    · rw [ofLex_toLex, Function.update_of_ne q.ne]; exact h2
  · exact .inr ⟨h1, h2⟩
  · rw [hz k q] at h2; exact absurd h2 (not_lt.2 (bot_le' _))
theorem upd_lt {i : Fin m} {x} (h : x < ofLex A i) : toLex (Function.update (ofLex A) i x) < A :=
  tl.2 ⟨i, fun k hk => by rw [ofLex_toLex, Function.update_of_ne hk.ne], by rw [ofLex_toLex, Function.update_self]; exact h⟩
theorem lt_upd {i : Fin m} {x} (h : ∀ k < i, ofLex B k = ofLex A k) (h' : ofLex B i < x) : B < toLex (Function.update (ofLex A) i x) :=
  tl.2 ⟨i, fun k hk => by rw [ofLex_toLex, Function.update_of_ne hk.ne]; exact h k hk, by rw [ofLex_toLex, Function.update_self]; exact h'⟩
theorem dom {i : Fin m} {x} (hz : ∀ k, i < k → ofLex A k = j 0) (h : B < A) (h' : toLex (Function.update (ofLex A) i x) ≤ B) :
    ∀ k, ofLex (toLex (Function.update (ofLex A) i x)) k ≤ ofLex B k := by
  rcases below hz h with q | ⟨q, _⟩
  · exact absurd (q x) (not_lt.2 h')
  · intro k
    rcases lt_trichotomy k i with p | rfl | p
    · rw [ofLex_toLex, Function.update_of_ne p.ne, q k p]
    · rw [ofLex_toLex, Function.update_self]; exact not_lt.1 fun l => absurd (lt_upd q l) (not_lt.2 h')
    · rw [ofLex_toLex, Function.update_of_ne p.ne', hz k p]; exact bot_le' _
theorem inn_lt {τ : Fin s} {A B : Yt (M τ)} : inn τ A < inn τ B ↔ A < B := by
  constructor
  · intro h; cases h with
    | left _ _ h => exact absurd h (lt_irrefl _)
    | right _ _ h => exact h
  · exact fun h => .right _ _ h
theorem inn_lt' {τ σ : Fin s} (h : τ < σ) (A B) : (inn τ A : Y M) < inn σ B := .left _ _ h
theorem inn_inv {τ : Fin s} {A : Yt (M τ)} {B : Y M} (h : B < inn τ A) : (ofLex B).1 < τ ∨ ∃ B', B = inn τ B' ∧ B' < A := by
  cases h with
  | left _ _ h => exact .inl h
  | right B _ h => exact .inr ⟨B, rfl, h⟩
theorem y_wf : WellFounded ((· < ·) : Y M → Y M → Prop) := ⟨fun ⟨τ, A⟩ => by
  change Acc _ (inn τ A)
  induction τ using WellFoundedLT.induction with
  | _ τ i1 =>
    induction A using WellFoundedLT.induction with
    | _ A i2 =>
      refine ⟨_, fun B h => ?_⟩
      rcases inn_inv h with q | ⟨B, rfl, q⟩
      · obtain ⟨σ, B⟩ := B; exact i1 σ q B
      · exact i2 B q⟩
end tuples

/-! ## The collapse -/
theorem pa_fin (q : Q M) : (pa q).Finite := by
  have : pa q = ⋃ y ∈ {y | y ∈ q.1}, pY y := by ext x; simp [pa]
  rw [this]; exact (List.finite_toSet q.1).biUnion fun y _ => Set.finite_range _
theorem pa_ct (S : Set Ordinal.{0}) (hS : S.Countable) : {q : Q M | pa q ⊆ S}.Countable := by
  haveI := hS.to_subtype
  let mk : (Σ τ : Fin s, Fin (M τ) → S) → Y M := fun f => inn f.1 (toLex fun k => j (f.2 k).1)
  have h := Set.countable_range fun l : List (Σ τ : Fin s, Fin (M τ) → S) => l.map mk
  refine (h.preimage_of_injOn (f := fun q : Q M => q.1) (Subtype.val_injective.injOn)).mono fun q hq => ?_
  have : ∀ l : List (Y M), (∀ y ∈ l, pY y ⊆ S) → ∃ l' : List (Σ τ : Fin s, Fin (M τ) → S), l'.map mk = l := fun l => by
    induction l with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons y l ih =>
      intro h
      obtain ⟨l', e⟩ := ih fun y hy => h y (by simp [hy])
      refine ⟨⟨(ofLex y).1, fun k => ⟨of (ofLex (ofLex y).2 k), h y (by simp) ⟨k, rfl⟩⟩⟩ :: l', ?_⟩
      rw [List.map_cons, e]; congr 1
      obtain ⟨τ, A⟩ := y
      change inn τ _ = inn τ A
      congr 1
      apply ofLex.injective; funext k; exact mk_of _
  exact this q.1 fun y hy x hx => hq ⟨y, hy, hx⟩
theorem ex (M : Fin s → ℕ) : Nonempty (Coll (Q M) pa) :=
  haveI : WellFoundedLT (Q M) := ⟨RnDilatorIteratedCollapse.cnf_wf y_wf⟩
  ex_coll pa pa_fin

variable (C : Coll (Q M) pa)
/-- The value of a row does not leave the countable ordinals. -/
theorem of_gv (r) : of (gv C.c r) = g C (val C.c) r := by
  induction r with
  | nil => rw [gv, g, of_j (omega_pos _)]
  | cons w P ih =>
    rw [gv, g, ← ih, of_j]
    exact isPrincipal_add_omega 1 (of_c _) (isPrincipal_opow_omega 1 omega0_lt_omega_one (c_lt C pa_ct _))
/-- Contents that may occur: normal, and all contents in it, too. -/
inductive Nw : R M → Prop
  | mk (l) (h : val C.c (.mk l) ∈ C.N) (f : (vl C.c l).Pairwise (· ≥ ·)) (g : ∀ b ∈ l, ∀ k, ∀ u ∈ b.2 k, Nw u) : Nw (.mk l)
theorem Nw.n {w} (h : Nw C w) : val C.c w ∈ C.N := by cases h; assumption

/-- The rule. -/
inductive Hy : R M → Ty (R M) → Prop
  | zero : Hy (.mk []) .zero
  | succ (τ a P) (h : ∀ k, a k = []) (h0 : τ.1 = 0) : Hy (.mk (⟨τ, a⟩ :: P)) (.succ (.mk P))
  | typ (τ σ a P) (h : ∀ k, a k = []) (h0 : τ.1 = σ.1 + 1) (i : Fin (M σ)) (hi : i.1 = 0) :
      Hy (.mk (⟨τ, a⟩ :: P)) (.dia fun y => .mk (⟨σ, Function.update (fun _ => []) i y⟩ :: P))
  | cop (τ a P) (i : Fin (M τ)) (r) (hi : i.1 + 1 = M τ) (h0 : a i = .mk [] :: r) :
      Hy (.mk (⟨τ, a⟩ :: P)) (.lim fun n => .mk (List.replicate n ⟨τ, Function.update a i r⟩ ++ P))
  | nxt (τ a P) (i i' : Fin (M τ)) (r) (hi : i'.1 = i.1 + 1) (h0 : a i = .mk [] :: r) (hz : ∀ k, i < k → a k = []) :
      Hy (.mk (⟨τ, a⟩ :: P)) (.dia fun y => .mk (⟨τ, Function.update (Function.update a i r) i' y⟩ :: P))
  | inn (τ a P) (i : Fin (M τ)) (u r t) (h0 : a i = u :: r) (hz : ∀ k, i < k → a k = []) (ht : Hy u t) (nz : t ≠ .zero) :
      Hy (.mk (⟨τ, a⟩ :: P)) (.lim fun n => .mk (⟨τ, Function.update a i (sq r t n)⟩ :: P))
variable {C}
theorem has (hM : ∀ τ, 0 < M τ) {w} (h : Nw C w) : ∃ t, Hy w t := by
  induction h with
  | mk l _ _ _ ih =>
    cases l with
    | nil => exact ⟨_, .zero⟩
    | cons b P =>
      obtain ⟨τ, a⟩ := b
      by_cases h : ∀ k, a k = []
      · by_cases h0 : τ.1 = 0
        · exact ⟨_, .succ τ a P h h0⟩
        · have := τ.2
          exact ⟨_, .typ τ ⟨τ.1 - 1, by omega⟩ a P h (by simp only; omega) ⟨0, hM _⟩ rfl⟩
      · push Not at h
        obtain ⟨i, hi, hm⟩ := WellFounded.has_min (wellFounded_gt (α := Fin (M τ))) {k | a k ≠ []} h
        have hz : ∀ k, i < k → a k = [] := fun k hk => not_not.1 fun q => hm k q hk
        obtain ⟨u, r, e⟩ := List.exists_cons_of_ne_nil hi
        obtain ⟨t, ht⟩ := ih ⟨τ, a⟩ (by simp) i u (by change u ∈ a i; rw [e]; simp)
        by_cases z : t = .zero
        · subst z
          cases ht
          rcases Nat.lt_or_ge (i.1 + 1) (M τ) with q | q
          · exact ⟨_, .nxt τ a P i ⟨i.1 + 1, q⟩ r rfl e hz⟩
          · exact ⟨_, .cop τ a P i r (by omega) e⟩
        · exact ⟨_, .inn τ a P i u r t e hz ht z⟩

section step
variable {b b' : Pt M} {P : List (Pt M)} (hw : Nw C (.mk (b :: P)))
include hw
theorem top : (∀ v ∈ vl C.c P, tp C.c b ≤ v) ∧ (vl C.c P).Pairwise (· ≥ ·) ∧ (val C.c (.mk (b :: P))).1 = vl C.c P ++ [tp C.c b] := by
  cases hw with
  | mk _ h f g =>
    have e := val_eq _ f
    rw [vl_cons] at f e
    obtain ⟨a1, _, a3⟩ := List.pairwise_append.1 f
    exact ⟨fun v hv => a3 v hv _ (by simp), a1, e⟩
theorem hered : (∀ k, ∀ u ∈ b.2 k, Nw C u) ∧ ∀ b ∈ P, ∀ k, ∀ u ∈ b.2 k, Nw C u := by
  cases hw with
  | mk _ h f g => exact ⟨g b (by simp), fun b hb => g b (by simp [hb])⟩
/-- Something smaller in the place of the last point, any number of times. -/
theorem pos_fall (l : tp C.c b' < tp C.c b) (n : ℕ) : (vl C.c (List.replicate n b' ++ P)).Pairwise (· ≥ ·) ∧
    (val C.c (.mk (List.replicate n b' ++ P))).1 = vl C.c P ++ List.replicate n (tp C.c b') ∧
    val C.c (.mk (List.replicate n b' ++ P)) < val C.c (.mk (b :: P)) := by
  obtain ⟨h1, h2, h3⟩ := top hw
  have f : (vl C.c (List.replicate n b' ++ P)).Pairwise (· ≥ ·) := by
    rw [vl_rep]
    refine List.pairwise_append.2 ⟨h2, List.pairwise_replicate.2 (.inr le_rfl), fun v hv x hx => ?_⟩
    rw [List.eq_of_mem_replicate hx]; exact l.le.trans (h1 v hv)
  have e := val_eq _ f
  rw [vl_rep] at e
  refine ⟨f, e, (cnf_lt_iff _ _).2 ?_⟩
  rw [e, h3]
  refine lx_pre _ ?_
  cases n with
  | zero => exact .nil
  | succ n => exact .rel l
/-- It is normal, if all between has at least its parts. -/
theorem low (l : tp C.c b' < tp C.c b) (n : ℕ) (h1 : ∀ x ∈ pY (tp C.c b'), x = 0 ∨ ∃ x' ∈ pY (tp C.c b), x ≤ x')
    (h2 : ∀ B, tp C.c b' ≤ B → B < tp C.c b → ∀ x ∈ pY (tp C.c b'), x = 0 ∨ ∃ x' ∈ pY B, x ≤ x')
    (h3 : ∀ k, ∀ u ∈ b'.2 k, Nw C u) : Nw C (.mk (List.replicate n b' ++ P)) := by
  obtain ⟨_, _, e⟩ := top hw
  obtain ⟨f, e', lt⟩ := pos_fall hw l n
  refine .mk _ (normal_of hw.n lt.le (fun x hx => ?_) fun z _ z1 z2 x hx => ?_) f fun d hd => ?_
  · obtain ⟨y, hy, hx⟩ := hx
    rw [e'] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact .inr ⟨x, ⟨y, by rw [e]; simp [hy], hx⟩, le_rfl⟩
    · rw [List.eq_of_mem_replicate hy] at hx
      exact (h1 x hx).imp_right fun ⟨x', a, l⟩ => ⟨x', ⟨_, by rw [e]; simp, a⟩, l⟩
  · obtain ⟨y, hy, hx⟩ := hx
    have z2 := (cnf_lt_iff _ _).1 z2
    rw [e] at z2
    have z1 : ¬ Lx z.1 (val C.c (.mk (List.replicate n b' ++ P))).1 := fun h => absurd ((cnf_lt_iff _ _).2 h) (not_lt.2 z1)
    rw [e'] at z1 hy
    rcases lx_inv z2 with (q | q) | ⟨B, r, q, qB⟩
    · exact absurd (lx_app q) z1
    · cases n with
      | zero =>
        rw [List.replicate_zero, List.append_nil, ← q] at hy
        exact .inr ⟨x, ⟨y, hy, hx⟩, le_rfl⟩
      | succ n => rw [q, List.replicate_succ] at z1; exact absurd (lx_ext _ _ _) z1
    · rcases List.mem_append.1 hy with hy | hy
      · exact .inr ⟨x, ⟨y, by rw [q]; simp [hy], hx⟩, le_rfl⟩
      · obtain ⟨hn, rfl⟩ := List.mem_replicate.1 hy
        refine (h2 B (not_lt.1 fun c => z1 ?_) qB x hx).imp_right fun ⟨x', a, l⟩ => ⟨x', ⟨B, by rw [q]; simp, a⟩, l⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [q, List.replicate_succ]; exact lx_pre _ (.rel c)
  · rcases List.mem_append.1 hd with hd | hd
    · rw [List.eq_of_mem_replicate hd]; exact h3
    · exact (hered hw).2 d hd
omit hw in
theorem zr {m} {a : Fin m → List (R M)} {i : Fin m} (hz : ∀ k, i < k → a k = []) : ∀ k, i < k → ofLex (tt C.c a) k = j 0 := fun k hk => by
  change gv C.c (a k) = _; rw [hz k hk, gv]
/-- The case of a smaller row at place `i`, zeros behind it. -/
theorem low_upd {τ : Fin s} {a : Fin (M τ) → List (R M)} (e : b = ⟨τ, a⟩) {i : Fin (M τ)} {r} (hz : ∀ k, i < k → a k = []) (l : gv C.c r < gv C.c (a i))
    (hr : ∀ u ∈ r, Nw C u) (n : ℕ) :
    tp C.c ⟨τ, Function.update a i r⟩ < tp C.c b ∧ Nw C (.mk (List.replicate n ⟨τ, Function.update a i r⟩ ++ P)) := by
  subst e
  have l' : tp C.c ⟨τ, Function.update a i r⟩ < tp C.c ⟨τ, a⟩ := inn_lt.2 (by rw [tt_upd]; exact upd_lt l)
  refine ⟨l', low hw l' n (fun x hx => ?_) (fun B h1 h2 x hx => ?_) fun (k : Fin (M τ)) u hu => ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k : Fin (M τ), of (gv C.c (Function.update a i r k)) = x := hx
    refine .inr ⟨_, ⟨k, rfl⟩, of_le.2 ?_⟩
    change gv C.c (Function.update a i r k) ≤ gv C.c (a k)
    by_cases h : k = i
    · subst h; rw [Function.update_self]; exact l.le
    · rw [Function.update_of_ne h]
  · obtain ⟨k, rfl⟩ := hx
    rcases inn_inv h2 with q | ⟨B, rfl, q⟩
    · exact absurd (inn_lt' (M := M) q (ofLex B).2 _) (not_lt.2 h1)
    · have h1 : tt C.c (Function.update a i r) ≤ B := not_lt.1 fun c => absurd (inn_lt.2 c) (not_lt.2 h1)
      rw [tt_upd] at h1
      have := dom (zr hz) q h1 k
      rw [← tt_upd] at this
      exact .inr ⟨_, ⟨k, rfl⟩, of_le.2 this⟩
  · by_cases h : k = i
    · subst h; exact hr u (by simpa using hu)
    · exact (hered hw).1 k u (by simpa [Function.update_of_ne h] using hu)
omit hw in
theorem lt_one {m} {a : Fin m → List (R M)} {i : Fin m} {r} (h0 : a i = .mk [] :: r) : of (gv C.c (a i)) = of (gv C.c r) + 1 := by
  have : C.c (val C.c (.mk [])) = 0 := by
    by_contra h
    obtain ⟨p, _, h, _⟩ := C.onto (pos_iff_ne_zero.2 h)
    have h := (cnf_lt_iff _ _).1 h
    rw [val_eq _ (by rw [vl]; exact .nil), vl] at h; exact lx_nil h
  rw [h0, of_gv, g, ← of_gv, this, opow_zero]
end step

/-- **The conditions hold.** -/
theorem cond {w t} (h : Hy w t) : Nw C w → Cd C (val C.c) (Nw C) w t := by
  induction h with
  | zero =>
    intro _ p _ h
    have h := (cnf_lt_iff _ _).1 h
    rw [val_eq _ (by rw [vl]; exact .nil), vl] at h; exact lx_nil h
  | succ τ a P h t0 =>
    intro hw
    obtain ⟨_, _, e⟩ := top hw
    have hP : (vl C.c P).Pairwise (· ≥ ·) := (top hw).2.1
    have e' := val_eq _ hP
    have az : ∀ B, ¬ B < tp C.c ⟨τ, a⟩ := fun B hB => by
      rcases inn_inv hB with q | ⟨B, rfl, q⟩
      · have q : (ofLex B).1.1 < τ.1 := q
        omega
      · obtain ⟨k, _, q⟩ := tl.1 q
        change _ < gv C.c (a k) at q
        rw [h k, gv] at q; exact absurd q (not_lt.2 (bot_le' _))
    have lt : val C.c (.mk P) < val C.c (.mk (⟨τ, a⟩ :: P)) := (cnf_lt_iff _ _).2 (by rw [e, e']; exact lx_ext _ _ _)
    have all : ∀ p, p < val C.c (.mk (⟨τ, a⟩ :: P)) → p ≤ val C.c (.mk P) := fun p hp => by
      have hp := (cnf_lt_iff _ _).1 hp
      rw [e] at hp
      rcases lx_inv hp with (q | q) | ⟨B, r, _, q⟩
      · exact le_of_lt ((cnf_lt_iff _ _).2 (by rw [e']; exact q))
      · exact le_of_eq (Subtype.ext (q.trans e'.symm))
      · exact absurd q (az B)
    refine ⟨.mk P (normal_of hw.n lt.le (fun x hx => .inr ⟨x, ?_, le_rfl⟩) fun z _ z1 z2 x hx => .inr ⟨x, ?_, le_rfl⟩) hP (hered hw).2, lt, fun p _ => all p⟩
    · obtain ⟨y, hy, hx⟩ := hx; rw [e'] at hy; exact ⟨y, by rw [e]; simp [hy], hx⟩
    · rw [le_antisymm (all z z2) z1]; exact hx
  | typ τ σ a P h t0 i i0 =>
    intro hw
    obtain ⟨_, _, e⟩ := top hw
    have st : σ < τ := Fin.lt_def.2 (by omega)
    set A : List (R M) → Fin (M σ) → List (R M) := fun y => Function.update (fun _ => []) i y with hA
    have T : ∀ y k, ofLex (tt C.c (A y)) k = if k = i then gv C.c y else j 0 := fun y k => by
      change gv C.c (Function.update (fun _ => []) i y k) = _
      by_cases h : k = i
      · subst h; rw [Function.update_self, if_pos rfl]
      · rw [Function.update_of_ne h, if_neg h, gv]
    have Tl : ∀ y, tp C.c ⟨σ, A y⟩ < tp C.c ⟨τ, a⟩ := fun y => inn_lt' st _ _
    have E := fun y => pos_fall hw (Tl y) 1
    have r1 : ∀ b : Pt M, List.replicate 1 b ++ P = b :: P := fun _ => rfl
    have z0 : ∀ x ∈ pY (tp C.c ⟨σ, A []⟩), x = 0 := fun x hx => by
      obtain ⟨k, rfl⟩ : ∃ k : Fin (M σ), of (ofLex (tt C.c (A [])) k) = x := hx
      rw [T, gv, ite_self, of_j (omega_pos _)]
    have L := low hw (Tl []) 1 (fun x hx => .inl (z0 x hx)) (fun _ _ _ x hx => .inl (z0 x hx)) fun (k : Fin (M σ)) u hu => by
      have : A [] = fun _ => [] := by rw [hA]; exact Function.update_eq_self i _
      simp [this] at hu
    simp only [r1] at E L
    refine ⟨L.n, fun y => (E y).2.2, fun y y' h => ?_, fun y x hx => ?_, fun y p _ hp hx => ?_, fun y hy hN => ?_⟩
    · refine (cnf_lt_iff _ _).2 ?_
      rw [(E y).2.1, (E y').2.1]
      refine lx_pre _ (.rel (inn_lt.2 (tl.2 ⟨i, fun k hk => ?_, ?_⟩)))
      · rw [T, T, if_neg hk.ne, if_neg hk.ne]
      · rw [T, T, if_pos rfl, if_pos rfl]; exact of_lt.1 (by rw [of_gv, of_gv]; exact h)
    · obtain ⟨v, hv, hx⟩ := hx
      rw [(E y).2.1] at hv
      rcases List.mem_append.1 hv with hv | hv
      · exact .inr ⟨v, by rw [(E []).2.1]; simp [hv], hx⟩
      · obtain rfl := List.eq_of_mem_replicate hv
        obtain ⟨k, rfl⟩ : ∃ k : Fin (M σ), of (ofLex (tt C.c (A y)) k) = x := hx
        left
        rw [T]; split_ifs
        · rw [of_gv]
        · rw [of_j (omega_pos _)]; exact zero_le
    · refine le_of_lt ((cnf_lt_iff _ _).2 ?_)
      have hp := (cnf_lt_iff _ _).1 hp
      rw [e] at hp
      rw [(E y).2.1]
      rcases lx_inv hp with (q | q) | ⟨B, s, q, qB⟩
      · exact lx_app q
      · rw [q]; exact lx_ext _ _ _
      · rw [q]
        refine lx_pre _ (.rel ?_)
        rcases inn_inv qB with c | ⟨B, rfl, c⟩
        · rcases lt_or_eq_of_le (show (ofLex B).1 ≤ σ from Fin.le_def.2 (by have : (ofLex B).1.1 < τ.1 := Fin.lt_def.1 c; omega)) with c | c
          · exact inn_lt' c _ _
          · obtain ⟨σ', B⟩ := B
            obtain rfl : σ' = σ := c
            have hB : of (ofLex B i) < of (gv C.c y) := by rw [of_gv]; exact hx _ ⟨inn σ' B, by rw [q]; exact List.mem_append_right _ List.mem_cons_self, i, rfl⟩
            refine inn_lt.2 (tl.2 ⟨i, fun k hk => ?_, by rw [T, if_pos rfl]; exact of_lt.1 hB⟩)
            have := Fin.lt_def.1 hk; omega
        · obtain ⟨k, _, c⟩ := tl.1 c
          change _ < gv C.c (a k) at c
          rw [h k, gv] at c; exact absurd c (not_lt.2 (bot_le' _))
    · refine .mk _ hN (E y).1 (List.forall_mem_cons.2 ⟨fun (k : Fin (M σ)) u hu => ?_, (hered hw).2⟩)
      change u ∈ Function.update (fun _ => []) i y k at hu
      by_cases h : k = i
      · subst h; rw [Function.update_self] at hu; exact hy u hu
      · rw [Function.update_of_ne h] at hu; simp at hu
  | cop τ a P i r hi h0 =>
    intro hw
    obtain ⟨_, _, e⟩ := top hw
    have hz : ∀ k, i < k → a k = [] := fun k hk => by have := k.2; have : i.1 < k.1 := hk; omega
    have one := lt_one (C := C) h0
    have l : gv C.c r < gv C.c (a i) := of_lt.1 (by rw [one]; exact Order.lt_add_one_iff.2 le_rfl)
    have hr : ∀ u ∈ r, Nw C u := fun u hu => (hered hw).1 i u (by change _ ∈ a i; rw [h0]; simp [hu])
    have L := low_upd hw rfl hz l hr
    refine ⟨fun n => ⟨(L n).2, (pos_fall hw (L n).1 n).2.2⟩, fun p _ hp => ?_⟩
    have hp := (cnf_lt_iff _ _).1 hp
    rw [e] at hp
    have E := fun n => (pos_fall hw (L 0).1 n).2.1
    rcases lx_inv hp with q | ⟨B, s, q, qB⟩
    · refine ⟨1, (cnf_lt_iff _ _).2 ?_⟩
      rw [E]
      rcases q with q | q
      exacts [lx_app q, by rw [q]; exact lx_ext _ _ _]
    · have hB : B ≤ tp C.c ⟨τ, Function.update a i r⟩ := by
        rcases inn_inv qB with c | ⟨B, rfl, qT⟩
        · exact (inn_lt' (M := M) c (ofLex B).2 _).le
        suffices B ≤ tt C.c (Function.update a i r) from not_lt.1 fun c => absurd (inn_lt.1 c) (not_lt.2 this)
        rw [tt_upd]
        rcases below (i := i) (zr hz) qT with h | ⟨h1, h2⟩
        · exact (h _).le
        · have h2 : of (ofLex B i) ≤ of (gv C.c r) := by
            have : of (ofLex B i) < of (gv C.c (a i)) := of_lt.2 h2
            rw [one] at this; exact Order.lt_add_one_iff.1 this
          rcases (of_le.1 h2).lt_or_eq with h2 | h2
          · exact (lt_upd h1 h2).le
          · refine le_of_eq (ofLex.injective (funext fun k => ?_))
            rw [ofLex_toLex]
            by_cases c : k = i
            · subst c; rw [Function.update_self]; exact h2
            · rw [Function.update_of_ne c]
              exact h1 k (by have : k.1 < M τ := k.2; have : k.1 ≠ i.1 := fun h => c (Fin.ext h); exact Fin.lt_def.2 (by omega))
      refine ⟨(B :: s).length + 1, (cnf_lt_iff _ _).2 ?_⟩
      rw [E, q]
      refine lx_pre _ (lx_rep fun b hb => ?_)
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hB
      · have := p.2; rw [q] at this
        exact le_trans ((List.pairwise_cons.1 (List.pairwise_append.1 this).2.1).1 b hb) hB
  | nxt τ a P i i' r hi h0 hz =>
    intro hw
    obtain ⟨_, _, e⟩ := top hw
    have ii : i < i' := Fin.lt_def.2 (by omega)
    have one := lt_one (C := C) h0
    have l : gv C.c r < gv C.c (a i) := of_lt.1 (by rw [one]; exact Order.lt_add_one_iff.2 le_rfl)
    have hr : ∀ u ∈ r, Nw C u := fun u hu => (hered hw).1 i u (by change _ ∈ a i; rw [h0]; simp [hu])
    have L := low_upd hw rfl hz l hr 1
    have hz' := zr (C := C) hz
    have T : ∀ y k, ofLex (tt C.c (Function.update (Function.update a i r) i' y)) k =
        if k = i' then gv C.c y else if k = i then gv C.c r else gv C.c (a k) := fun y k => by
      change gv C.c (Function.update (Function.update a i r) i' y k) = _
      by_cases h : k = i'
      · subst h; rw [Function.update_self, if_pos rfl]
      · rw [Function.update_of_ne h, if_neg h]
        by_cases h : k = i
        · subst h; rw [Function.update_self, if_pos rfl]
        · rw [Function.update_of_ne h, if_neg h]
    have T0 : Function.update (Function.update a i r) i' [] = Function.update a i r := by
      funext k
      by_cases h : k = i'
      · subst h; rw [Function.update_self, Function.update_of_ne ii.ne', hz _ ii]
      · rw [Function.update_of_ne h]
    have Tl : ∀ y, tp C.c ⟨τ, Function.update (Function.update a i r) i' y⟩ < tp C.c ⟨τ, a⟩ := fun y => inn_lt.2 <| tl.2 ⟨i, fun k hk => by
      rw [T, if_neg (hk.trans ii).ne, if_neg hk.ne]; rfl, by rw [T, if_neg ii.ne, if_pos rfl]; exact l⟩
    have E := fun y => pos_fall hw (Tl y) 1
    have r1 : ∀ b : Pt M, List.replicate 1 b ++ P = b :: P := fun _ => rfl
    simp only [r1] at E L
    refine ⟨by rw [T0]; exact L.2.n, fun y => (E y).2.2, fun y y' h => ?_, fun y x hx => ?_, fun y p _ hp hx => ?_, fun y hy hN => ?_⟩
    · refine (cnf_lt_iff _ _).2 ?_
      rw [(E y).2.1, (E y').2.1]
      refine lx_pre _ (.rel (inn_lt.2 (tl.2 ⟨i', fun k hk => ?_, ?_⟩)))
      · rw [T, T, if_neg hk.ne, if_neg hk.ne]
      · rw [T, T, if_pos rfl, if_pos rfl]; exact of_lt.1 (by rw [of_gv, of_gv]; exact h)
    · obtain ⟨v, hv, hx⟩ := hx
      rw [(E y).2.1] at hv
      rcases List.mem_append.1 hv with hv | hv
      · exact .inr ⟨v, by rw [(E []).2.1]; simp [hv], hx⟩
      · obtain rfl := List.eq_of_mem_replicate hv
        obtain ⟨k, rfl⟩ : ∃ k : Fin (M τ), of (ofLex (tt C.c (Function.update (Function.update a i r) i' y)) k) = x := hx
        by_cases h : k = i'
        · left; rw [T, if_pos h, of_gv]
        · right
          refine ⟨tp C.c ⟨τ, Function.update (Function.update a i r) i' []⟩, by rw [(E []).2.1]; simp, k, ?_⟩
          change of (ofLex (tt C.c (Function.update (Function.update a i r) i' [])) k) = of (ofLex (tt C.c (Function.update (Function.update a i r) i' y)) k)
          rw [T, T, if_neg h, if_neg h]
    · refine le_of_lt ((cnf_lt_iff _ _).2 ?_)
      have hp := (cnf_lt_iff _ _).1 hp
      rw [e] at hp
      rw [(E y).2.1]
      rcases lx_inv hp with (q | q) | ⟨B, s, q, qB⟩
      · exact lx_app q
      · rw [q]; exact lx_ext _ _ _
      · rw [q]
        refine lx_pre _ (.rel ?_)
        rcases inn_inv qB with c | ⟨B, rfl, qT⟩
        · exact inn_lt' (M := M) c (ofLex B).2 _
        refine inn_lt.2 ?_
        have hB : of (ofLex B i') < of (gv C.c y) := by rw [of_gv]; exact hx _ ⟨inn τ B, by rw [q]; simp, i', rfl⟩
        obtain ⟨k0, k1, k2⟩ := tl.1 qT
        rcases lt_trichotomy k0 i with c | rfl | c
        · refine tl.2 ⟨k0, fun k hk => ?_, ?_⟩
          · rw [T, if_neg ((hk.trans c).trans ii).ne, if_neg (hk.trans c).ne]; exact k1 k hk
          · rw [T, if_neg (c.trans ii).ne, if_neg c.ne]; exact k2
        · have h2 : of (ofLex B k0) ≤ of (gv C.c r) := by
            have : of (ofLex B k0) < of (gv C.c (a k0)) := of_lt.2 k2
            rw [one] at this; exact Order.lt_add_one_iff.1 this
          rcases (of_le.1 h2).lt_or_eq with h2 | h2
          · exact tl.2 ⟨k0, fun k hk => by rw [T, if_neg (hk.trans ii).ne, if_neg hk.ne]; exact k1 k hk, by rw [T, if_neg ii.ne, if_pos rfl]; exact h2⟩
          · refine tl.2 ⟨i', fun k hk => ?_, by rw [T, if_pos rfl]; exact of_lt.1 hB⟩
            rw [T, if_neg hk.ne]
            split_ifs with c
            · rw [c]; exact h2
            · exact k1 k (by have : k.1 ≠ k0.1 := fun h => c (Fin.ext h); have : k.1 < i'.1 := hk; exact Fin.lt_def.2 (by omega))
        · rw [hz' k0 c] at k2; exact absurd k2 (not_lt.2 (bot_le' _))
    · refine .mk _ hN (E y).1 (List.forall_mem_cons.2 ⟨fun (k : Fin (M τ)) u hu => ?_, (hered hw).2⟩)
      change u ∈ Function.update (Function.update a i r) i' y k at hu
      by_cases h : k = i'
      · subst h; rw [Function.update_self] at hu; exact hy u hu
      · rw [Function.update_of_ne h] at hu
        by_cases h : k = i
        · subst h; rw [Function.update_self] at hu; exact hr u hu
        · rw [Function.update_of_ne h] at hu; exact (hered hw).1 k u hu
  | inn τ a P i u r t h0 hz ht nz ih =>
    intro hw
    obtain ⟨_, _, e⟩ := top hw
    have hu : Nw C u := (hered hw).1 i u (by change _ ∈ a i; rw [h0]; simp)
    have cd := ih hu
    have hr : ∀ u ∈ r, Nw C u := fun u hu => (hered hw).1 i u (by change _ ∈ a i; rw [h0]; simp [hu])
    have S := fun n => sq_ok (P := r) (val := val C.c) (Nw := Nw C) (fun w h => Nw.n C h) hu cd n
    have L := fun n => low_upd hw rfl hz (r := sq r t n) (of_lt.1 (by rw [h0, of_gv, of_gv]; exact (S n).2))
      (fun v hv => ((S n).1 v hv).elim (hr v) And.left) 1
    have E := fun n => pos_fall hw (L n).1 1
    have r1 : ∀ b : Pt M, List.replicate 1 b ++ P = b :: P := fun _ => rfl
    simp only [r1] at E L
    refine ⟨fun n => ⟨(L n).2, (E n).2.2⟩, fun p _ hp => ?_⟩
    have hp := (cnf_lt_iff _ _).1 hp
    rw [e] at hp
    rcases lx_inv hp with q | ⟨B, s, q, qB⟩
    · refine ⟨1, (cnf_lt_iff _ _).2 ?_⟩
      rw [(E 1).2.1]
      rcases q with q | q
      exacts [lx_app q, by rw [q]; exact lx_ext _ _ _]
    · suffices h : ∃ n, B < tp C.c ⟨τ, Function.update a i (sq r t n)⟩ by
        obtain ⟨n, h⟩ := h
        exact ⟨n, (cnf_lt_iff _ _).2 (by rw [(E n).2.1, q]; exact lx_pre _ (.rel h))⟩
      rcases inn_inv qB with c | ⟨B, rfl, qT⟩
      · exact ⟨0, inn_lt' (M := M) c (ofLex B).2 _⟩
      suffices h : ∃ n, B < tt C.c (Function.update a i (sq r t n)) from h.imp fun n h => inn_lt.2 h
      simp only [tt_upd]
      rcases below (i := i) (zr hz) qT with h | ⟨h1, h2⟩
      · exact ⟨0, h _⟩
      · have h2 : of (ofLex B i) < g C (val C.c) (u :: r) := by rw [← of_gv, ← h0]; exact of_lt.2 h2
        have : ∃ n, of (ofLex B i) < g C (val C.c) (sq r t n) := by
          rcases sq_co cd h2 with h | h
          · refine ⟨1, h.trans_lt ?_⟩
            cases t with
            | zero => exact absurd rfl nz
            | succ w' => rw [RoadFootDiag.sq, g_rep, Nat.cast_one, mul_one]; exact lt_add_of_pos_right _ (RoadFootDiag.pos _)
            | lim f => exact lt_add_of_pos_right _ (RoadFootDiag.pos _)
            | dia D => exact lt_add_of_pos_right _ (RoadFootDiag.pos _)
          · exact h
        obtain ⟨n, h⟩ := this
        exact ⟨n, lt_upd h1 (of_lt.1 (by rw [of_gv]; exact h))⟩

/-- **The rank of a point 0**: ω to the order type of the normal elements below the value of its contents. -/
theorem rank_word (hM : ∀ τ, 0 < M τ) {w} (hw : Nw C w) (a : Acc (fun v w => Call Hy w v) [w]) :
    haveI := (type_c C (val C.c w)).1
    a.rank = ω ^ typeLT {p : Q M // p ∈ C.N ∧ p < val C.c w} :=
  rank_point (fun _ h => Nw.n C h) (fun _ hw _ h => cond h hw) (fun _ h => has hM h) hw a
theorem runs_end {w} (hw : Nw C w) : Acc (fun v w => Call Hy w v) [w] :=
  ends (fun _ h => Nw.n C h) (fun _ hw _ h => cond h hw) (by simpa using hw)
/-- A leaf of type `τ`: a point of this type with empty rows. -/
def lf (τ : Fin s) : R M := .mk [⟨τ, fun _ => []⟩]
theorem lf_val (τ : Fin s) : (val C.c (lf τ)).1 = [inn τ (toLex fun _ => j 0)] ∧ (vl C.c [⟨τ, fun _ => []⟩]).Pairwise (· ≥ ·) := by
  have h : vl C.c [⟨τ, fun _ => []⟩] = [inn τ (toLex fun _ => j 0)] := by rw [vl_cons, vl]; simp only [tp, tt, gv, List.nil_append]
  have f : (vl C.c [⟨τ, fun _ => []⟩]).Pairwise (· ≥ ·) := by rw [h]; exact List.pairwise_singleton _ _
  exact ⟨(val_eq _ f).trans h, f⟩
theorem lf_nw (τ : Fin s) : Nw C (lf τ) := by
  obtain ⟨h, f⟩ := lf_val (C := C) τ
  refine .mk _ ((C.norm _).2 fun x hx => ?_) f fun b hb k u hu => ?_
  · obtain ⟨y, hy, hx⟩ := hx
    change y ∈ (val C.c (lf τ)).1 at hy
    rw [h, List.mem_singleton] at hy
    subst hy
    obtain ⟨k, rfl⟩ := hx
    change of (j 0) < _
    rw [of_j (omega_pos _)]; exact RoadFootDiag.pos _
  · obtain rfl := List.mem_singleton.1 hb; simp at hu
/-- Below it lies all that has only smaller types. -/
theorem lf_lt (τ : Fin s) (p : Q M) : p < val C.c (lf τ) ↔ ∀ y ∈ p.1, (ofLex y).1 < τ := by
  rw [cnf_lt_iff, (lf_val τ).1]
  obtain ⟨l, hl⟩ := p
  cases l with
  | nil => exact ⟨fun _ => by simp, fun _ => .nil⟩
  | cons y l =>
    have two : y < inn τ (toLex fun _ => j 0) ↔ (ofLex y).1 < τ := by
      constructor
      · intro h
        rcases inn_inv h with q | ⟨B, _, q⟩
        · exact q
        · obtain ⟨k, _, q⟩ := tl.1 q; exact absurd q (not_lt.2 (bot_le' _))
      · exact fun h => inn_lt' (M := M) h (ofLex y).2 _
    constructor
    · intro h
      have : y < inn τ (toLex fun _ => j 0) := by
        cases h with
        | rel h => exact h
        | cons h => exact absurd h lx_nil
      exact fun z hz => (List.mem_cons.1 hz).elim (fun e => e ▸ two.1 this) fun hz => by
        have q : z ≤ y := (List.pairwise_cons.1 hl).1 z hz
        have := q.trans_lt this
        rcases inn_inv this with q | ⟨B, _, q⟩
        · exact q
        · obtain ⟨k, _, q⟩ := tl.1 q; exact absurd q (not_lt.2 (bot_le' _))
    · exact fun h => .rel (two.2 (h y List.mem_cons_self))
theorem type_sub (C : Coll (Q M) pa) (q : Q M) (P : Q M → Prop) (h : ∀ p, p < q ↔ P p) :
    ∃ _ : WellFoundedLT {p : Q M // p ∈ C.N ∧ P p}, typeLT {p : Q M // p ∈ C.N ∧ P p} = C.c q := by
  obtain rfl : (fun p => p < q) = P := funext fun p => propext (h p)
  exact type_c C q
/-- **The start word**: a point 0, and in it only a leaf of type `τ`. Its rank is ω to the order type of all normal rows of tuples of the types below `τ`. -/
theorem rank_start (hM : ∀ τ, 0 < M τ) (τ : Fin s) (a : Acc (fun v w => Call Hy w v) [(lf τ : R M)]) :
    ∃ _ : WellFoundedLT {p : Q M // p ∈ C.N ∧ ∀ y ∈ p.1, (ofLex y).1 < τ},
      a.rank = ω ^ typeLT {p : Q M // p ∈ C.N ∧ ∀ y ∈ p.1, (ofLex y).1 < τ} := by
  obtain ⟨i, e⟩ := type_sub C _ _ (lf_lt τ)
  refine ⟨i, ?_⟩
  rw [e, rank_eq (fun _ h => Nw.n C h) (fun _ hw _ h => cond h hw) (fun _ h => has hM h) (fun x h => by rw [List.mem_singleton.1 h]; exact lf_nw τ) a, g_one]
/-- Every normal element is a value. -/
theorem onto {p} (hp : p ∈ C.N) : ∃ w, Nw C w ∧ val C.c w = p := by
  induction o : C.c p using WellFoundedLT.induction generalizing p with
  | _ o ih =>
    subst o
    have row : ∀ x ∈ pa p, ∃ r : List (R M), (∀ u ∈ r, Nw C u) ∧ of (gv C.c r) = x := fun x hx => by
      obtain ⟨l, h1, rfl⟩ := ex_row C ((C.norm p).1 hp x hx)
      clear hx
      induction l with
      | nil => exact ⟨[], by simp, by rw [of_gv]; rfl⟩
      | cons q l il =>
        obtain ⟨r, h2, h3⟩ := il fun s hs => h1 s (by simp [hs])
        obtain ⟨w, h4, h5⟩ := ih _ (h1 q (by simp)).2 (h1 q (by simp)).1 rfl
        exact ⟨w :: r, by simpa using ⟨h4, h2⟩, by rw [of_gv] at h3 ⊢; rw [g, g, h3, h5]; rfl⟩
    have : ∀ l : List (Y M), (∀ y ∈ l, pY y ⊆ pa p) → ∃ P, vl C.c P = l ∧ ∀ b ∈ P, ∀ k, ∀ u ∈ b.2 k, Nw C u := fun l => by
      induction l using List.reverseRecOn with
      | nil => exact fun _ => ⟨[], by rw [vl], by simp⟩
      | append_singleton l y il =>
        intro h
        obtain ⟨P, h1, h2⟩ := il fun z hz => h z (by simp [hz])
        obtain ⟨τ, y⟩ := y
        choose r r1 r2 using fun k : Fin (M τ) => row (of (ofLex y k)) (h ⟨τ, y⟩ (by simp) ⟨k, rfl⟩)
        refine ⟨⟨τ, r⟩ :: P, ?_, fun a ha => ?_⟩
        · rw [vl_cons, h1]; congr 2
          change inn τ _ = inn τ y
          congr 1
          apply ofLex.injective; funext k
          change gv C.c (r k) = _
          rw [← mk_of (gv C.c (r k)), r2, mk_of]
        · rcases List.mem_cons.1 ha with rfl | ha
          exacts [r1, h2 a ha]
    obtain ⟨P, h1, h2⟩ := this p.1 fun y hy x hx => ⟨y, hy, hx⟩
    have f : (vl C.c P).Pairwise (· ≥ ·) := by rw [h1]; exact p.2
    have e : val C.c (.mk P) = p := Subtype.ext ((val_eq _ f).trans h1)
    exact ⟨.mk P, .mk P (by rw [e]; exact hp) f h2, e⟩
end LogicUnity.CrossRepo.RoadFootRowsTuple
