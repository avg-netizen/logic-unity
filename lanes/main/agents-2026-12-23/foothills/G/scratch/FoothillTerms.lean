import LogicUnity.CrossRepo.RoadCrossRootFoothillPieces

/-!
# Pieces with several unread parts

The structural form of the principle in `FoothillPieces`, with hypotheses that can be read off
from the rules of a system.

* There are finitely many pieces `a`, each with a fixed number `ar a` of places, and finitely many
  states. A *part* is a tree of pieces (`Tm`).
* A configuration is a state and a finite list of parts, the *agenda*.
* A step reads the state and the piece on top of the first part, `a (u₁, …, uₖ)`. It replaces this
  part by finitely many parts, built from new pieces and from `u₁, …, uₖ`, which may be copied,
  exchanged or dropped, and chooses a new state (`Step.rule`). The rules are arbitrary, also in
  number.

So a part that has been entered is read to its end, or dropped, before the next one is continued,
and only a state is handed over. A letter above one word is the case `ar a = 1`.

`rank_lt`: if such a system terminates, all ranks are below `ω ^ ω ^ N`, where `N` is the number
of triples of a state, a piece and a type for each of its places. A type of a part is the set of
pairs of states `p, r` such that it can be entered in `p` and left in `r`.

With two stacks (`FoothillTwoStacks`) the ranks are unbounded: there two parts are read in turns.
-/

namespace LogicUnity.FoothillTerms

open Ordinal

variable {Q A : Type} {ar : A → ℕ}

/-- Trees of pieces; `var v` is an unread part of which only the name `v` is known. -/
inductive Tm (ar : A → ℕ) (V : Type) : Type
  | var (v : V) : Tm ar V
  | node (a : A) (u : Fin (ar a) → Tm ar V) : Tm ar V

namespace Tm

variable {U V W : Type}

def subst (σ : W → Tm ar V) : Tm ar W → Tm ar V
  | var w => σ w
  | node a u => node a fun i => (u i).subst σ

theorem subst_subst (σ : W → Tm ar V) (τ : U → Tm ar W) (t : Tm ar U) :
    (t.subst τ).subst σ = t.subst fun x => (τ x).subst σ := by
  induction t with
  | var x => rfl
  | node a u ih => simp only [subst, ih]

end Tm

open Tm

/-- The rules: state and piece on top, new state and new parts. -/
abbrev Rules (Q : Type) (ar : A → ℕ) : Type := Q → (a : A) → Q → List (Tm ar (Fin (ar a))) → Prop

/-- What is known about the unread parts: in which states they can be entered and left. -/
abbrev Env (Q V : Type) : Type := V → Q → Q → Prop

variable (R : Rules Q ar) {V W : Type} (E : Env Q V)

/-- One step leads from the second argument to the first. -/
inductive Step : Q × List (Tm ar V) → Q × List (Tm ar V) → Prop
  | pop {p r v} (S) (h : E v p r) : Step (r, S) (p, var v :: S)
  | rule {p a r L} (u : Fin (ar a) → Tm ar V) (S) (h : R p a r L) :
      Step (r, L.map (subst u) ++ S) (p, node a u :: S)

/-- Several steps, forwards. -/
def Leads : Q × List (Tm ar V) → Q × List (Tm ar V) → Prop :=
  Relation.ReflTransGen (fun c d => Step R E d c)

/-- The type of a part. -/
def ty (t : Tm ar V) (p r : Q) : Prop := Leads R E (p, [t]) (r, [])

open Classical in
/-- The rank of a configuration; zero if the system does not terminate. -/
noncomputable def rk (c : Q × List (Tm ar V)) : Ordinal.{0} :=
  if h : WellFounded (Step R E) then @IsWellFounded.rank _ (Step R E) ⟨h⟩ c else 0

variable {R E}

theorem Step.append {d c : Q × List (Tm ar V)} (h : Step R E d c) (S : List (Tm ar V)) :
    Step R E (d.1, d.2 ++ S) (c.1, c.2 ++ S) := by
  cases h with
  | pop T h => exact .pop _ h
  | rule u T h =>
    have := Step.rule (E := E) u (T ++ S) h
    rwa [← List.append_assoc] at this

theorem Step.of_append {d : Q × List (Tm ar V)} {p : Q} {s : Tm ar V} {T S : List (Tm ar V)}
    (h : Step R E d (p, (s :: T) ++ S)) :
    ∃ d', Step R E d' (p, s :: T) ∧ d = (d'.1, d'.2 ++ S) := by
  rw [List.cons_append] at h
  cases h with
  | pop _ h => exact ⟨_, .pop T h, rfl⟩
  | rule u _ h => exact ⟨_, .rule u T h, by rw [List.append_assoc]⟩

theorem Leads.append {c d : Q × List (Tm ar V)} (h : Leads R E c d) (S : List (Tm ar V)) :
    Leads R E (c.1, c.2 ++ S) (d.1, d.2 ++ S) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (h.append S)

theorem map_subst (σ : W → Tm ar V) {n : ℕ} (u : Fin n → Tm ar W) (L : List (Tm ar (Fin n))) :
    (L.map (subst u)).map (subst σ) = L.map (subst fun i => (u i).subst σ) := by
  rw [List.map_map]; exact List.map_congr_left fun t _ => subst_subst σ u t

/-- A step above names for the unread parts is one or more steps above the parts. -/
theorem Step.under {σ : W → Tm ar V} {d c : Q × List (Tm ar W)}
    (h : Step R (fun w => ty R E (σ w)) d c) :
    Relation.TransGen (Step R E) (d.1, d.2.map (subst σ)) (c.1, c.2.map (subst σ)) := by
  cases h with
  | @pop p r v T h =>
    have h1 : Leads R E (p, [σ v] ++ T.map (subst σ)) (r, [] ++ T.map (subst σ)) :=
      Leads.append h _
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with h2 | h2
    · exact absurd (congrArg (fun c => c.2.length) h2) (by simp)
    · exact Relation.transGen_swap.1 h2
  | rule u T h =>
    refine .single ?_
    simp only [List.map_append, map_subst]
    exact .rule (fun i => (u i).subst σ) (T.map (subst σ)) h

theorem Leads.under {σ : W → Tm ar V} {c d : Q × List (Tm ar W)}
    (h : Leads R (fun w => ty R E (σ w)) c d) :
    Leads R E (c.1, c.2.map (subst σ)) (d.1, d.2.map (subst σ)) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.trans (Relation.transGen_swap.1 h.under).to_reflTransGen

theorem wf_ty (hE : WellFounded (Step R E)) (σ : W → Tm ar V) :
    WellFounded (Step R fun w => ty R E (σ w)) :=
  Subrelation.wf (fun {_ _} h => Step.under h)
    (InvImage.wf (fun c : Q × List (Tm ar W) => (c.1, c.2.map (subst σ))) hE.transGen)

section Rank

theorem rk_lt (hE : WellFounded (Step R E)) {d c : Q × List (Tm ar V)} (h : Step R E d c) :
    rk R E d < rk R E c := by
  simp only [rk, hE, dif_pos]
  haveI : IsWellFounded _ (Step R E) := ⟨hE⟩
  exact IsWellFounded.rank_lt_of_rel h

theorem rk_le {c : Q × List (Tm ar V)} {α : Ordinal}
    (h : ∀ d, Step R E d c → rk R E d < α) : rk R E c ≤ α := by
  by_cases hE : WellFounded (Step R E)
  · simp only [rk, hE, dif_pos] at h ⊢
    rw [@IsWellFounded.rank_eq _ (Step R E) ⟨hE⟩]
    exact Ordinal.iSup_le fun d => Order.succ_le_of_lt (h d.1 d.2)
  · simp only [rk, hE, dif_neg, not_false_eq_true]; exact zero_le

theorem wf_of_lt {c : Q × List (Tm ar V)} {α : Ordinal} (h : α < rk R E c) :
    WellFounded (Step R E) := by
  by_contra hE
  simp only [rk, hE, dif_neg, not_false_eq_true] at h
  exact absurd h (not_lt.2 zero_le)

theorem rk_nil (p : Q) : rk R E (p, []) = 0 := le_antisymm (rk_le fun _ hd => nomatch hd) zero_le

variable (hE : WellFounded (Step R E))
include hE

theorem rk_trans {d c : Q × List (Tm ar V)} (h : Relation.TransGen (Step R E) d c) :
    rk R E d < rk R E c := by
  induction h with
  | single h => exact rk_lt hE h
  | tail _ h ih => exact ih.trans (rk_lt hE h)

theorem rk_leads {c d : Q × List (Tm ar V)} (h : Leads R E c d) : rk R E d ≤ rk R E c := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact (rk_lt hE h).le.trans ih

theorem rk_le_append (c : Q × List (Tm ar V)) (S : List (Tm ar V)) :
    rk R E c ≤ rk R E (c.1, c.2 ++ S) := by
  induction c using hE.induction with
  | _ c ih => exact rk_le fun d hd => (ih d hd).trans_lt (rk_lt hE (hd.append S))

theorem rk_append_le (c : Q × List (Tm ar V)) (S : List (Tm ar V)) (β : Ordinal)
    (hβ : ∀ r, Leads R E c (r, []) → rk R E (r, S) ≤ β) :
    rk R E (c.1, c.2 ++ S) ≤ β + rk R E c := by
  induction c using hE.induction with
  | _ c ih =>
    obtain ⟨p, _ | ⟨s, T⟩⟩ := c
    · exact (hβ p .refl).trans (le_add_right le_rfl)
    · refine rk_le fun d hd => ?_
      obtain ⟨d', hd', rfl⟩ := hd.of_append
      refine (ih d' hd' fun r hr => hβ r (.head hd' hr)).trans_lt ?_
      gcongr
      exact rk_lt hE hd'

theorem rk_le_under (σ : W → Tm ar V) (c : Q × List (Tm ar W)) :
    rk R (fun w => ty R E (σ w)) c ≤ rk R E (c.1, c.2.map (subst σ)) := by
  induction c using (wf_ty hE σ).induction with
  | _ c ih => exact rk_le fun d hd => (ih d hd).trans_lt (rk_trans hE hd.under)

/-- The unread parts multiply the rank by at most their own ranks. -/
theorem rk_under_le [Finite Q] (σ : W → Tm ar V) (β : Ordinal) (h0 : 0 < β)
    (c : Q × List (Tm ar W))
    (hβ : ∀ r w T, Leads R (fun w => ty R E (σ w)) c (r, var w :: T) → rk R E (r, [σ w]) ≤ β) :
    rk R E (c.1, c.2.map (subst σ)) ≤ β * (rk R (fun w => ty R E (σ w)) c + 1) := by
  have hT := wf_ty hE σ
  induction c using hT.induction with
  | _ c ih =>
    have ih' : ∀ d, Step R (fun w => ty R E (σ w)) d c →
        rk R E (d.1, d.2.map (subst σ)) ≤ β * (rk R (fun w => ty R E (σ w)) d + 1) :=
      fun d hd => ih d hd fun r w T h => hβ r w T (.head hd h)
    rcases c with ⟨p, _ | ⟨w | ⟨a, u⟩, T⟩⟩
    · rw [List.map_nil, rk_nil]; exact zero_le
    · have h1 : rk R E (p, [σ w]) ≤ β := hβ p w T .refl
      by_cases hex : ∃ r, ty R E (σ w) p r
      · haveI : Nonempty {r // ty R E (σ w) p r} := ⟨⟨_, hex.choose_spec⟩⟩
        obtain ⟨r, hr⟩ := Finite.exists_max
          (fun r : {r // ty R E (σ w) p r} => rk R (fun w => ty R E (σ w)) (r.1, T))
        have h2 := rk_append_le hE (p, [σ w]) (T.map (subst σ))
          (β * (rk R (fun w => ty R E (σ w)) (r.1, T) + 1))
          fun s hs => (ih' _ (.pop T hs)).trans (by gcongr; exact hr ⟨s, hs⟩)
        calc rk R E (p, (var w :: T).map (subst σ))
            ≤ β * (rk R (fun w => ty R E (σ w)) (r.1, T) + 1) + rk R E (p, [σ w]) := h2
          _ ≤ β * (rk R (fun w => ty R E (σ w)) (r.1, T) + 1) + β := by gcongr
          _ = β * (rk R (fun w => ty R E (σ w)) (r.1, T) + 1 + 1) := (mul_add_one _ _).symm
          _ ≤ β * (rk R (fun w => ty R E (σ w)) (p, var w :: T) + 1) := by
            gcongr
            exact Order.add_one_le_of_lt (rk_lt hT (.pop T r.2))
      · have h2 := rk_append_le hE (p, [σ w]) (T.map (subst σ)) 0 fun s hs => absurd ⟨s, hs⟩ hex
        rw [zero_add] at h2
        calc rk R E (p, (var w :: T).map (subst σ)) ≤ β * 1 := by rw [mul_one]; exact h2.trans h1
          _ ≤ _ := by gcongr; exact le_add_left le_rfl
    · refine rk_le fun d hd => ?_
      have hd2 : Step R E d (p, node a (fun i => (u i).subst σ) :: T.map (subst σ)) := hd
      cases hd2 with
      | @rule _ _ r L _ _ h =>
        have h1 := ih' _ (.rule u T h)
        simp only [List.map_append, map_subst] at h1
        exact h1.trans_lt (mul_lt_mul_of_pos_left (Order.lt_add_one_iff.2
          (Order.add_one_le_of_lt (rk_lt hT (Step.rule u T h)))) h0)

theorem exists_part [Finite Q] (m : Ordinal) (S : List (Tm ar V)) (p : Q)
    (h : ω ^ m ≤ rk R E (p, S)) :
    ∃ r s, ω ^ m ≤ rk R E (r, [s]) ∧ rk R E (r, [s]) ≤ rk R E (p, S) := by
  induction S generalizing p with
  | nil => rw [rk_nil] at h; exact absurd h (not_le.mpr (opow_pos _ omega0_pos))
  | cons s S ih =>
    by_cases h1 : ω ^ m ≤ rk R E (p, [s])
    · exact ⟨p, s, h1, rk_le_append hE (p, [s]) S⟩
    by_cases h2 : ∃ r, Leads R E (p, [s]) (r, []) ∧ ω ^ m ≤ rk R E (r, S)
    · obtain ⟨r, hr, h2⟩ := h2
      obtain ⟨r', t, h3, h4⟩ := ih r h2
      exact ⟨r', t, h3, h4.trans (rk_leads hE (hr.append S))⟩
    · push Not at h1 h2
      have hex : ∃ β < ω ^ m, ∀ r, Leads R E (p, [s]) (r, []) → rk R E (r, S) ≤ β := by
        by_cases hr : ∃ r, Leads R E (p, [s]) (r, [])
        · haveI : Nonempty {r // Leads R E (p, [s]) (r, [])} := ⟨⟨_, hr.choose_spec⟩⟩
          obtain ⟨r, hr⟩ := Finite.exists_max
            (fun r : {r // Leads R E (p, [s]) (r, [])} => rk R E (r.1, S))
          exact ⟨_, h2 r.1 r.2, fun r' h => hr ⟨r', h⟩⟩
        · exact ⟨0, opow_pos _ omega0_pos, fun r h => absurd ⟨r, h⟩ hr⟩
      obtain ⟨β, hβ, h3⟩ := hex
      exact absurd h (not_le.mpr ((rk_append_le hE (p, [s]) S β h3).trans_lt
        (isPrincipal_add_omega0_opow m hβ h1)))

theorem exists_piece [Finite Q] (m : Ordinal) (t : Tm ar V) (p : Q)
    (h : ω ^ ω ^ m ≤ rk R E (p, [t])) :
    ∃ (r : Q) (a : A) (F : Env Q (Fin (ar a))), ω ^ ω ^ m ≤ rk R F (r, [node a var]) ∧
      rk R F (r, [node a var]) ≤ rk R E (p, [t]) := by
  have hlim : (1 : Ordinal) < ω ^ ω ^ m :=
    one_lt_omega0.trans_le (left_le_opow _ (opow_pos _ omega0_pos))
  induction t generalizing p with
  | var v =>
    refine absurd h (not_le.mpr (lt_of_le_of_lt (rk_le fun d hd => ?_) hlim))
    cases hd with
    | pop _ => rw [rk_nil]; exact zero_lt_one
  | node a u ih =>
    set F : Env Q (Fin (ar a)) := fun w => ty R E (u w) with hF
    by_cases ha : ω ^ ω ^ m ≤ rk R F (p, [node a var])
    · exact ⟨p, a, F, ha, rk_le_under hE u (p, [node a var])⟩
    by_cases hu : ∃ r w, (∃ T, Leads R F (p, [node a var]) (r, var w :: T)) ∧
        ω ^ ω ^ m ≤ rk R E (r, [u w])
    · obtain ⟨r, w, ⟨T, hT⟩, hu⟩ := hu
      obtain ⟨r', b, G, h2, h3⟩ := ih w r hu
      exact ⟨r', b, G, h2, h3.trans
        ((rk_le_append hE (r, [u w]) (T.map (subst u))).trans (rk_leads hE hT.under))⟩
    · push Not at ha hu
      have hex : ∃ β < ω ^ ω ^ m, 0 < β ∧ ∀ r w T,
          Leads R F (p, [node a var]) (r, var w :: T) → rk R E (r, [u w]) ≤ β := by
        by_cases hr : ∃ x : Q × Fin (ar a), ∃ T, Leads R F (p, [node a var]) (x.1, var x.2 :: T)
        · haveI : Nonempty {x : Q × Fin (ar a) //
            ∃ T, Leads R F (p, [node a var]) (x.1, var x.2 :: T)} := ⟨⟨_, hr.choose_spec⟩⟩
          obtain ⟨x, hx⟩ := Finite.exists_max (fun x : {x : Q × Fin (ar a) //
            ∃ T, Leads R F (p, [node a var]) (x.1, var x.2 :: T)} => rk R E (x.1.1, [u x.1.2]))
          exact ⟨max 1 (rk R E (x.1.1, [u x.1.2])), max_lt hlim (hu _ _ x.2), by simp,
            fun r w T h => (hx ⟨(r, w), T, h⟩).trans (le_max_right _ _)⟩
        · exact ⟨1, hlim, zero_lt_one, fun r w T h => absurd ⟨(r, w), T, h⟩ hr⟩
      obtain ⟨β, hβ, h0, h3⟩ := hex
      refine absurd h (not_le.mpr ((rk_under_le hE u β h0 (p, [node a var]) h3).trans_lt
        (isPrincipal_mul_omega0_opow_opow m hβ ?_)))
      exact isPrincipal_add_omega0_opow _ ha hlim

end Rank

/-- A state, a piece, and a type for each of its places. -/
abbrev Kind (Q : Type) (ar : A → ℕ) : Type := Q × (a : A) × Env Q (Fin (ar a))

/-- **Finitely many pieces with several places each: if the system terminates, all ranks are below
`ω ^ ω ^ N`, where `N` is the number of kinds.** -/
theorem rank_lt [Finite Q] [Finite A] (R : Rules Q ar) (E : Env Q V) (c : Q × List (Tm ar V)) :
    rk R E c < ω ^ ω ^ ((Nat.card (Kind Q ar) : ℕ) : Ordinal) := by
  refine FoothillPieces.lt_of_finite (K := Kind Q ar)
    (C := (X : (V : Type) × Env Q V) × Q × List (Tm ar X.1))
    (rk := fun c => rk R c.1.2 c.2) (θ := fun m => ω ^ ω ^ m)
    (r := fun x => rk R x.2.2 (x.1, [node x.2.1 var]))
    FoothillPieces.strictMono_opow_opow ?_ ?_ ⟨⟨V, E⟩, c⟩
  · intro c m h
    have hF := wf_of_lt ((opow_pos _ omega0_pos).trans_le h)
    obtain ⟨p, s, h1, h2⟩ := exists_part hF _ c.2.2 c.2.1 h
    obtain ⟨r, a, F, h3, h4⟩ := exists_piece hF m s p h1
    exact ⟨(r, ⟨a, F⟩), h3, h4.trans h2⟩
  · intro x α hα
    have hF := wf_of_lt hα
    by_contra hc
    push Not at hc
    refine absurd hα (not_lt.2 (rk_le fun d hd => ?_))
    by_contra hd'
    exact absurd (rk_lt hF hd) (not_lt.2 (hc ⟨⟨_, x.2.2⟩, d⟩ (not_lt.1 hd')))

/-- The number of kinds. -/
theorem card_kind [Finite Q] [Fintype A] : Nat.card (Kind Q ar) =
    Nat.card Q * ∑ a, 2 ^ (Nat.card Q * Nat.card Q * ar a) := by
  cases nonempty_fintype Q
  rw [Nat.card_prod, Nat.card_sigma]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Nat.card_fun, ← pow_mul]

end LogicUnity.FoothillTerms

