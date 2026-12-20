import LogicUnity.CrossRepo.HeightWilkenTracePrefix

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal
open Wilken2021
open ConeWilkenCompare (Frame Param)
open DotBuchholzWilken (Principal)
variable {F : Frame}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

/-!
# A reading in the same finite Wilken system

Write the ordinal sum of the children followed by the earlier
prefix letter. To reserve space for that last letter, lift children
of smaller rank to the next rank. At the top level the prefix is
always zero, so there is no need to lift anything.
-/

noncomputable def stretch (F : Frame) (N i k : ℕ) (x : O) :=
  if k < i ∧ i < N then theta F.Ω N i x else x

noncomputable def input (F : Frame) (j : ℕ) (x y : O) : O := F.Ω j + x + y

mutual
  inductive Node (F : Frame) (N : ℕ) : ℕ → Trace → O → Prop
    | inheritAt {j : ℕ} {s p : Trace} {x : O} :
        Legal N (j+1) s → Exposed j p s → call N j s = call N j p →
        Node F N j p x → Node F N j s x
    | direct {j : ℕ} {s : Trace} {u x y : O} :
        j < N → Low N j (call N j s) s → Split u (mass N s) (call N j s) →
        Before F N j s u y → Script F N (j+1) s x →
        Node F N j s (theta F.Ω N j (input F j x y))

  inductive Before (F : Frame) (N : ℕ) : ℕ → Trace → O → O → Prop
    | zero {j : ℕ} {s : Trace} : Before F N j s 0 0
    | use {j : ℕ} {s p : Trace} {x : O} :
        Exposed j p s → Node F N j p x → Before F N j s (call N j p) x

  inductive Script (F : Frame) (N : ℕ) : ℕ → Trace → O → Prop
    | nil {i : ℕ} : Script F N i .nil 0
    | cons {i k : ℕ} {a r : Trace} {x y : O} :
        k ≤ i → Node F N k a x → Script F N i r y →
        Script F N i (.cons k a r) (stretch F N i k x + y)
end

theorem outer_exposed {j : ℕ} {a t : Trace} (p : HeightWilkenPattern.Outer j a t) :
    Exposed j a t := by
  induction p with
  | here => exact .here ..
  | rest _ ih => exact ih.rest

theorem script_exists_of_nodes (v : Legal N i t)
    (h : ∀ j a, HeightWilkenPattern.Outer j a t → ∃ x, Node F N j a x) :
    ∃ y, Script F N i t y := by
  induction t with
  | nil => exact ⟨_, .nil⟩
  | cons j a r _ ih =>
    obtain ⟨x, h'⟩ := h j a .here
    obtain ⟨y, t⟩ := ih v.parts.2.2.2 (fun _ _ g => h _ _ (.rest g))
    exact ⟨_, .cons v.parts.1 h' t⟩

theorem node_exists (F : Frame) (hj : j < N) (v : Legal N (j+1) t) :
    ∃ x, Node F N j t x := by
  induction n : width t using Nat.strong_induction_on generalizing t j with
  | h m ih =>
    have lower (k : ℕ) (a : Trace) (g : Exposed k a t) : ∃ x, Node F N k a x :=
      ih _ (g.short.trans_eq n) (g.legal v).1 (g.legal v).2 rfl
    rcases low_or_last N j t with p|⟨a, g, eq⟩
    · obtain ⟨x, q⟩ := script_exists_of_nodes v (fun k a h => lower k a (outer_exposed h))
      obtain ⟨u, b, z⟩ := prefix_exists p
      have h : ∃ y, Before F N j t u y := by
        rcases z with rfl|⟨a, g, rfl⟩
        · exact ⟨_, .zero⟩
        · obtain ⟨y, e⟩ := lower j a g
          exact ⟨_, .use g e⟩
      obtain ⟨_, r⟩ := h
      exact ⟨_, .direct hj p b r q⟩
    · obtain ⟨x, z⟩ := lower j a g.exposed
      exact ⟨_, .inheritAt v g.exposed eq z⟩

theorem script_exists (F : Frame) (v : Legal N i t) : ∃ y, Script F N i t y :=
  script_exists_of_nodes v (fun _ _ h => node_exists F ((outer_exposed h).legal v).1
    ((outer_exposed h).legal v).2)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.node_exists
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.script_exists

