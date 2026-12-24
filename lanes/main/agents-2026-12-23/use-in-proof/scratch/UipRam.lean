import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Ramsey's theorem for finite tuples of natural numbers

`ramsey`: each colouring of the increasing N-tuples with finitely many colours is constant on the tuples of some increasing sequence.
-/

namespace LogicUnity.CrossRepo.MainBenchUip
set_option autoImplicit false

/-- One step: a colouring of the (N+1)-tuples that begin with φ 0 becomes constant. -/
theorem ram_step {N r : ℕ} (ih : ∀ C : (Fin N → ℕ) → Fin r, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d, ∀ s, StrictMono s → C (φ ∘ s) = d)
    (C : (Fin (N+1) → ℕ) → Fin r) (φ : {φ : ℕ → ℕ // StrictMono φ}) :
    ∃ χ : {φ : ℕ → ℕ // StrictMono φ}, (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ χ.1 = φ.1 ∘ ψ ∧ 0 < ψ 0) ∧ ∃ d, ∀ s : Fin N → ℕ, StrictMono s → C (Fin.cons (φ.1 0) (χ.1 ∘ s)) = d := by
  obtain ⟨ψ, hψ, d, hd⟩ := ih fun s => C (Fin.cons (φ.1 0) (φ.1 ∘ Nat.succ ∘ s))
  have h : StrictMono (Nat.succ ∘ ψ) := fun a b l => Nat.succ_lt_succ (hψ l)
  exact ⟨⟨φ.1 ∘ Nat.succ ∘ ψ, φ.2.comp h⟩, ⟨_, h, rfl, Nat.succ_pos _⟩, d, hd⟩

/-- **Ramsey's theorem.** -/
theorem ramsey {r : ℕ} : ∀ (N : ℕ) (C : (Fin N → ℕ) → Fin r), ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d, ∀ s, StrictMono s → C (φ ∘ s) = d
  | 0, C => ⟨id, strictMono_id, C Fin.elim0, fun s _ => congrArg C (Subsingleton.elim _ _)⟩
  | N+1, C => by
    classical
    choose nx h1 d hd using ram_step (ramsey N) C
    let F : ℕ → {φ : ℕ → ℕ // StrictMono φ} := fun k => Nat.rec ⟨id, strictMono_id⟩ (fun _ φ => nx φ) k
    have Fs (k : ℕ) : F (k+1) = nx (F k) := rfl
    let x (k : ℕ) : ℕ := (F k).1 0
    have sub (k : ℕ) : ∀ m, ∃ u, x (k + m) = (F k).1 u := by
      have (m : ℕ) : ∃ ψ : ℕ → ℕ, (F (k+m)).1 = (F k).1 ∘ ψ := by
        induction m with
        | zero => exact ⟨id, rfl⟩
        | succ m ih =>
          obtain ⟨ψ, e⟩ := ih
          obtain ⟨χ, -, e', -⟩ := h1 (F (k+m))
          exact ⟨ψ ∘ χ, by rw [← add_assoc, Fs, e', e]; rfl⟩
      intro m
      obtain ⟨ψ, e⟩ := this m
      exact ⟨ψ 0, by change (F (k+m)).1 0 = _; rw [e]; rfl⟩
    have hx : StrictMono x := strictMono_nat_of_lt_succ fun k => by
      obtain ⟨χ, -, e, p⟩ := h1 (F k)
      change (F k).1 0 < (F (k+1)).1 0
      rw [Fs, e]; exact (F k).2 p
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber fun k => d (F k)
    have inf : (Set.Infinite ((fun k => d (F k)) ⁻¹' {c})) := Set.infinite_coe_iff.mp hc
    let θ := Nat.orderEmbeddingOfSet ((fun k => d (F k)) ⁻¹' {c})
    have hθ (n : ℕ) : d (F (θ n)) = c := by
      have : θ n ∈ Set.range θ := ⟨n, rfl⟩
      rw [Nat.orderEmbeddingOfSet_range] at this
      exact this
    refine ⟨x ∘ θ, hx.comp θ.strictMono, c, fun s hs => ?_⟩
    let k := θ (s 0)
    have T (i : Fin N) : ∃ u, x (θ (s i.succ)) = (F (k+1)).1 u := by
      have l : k + 1 ≤ θ (s i.succ) := θ.strictMono (hs (Fin.succ_pos i))
      obtain ⟨u, e⟩ := sub (k+1) (θ (s i.succ) - (k+1))
      exact ⟨u, by rw [← e, Nat.add_sub_cancel' l]⟩
    choose t ht using T
    have mt : StrictMono t := fun i j l => (F (k+1)).2.lt_iff_lt.mp (by
      rw [← ht, ← ht]; exact hx (θ.strictMono (hs (Fin.succ_lt_succ_iff.mpr l))))
    have := hd (F k) t mt
    rw [hθ] at this
    rw [← this]
    congr 1
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    exact ht i

end LogicUnity.CrossRepo.MainBenchUip
