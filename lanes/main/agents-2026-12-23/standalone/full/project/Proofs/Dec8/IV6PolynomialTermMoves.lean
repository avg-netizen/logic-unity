-- Origin: logic-lineages, module Proofs.Dec8.IV6PolynomialTermMoves; 17 of 215 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6EpsilonSupport

/-! # IV6PolynomialTermMoves

1 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8.EpsTerm:
`val_below_epsilon_of_atoms`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

set_option maxHeartbeats 3000000

namespace EpsTerm

theorem val_below_epsilon_of_atoms {ι : Type*} [DecidableEq ι]
    (t : EpsTerm ι) {B : Ord} (be : (ω : Ord)^B=B)
    (f : ι→Ord) (scope : ∀ i∈t.support,f i<B) : t.val f<B := by
  induction t with
  | zero => exact epsilon_pos be
  | eps i => exact scope i (Finset.mem_singleton_self _)
  | node e n r he hr =>
    have pow : (ω : Ord)^(Order.succ (e.val f))<B := by
      have lt := he (fun i im => scope i (Finset.mem_union_left _ im))
      exact ((Ordinal.isNormal_opow one_lt_omega0).strictMono
        ((epsilon_is_limit be).isSuccPrelimit.succ_lt lt)).trans_eq be
    have p : (ω : Ord)^e.val f*n<B := by
      have L := omega_term_lt_next_head (e.val f) n (opow_pos _ omega0_pos)
      rw [add_zero] at L
      exact L.trans pow
    have q := hr (fun i im => scope i (Finset.mem_union_right _ im))
    exact (be ▸ isPrincipal_add_omega0_opow B : IsPrincipal (· + ·) B) p q

end EpsTerm

end Proofs.Dec8
