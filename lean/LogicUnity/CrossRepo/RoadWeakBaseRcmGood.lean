import LogicUnity.CrossRepo.RoadWeakBaseRcmMap
import LogicUnity.CrossRepo.RoadWeakBaseRstMore

/-!
# WEAK BASE, covering by the rows, part 11: the theorems for canonical codes, in every model of RCA₀

`bod U`: the tape U without its first three rows. **`RCv U V`: U is covered by V**: there is a covering map (`CM`), as a coded sequence, from the node rows of U to those of V. No source, no value and no
parser occurs in it.
* `rcv_iff`: for canonical codes this is the embedding of the trees `th 0 (ex U)`, `th 0 (ex V)`.
* **`rcv_clash`: if U is covered by V, then V does not come before U.** No KT(Σ). `le_of_rcv`, `rcv_antisymm`, `rcv_refl`, `rcv_trans`.
* **`rcv_good`: KT(Σ) ⇒ each sequence of canonical codes has i < j such that the code i is covered by the code j.** `no_descent_of_rcv`: this covering principle excludes descent; no KT(Σ).
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Rcm
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {h t T U V W : 𝔐.N}

/-- The tape without its first three rows. -/
noncomputable def bod (U : 𝔐.N) : 𝔐.N := tl (tl (tl U))
/-- **U is covered by V**: a map of row positions, as a coded sequence. -/
def RCv (U V : 𝔐.N) : Prop := ∃ f, CM (bod U) (bod V) (ent f)

/-- The notation of the source of U. -/
noncomputable def ex (U : 𝔐.N) : 𝔐.N := tid (cp 0 (srcT U))
theorem ex_hp (U : 𝔐.N) : HP 0 (ex U) := hp_tid (hp_cp (srcT_leg U) 0)
theorem bod_cod (h : Cod U) : bod U = RR 0 (rea 0 (ex U)) := by
  conv_lhs => rw [← h.2]
  rw [bod, prt, stm]; simp only [li, app_cons, app_nil, tl_cons]; rfl
/-- **The tree is read from the rows of a canonical code.** -/
theorem cod_good (h : Cod U) : Good (bod U) (tbl 0 + nu 2) (th 0 (ex U)) := by rw [bod_cod h]; exact rea_good _ _ (ex_hp U)

/-- **For canonical codes, covering is embedding of the trees.** -/
theorem rcv_iff (hU : Cod U) (hV : Cod V) : RCv U V ↔ Emb (th 0 (ex U)) (th 0 (ex V)) := by
  have gU := cod_good hU; have gV := cod_good hV
  constructor
  · rintro ⟨f, C⟩
    rcases gU.rt with ⟨r, l, rr, k⟩ | ⟨-, e⟩
    · obtain ⟨r', rr', ⟨n, hn⟩, L⟩ := C.rt r ⟨l, rr⟩
      rcases gV.rt with ⟨r1, l1, rr1, k1⟩ | ⟨no, -⟩
      · have : r1 = r' := Lst.uq rr1 rr'.2 l1 rr'.1
        subst this
        exact emb_of_map (f := ent f) (by rdd) C ⟨l, rr⟩ _ _ r n 0 _ r1 _ (itp_zero _ _) k k1 (.inl rr1.1.1) hn fun _ l _ l' _ x y => add_le_add_left (L l l' x y) _
      · exact absurd rr'.2 (no _ rr'.1)
    · rw [e]
      rcases gV.rt with ⟨r1, l1, rr1, k1⟩ | ⟨-, e'⟩
      · exact (has _ _ _ k1).1 rr1.1.1
      · rw [e']; exact emb_a _
  · intro E
    rcases gU.rt with ⟨r, l, rr, k⟩ | ⟨no, -⟩
    · rcases gV.rt with ⟨r1, l1, rr1, k1⟩ | ⟨-, e'⟩
      · exact map_of_emb gU.wf.z' ⟨l, rr⟩ ⟨l1, rr1⟩ k k1 E
      · rw [e'] at E; exact absurd (emb_atom.mp E) (rd_node (.inl rr.1.1) k _)
    · exact ⟨0, fun r h => absurd h.2 (no r h.1), fun i ⟨r, h, _⟩ => absurd h.2 (no r h.1), fun _ i p ⟨r, h, _⟩ => absurd h.2 (no r h.1)⟩

theorem clt_ex (U V : 𝔐.N) : cLt U V ↔ cE (ex U) (ex V) = .lt := by rw [cLt, sLt, cp_can (srcT_leg U), cp_can (srcT_leg V)]; rfl
/-- **If U is covered by V, then V does not come before U**, in every model of RCA₀. No KT(Σ). -/
theorem rcv_clash (hU : Cod U) (hV : Cod V) (h : RCv U V) : ¬ cLt V U := fun c => by
  have := emb_value (ex_hp U) (ex_hp V) ((rcv_iff hU hV).mp h)
  rw [cE_swap, (clt_ex V U).mp c] at this; exact this rfl
theorem cod_ext (hU : Cod U) (hV : Cod V) (e : cE (ex U) (ex V) = .eq) : U = V := by
  rw [← hU.2, ← hV.2]; exact prt_congr (can_unique (srcT_leg U) (srcT_leg V) (eq_trans' (by rw [cE_swap, show cE (ex U) (cp 0 (srcT U)) = .eq from tid_eq _]; rfl) (eq_trans' e (tid_eq _))))
/-- U is covered by V: they are equal, or U comes before V. -/
theorem le_of_rcv (hU : Cod U) (hV : Cod V) (h : RCv U V) : U = V ∨ cLt U V := by
  have := emb_value (ex_hp U) (ex_hp V) ((rcv_iff hU hV).mp h)
  rcases e : cE (ex U) (ex V)
  · exact .inr ((clt_ex U V).mpr e)
  · exact .inl (cod_ext hU hV e)
  · exact absurd e this
theorem rcv_antisymm (hU : Cod U) (hV : Cod V) (h : RCv U V) (k : RCv V U) : U = V := (le_of_rcv hU hV h).resolve_right (rcv_clash hV hU k)
theorem emb_rf (t : 𝔐.N) (h : Tr sig4 sig4 t) : Emb t t := by
  refine strong1 (R := fun t => Tr sig4 sig4 t → Emb t t) (by rdd [(sig_tr (P := sig4) (Q := sig4)).ap1, sig_emb.ap2]) (fun t ih h => ?_) t h
  rcases tr_iff.mp h with ⟨e, -⟩ | ⟨e, -, a, b, c⟩
  · rw [e]; exact emb_a _
  · have t0 : t ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    rw [e]; exact emb_c (ih _ (t1_lt t0) a) (ih _ (t2_lt t0) b) (ih _ (t3_lt t0) c)
theorem emb_tran {x y z : 𝔐.N} (hz : Tr sig4 sig4 z) (h : Emb x y) (k : Emb y z) : Emb x z := by
  refine strong3 (R := fun z x y => Tr sig4 sig4 z → Emb x y → Emb y z → Emb x z) (by rdd [(sig_tr (P := sig4) (Q := sig4)).ap1, sig_emb.ap2]) (fun z ih x y hz h k => ?_) z x y hz h k
  rcases tr_iff.mp hz with ⟨e, -⟩ | ⟨e, -, a, b, c⟩
  · rw [e] at k ⊢; rw [emb_atom.mp k] at h; exact h
  · have t0 : z ≠ 0 := by rw [e]; exact node_ne _ _ _ _
    have l1 := t1_lt t0; have l2 := t2_lt t0; have l3 := t3_lt t0
    rw [e] at k ⊢
    rcases emb_node.mp k with k | k | k | ⟨u, v, w, e', k1, k2, k3⟩
    · exact emb_l (.inl (ih _ l1 _ _ a h k))
    · exact emb_l (.inr (.inl (ih _ l2 _ _ b h k)))
    · exact emb_l (.inr (.inr (ih _ l3 _ _ c h k)))
    · rw [e'] at h
      rcases emb_node.mp h with h | h | h | ⟨u', v', w', e2, h1, h2, h3⟩
      · exact emb_l (.inl (ih _ l1 _ _ a h k1))
      · exact emb_l (.inr (.inl (ih _ l2 _ _ b h k2)))
      · exact emb_l (.inr (.inr (ih _ l3 _ _ c h k3)))
      · rw [e2]; exact emb_c (ih _ l1 _ _ a h1 k1) (ih _ l2 _ _ b h2 k2) (ih _ l3 _ _ c h3 k3)
theorem rcv_refl (hU : Cod U) : RCv U U := (rcv_iff hU hU).mpr (emb_rf _ (th_tr _ _).1)
theorem rcv_trans (hU : Cod U) (hV : Cod V) (hW : Cod W) (h : RCv U V) (k : RCv V W) : RCv U W := (rcv_iff hU hW).mpr (emb_tran (th_tr _ _).1 ((rcv_iff hU hV).mp h) ((rcv_iff hV hW).mp k))

/-- **KT(Σ) ⇒ each sequence of canonical codes has i < j such that the code i is covered by the code j**, by a map of row positions, in every model of RCA₀. -/
theorem rcv_good (w : KT 𝔐 sig4 sig4) : GoodPairs {U : 𝔐.N | Cod U} RCv := by
  obtain ⟨H, h, v⟩ := fn_set (𝔐 := 𝔐) (g := fun U => th 0 (ex U)) (by unfold ex; rdd [fn_th.app2, fn_tid.app1, fn_cp.app2, fn_srcT.app1])
  intro F f dom
  obtain ⟨i, j, l, e⟩ := w.pullback h (D := {U : 𝔐.N | Cod U}) (fun U _ => by rw [v]; exact (th_tr _ _).1) F f dom
  exact ⟨i, j, l, (rcv_iff (dom i) (dom j)).mpr (by rwa [v, v] at e)⟩
/-- One sequence, one pair: if the code i is covered by the code j, the sequence does not descend between i and j. -/
theorem break_rcv {F : Set 𝔐.N} (f : IsFun F) (dom : ∀ n, Cod (f.val n)) {i j : 𝔐.N} (l : i < j) (g : RCv (f.val i) (f.val j)) : ∃ n, i ≤ n ∧ n < j ∧ ¬ cLt (f.val (n + 1)) (f.val n) :=
  break_of (cov := fun U V => Cod U ∧ Cod V ∧ RCv U V) (fun _ _ h => rcv_clash h.1 h.2.1 h.2.2) f l ⟨dom i, dom j, g⟩
/-- **The covering principle excludes descent**, in every model of RCA₀. No KT(Σ). -/
theorem no_descent_of_rcv (g : GoodPairs {U : 𝔐.N | Cod U} RCv) : NoDescent {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := by
  rintro ⟨F, f, dom, d⟩
  obtain ⟨i, j, l, h⟩ := g F f dom
  obtain ⟨n, -, -, c⟩ := break_rcv f dom l h
  exact c (less_cod.mp (d n))
end

end LogicUnity.CrossRepo.WeakBase.Rcm
