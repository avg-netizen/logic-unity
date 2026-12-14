import LogicUnity.CrossRepo.DeepRequestsBoundMono
import LogicUnity.CrossRepo.DeepRequestsValue

/-! Laws of the A-R994 valuation `ev` that hold as inequalities (note
`I1-GAIN2-BOUND-draft.md`).

* `ev_nil`, `ev_leaf`: the empty and leaf laws hold exactly at the roots.
* Regular stems: `TRefl T` (every threshold compares `T` with itself). `Delta`, copy-head
  stems, `pStem` and `pchain` are regular; `pStem` and `pchain` preserve monotone
  operators when the increment and the count are monotone (`pStem_good`,
  `pchain_regular`).
* `ev_copyLeaf_ge`: at a point `s`, if the base stem is regular and the increment and
  count do not drop above `s`, the copy-leaf limit of `ev` only undershoots: the
  parent's action is at most the supremum of the children's actions. -/
namespace LogicUnity.CrossRepo.DeepRequestsBound

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer Approaches)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo.DeepRequests (Term Items Forest Body Roots)

theorem ev_nil : (ev (.nil : Roots) []).val 0 = 0 := rfl

theorem ev_leaf (i : Roots) : (ev (.node i .nil) []).val 0 = (ev i []).val 0 + 1 := by
  change (ev i []).val 0 + ω^(0:O) = _
  rw [opow_zero]

/-- A transformer that compares with itself from every threshold. -/
def TRefl (T : Transformer) : Prop := ∀ σ, TLe σ T T

theorem Delta_refl : TRefl Delta := Delta_le

theorem deepStem_trefl (a : O) {S : Transformer} (hS : TGood S) (hr : Raises S) (hR : TRefl S)
    (v : O) : TRefl (deepStem a S v) := fun σ => deepStem_le_same a hS hr hr (hR σ) le_rfl

theorem pStem_trefl (A V : O → O) {X : Transformer} (hX : TGood X) (hr : Raises X)
    (hR : TRefl X) : TRefl (pStem A X V) := fun σ g h hg hh gh x hx =>
  deepStem_le_same (A x) hX hr hr (hR σ) le_rfl g h hg hh gh x hx

theorem pStem_good {A V : O → O} {X : Transformer} (hX : TGood X) (hr : Raises X)
    (hR : TRefl X) (hA : Monotone A) (hV : Monotone V) : TGood (pStem A X V) := fun g hg =>
  ⟨fun x => (hg.1 x).trans (pStem_raises A hr V g hg.1 x),fun x y hxy =>
    (deepStem_le (hA hxy) hX hr hr (hR x) (hV hxy) g g hg hg.1 (fun _ _ => le_rfl) x le_rfl).trans
      ((deepStem_good (A y) hX hr (V y) g hg).2 hxy)⟩

theorem pchain_regular {A V : O → O} {X : Transformer} (hX : TGood X) (hr : Raises X)
    (hR : TRefl X) (hA : Monotone A) (hV : Monotone V) :
    ∀ n, TGood (pchain A X V n) ∧ TRefl (pchain A X V n)
  | 0 => ⟨pStem_good hX hr hR hA hV,pStem_trefl A V hX hr hR⟩
  | n+1 => by
    rw [pchain_succ]
    obtain ⟨g,r⟩ := pchain_regular hX hr hR hA hV n
    exact ⟨pStem_good g (pchain_raises A hr V n) r hA monotone_const,
      pStem_trefl A _ g (pchain_raises A hr V n) r⟩

/-- **The copy-leaf law of `ev` as an inequality.** If the base stem is regular and the
increment and count do not drop above `s`, the parent's action at `s` is at most the
supremum of the children's actions. -/
theorem ev_copyLeaf_ge (b : Body) (k : Items) (ρ : List O) {g : Op} (hg : Good g) (s : O)
    (hS : TGood (ev b ρ).stem) (hR : TRefl (ev b ρ).stem)
    (hA : ∀ x, s ≤ x → incr k ρ s ≤ incr k ρ x)
    (hV : ∀ x, s ≤ x → (ev b ρ).val s ≤ (ev b ρ).val x) :
    (ev (.copy b (.node k .nil)) ρ).act g s ≤
      ⨆ m : ℕ, (ev (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s := by
  have e : ∀ m : ℕ, (ev (Term.rep (fun x => .copy x k) (2^(m+1)) b) ρ).act g s =
      pchain (incr k ρ) (ev b ρ).stem (ev b ρ).val (2^(m+1)-1) g s := by
    intro m
    have p : 2^(m+1) = (2^(m+1)-1)+1 := by have := Nat.one_le_two_pow (n:=m+1); omega
    conv_lhs => rw [p]
    rw [Val.act_zero _ (rep_copy b k ρ _).1,(rep_copy b k ρ _).2]
  simp only [e]
  rw [Val.act_zero _ rfl,copy_stem]
  change deepStem (incr (.node k .nil) ρ s) _ _ g s ≤ _
  rw [incr_leaf]
  exact copyLeaf_ge hS (exps b ρ) (hR s) hg hA hV

end LogicUnity.CrossRepo.DeepRequestsBound

#print axioms LogicUnity.CrossRepo.DeepRequestsBound.ev_leaf
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.pchain_regular
#print axioms LogicUnity.CrossRepo.DeepRequestsBound.ev_copyLeaf_ge
