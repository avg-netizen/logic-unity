import LogicUnity.CrossRepo.O8Gain2Feed

/-! Exact item readings by accessible descent. Zero-index children are
included so the witness can later be replayed in another owner. -/
namespace LogicUnity.CrossRepo.O9Gain2
open Ordinal Relation
open LogicUnity.CrossRepo.DeepRequests (Term Items Roots)
open LogicUnity.CrossRepo.Gain2KPrimeProduct
open LogicUnity.CrossRepo.Gain2KPrimeRetained (ZCtx iterLx)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0)
open LogicUnity.CrossRepo.O3Gain2KidsAction
open LogicUnity.CrossRepo.O3Gain2Bound (child_good)
open LogicUnity.CrossRepo.O4Gain2OpAction (Read)
open LogicUnity.CrossRepo.O1Gain2PrefixAction (append_eq rank_supLawful)
open LogicUnity.CrossRepo.Gain2KPrimePath (rootI)
private abbrev O := Ordinal.{0}
private abbrev Kids := Term .kids

inductive Tree : Items → O → Prop
  | nil : Tree .nil 0
  | leaf {i x} : Tree i x → Tree (.node i .nil) (x+1)
  | move {i j x} : Term.Move [] none i j → Tree j x → Tree i x
  | lim {i f} (v : ℕ → O) : Term.Lim i f → (∀ n, Tree (f n) (v n)) → Tree i (⨆ n, v n)

theorem Tree.read {i x} (h : Tree i x) : Read i x := by
  induction h with
  | nil => exact .nil
  | leaf _ ih => exact .leaf ih
  | move m _ ih => exact .red (fun c hf ho => .single (c.mv (by rw [hf,ho]; exact m))) ih
  | lim v l _ ih => exact .sup v le_rfl fun n => .red (fun c _ _ => .single (c.lm n l)) (ih n)

noncomputable def mass (x : O) := (ω:O) ^ ω ^ x

theorem massStrict : StrictMono mass := ((isNormal_opow one_lt_omega0).comp
    (isNormal_opow one_lt_omega0)).strictMono

private theorem emptyUpper {k : Kids} (g : Good (slot k .nil)) :
    r (slot k .nil) ≤ r (box k) * mass 0 := by
  simp only [mass,opow_zero,opow_one]
  have b := (g.down (peel g).to_reflTransGen).1
  have e (n : ℕ) (h : Good (copies k n)) : r (copies k n) = r (box k) * (n:O) := by
    induction n with
    | zero => rw [Nat.cast_zero,mul_zero]; exact rank_subLawful.nil
    | succ n ih =>
      have eq : copies k (n+1) = .node (copies k n) k := Term.rep_succ ..
      rw [eq] at h ⊢
      rw [append_eq h.prefix b h.ranked,ih h.prefix,Nat.cast_succ,mul_add_one]
  have l := Term.Lim.nodeLeaf (z := .roots) .nil k
  refine (rank_subLawful.lim _ _ trivial l g.ok).trans (Ordinal.iSup_le fun n => ?_)
  exact (e _ (g.down (.single (.lim (n+1) l))).1).le.trans (mul_le_mul_right (natCast_lt_omega0 _).le _)

private theorem stackUpper {a : Items} {x : O}
    (act : ∀ l, Good (slot l a) → r (slot l a) ≤ r (box l) * mass x)
    (k : Kids) (n : ℕ) (g : Good (box (stack k a n))) : r (box (stack k a n)) ≤ r (box k) * mass x ^ n := by
  induction n with
  | zero => rw [pow_zero,mul_one]; exact le_rfl
  | succ n ih =>
    rw [stack_succ] at g ⊢
    have l := ih (g.down (peel g).to_reflTransGen).1
    rw [pow_succ,←mul_assoc]
    exact (act _ g).trans (mul_le_mul_left l _)

theorem Tree.rank {k a x} (h : Tree a x) (g : Good (slot k a)) :
    r (slot k a) = r (box k) * mass x := by
  refine le_antisymm ?_ (h.read.sound g)
  induction h generalizing k with
  | nil => exact emptyUpper g
  | @leaf i x _ ih =>
    have l := Term.Lim.node (i := (.nil : Roots)) (.nodeLeaf (z := .kids) k i)
    refine (rank_subLawful.lim _ _ trivial l g.ok).trans (Ordinal.iSup_le fun n => ?_)
    have st : Step0 (slot k (.node i .nil)) (box (stack k i (2^(n+1)))) := .lim _ l
    have ub := stackUpper (fun _ h => ih h) k _ (g.down (.single st)).1
    rw [mass,opow_add,opow_one,opow_mul]
    refine ub.trans (mul_le_mul_right ?_ _)
    rw [←opow_natCast]
    exact opow_le_opow_right (opow_pos _ omega0_pos) (natCast_lt_omega0 _).le
  | move hm _ ih =>
    exact (rank_subLawful.move _ _ trivial (.node (.node hm)) g.ok).trans
      (ih (g.down (.single (.move (.node (.node hm))))).1)
  | lim v hl _ ih =>
    have l := Term.Lim.node (i := (.nil : Roots)) (.node (i := k) hl)
    exact (rank_subLawful.lim _ _ trivial l g.ok).trans (Ordinal.iSup_le fun n =>
      (ih (n+1) (g.down (.single (.lim (n+1) l))).1).trans
        (mul_le_mul_right (massStrict.monotone (Ordinal.le_iSup v _)) _))

theorem exactSlot {k a} (g : Good (slot k a)) : ∃ x, Tree a x := by
  refine slot_induction (P := fun _ a => ∃ x, Tree a x) ?_ g
  intro k a ga ih
  rcases Term.classify (fs := []) (own := none) a ga.ok.2.2 (fun _ h => h.elim) (by simp) with
    rfl | ⟨i,rfl⟩ | ⟨u,hm⟩ | ⟨f,hl⟩
  · exact ⟨0,.nil⟩
  · have d : Step0 (slot k (.node i .nil)) (slot k i) :=
      (ZCtx.root.node .nil).lm 0 (Term.Lim.nodeLeaf (z := .kids) k i)
    obtain ⟨_,hx⟩ := ih _ _ (.single d) (ga.down (.single d)).1
    exact ⟨_,.leaf hx⟩
  · have d : Step0 (slot k a) (slot k u) := .move (.node (.node hm))
    obtain ⟨_,hx⟩ := ih _ _ (.single d) (ga.down (.single d)).1
    exact ⟨_,.move hm hx⟩
  · have d (n) : Step0 (slot k a) (slot k (f n)) := .lim n (.node (.node hl))
    choose v h using fun n => ih _ _ (.single (d n)) (ga.down (.single (d n))).1
    exact ⟨_,.lim v hl h⟩

theorem rootRank {a x} (g : Good (rootI a)) (h : Tree a x) : r (rootI a) = mass x := by
  have b : r (box .nil) = 1 := by
    have p := rank_subLawful.leaf .nil trivial trivial
    rw [rank_subLawful.nil,zero_add] at p
    exact le_antisymm p (O3Gain2Bound.empty_box (g.down (peel g).to_reflTransGen).1)
  exact (h.rank (k := .nil) g).trans (by rw [b,one_mul])

theorem complete {a x} (g : Good (rootI a)) : Read a x ↔ mass x ≤ r (rootI a) := by
  obtain ⟨v,h⟩ := exactSlot g
  rw [rootRank g h,massStrict.le_iff_le]
  refine ⟨fun u => massStrict.le_iff_le.mp ?_,fun l => h.read.weaken l⟩
  have l := mul_le_mul_left (O3Gain2Bound.empty_box (g.down (peel g).to_reflTransGen).1) (mass x)
  rw [one_mul] at l
  exact l.trans ((u.sound g).trans_eq (rootRank g h))

#print axioms exactSlot
#print axioms Tree.rank
#print axioms rootRank
#print axioms complete
end LogicUnity.CrossRepo.O9Gain2
