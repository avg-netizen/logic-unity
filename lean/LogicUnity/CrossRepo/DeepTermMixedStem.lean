import LogicUnity.CrossRepo.DeepTermSuccessorStemCompare

/-! # Mixed successor/limit copy forests

A positive chain-marker block carries its whole calibrated base, up to one derivative,
instead of requiring a least-next-range state after every block.  The executable forest
parser accepts nonincreasing positive coded stems; equal neighbors merge.
-/
namespace LogicUnity.CrossRepo.DeepTermMixedStem

open Ordinal Order
open LogicUnity.Lanes.AstraA (action calibrates Calibrates)
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (iter_one iter_add)
open LogicUnity.Lanes.AstraA5 (NextRange)
open LogicUnity.Lanes.AstraA6 (EpsilonBase)
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DeepCalibration (lit lit_raises iter_congr)
open LogicUnity.CrossRepo.DeepTermCompare6 (TC)
open LogicUnity.CrossRepo.DeepTermCompare7 (AK KOK AK_append AK_nil kok_single kok_last
  kok_push nfV nfV_spec isNil val_ne_zero code_ne_zero power_ne_zero natC natC_spec)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec V Entry V_cons)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (F plus plus_spec power power_spec less
  less_spec good_zero eval_zero)
open LogicUnity.CrossRepo.VeblenLink (Base epsilonBase_F base_action)
open LogicUnity.CrossRepo.DeepTermSuccessorStem (epsilonBase_sec block block_limit
  block_limit_stem unit_succ)

abbrev O := Ordinal.{0}
local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

theorem epsilonBase_V : ∀ (L : List Entry) {f : O → O},
    EpsilonBase f → EpsilonBase (V f L)
  | [], _, hf => hf
  | (p,a) :: L, _, hf => by
    rw [V_cons]
    exact epsilonBase_V L (epsilonBase_sec hf p a)

theorem epsilonBase_AK (K : List (TC × TC)) : EpsilonBase (AK K) :=
  epsilonBase_V _ epsilonBase_F

/-- The actual stem code of a chain certificate. -/
def stemC (g0 : TC) (n : ℕ) : TC := plus g0 (natC n)

theorem stemC_spec {g0 : TC} (hg : g0.Good) (n : ℕ) :
    (stemC g0 n).Good ∧ tev (stemC g0 n) = tev g0 + (n : O) := by
  obtain ⟨g,v⟩ := plus_spec g0 (natC n) hg (natC_spec n).1
  exact ⟨g, by simpa only [stemC, (natC_spec n).2] using v⟩

/-- A mixed final block, with the calibrated base of every earlier block retained. -/
def MInv (K0 : List (TC × TC)) (γ α : TC) (op : O → O) : Prop :=
  γ.Good ∧ α.Good ∧ α ≠ .zero ∧ γ ≠ .zero ∧ KOK (K0 ++ [(γ,α)]) ∧
    ∃ op0, op = it (lit (tev γ)) (tev α) op0 ∧ Base (AK K0) op0

theorem MInv.base {K0 : List (TC × TC)} {γ α : TC} {op : O → O}
    (H : MInv K0 γ α op) : Base (AK (K0 ++ [(γ,α)])) op := by
  obtain ⟨γg, αg, α0, γ0, -, op0, rfl, H0⟩ := H
  rw [AK_append]
  exact block (epsilonBase_AK _) H0
    (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (val_ne_zero γg γ0)))
    (val_ne_zero αg α0)

theorem MInv.exp {K0 : List (TC × TC)} {γ α : TC} {op : O → O}
    (H : MInv K0 γ α op) : Exp op := H.base.exp

theorem MInv.next_of_limit_stem {K0 : List (TC × TC)} {γ α : TC} {op : O → O}
    (H : MInv K0 γ α op) (hγ : IsSuccLimit (tev γ)) :
    NextRange (AK (K0 ++ [(γ,α)])) op := by
  obtain ⟨-, αg, α0, -, -, op0, rfl, H0⟩ := H
  rw [AK_append]
  exact block_limit_stem (epsilonBase_AK _) H0 hγ (val_ne_zero αg α0)

theorem MInv.next_of_limit_count {K0 : List (TC × TC)} {γ α : TC} {op : O → O}
    (H : MInv K0 γ α op) (hα : IsSuccLimit (tev α)) :
    NextRange (AK (K0 ++ [(γ,α)])) op := by
  obtain ⟨γg, -, -, γ0, -, op0, rfl, H0⟩ := H
  rw [AK_append]
  exact block_limit (epsilonBase_AK _) H0
    (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (val_ne_zero γg γ0))) hα

/-- The mixed forest parser.  Its last block may have a successor or limit stem and count. -/
def mst : Term z → Option (List (TC × TC) × TC × TC)
  | .mark l b =>
    match (nfV b).ch with
    | some (g0,n,v) =>
      let γ := stemC g0 n
      if γ = .zero then none
      else if isNil l then some ([],γ,power v)
      else match mst l with
        | some (K0,γ',α) =>
          if γ = γ' then some (K0,γ,plus α (power v))
          else if less γ γ' then some (K0 ++ [(γ',α)],γ,power v) else none
        | none => none
    | _ => none
  | _ => none

/-- Every accepted mixed forest has the exact retained-base semantics. -/
theorem mst_spec : ∀ {z} (t : Term z) {K0 : List (TC × TC)} {γ α : TC},
    mst t = some (K0,γ,α) → MInv K0 γ α t.eval.op := by
  intro z t
  induction t with
  | mark l b hl _ =>
    intro K0 γ α h
    have op : (Term.mark l b).eval.op = it b.eval.stem (ω ^ b.eval.val) l.eval.op := rfl
    simp only [mst] at h
    split at h
    next g0 n v ec =>
      obtain ⟨g0g, vg, -, bv, bs⟩ := (nfV_spec b).2.1 _ _ _ ec
      obtain ⟨gg, gv⟩ := stemC_spec g0g n
      have st : ∀ g, Exp g → b.eval.stem g = lit (tev (stemC g0 n)) g := by
        intro g hg
        rw [bs g hg, gv]
      obtain ⟨pg,pv⟩ := power_spec vg
      split_ifs at h with h0 hn
      · cases l with
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          refine ⟨gg,pg,power_ne_zero _,h0,kok_single gg pg (power_ne_zero _),
            action 0, ?_, base_action⟩
          rw [op,pv,← bv]
          exact iter_congr (lit_raises _) st (calibrates 0).expansive _
        | _ => simp [isNil] at hn
      · split at h
        next K0' γ' α' ew =>
          have H := hl ew
          obtain ⟨γg,αg,α0,γ0,kok,op0,eop,H0⟩ := H
          split_ifs at h with he hlt
          · subst γ'
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            obtain ⟨sg,sv⟩ := plus_spec α' (power v) αg pg
            have s0 : plus α' (power v) ≠ .zero := code_ne_zero sg (by
              rw [sv]
              exact (add_pos_of_pos_of_nonneg
                (pos_iff_ne_zero.2 (val_ne_zero αg α0)) zero_le).ne')
            have H' : MInv K0' (stemC g0 n) α' l.eval.op :=
              ⟨γg,αg,α0,γ0,kok,op0,eop,H0⟩
            refine ⟨γg,sg,s0,γ0,kok_last kok sg s0,op0,?_,H0⟩
            rw [op,iter_congr (lit_raises _) st H'.exp,eop,
              iter_add (lit_raises _) H0.exp,sv,pv,bv]
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl,rfl,rfl⟩ := h
            have H' : MInv K0' γ' α' l.eval.op :=
              ⟨γg,αg,α0,γ0,kok,op0,eop,H0⟩
            have lt : tev (stemC g0 n) < tev γ' := (less_spec gg γg).1 hlt
            refine ⟨gg,pg,power_ne_zero _,h0,kok_push kok gg pg (power_ne_zero _) lt,
              l.eval.op,?_,H'.base⟩
            rw [op,pv,← bv]
            exact iter_congr (lit_raises _) st H'.exp _
        next => simp at h
    next => simp at h
  | _ => intro K0 γ α h; simp [mst] at h


/-- Every existing position is at least the last position. -/
theorem kok_last_le {K0 : List (TC × TC)} {γ α : TC} (H : KOK (K0 ++ [(γ,α)])) :
    ∀ e ∈ K0 ++ [(γ,α)], tev γ ≤ tev e.1 := by
  intro e he
  have d := H.2.2.2
  rw [List.map_append, List.map_singleton] at d
  unfold TransfiniteVeblenCodeSem.Dec at d
  rw [List.pairwise_append] at d
  rcases List.mem_append.1 he with he | he
  · exact (d.2.2 _ (List.mem_map.2 ⟨e,he,rfl⟩) (TransfiniteVeblenCode.ev (γ,α)) (by simp)).le
  · rw [List.mem_singleton.1 he]

theorem mst_not_nil {t : Term z} {K0 : List (TC × TC)} {γ α : TC}
    (h : mst t = some (K0,γ,α)) : isNil t = false := by
  cases t <;> try rfl
  simp [mst] at h

/-- The state of a prefix, including the empty initial forest. -/
def forestPrefix (l : Forest) : Option (List (TC × TC)) :=
  if isNil l then some [] else (mst l).map fun (K0,γ,α) => K0 ++ [(γ,α)]

theorem prefix_spec {l : Forest} {K : List (TC × TC)} (h : forestPrefix l = some K) :
    (K = [] ∨ KOK K) ∧ Base (AK K) l.eval.op := by
  unfold forestPrefix at h
  split_ifs at h with hn
  · cases l with
    | nil => cases h; exact ⟨Or.inl rfl,base_action⟩
    | _ => simp [isNil] at hn
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨K0,γ,α⟩,hs,rfl⟩ := h
    have H := mst_spec l hs
    exact ⟨Or.inr H.2.2.2.2.1,H.base⟩

/-- The last stem is exactly the stem certified for the last source body. -/
theorem mst_mark_stem {l : Forest} {b : Body} {g0 v γ α : TC} {n : ℕ}
    {K0 : List (TC × TC)} (hc : (nfV b).ch = some (g0,n,v))
    (h : mst (Term.mark l b) = some (K0,γ,α)) : γ = stemC g0 n := by
  simp only [mst,hc] at h
  split_ifs at h with h0 hn
  · cases h; rfl
  · split at h
    next L δ β hs =>
      split_ifs at h with he hl
      · cases h; rfl
      · cases h; rfl
    next => simp at h

/-- A positive last body count makes the accumulated last-block count a limit. -/
theorem mst_mark_limit_count {l : Forest} {b : Body} {g0 v γ α : TC} {n : ℕ}
    {K0 : List (TC × TC)} (hc : (nfV b).ch = some (g0,n,v))
    (hv : v ≠ .zero) (h : mst (Term.mark l b) = some (K0,γ,α)) :
    IsSuccLimit (tev α) := by
  have vg := ((nfV_spec b).2.1 _ _ _ hc).2.1
  obtain ⟨pg,pv⟩ := power_spec vg
  have lim : IsSuccLimit (tev (power v)) := by
    rw [pv]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (val_ne_zero vg hv)
  simp only [mst,hc] at h
  split_ifs at h with h0 hn
  · cases h; exact lim
  · split at h
    next L δ β hs =>
      split_ifs at h with he hl
      · cases h
        have βg := (mst_spec l hs).2.1
        rw [(plus_spec β (power v) βg pg).2]
        exact (isNormal_add_right _).map_isSuccLimit lim
      · cases h; exact lim
    next => simp at h

/-- Every accepted final marker has a retained prefix whose positions dominate its stem. -/
theorem mst_mark_prefix {l : Forest} {b : Body} {g0 v γ α : TC} {n : ℕ}
    {K0 : List (TC × TC)} (hc : (nfV b).ch = some (g0,n,v))
    (h : mst (Term.mark l b) = some (K0,γ,α)) :
    ∃ K, forestPrefix l = some K ∧ ∀ e ∈ K, tev (stemC g0 n) ≤ tev e.1 := by
  have gg := (stemC_spec ((nfV_spec b).2.1 _ _ _ hc).1 n).1
  simp only [mst,hc] at h
  split_ifs at h with h0 hn
  · exact ⟨[],by simp [forestPrefix,hn],by simp⟩
  · split at h
    next L δ β hs =>
      have H := mst_spec l hs
      have hp : forestPrefix l = some (L ++ [(δ,β)]) := by simp [forestPrefix,hn,hs]
      split_ifs at h with he hl
      · refine ⟨_,hp,?_⟩
        rw [he]
        exact kok_last_le H.2.2.2.2.1
      · refine ⟨_,hp,fun e he' => ?_⟩
        exact ((less_spec gg H.1).1 hl).le.trans (kok_last_le H.2.2.2.2.1 e he')
    next => simp at h

/-- All positions in a list must be strictly above the appended position. -/
def below (K : List (TC × TC)) (p : TC) : Bool :=
  K.all fun e => less p e.1

theorem below_spec {K : List (TC × TC)} {p : TC} (hp : p.Good)
    (hg : ∀ e ∈ K, e.1.Good) :
    below K p = true ↔ ∀ e ∈ K, tev p < tev e.1 := by
  simp only [below,List.all_eq_true]
  exact forall₂_congr fun e he => less_spec hp (hg e he)

/-- Appending a smaller entry also covers the initially empty list. -/
theorem kok_extend {K : List (TC × TC)} (hK : K = [] ∨ KOK K) {p a : TC}
    (hp : p.Good) (ha : a.Good) (ha0 : a ≠ .zero)
    (hlt : ∀ e ∈ K, tev p < tev e.1) : KOK (K ++ [(p,a)]) := by
  rcases hK with rfl | hK
  · exact kok_single hp ha ha0
  · refine ⟨?_,by simp,?_,?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hK.1 e he
      · rw [List.mem_singleton.1 he]; exact ⟨hp,ha⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hK.2.2.1 e he
      · rw [List.mem_singleton.1 he]; exact ha0
    · rw [List.map_append,List.map_singleton]
      apply DeepTermCompare7.dec_append hK.2.2.2
      intro e he
      obtain ⟨d,hd,rfl⟩ := List.mem_map.1 he
      exact hlt d hd

theorem prefix_positions_good {l : Forest} {K : List (TC × TC)}
    (h : forestPrefix l = some K) : ∀ e ∈ K, e.1.Good := by
  rcases (prefix_spec h).1 with rfl | hK
  · simp
  · exact fun e he => (hK.1 e he).1

end LogicUnity.CrossRepo.DeepTermMixedStem
