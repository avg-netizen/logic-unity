import LogicUnity.Lanes.AstraA3.Foreign
import LogicUnity.Lanes.AstraA6.BlockGainMove
import LogicUnity.Lanes.AstraA6.BlockRowBounds

namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 BlockAmplification

/-- The five rows of the foreign block at fresh address `a`. -/
def gadget (a : ℕ) : Pat := flatStart a ++ [Foreign.foreign a]

theorem rank_gadget {R : Pat} {a : ℕ} {β : O} (ha : (base ++ R).length + 1 = a)
    (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) β) :
    HasRankRaw ((base ++ R) ++ gadget a) (β + candidate) := by
  rw [gadget, ← List.append_assoc]
  exact rank_of_moves (Foreign.foreign_moves ha hs) (rank_childBlock ha hs hr)

private theorem gadget_shift {a d : ℕ} (ha : 3 ≤ a) :
    (gadget a).map (mapRow (sh a d)) = gadget (a + d) := by
  simp (disch := omega) [gadget, flatStart, Foreign.foreign, mapRow, nodeRow, sh,
    show a ≠ 0 by omega, show 0 < a by omega,
    show 1 < a by omega, show 2 < a by omega, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem next_node_shift {a d : ℕ} (ha : 3 ≤ a) :
    mapRow (sh (a + 1) d) (nodeRow a (a + 1)) = nodeRow a (a + 1 + d) := by
  simp (disch := omega) [mapRow, nodeRow, sh, show a ≠ 0 by omega,
    show 0 < a + 1 by omega, show 1 < a + 1 by omega, show 2 < a + 1 by omega,
    Nat.add_left_comm, Nat.add_comm]

private theorem gainRequest_shift (a d : ℕ) :
    mapRow (sh (a + 2) d) (gainRequest a (a + 2)) = gainRequest a (a + 2 + d) := by
  simp [gainRequest, mapRow, sh, show a + 1 < a + 2 by omega,
    Nat.add_left_comm, Nat.add_comm]

private theorem base_length_le {P : Pat} (hbase : base <+: P) : 2 ≤ P.length :=
  hbase.length_le

private theorem node_limit_of_base {P : Pat} (hbase : base <+: P) {h j : ℕ} (hh : h ≠ 0) :
    Raw.case (P ++ [nodeRow h j]) = .limit := by
  obtain ⟨R, rfl⟩ := hbase
  rw [case_node, if_neg hh]

private theorem initial_block_prefix {h : ℕ} {B : Pat} {pos bd} {k : ℕ} (hk : 0 < k) :
    B <+: (suffixLayout h B pos bd).blocks h k := by
  have shift_zero : sh h 0 = id := by funext x; simp [sh]
  have map_zero : mapRow (sh h 0) = id := by funext r; simp [mapRow, shift_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction n with
  | zero => simp [Layout.blocks, suffixLayout, map_zero]
  | succ n ih => exact ih (by omega) |>.trans (List.prefix_append ..)

/-- Apply the block amplifier with a callback on each ranked cut. Its prefix
still contains the whole original source and retains the local row bounds. -/
private theorem gain_repeated {U B C : Pat} {h : ℕ} {δ β α : O}
    (hbase : base <+: U) (hu : U.length + 1 = h) (pos : 0 < B.length) (hc : C <+: B)
    (hQ : LocallyStable (U ++ B)) (hbound : BlockRowsBounded (U ++ B))
    (hβ : HasRankRaw (U ++ B) β)
    (hα : HasRankRaw ((U ++ B) ++ [nodeRow h ((U ++ B).length + 1)]) α)
    (step : ∀ {T : Pat} {η γ : O}, U ++ B <+: T → LocallyStable T → BlockRowsBounded T →
      HasRankRaw T η → HasRankRaw (T ++ C.map (mapRow (sh h (T.length - U.length)))) γ →
      η + δ ≤ γ) : β + δ * ω ≤ α := by
  have hUQ : U <+: U ++ B := List.prefix_append ..
  have hCQ : U ++ C <+: U ++ B := by
    obtain ⟨tail, e⟩ := hc
    exact ⟨tail, by rw [List.append_assoc, e]⟩
  have hmin := base_length_le hbase
  have ht : 3 ≤ h := by omega
  have hd : ∀ r ∈ B, ∀ x ∈ r.1, x ≤ h + B.length := by
    intro r hr x hx
    have hb := blockRowsBounded_entries hbound r (List.mem_append_right _ hr) x hx
    simpa only [List.length_append, ← hu, Nat.add_right_comm] using hb
  have hU := locally_prefix hQ hUQ (blockRowsBounded_addresses (blockRowsBounded_prefix hbound hUQ))
  have hC := locally_prefix hQ hCQ (blockRowsBounded_addresses (blockRowsBounded_prefix hbound hCQ))
  have hk := node_limit_of_base (hbase.trans hUQ) (by omega : h ≠ 0)
    (j := (U ++ B).length + 1)
  apply repeated_block_gain hu ht pos hd hU hQ hC hc hk hβ _ hα
  intro k hpos γ T hγ
  let b := suffixLayout h B pos hd
  have hT : LocallyStable T := blocks_local hu pos hd hU hQ k
  have hTRows : BlockRowsBounded T :=
    blockRowsBounded_blocks hu pos hd (blockRowsBounded_prefix hbound hUQ) hbound k
  have hQT : U ++ B <+: T := by
    obtain ⟨tail, e⟩ := initial_block_prefix (h := h) (B := B) (pos := pos) (bd := hd) hpos
    refine ⟨tail, ?_⟩
    change U ++ B ++ tail = U ++ b.blocks h k
    rw [List.append_assoc, e]
  have hTmin := base_length_le ((hbase.trans hUQ).trans hQT)
  obtain ⟨η, _, hη⟩ := rank_prefix (stable_of_local hT) hTmin hγ (List.prefix_append ..)
  have hlen : T.length - U.length = B.length * k := by
    change (U ++ b.blocks h k).length - U.length = B.length * k
    rw [List.length_append, Nat.add_sub_cancel_left, b.blocks_len (a := h) le_rfl]
    rfl
  exact ⟨η, hη, step hQT hT hTRows hη (by rwa [hlen])⟩

/-- A child of an ordinary root gains at least omega above
any ranked bounded stable prefix containing that root.
Each expanded block adds a new literal successor root. -/
theorem gain_over_ordinary_root {U D : Pat} {a : ℕ} {β α : O}
    (basePre : base<+:U) (atRoot : U.length+1=a) :
    let Q := U++([nodeRow 0 a]++D)
    LocallyStable Q → BlockRowsBounded Q → HasRankRaw Q β →
    HasRankRaw (Q++[nodeRow a (Q.length+1)]) α → β+ω≤α := by
  intro Q loc bd ranked child
  have ab : 2≤U.length := basePre.length_le
  have a3 : 3≤a := by omega
  have gain := gain_repeated (U:=U) (B:=[nodeRow 0 a]++D) (C:=[nodeRow 0 a])
    (δ:=1) basePre atRoot (by simp) (List.prefix_append ..) loc bd ranked child
  simp only [one_mul] at gain
  apply gain
  intro T η γ ht _ _ hη hγ
  have old : U<+:T := (List.prefix_append ..).trans ht
  have hb : base<+:T := basePre.trans old
  have address : a+(T.length-U.length)=T.length+1 := by have := old.length_le; omega
  have shifted : mapRow (sh a (T.length-U.length)) (nodeRow 0 a)=
      nodeRow 0 (T.length+1) := by
    simp [nodeRow,mapRow,sh,show 0<a by omega,show 1<a by omega,show 2<a by omega]
    constructor <;> omega
  simp only [List.map_singleton,shifted] at hγ
  have kind : Raw.case (T++[nodeRow 0 (T.length+1)])=.successor := by
    obtain ⟨R,e⟩ := hb
    rw [←e,case_node]
    rfl
  have H : HasRankRaw (T++[nodeRow 0 (T.length+1)]) (η+1) :=
    .succ kind (by simpa using hη)
  exact (hasRankRaw_unique H hγ).le

/-- A rooted block remembers k ordinary children of its own
root. Other rows may intervene, and need only have stable
completion and bounded addresses. -/
inductive OwnerChildren (a : ℕ) : ℕ → Pat → Prop
  | root (D : Pat) : OwnerChildren a 0 ([nodeRow 0 a]++D)
  | child {k : ℕ} {B : Pat} (h : OwnerChildren a k B) (D : Pat) :
      OwnerChildren a (k+1) (B++[nodeRow a (a+B.length)]++D)

theorem owner_root_shift (a d : ℕ) (h : 3≤a) :
    mapRow (sh a d) (nodeRow 0 a)=nodeRow 0 (a+d) := by
  simp [mapRow,nodeRow,sh,show 0<a by omega,show 1<a by omega,show 2<a by omega]
  omega

theorem owner_child_shift (a j d : ℕ) (h : 3≤a) (le : a≤j) :
    mapRow (sh a d) (nodeRow a j)=nodeRow (a+d) (j+d) := by
  simp [mapRow,nodeRow,sh,show a≠0 by omega,
    show 0<a by omega,show 1<a by omega,show 2<a by omega,
    not_lt.mpr le,show ¬j+1<a by omega]
  omega

theorem OwnerChildren.shift {a k : ℕ} {B : Pat} (h : OwnerChildren a k B) (a3 : 3≤a)
    (d : ℕ) : OwnerChildren (a+d) k (B.map (mapRow (sh a d))) := by
  induction h with
  | root D =>
    simp only [List.map_append,List.map_singleton,owner_root_shift _ _ a3]
    exact .root _
  | @child k B child D ih =>
    simp only [List.map_append,List.map_singleton,owner_child_shift _ _ _ a3 (by omega : a≤a+B.length)]
    rw [show a+B.length+d=a+d+(B.map (mapRow (sh a d))).length by simp; omega]
    exact .child ih _

/-- Every remembered child adds an exponent level. This is a
lower bound for an existing raw rank, not a rank existence theorem. -/
theorem gain_owner_children (k : ℕ) {U B : Pat} {a : ℕ} {β α : O}
    (chain : OwnerChildren a k B) (basePre : base<+:U) (atRoot : U.length+1=a)
    (loc : LocallyStable (U++B)) (bd : BlockRowsBounded (U++B))
    (before : HasRankRaw (U++B) β)
    (rank : HasRankRaw ((U++B)++[nodeRow a ((U++B).length+1)]) α) :
    β+ω^(k+1:ℕ)≤α := by
  induction k generalizing U B a β α with
  | zero =>
    cases chain with
    | root D =>
      simpa using gain_over_ordinary_root basePre atRoot loc bd before rank
  | succ k ih =>
    cases chain with
    | @child _ D old tail =>
      let C := D++[nodeRow a (a+D.length)]
      have a3 : 3≤a := by have H : 2≤U.length := basePre.length_le; omega
      have dp : U++D<+:U++C++tail := by
        refine ⟨[nodeRow a (a+D.length)]++tail,?_⟩
        simp [C,List.append_assoc]
      change LocallyStable (U++(C++tail)) at loc
      have dp' : U++D<+:U++(C++tail) := by simpa only [List.append_assoc] using dp
      have dBound := blockRowsBounded_prefix bd dp'
      have dLocal := locally_prefix loc dp' (blockRowsBounded_addresses dBound)
      have amp := gain_repeated (C:=C) (δ:=ω^(k+1:ℕ)) basePre atRoot
        (by simp [C]) (List.prefix_append ..) loc bd before rank
      rw [pow_succ]
      apply amp
      intro T η γ pT locT boundT hη hγ
      have uT : U<+:T := (List.prefix_append ..).trans pT
      have tbase := basePre.trans uT
      have tmin : 2≤T.length := tbase.length_le
      let d := T.length-U.length
      let f := mapRow (sh a d)
      let V := T++D.map f
      have ad : a+d=T.length+1 := by have := uT.length_le; omega
      have vbase := tbase.trans (List.prefix_append T (D.map f))
      have vmin : 2≤V.length := vbase.length_le
      have vloc : LocallyStable V := by
        obtain ⟨S,e⟩ := uT
        have shift : d=S.length := by simp [d,←e]
        change LocallyStable (T++D.map f)
        have res := certify_shift_append atRoot (e.symm ▸ locT) dLocal
        rw [e,←shift] at res
        exact res
      have vbd : BlockRowsBounded V := by
        obtain ⟨S,e⟩ := uT
        have shift : d=S.length := by simp [d,←e]
        change BlockRowsBounded (T++D.map f)
        have res := blockRowsBounded_shift_append atRoot (e.symm ▸ boundT) dBound
        rw [e,←shift] at res
        exact res
      have endEq : T++C.map f=V++[nodeRow (a+d) (V.length+1)] := by
        have len : a+D.length+d=V.length+1 := by simp [V]; omega
        dsimp only [C]
        rw [List.map_append,List.map_singleton]
        change (T++(D.map f++[mapRow (sh a d) (nodeRow a (a+D.length))]))=_
        rw [owner_child_shift _ _ _ a3 (by omega),len,←List.append_assoc]
      change HasRankRaw (T++C.map f) γ at hγ
      rw [endEq] at hγ
      obtain ⟨ν,_,rν⟩ := rank_prefix (stable_of_local vloc) vmin hγ (List.prefix_append ..)
      obtain ⟨ρ,hρ,rρ⟩ := rank_prefix (stable_of_local locT) tmin rν (List.prefix_append ..)
      have eta : η≤ν := (hasRankRaw_unique hη rρ).symm ▸ hρ
      have shifted := old.shift a3 d
      have child := ih shifted tbase ad.symm vloc vbd rν hγ
      exact (add_le_add eta le_rfl).trans child

/-- The limit node over the first row of the gadget gains `Ξ · ω`. -/
theorem gain_node_first {R tail : Pat} {a : ℕ} {β α : O}
    (ha : (base ++ R).length + 1 = a) :
    let Q := ((base ++ R) ++ gadget a) ++ tail
    LocallyStable Q → BlockRowsBounded Q → HasRankRaw Q β →
    HasRankRaw (Q ++ [nodeRow a (Q.length + 1)]) α → β + candidate * ω ≤ α := by
  intro Q hQ hbound hβ hα
  let U := base ++ R
  let B := gadget a ++ tail
  have hu : U.length + 1 = a := ha
  have eq : U ++ B = Q := by simp [U, B, Q, List.append_assoc]
  have hbase : base <+: U := List.prefix_append ..
  have hbaseQ : base <+: U ++ B := hbase.trans (List.prefix_append ..)
  have hmin := base_length_le hbase
  have ha3 : 3 ≤ a := by omega
  refine gain_repeated (B := B) (C := gadget a) hbase hu (by simp [B, gadget, flatStart])
    (List.prefix_append ..) (eq.symm ▸ hQ) (eq.symm ▸ hbound) (eq.symm ▸ hβ) ?_ ?_
  · rwa [eq]
  · intro T η γ hQT hT _ hη hγ
    have hlen := (show U <+: T from (List.prefix_append ..).trans hQT).length_le
    have address : a + (T.length - U.length) = T.length + 1 := by omega
    have hbaseT := hbaseQ.trans hQT
    obtain ⟨S, rfl⟩ := hbaseT
    rw [gadget_shift ha3, address] at hγ
    have hex := rank_gadget rfl (stable_of_local hT) hη
    exact (hasRankRaw_unique hex hγ).le

/-- The limit node over the second row of the gadget gains `Ξ · ω²`. -/
theorem gain_node_second {R tail : Pat} {a : ℕ} {β α : O}
    (ha : (base ++ R).length + 1 = a) :
    let Q := ((base ++ R) ++ gadget a) ++ tail
    LocallyStable Q → BlockRowsBounded Q → HasRankRaw Q β →
    HasRankRaw (Q ++ [nodeRow (a + 1) (Q.length + 1)]) α →
    β + candidate * ω ^ (2 : O) ≤ α := by
  intro Q hQ hbound hβ hα
  let U := (base ++ R) ++ [nodeRow 0 a]
  let B := (gadget a).drop 1 ++ tail
  let C := [nodeRow a (a + 1)]
  have eq : U ++ B = Q := by simp [U, B, Q, gadget, flatStart, List.append_assoc]
  have hu : U.length + 1 = a + 1 := by
    simpa only [U, List.length_append, List.length_singleton] using congrArg (· + 1) ha
  have hbase : base <+: U := (List.prefix_append ..).trans (List.prefix_append ..)
  have hC : C <+: B := by simp [B, C, gadget, flatStart]
  have ha3 : 3 ≤ a := by have := base_length_le (List.prefix_append base R); omega
  have hmul : candidate * ω ^ (2 : O) = (candidate * ω) * ω := by
    rw [show (2 : O) = ((2 : ℕ) : O) by norm_cast, opow_natCast, pow_two, mul_assoc]
  rw [hmul]
  refine gain_repeated hbase hu (by simp [B, gadget, flatStart]) hC
    (eq.symm ▸ hQ) (eq.symm ▸ hbound) (eq.symm ▸ hβ) ?_ ?_
  · rwa [eq]
  · intro T η γ hQT hT hbT hη hγ
    have hlen := (show U <+: T from (List.prefix_append ..).trans hQT).length_le
    have address : a + 1 + (T.length - U.length) = T.length + 1 := by omega
    have hp : ((base ++ R) ++ gadget a) <+: T := by
      have hpQ : Q <+: T := eq ▸ hQT
      exact (List.prefix_append _ tail).trans hpQ
    obtain ⟨S, rfl⟩ := hp
    simp only [C, List.map_singleton, next_node_shift ha3, address] at hγ
    exact gain_node_first ha hT hbT hη hγ

/-- The limit node over the third row of the gadget gains `Ξ · ω³`.
The first row of each new block exposes the preceding limit by a transient move. -/
theorem gain_node_third {R tail : Pat} {a : ℕ} {β α : O}
    (ha : (base ++ R).length + 1 = a) :
    let Q := ((base ++ R) ++ gadget a) ++ tail
    LocallyStable Q → BlockRowsBounded Q → HasRankRaw Q β →
    HasRankRaw (Q ++ [nodeRow (a + 2) (Q.length + 1)]) α →
    β + candidate * ω ^ (3 : O) ≤ α := by
  intro Q hQ hbound hβ hα
  let U := (base ++ R) ++ [nodeRow 0 a, nodeRow a (a + 1)]
  let B := (gadget a).drop 2 ++ tail
  let C := [gainRequest a (a + 2)]
  have eq : U ++ B = Q := by simp [U, B, Q, gadget, flatStart, List.append_assoc]
  have hu : U.length + 1 = a + 2 := by
    have hl : U.length = (base ++ R).length + 2 := by simp [U, Nat.add_assoc]
    omega
  have hbase : base <+: U := (List.prefix_append ..).trans (List.prefix_append ..)
  have hC : C <+: B := by simp [B, C, gadget, flatStart, gainRequest]
  have ha3 : 3 ≤ a := by have := base_length_le (List.prefix_append base R); omega
  rw [show (3 : O) = (2 : O) + 1 by exact_mod_cast (show (3 : ℕ) = 2 + 1 from rfl),
    opow_add_one, ← mul_assoc]
  refine gain_repeated hbase hu (by simp [B, gadget, flatStart]) hC
    (eq.symm ▸ hQ) (eq.symm ▸ hbound) (eq.symm ▸ hβ) ?_ ?_
  · rwa [eq]
  · intro T η γ hQT hT hbT hη hγ
    have hlen := (show U <+: T from (List.prefix_append ..).trans hQT).length_le
    have address : a + 2 + (T.length - U.length) = T.length + 1 := by omega
    have hp : ((base ++ R) ++ gadget a) <+: T := by
      have hpQ : Q <+: T := eq ▸ hQT
      exact (List.prefix_append _ tail).trans hpQ
    have hfirst : T[a]? = some (nodeRow a (a + 1)) := by
      obtain ⟨S, rfl⟩ := hp
      let P := (base ++ R) ++ [nodeRow 0 a]
      have plen : P.length = a := by simpa only [P, List.length_append, List.length_singleton] using ha
      have split : ((base ++ R) ++ gadget a) ++ S = P ++ (nodeRow a (a + 1) :: ((gadget a).drop 2 ++ S)) := by
        simp [P, gadget, flatStart, List.append_assoc]
      rw [split, ← plen]
      simp
    simp only [C, List.map_singleton, gainRequest_shift, address] at hγ
    obtain ⟨γ', hle, hγ'⟩ := gainMove_below ha3 (stable_of_local hT) hfirst
      (fun r hr => blockRowsBounded_entries hbT r (List.mem_of_mem_drop hr)) hγ
    obtain ⟨S, rfl⟩ := hp
    exact (gain_node_second ha hT hbT hη hγ').trans hle

end LogicUnity.Lanes.AstraA6
