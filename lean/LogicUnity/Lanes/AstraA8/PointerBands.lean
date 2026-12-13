import LogicUnity.Lanes.AstraA8.FloorTests

/-! At any cut in a tape of independent blocks, at most one nonbase
pointer can refer across that cut. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open RawNodeProjection

def Bands (P : Pat) :=
  ∀ t∈P, 3≤src t → ∀ r∈P, 3≤src r → src t≤fromEnd r.1 2 → src t≤src r

theorem Bands.pre (b : Bands P) (s : Q<+:P) : Bands Q :=
  fun _ m l _ n a=>b _ (s.subset m) l _ (s.subset n) a

theorem owner_bound (v : Valid P) (m : r∈P) : fromEnd r.1 2≤P.length := by
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem m
  rw [(v.rows i h).own];omega

theorem owner_tail (v : Valid (H++B)) (m : r∈B) : H.length<fromEnd r.1 2 := by
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem m
  have e := (v.rows (H.length+i) (by simp;omega)).own
  rw [List.getElem_append_right (by omega)] at e
  simp only [Nat.add_sub_cancel_left] at e
  omega

theorem Bands.blocks (v : Valid (H++B)) (b : Bands (H++B)) (lo : 3≤p)
    (eq : H.length+1=p) (z : ∀ t∈B, 3≤src t → p≤src t) (k : ℕ) :
    Bands (H++RawTransientClosure.copies p B k) := by
  suffices ∀ k, let X := H++RawTransientClosure.copies p B k
      Bands X ∧ ∀ t∈X, src t≤X.length ∧ fromEnd t.1 2≤X.length from (this k).1
  intro j
  induction j with
  | zero =>
    simp only [RawTransientClosure.copies,List.append_nil]
    have w := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
      (by change 2≤_;omega)) (List.prefix_append H B)
    exact ⟨b.pre (List.prefix_append ..),fun t m=>⟨(src_lt (row_mem w m).choose_spec).le.trans
      (owner_bound w m),owner_bound w m⟩⟩
  | succ j ih =>
    let X := H++RawTransientClosure.copies p B j
    let f := sh p (B.length*j)
    let D := B.map (mapRow f)
    have F := shift_ren lo (B.length*j)
    have size : X.length=H.length+B.length*j := by simp [X,RawTransientClosure.copies_len]
    have bounds (t) (m : t∈D) (l : 3≤src t) : X.length<src t := by
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
      rw [F.src _ trivial] at l ⊢
      have pos : 3≤src u := by by_contra! sm;rw [F.fix _ (by omega)] at l;omega
      unfold sh
      rw [if_neg (not_lt.mpr (z _ mu pos))];have := z _ mu pos;omega
    simp only [RawTransientClosure.copies,←List.append_assoc]
    change Bands (X++D) ∧ ∀ t∈X++D, src t≤(X++D).length ∧ fromEnd t.1 2≤(X++D).length
    obtain ⟨a,c⟩ := ih
    constructor
    · intro t mt lt r mr lr le
      rcases List.mem_append.mp mt with m|m <;> rcases List.mem_append.mp mr with n|n
      · exact a _ m lt _ n lr le
      · exact (c _ m).1.trans (bounds _ n lr).le
      · exact ((bounds _ m lt).not_ge (le.trans (c _ n).2)).elim
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp n
      rw [F.src _ trivial] at lt le ⊢
      rw [F.src _ trivial] at lr ⊢
      change _≤fromEnd (w.1.map f) 2 at le
      rw [F.last] at le
      apply (shift_mono p _).monotone
      apply b _ (List.mem_append_right _ mu) _ _ (List.mem_append_right _ mw) _
        ((shift_mono p _).le_iff_le.mp le)
      · by_contra! sm;rw [F.fix _ (by omega)] at lt;omega
      · by_contra! sm;rw [F.fix _ (by omega)] at lr;omega
    intro t mt
    rw [List.length_append]
    rcases List.mem_append.mp mt with m|m
    · exact ⟨(c _ m).1.trans (Nat.le_add_right ..),(c _ m).2.trans (Nat.le_add_right ..)⟩
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    have e : D.length=B.length := List.length_map _
    have a := owner_bound v (List.mem_append_right _ mu)
    have d := src_lt (row_mem v (List.mem_append_right _ mu)).choose_spec
    rw [List.length_append] at a
    rw [F.src _ trivial]
    change _ ∧ fromEnd (u.1.map f) 2≤_
    rw [F.last]
    unfold sh;split_ifs <;> omega

theorem Bands.step (v : Valid P) (u : Pure P) (b : Bands P) (g : StepR rawStep Q P) :
    Bands Q := by
  obtain ⟨k,e⟩ := g
  cases a : Raw.case P with
  | zero => exact (step_zero a e).elim
  | del => rw [step_del a e];exact b.pre (List.dropLast_prefix _)
  | successor => rw [step_succ a e];exact b.pre (List.dropLast_prefix _)
  | M => exact (pure_no_M v u a).elim
  | limit =>
    obtain ⟨Y,p,rfl,lo,fit⟩ := limit_node v a
    rw [node_step v lo fit] at e
    cases e
    have eq : (Y.take (p-1)).length+1=p := by simp;omega
    have w : Valid (Y.take (p-1)++Y.drop (p-1)) := by
      rw [List.take_append_drop];simpa using v.dropLast (by simp;omega)
    have d : Bands (Y.take (p-1)++Y.drop (p-1)) := by
      rw [List.take_append_drop];exact b.pre (List.prefix_append ..)
    apply d.blocks w lo eq
    intro t m hi
    have h := owner_tail w m
    have z := b (nodeRow p (Y.length+1)) (by simp)
    rw [show src (nodeRow p (Y.length+1))=p by rw [nodeRow,if_neg (by omega)];rfl] at z
    exact z lo _ (List.mem_append_left _ (List.mem_of_mem_drop m)) hi (by omega)

theorem after_node (g : StepR rawStep Q floorNode) : Bands Q := by
  obtain ⟨k,e⟩ := g
  have v : Valid (landing++[nodeRow 4 (landing.length+1)]) := valid_iff_syntax.mpr (by decide)
  change rawStep (landing++[nodeRow 4 (landing.length+1)]) k=some Q at e
  rw [node_step v (by decide) (by decide)] at e
  cases e
  suffices ∀ t∈landing.take (4-1)++RawTransientClosure.copies 4 (landing.drop (4-1)) (2^(k+1)),
      src t≤3 from fun _ m _ _ _ l _=>(this _ m).trans l
  have aux (n) : ∀ t∈RawTransientClosure.copies 4 (landing.drop (4-1)) n,src t=3 := by
    induction n with
    | zero => simp [RawTransientClosure.copies]
    | succ n ih =>
      intro t m
      rcases List.mem_append.mp m with u|u
      · exact ih _ u
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp u
      rw [(shift_ren (by decide : 3≤4) _).src _ trivial]
      rw [(show ∀ s∈landing.drop (4-1),src s=3 by decide) _ mr]
      rfl
  intro t m
  rcases List.mem_append.mp m with h|h
  · exact (show ∀ r∈landing.take (4-1),src r≤3 by decide) _ h
  exact (aux _ _ h).le

#print axioms Bands.pre
#print axioms owner_bound
#print axioms owner_tail
#print axioms Bands.blocks
#print axioms Bands.step
#print axioms after_node
end LogicUnity.Lanes.AstraA8.Transform

