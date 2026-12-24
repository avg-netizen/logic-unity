import LogicUnity.CrossRepo.RoadCrossRootOutsideFour
/-!
# CROSS-ROOT: tapes with idle rows have the ranks of tapes without them, 1: the laws

`Block U x` asks that no call of the tape over `U` is under rule 2 (the last row cannot be copied and is dropped).
`Weak U x` is the same without this condition. The laws for products, powers and closing rows need it nowhere.

* **`Weak.mul`, `Weak.opow`, `Weak.close`, `Weak.diagonal`**: the laws.
* **`Weak.dead`**: a row that cannot be copied does not change the rank.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace StandIns
variable {U V W D P Q : Pat} {t : Row×ℕ} {a b c x y : O} {p i m : ℕ}

/-- A block without the condition that no call is under rule 2. -/
structure Weak (U : Pat) (x : O) : Prop where
  linked : Linked U
  valid : Valid (stem++U)
  stable : Stable (stem++U)
  rank : HasRankRaw (stem++U) x

theorem of_block (h : Block U x) : Weak U x := ⟨h.linked,h.root.valid,h.root.stable,h.rank⟩

theorem Weak.child (h : Weak V b) (l : Linked W) (e : rawStep (stem++V) m = some (stem++W)) (r : HasRankRaw (stem++W) c) : Weak W c :=
  ⟨l,raw_call_valid h.valid e,raw_stable h.valid h.stable ⟨_,e⟩,r⟩

theorem Weak.layer (h : Weak U a) (k : Weak V b) (r : HasRankRaw (lay p U V) x) : Weak (Product.layer p U V) x := by
  refine ⟨Linked.cat.mpr ⟨h.linked,k.linked.place p U.length⟩,?_,?_,?_⟩ <;> rw [as_layer]
  · exact lay_valid h.valid k.valid
  · exact lay_stable k.valid k.stable k.linked h.stable
  · exact r

theorem Weak.prefix (h : Weak (D++[t]) b) : ∃ c, Weak D c ∧ Relation.TransGen (StepR rawStep) (stem++D) (stem++(D++[t])) := by
  have e := RawStablePrefixAccess.complete_proper_prefix_strict h.valid h.stable ⟨_,h.rank⟩ (show 2 ≤ (stem++D).length by simp; omega) (by simp)
  rw [← List.append_assoc,List.take_left,List.append_assoc] at e
  have q := RawStablePrefixAccess.complete_prefix_reached h.valid h.stable ⟨_,h.rank⟩ (show 2 ≤ (stem++D).length by simp; omega) (by simp)
  rw [← List.append_assoc,List.take_left,List.append_assoc] at q
  obtain ⟨c,r⟩ := Reaches.ranked q ⟨_,h.rank⟩
  have pre : stem++D <+: stem++(D++[t]) := by rw [← List.append_assoc]; exact List.prefix_append ..
  exact ⟨c,⟨(Linked.cat.mp h.linked).1,h.valid.prefix ((List.prefix_append base _).trans (List.prefix_append ..)) pre,stable_prefix h.valid h.stable pre,r⟩,e⟩

/-! ## One more row -/

theorem Weak.snoc (h : Weak U a) (row : RowAt (slot U) t) (us : suitable t.1 = false) (f : Form t) (r : HasRankRaw (stem++U++[t]) x) : Weak (U++[t]) x := by
  refine ⟨Linked.cat.mpr ⟨h.linked,fun r m => by obtain rfl := List.mem_singleton.mp m; exact f⟩,?_,?_,?_⟩ <;> rw [← List.append_assoc]
  · exact valid_snoc h.valid row
  · exact stable_append_unsuitable h.stable us
  · exact r

/-- **A row that cannot be copied does not change the rank.** -/
theorem Weak.dead (h : Weak U a) (row : RowAt (slot U) t) (us : suitable t.1 = false) (f : Form t) (n : copied (stem++U++[t]) = none) : Weak (U++[t]) a := by
  refine h.snoc row us f (.del ?_ (by rw [List.dropLast_concat]; exact h.rank))
  rw [Raw.case,if_neg (by simp; omega),if_pos n]

theorem Weak.node (h : Weak U a) (lo : 3 ≤ p) (lt : p < slot U) (r : HasRankRaw (stem++U++[nodeRow p (slot U)]) x) : Weak (U++[nodeRow p (slot U)]) x := by
  refine h.snoc (RankLowerBounds.rowAt_nodeRow (by omega) (.inr ⟨lo,lt⟩)) (by simp [nodeRow,suitable,show p ≠ 0 by omega]) ?_ r
  exact (Linked.node (U:=[]) (by simp [Linked]) lo lt) _ (by simp)

theorem slot_eq' (U : Pat) : slot U = (stem++U).length+1 := by rw [slot_eq]; simp; omega

theorem Weak.first (h : Weak U a) : Weak (U++[nodeRow 3 (slot U)]) (a*ω) := by
  refine h.node le_rfl (by rw [slot_eq]; omega) ?_
  have e : stem++U = base++(Above.leaf++U) := List.append_assoc ..
  have r := omega_pointer_rank (D:=Above.leaf++U) (a:=a) (by rw [List.length_append]; exact Nat.add_pos_left leaf_solid.pos _) (e ▸ h.valid) (e ▸ h.stable)
    (fun r m => (List.mem_append.mp m).elim (leaf_solid.iso r) fun m => (h.linked r m).shell) (e ▸ h.rank)
  rw [slot_eq',e]
  simpa [omegaPointer] using r

/-! ## The laws -/

structure WLaw (p : ℕ) (U : Pat) (a : O) (φ : O → O) : Prop where
  unit : φ 1 = a
  continuous : ∀ g : ℕ → O, φ (⨆ n,g n) = ⨆ n,φ (g n)
  first : ∀ ⦃W c⦄, Weak W c → Weak (Product.layer p U W) (φ c) →
    Weak (Product.layer p U W ++ [nodeRow (jump p U.length 3) (slot (Product.layer p U W))]) (φ (c*ω))

variable {φ : O → O}

theorem stem_rank : HasRankRaw (stem++[]) 1 := by rw [List.append_nil]; exact leaf_solid.rank

theorem later (h : Weak U a) (v : Valid (stem++D)) (s : Linked D) (lo : 4 ≤ i) (fit : i < (stem++D).length+1) (j : ℕ) (big : 4 ≤ j) (m : ℕ) :
    Product.Same p U (E (stem++(D++[nodeRow i j])) m) (E (lay p U (D++[nodeRow i j])) m) := by
  rw [← List.append_assoc,lay_node _ _ (by omega) big,raised _ _ lo,expand_node (by omega),expand_node (by omega)]
  obtain ⟨out,l,r,f⟩ := iterate_at_cut (pivot:=p) h.valid v s lo fit m
  exact same_of_map l r f

theorem WLaw.apply (law : WLaw p U a φ) (h : Weak U a) (k : Weak V b) : Weak (Product.layer p U V) (φ b) := by
  suffices H : ∀ P, Acc (Relation.TransGen (StepR rawStep)) P → ∀ V b, P = stem++V → Weak V b → HasRankRaw (lay p U V) (φ b) from
    h.layer k (H _ ((raw_calls_accessible k.rank).transGen) V b rfl k)
  intro P acc
  induction acc with
  | intro P _ ih =>
  rintro V b rfl k
  rcases nil_or_last V with rfl|⟨D,t,rfl⟩
  · rw [hasRankRaw_unique k.rank stem_rank,law.unit]
    simpa [lay,relabel] using h.rank
  have v := k.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (k.linked t (by simp)) with hi|⟨r0,lo,fit,rfl⟩
  · obtain ⟨s,g⟩ := active_tags (pivot:=p) h.valid v hi
    rw [List.append_assoc] at s
    by_cases n : (body D t).isNone = true
    · rw [if_pos n] at s g
      have kr := k.rank
      have r : HasRankRaw (stem++D) b := by
        cases kr with
        | del _ r => rwa [← List.append_assoc,List.dropLast_concat] at r
        | _ => simp [s] at *
      obtain ⟨c,j,e⟩ := k.prefix
      have := hasRankRaw_unique j.rank r; subst this
      refine .del g ?_
      rw [lay_snoc,List.dropLast_concat]
      exact ih _ e D _ rfl j
    rw [if_neg n] at s g
    obtain ⟨out,l,r,f⟩ := active_moves_at_cut (pivot:=p) h.valid h.stable v (Linked.cat.mp k.linked).1 hi
    obtain ⟨Q,j,q⟩ := rank_m s k.rank
    rw [← List.append_assoc,l] at j
    obtain ⟨W,o,rfl⟩ := Option.map_eq_some_iff.mp j
    have step : rawStep (stem++(D++[t])) 0 = some (stem++W) := by
      simp only [rawStep,s,if_true]; rw [← List.append_assoc,l,o]; rfl
    exact .trans g (by rw [r,o]; rfl) (ih _ (.single ⟨_,step⟩) W b rfl (k.child (f W o) step q))
  have big : 4 ≤ (stem++D).length+1 := by simp
  rcases lo.eq_or_lt with e|l
  · subst e
    obtain ⟨c,j,e⟩ := k.prefix
    have small := h.layer j (ih _ e D _ rfl j)
    have jf := j.first
    rw [slot_eq'] at jf
    rw [hasRankRaw_unique k.rank jf.rank,← as_layer,layer_node big le_rfl]
    have z := (law.first j small).rank
    rwa [slot_eq'] at z
  · obtain ⟨_,j,_⟩ := k.prefix
    obtain ⟨z,g⟩ := node_tags (pivot:=p) (U:=U) (D:=D) lo big
    obtain ⟨f,q,rfl,e,r⟩ := rank_lim z k.rank
    have H : ∀ m, ∃ R, E (lay p U (D++[nodeRow r0 ((stem++D).length+1)])) (m+1) = some R ∧ HasRankRaw R (φ (f m)) := by
      intro m
      obtain ⟨W,w,o,l'⟩ := @later U D a p r0 h j.valid j.linked l fit _ big (m+1) _ (e m)
      have step : rawStep (stem++(D++[nodeRow r0 ((stem++D).length+1)])) m = some (stem++W) := by
        simp only [rawStep,z]; rw [← w]; exact e m
      exact ⟨_,o,ih _ (.single ⟨_,step⟩) W _ rfl (k.child l' step (w ▸ r m))⟩
    choose w step ranked using H
    rw [law.continuous]
    exact .lim _ w g step ranked

theorem Weak.mul (h : Weak U a) (k : Weak V b) : Weak (product U V) (a*b) := by
  rw [← layer_mul]
  refine WLaw.apply (φ:=fun x => a*x) ⟨mul_one _,fun g => by rw [Ordinal.mul_iSup],fun W c _ f => ?_⟩ h k
  rw [show jump 0 U.length 3 = 3 from rfl,← mul_assoc]
  exact f.first

theorem Weak.finite (h : Weak U a) (n : ℕ) : Weak (RawTransientClosure.copies 4 U n) (a^(n:O)) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using of_block unit
  | succ n ih =>
    rw [Nat.cast_succ,opow_add_one]
    simpa only [product,liftAt,RawTransientClosure.copies_len,RawTransientClosure.copies] using ih.mul h

/-- **The closing row**: the supremum of the calls. -/
theorem close_from {G : Pat} (g3 : 3 ≤ point G) (v : Valid (base++(G++V))) (l : 0 < V.length) {g : ℕ → O}
    (k : ∀ m, HasRankRaw (base++(G++RawTransientClosure.copies (point G) V (2^(m+1)))) (g m)) :
    HasRankRaw (base++(G++V)++[nodeRow (point G) (point (G++V))]) (⨆ m,g m) := by
  have split : base++(G++V) = (base++G)++V := (List.append_assoc ..).symm
  have f : (base++G).length+1 = point G := rfl
  have bd := valid_suffix_bounds v split f
  have tag : Raw.case (base++(G++V)++[nodeRow (point G) (point (G++V))]) = .limit := by
    rw [case_node,if_neg (show point G ≠ 0 by omega)]
  refine .lim _ _ tag (fun m => ?_) k
  rw [split]
  simpa only [layout_copies _ _ l bd,List.append_assoc] using E_suffix f g3 l bd (point (G++V)) (m+1)

theorem Weak.close {g : ℕ → O} (h : Weak (U++V) a) (l : 0 < V.length) (k : ∀ m, Weak (sequence U V (2^(m+1))) (g m)) :
    Weak (closeAt U V) (⨆ m,g m) := by
  have u : 3 < slot U := by rw [slot_eq]; omega
  have t : slot U < slot (U++V) := by rw [slot_eq,slot_eq,List.length_append]; omega
  refine h.node u.le t ?_
  have r := close_from (G:=Above.leaf++U) (V:=V) (g:=g) (by rw [as_point]; exact u.le) (by simpa [stem,List.append_assoc] using h.valid) l
    (fun m => by have := (k m).rank; rw [as_point]; simpa [stem,Product.sequence,List.append_assoc] using this)
  rw [List.append_assoc Above.leaf U V,as_point,as_point] at r
  simpa [stem,List.append_assoc] using r

theorem Weak.omega (h : Weak U a) (l : 1 < a) (u : 0 < U.length) : Weak (U++[nodeRow 4 (slot U)]) (a^(ω:O)) := by
  have d : (⨆ m : ℕ, a^((2^(m+1) : ℕ) : O)) = a^(ω:O) := by simpa using dyadic l 1
  have z := Weak.close (U:=[]) (V:=U) h u (g:=fun m => a^((2^(m+1) : ℕ) : O)) (fun m => h.finite _)
  rw [d] at z
  exact z

theorem Weak.pos (h : Weak V b) : 0 < b := by
  rcases Nat.eq_zero_or_pos V.length with e|q
  · obtain rfl := List.length_eq_zero_iff.mp e
    rw [hasRankRaw_unique h.rank stem_rank]; exact zero_lt_one
  have e := RawStablePrefixAccess.complete_prefix_reached h.valid h.stable ⟨_,h.rank⟩ (show 2 ≤ stem.length by decide) (by simp)
  rw [List.take_left] at e
  have mono : ∀ {P Q : Pat}, Reaches P Q → ∀ a, HasRankRaw P a → ∃ c ≤ a, HasRankRaw Q c := by
    intro P Q w
    induction w with
    | refl => exact fun _ r => ⟨_,le_rfl,r⟩
    | tail _ s ih => intro a r; obtain ⟨c,l,r⟩ := rank_below_call r s; obtain ⟨d,l',r'⟩ := ih _ r; exact ⟨d,l'.trans l,r'⟩
  obtain ⟨c,l,r⟩ := mono e _ h.rank
  rw [hasRankRaw_unique r (by simpa using stem_rank)] at l
  exact zero_lt_one.trans_le l

theorem Weak.opow (h : Weak U a) (l : 1 < a) (n : 0 < U.length) (k : Weak V b) : Weak (Product.layer 1 U V) (a^b) := by
  refine WLaw.apply (φ:=fun x => a^x) ⟨opow_one _,fun g => (isNormal_opow l).map_iSup bddAbove_of_small,fun W c w s => ?_⟩ h k
  rw [show jump 1 U.length 3 = 4 by simp [jump,Nat.min_eq_left n],opow_mul]
  exact s.omega (one_lt_opow.mpr ⟨l,w.pos.ne'⟩) (by simp [Product.layer,relabel]; omega)

theorem Weak.diagonal (h : Weak U a) (l : 1 < a) (n : 0 < U.length) : Weak (Product.diagonal U) (a^a) := by
  have g : 4 < slot U := by rw [slot_eq]; omega
  have k := h.opow l n h
  have cp := diagonal_copy h.valid n
  have tag : Raw.case (stem++U++[BOGainMultiplication.stub (slot U)]) = .M := by
    rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp)]
    exact kind_concat (q:=stem++U) (s:=[3,4,slot U,slot U+1]) (l:=1) (by simp; omega)
  have step := M_of_triv cp (fun r m z => by simpa using k.stable [] r m z)
  exact h.snoc (stub_at g) (by simp [suitable,BOGainMultiplication.stub]) (.upper (stub_form g)) (.trans tag step k.rank)

end StandIns
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.StandIns.Weak.diagonal
