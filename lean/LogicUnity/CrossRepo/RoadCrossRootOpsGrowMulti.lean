import LogicUnity.CrossRepo.RoadCrossRootOpsNormFin

/-!
# Counting multisets by weight

`E` a set of letters with weights `w e ≥ 1`, finitely many of each weight. `Bag E w n`: the finite multisets over `E` of total weight `n`; `bagN E w n`: their number; `kindN E w d`: the number of letters of weight `d`.
* `bag_finite`, `bagN_zero`: `bagN 0 = 1`.
* **`bag_rec`**: `n·bagN n = Σ_{i=1..n} (Σ_{d ∣ i} d·kindN d)·bagN (n-i)`. So `Σ bagN n xⁿ = ∏ (1-x^d)^(-kindN d)`.
* `bag_le`: `bagN n ≤ Σ_{d=1..n} kindN d·bagN (n-d)` for `n ≥ 1`.
* `bagL l n`: a program for the numbers `bagN n, …, bagN 0` from the list `l` of the numbers `kindN 1, kindN 2, …`. **`bagL_spec`**.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Bags
open Finset

variable {α β : Type*} {E : Set α} {w : α → ℕ} {n d j K : ℕ} {e : α} {s : Multiset α}

/-- The multisets over `E` of weight `n`. -/
def Bag (E : Set α) (w : α → ℕ) (n : ℕ) : Set (Multiset α) := {s | (∀ e ∈ s, e ∈ E) ∧ (s.map w).sum = n}
noncomputable def bagN (E : Set α) (w : α → ℕ) (n : ℕ) : ℕ := (Bag E w n).ncard
noncomputable def kindN (E : Set α) (w : α → ℕ) (d : ℕ) : ℕ := {e | e ∈ E ∧ w e = d}.ncard

/-- Weights are positive, and there are finitely many letters of each weight. -/
structure Fine (E : Set α) (w : α → ℕ) : Prop where
  pos : ∀ e ∈ E, 1 ≤ w e
  fin : ∀ d, {e | e ∈ E ∧ w e = d}.Finite

theorem bag_cons : e ::ₘ s ∈ Bag E w (w e+n) ↔ e ∈ E ∧ s ∈ Bag E w n := by
  simp only [Bag,Set.mem_setOf_eq,Multiset.mem_cons,forall_eq_or_imp,Multiset.map_cons,Multiset.sum_cons,Nat.add_left_cancel_iff,and_assoc]

theorem bag_zero (H : Fine E w) : Bag E w 0 = {0} := by
  ext s; constructor
  · rintro ⟨a,b⟩
    refine Multiset.eq_zero_of_forall_notMem fun e m => ?_
    have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem w m)
    have := H.pos e (a e m); omega
  · rintro rfl; exact ⟨by simp,by simp⟩
theorem bagN_zero (H : Fine E w) : bagN E w 0 = 1 := by rw [bagN,bag_zero H,Set.ncard_singleton]

theorem bag_cover (H : Fine E w) (p : 1 ≤ n) : Bag E w n ⊆ ⋃ d ∈ Icc 1 n, Set.image2 (fun e s => e ::ₘ s) {e | e ∈ E ∧ w e = d} (Bag E w (n-d)) := by
  intro s hs
  obtain ⟨e,m⟩ : ∃ e, e ∈ s := by
    refine Multiset.exists_mem_of_ne_zero ?_
    rintro rfl; have := hs.2; simp at this; omega
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem m
  have q := hs.2
  rw [Multiset.map_cons,Multiset.sum_cons] at q
  have h1 := hs.1 e (Multiset.mem_cons_self _ _)
  have := H.pos e h1
  simp only [Set.mem_iUnion]
  refine ⟨w e,mem_Icc.mpr ⟨this,by omega⟩,e,⟨h1,rfl⟩,t,⟨fun x hx => hs.1 x (Multiset.mem_cons_of_mem hx),by omega⟩,rfl⟩

theorem bag_finite (H : Fine E w) (n : ℕ) : (Bag E w n).Finite := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|p
    · rw [bag_zero H]; exact Set.finite_singleton _
    · refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun d hd => ?_) (bag_cover H p)
      have := mem_Icc.mp hd
      exact (H.fin d).image2 _ (ih (n-d) (by omega))

theorem ncard_cover (t : Finset β) (S : β → Set α) : (⋃ d ∈ t, S d).ncard ≤ ∑ d ∈ t, (S d).ncard := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t h ih =>
    rw [Finset.set_biUnion_insert,sum_insert h]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Take one letter away. -/
theorem bag_le (H : Fine E w) (p : 1 ≤ n) : bagN E w n ≤ ∑ d ∈ Icc 1 n, kindN E w d*bagN E w (n-d) := by
  have fin : ∀ d, (Set.image2 (fun e s => e ::ₘ s) {e | e ∈ E ∧ w e = d} (Bag E w (n-d))).Finite := fun d => (H.fin d).image2 _ (bag_finite H _)
  refine (Set.ncard_le_ncard (bag_cover H p) (Set.Finite.biUnion (Finset.finite_toSet _) fun d _ => fin d)).trans ?_
  refine (ncard_cover _ _).trans (sum_le_sum fun d _ => ?_)
  rw [← Set.image_uncurry_prod]
  refine (Set.ncard_image_le ((H.fin d).prod (bag_finite H _))).trans ?_
  rw [Set.ncard_prod,kindN,bagN]

/-! ## The recursion -/

theorem bag_rep [DecidableEq α] (H : Fine E w) (he : e ∈ E) (l : j*w e ≤ n) : #{s ∈ (bag_finite H n).toFinset | j ≤ s.count e} = bagN E w (n-j*w e) := by
  rw [bagN,Set.ncard_eq_toFinset_card _ (bag_finite H _)]
  refine (card_nbij' (fun s => s+Multiset.replicate j e) (fun s => s-Multiset.replicate j e) ?_ ?_ ?_ ?_).symm
  · intro s hs
    simp only [Set.Finite.coe_toFinset,mem_filter,mem_coe,Set.Finite.mem_toFinset] at hs ⊢
    refine ⟨⟨fun x hx => ?_,?_⟩,by simp⟩
    · rcases Multiset.mem_add.mp hx with h|h
      · exact hs.1 x h
      · rw [Multiset.eq_of_mem_replicate h]; exact he
    · rw [Multiset.map_add,Multiset.sum_add,hs.2,Multiset.map_replicate,Multiset.sum_replicate,smul_eq_mul]; omega
  · intro s hs
    simp only [Set.Finite.coe_toFinset,mem_filter,mem_coe,Set.Finite.mem_toFinset] at hs ⊢
    have le : Multiset.replicate j e ≤ s := Multiset.le_count_iff_replicate_le.mp hs.2
    refine ⟨fun x hx => hs.1.1 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),?_⟩
    have := hs.1.2
    rw [← Multiset.sub_add_cancel le,Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,Multiset.sum_replicate,smul_eq_mul] at this
    omega
  · intro s _; exact Multiset.add_sub_cancel_right
  · intro s hs
    simp only [Set.Finite.coe_toFinset,mem_filter,mem_coe,Set.Finite.mem_toFinset] at hs
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp hs.2)

theorem bag_count [DecidableEq α] (H : Fine E w) (he : e ∈ E) : ∑ s ∈ (bag_finite H n).toFinset, s.count e = ∑ i ∈ Icc 1 n with w e ∣ i, bagN E w (n-i) := by
  have p := H.pos e he
  have le : ∀ s ∈ (bag_finite H n).toFinset, s.count e*w e ≤ n := by
    intro s hs
    have hs := (Set.Finite.mem_toFinset _).mp hs
    have a : Multiset.replicate (s.count e) e ≤ s := Multiset.le_count_iff_replicate_le.mp le_rfl
    have := hs.2
    rw [← Multiset.sub_add_cancel a,Multiset.map_add,Multiset.sum_add,Multiset.map_replicate,Multiset.sum_replicate,smul_eq_mul] at this
    omega
  have c : ∀ s ∈ (bag_finite H n).toFinset, s.count e = ∑ j ∈ Icc 1 (n/w e), if j ≤ s.count e then 1 else 0 := by
    intro s hs
    have := (Nat.le_div_iff_mul_le p).mpr (le s hs)
    rw [sum_boole,show ({j ∈ Icc 1 (n/w e) | j ≤ s.count e}) = Icc 1 (s.count e) by ext j; simp only [mem_filter,mem_Icc]; omega]; simp
  rw [sum_congr rfl c,sum_comm]
  have r : ∀ j ∈ Icc 1 (n/w e), (∑ s ∈ (bag_finite H n).toFinset, if j ≤ s.count e then 1 else 0) = bagN E w (n-j*w e) := by
    intro j hj
    rw [sum_boole,Nat.cast_id]
    exact bag_rep H he ((Nat.le_div_iff_mul_le p).mp (mem_Icc.mp hj).2)
  rw [sum_congr rfl r]
  refine sum_nbij' (fun j => j*w e) (fun i => i/w e) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos this.1 p,(Nat.le_div_iff_mul_le p).mp this.2⟩,Nat.dvd_mul_left _ _⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_filter.mp hi
    have := mem_Icc.mp a
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd this.1 b) p,Nat.div_le_div_right this.2⟩
  · intro j _; exact Nat.mul_div_cancel _ p
  · intro i hi; exact Nat.div_mul_cancel (mem_filter.mp hi).2
  · intro j _; rfl

/-- `Σ_{d ∣ i} d·kind d`. -/
noncomputable def sig (E : Set α) (w : α → ℕ) (i : ℕ) : ℕ := ∑ d ∈ i.divisors, d*kindN E w d

/-- **The recursion for the number of multisets.** -/
theorem bag_rec (H : Fine E w) (n : ℕ) : n*bagN E w n = ∑ i ∈ Icc 1 n, sig E w i*bagN E w (n-i) := by
  classical
  -- the letters of weight at most `n`
  have fU : {e | e ∈ E ∧ w e ≤ n}.Finite := by
    refine (Set.Finite.biUnion (Finset.finite_toSet (Icc 0 n)) fun d _ => H.fin d).subset fun e h => ?_
    simp only [Set.mem_iUnion]; exact ⟨w e,mem_coe.mpr (mem_Icc.mpr ⟨Nat.zero_le _,h.2⟩),h.1,rfl⟩
  have a : n*bagN E w n = ∑ s ∈ (bag_finite H n).toFinset, (s.map w).sum := by
    rw [sum_congr rfl (fun s hs => ((Set.Finite.mem_toFinset _).mp hs).2),sum_const,smul_eq_mul,Nat.mul_comm,bagN,Set.ncard_eq_toFinset_card _ (bag_finite H _)]
  have b : ∀ s ∈ (bag_finite H n).toFinset, (s.map w).sum = ∑ e ∈ fU.toFinset, s.count e*w e := by
    intro s hs
    have hs := (Set.Finite.mem_toFinset _).mp hs
    rw [Finset.sum_multiset_map_count]
    refine (sum_subset (fun e he => ?_) fun e _ h => ?_).trans (sum_congr rfl fun _ _ => rfl)
    · have m := Multiset.mem_toFinset.mp he
      have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem w m)
      exact (Set.Finite.mem_toFinset _).mpr ⟨hs.1 e m,by rw [hs.2] at this; exact this⟩
    · rw [Multiset.count_eq_zero.mpr fun m => h (Multiset.mem_toFinset.mpr m),zero_smul]
  rw [a,sum_congr rfl b,sum_comm]
  have c : ∀ e ∈ fU.toFinset, ∑ s ∈ (bag_finite H n).toFinset, s.count e*w e = ∑ i ∈ Icc 1 n, if w e ∣ i then w e*bagN E w (n-i) else 0 := by
    intro e he
    rw [← sum_mul,bag_count H ((Set.Finite.mem_toFinset _).mp he).1,sum_filter,sum_mul]
    exact sum_congr rfl fun i _ => by split <;> simp [Nat.mul_comm]
  rw [sum_congr rfl c,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_Icc.mp hi
  rw [← sum_filter,← sum_mul]
  congr 1
  rw [sig,← sum_fiberwise_of_maps_to (s:={e ∈ fU.toFinset | w e ∣ i}) (t:=i.divisors) (g:=w) fun e he => Nat.mem_divisors.mpr ⟨(mem_filter.mp he).2,by omega⟩]
  refine sum_congr rfl fun d hd => ?_
  have hd := Nat.mem_divisors.mp hd
  have dl := Nat.le_of_dvd (by omega) hd.1
  rw [sum_congr rfl (fun e he => (mem_filter.mp he).2),sum_const,smul_eq_mul,Nat.mul_comm]
  congr 1
  rw [kindN,Set.ncard_eq_toFinset_card _ (H.fin d)]
  congr 1
  ext e
  simp only [mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨⟨x,_⟩,_⟩,z⟩; exact ⟨x,z⟩
  · rintro ⟨x,rfl⟩; exact ⟨⟨⟨x,by omega⟩,hd.1⟩,rfl⟩

/-! ## The program -/

def dotL : List ℕ → List ℕ → ℕ
  | a::l, b::m => a*b+dotL l m
  | _, _ => 0
/-- `Σ_{d ∣ i} d·l(d)`, where `l = [l(1), l(2), …]`. -/
def sigL (l : List ℕ) (i : ℕ) : ℕ := ((List.range i).map fun d => if i % (d+1) = 0 then (d+1)*l.getD d 0 else 0).sum
/-- `[bag n, …, bag 0]`. -/
def bagL (s : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => dotL s (bagL s n)/(n+1)::bagL s n
/-- The list `[sig 1, …, sig K]`. -/
def sigs (l : List ℕ) (K : ℕ) : List ℕ := (List.range K).map fun i => sigL l (i+1)

theorem dotL_eq : ∀ (n : ℕ) (f g : ℕ → ℕ) (s : List ℕ), n ≤ s.length → (∀ i < n, s.getD i 0 = f i) → dotL s ((List.range n).map g) = ∑ i ∈ range n, f i*g i
  | 0, f, g, s, _, _ => by cases s <;> simp [dotL]
  | n+1, f, g, [], l, _ => by simp at l
  | n+1, f, g, a::s, l, h => by
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,dotL,sum_range_succ',Nat.add_comm]
    congr 1
    · exact dotL_eq n (fun i => f (i+1)) (g∘Nat.succ) s (by simpa using l) fun i q => by simpa using h (i+1) (by omega)
    · have := h 0 (by omega); simp at this; rw [this]

theorem list_sum (i : ℕ) (f : ℕ → ℕ) : ((List.range i).map f).sum = ∑ d ∈ range i, f d := by simp [Finset.sum,Finset.range,Multiset.range]

theorem sigL_eq {l : List ℕ} {i : ℕ} (h : ∀ d < i, l.getD d 0 = kindN E w (d+1)) : sigL l i = sig E w i := by
  rw [sigL,list_sum,sig,Nat.divisors,sum_filter,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  refine sum_congr rfl fun d hd => ?_
  rw [h d (mem_range.mp hd),Nat.add_comm 1 d]
  simp only [Nat.dvd_iff_mod_eq_zero]

/-- **The program is right**, if the list has the numbers of letters of weight `1, …, K`. -/
theorem bagL_spec (H : Fine E w) {l : List ℕ} (h : ∀ d < K, l.getD d 0 = kindN E w (d+1)) : ∀ n ≤ K, bagL (sigs l K) n = (List.range (n+1)).map fun i => bagN E w (n-i)
  | 0, _ => by simp [bagL,bagN_zero H]
  | n+1, q => by
    have ih := bagL_spec H h n (by omega)
    have e : dotL (sigs l K) ((List.range (n+1)).map fun i => bagN E w (n-i)) = (n+1)*bagN E w (n+1) := by
      rw [dotL_eq (n+1) (fun i => sig E w (i+1)) _ _ (by simpa [sigs] using q) fun i hi => ?_,bag_rec H (n+1),← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel]
      · refine sum_congr rfl fun i _ => ?_
        rw [Nat.add_comm 1 i,show n+1-(i+1) = n-i by omega]
      · rw [List.getD_eq_getElem?_getD,sigs,List.getElem?_map,List.getElem?_range (by omega)]
        exact sigL_eq fun d hd => h d (by omega)
    rw [bagL,ih,e,Nat.mul_div_cancel_left _ (by omega),List.range_succ_eq_map (n:=n+1),List.map_cons,List.map_map,Nat.sub_zero]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp,Nat.succ_eq_add_one]; congr 1; omega
/-- The number itself. -/
theorem bagL_head (H : Fine E w) {l : List ℕ} (h : ∀ d < K, l.getD d 0 = kindN E w (d+1)) (n : ℕ) (q : n ≤ K) : (bagL (sigs l K) K).getD (K-n) 0 = bagN E w n := by
  rw [bagL_spec H h K le_rfl,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega)]
  show bagN E w (K-(K-n)) = _
  congr 1; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Bags

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Bags.bagL_head
