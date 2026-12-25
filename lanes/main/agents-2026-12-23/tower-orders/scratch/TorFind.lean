import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwrProgram

/-!
# The diagram of a name that moves, without search

c is a finite pattern as data, with the points 0, …, size−1.

* `Code.tall m j`: a chain of m+1 points in the relation R₂ ends in j. `peak n`: the first point e that ends a chain of n+2 points.
* `stop`: the first point v ≤₁ e that is ≤₂ some later point. The points u < v with u ≤₁ e are the marks.
* `extract n c`: the plan with the points before the first mark as `low`, and the points between two marks (after the last one: between it and v) as blocks.
  The points before v keep their numbers.
* `extract_correct`: **if the name of the point p of c is moved by some h, then `extract n c` is a plan, and its point number p has the same name.**
  Nothing is searched: the plan consists of pieces of c.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal
open Chain

namespace Twr

/-! ### Chains that end in a point -/

/-- A chain of m+1 points in the relation R₂ ends in j. -/
def Code.tall (c : Code) : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, j => (List.range j).any fun i => decide ((i,j) ∈ c.two) && c.tall m i

theorem tall_succ {c : Code} {m j : ℕ} : c.tall (m+1) j = true ↔ ∃ i < j, (i,j) ∈ c.two ∧ c.tall m i = true := by
  simp [Code.tall]

theorem tall_iff {c : Code} (pat : c.str.IsPattern) : ∀ {m j : ℕ}, j < c.size → (c.tall m j = true ↔
    ∃ Y ⊆ c.str.U, Y.card = m + 1 ∧ j ∈ Y ∧ (∀ y ∈ Y, y ≤ j) ∧ Line c.str Y) := by
  classical
  have U {i : ℕ} (h : i < c.size) : i ∈ c.str.U := Finset.mem_range.mpr h
  intro m
  induction m with
  | zero =>
    intro j hj
    refine ⟨fun _ => ⟨{j},Finset.singleton_subset_iff.mpr (U hj),rfl,Finset.mem_singleton_self j,
      fun y h => (Finset.mem_singleton.mp h).le,fun x hx y hy _ => ?_⟩,fun _ => rfl⟩
    rw [Finset.mem_singleton.mp hx,Finset.mem_singleton.mp hy]; exact pat.refl₂ j (U hj)
  | succ m ih =>
    intro j hj
    rw [tall_succ]
    constructor
    · rintro ⟨i,hi,r,t⟩
      obtain ⟨Y,s,k,mi,b,line⟩ := (ih (hi.trans hj)).mp t
      have nj : j ∉ Y := fun h => absurd (b j h) (not_le.mpr hi)
      refine ⟨insert j Y,Finset.insert_subset (U hj) s,by rw [Finset.card_insert_of_notMem nj,k],Finset.mem_insert_self _ _,?_,?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact le_rfl
        · exact (b y hy).trans hi.le
      · intro x hx y hy l
        rcases Finset.mem_insert.mp hx with ex|hx' <;> rcases Finset.mem_insert.mp hy with ey|hy'
        · rw [ex,ey]; exact pat.refl₂ _ (U hj)
        · exact absurd (l.trans (b y hy')) (not_le.mpr (ex ▸ hi))
        · rw [ey]; exact pat.trans₂ x (s hx') i (s mi) _ (U hj) (line x hx' i mi (b x hx')) r
        · exact line x hx' y hy' l
    · rintro ⟨Y,s,k,mj,b,line⟩
      have cY : (Y.erase j).card = m + 1 := by rw [Finset.card_erase_of_mem mj,k]; rfl
      have ne : (Y.erase j).Nonempty := Finset.card_pos.mp (by omega)
      let i := (Y.erase j).max' ne
      have mi : i ∈ Y.erase j := Finset.max'_mem _ ne
      have iY := Finset.mem_of_mem_erase mi
      have ij : i < j := lt_of_le_of_ne (b i iY) (Finset.ne_of_mem_erase mi)
      exact ⟨i,ij,line i iY j mj ij.le,(ih (ij.trans hj)).mpr ⟨Y.erase j,(Finset.erase_subset _ _).trans s,cY,mi,
        fun y hy => Finset.le_max' _ y hy,fun x hx y hy => line x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)⟩⟩

/-- Below the first point that ends a chain of n+2 points there is no such chain. -/
theorem low_before {c : Code} (pat : c.str.IsPattern) {n e : ℕ} (he : e ≤ c.size) (first : ∀ j < e, c.tall (n+1) j = false)
    {Y : Finset ℕ} (hY : ∀ y ∈ Y, y < e) (line : Line c.str Y) : Y.card ≤ n + 1 := by
  classical
  by_contra t
  obtain ⟨Z,sZ,kZ⟩ := Finset.exists_subset_card_eq (s := Y) (n := n+2) (by omega)
  have ne : Z.Nonempty := Finset.card_pos.mp (by omega)
  have mj := Finset.max'_mem Z ne
  have lj := hY _ (sZ mj)
  have := (tall_iff pat (m := n+1) (lj.trans_le he)).mpr ⟨Z,fun z hz => Finset.mem_range.mpr ((hY z (sZ hz)).trans_le he),kZ,mj,
    fun y hy => Finset.le_max' _ y hy,fun x hx y hy => line x (sZ hx) y (sZ hy)⟩
  rw [first _ lj] at this
  exact Bool.false_ne_true this

/-! ### Pieces of a pattern -/

/-- The points from a to b, without b. -/
def Code.cut (c : Code) (a b : ℕ) : Code where
  size := b - a
  one := Plan.pairs (b-a) fun i j => decide ((a+i,a+j) ∈ c.one)
  two := Plan.pairs (b-a) fun i j => decide ((a+i,a+j) ∈ c.two)

theorem cut_one {c : Code} {a b i j : ℕ} : (i,j) ∈ (c.cut a b).one ↔ i < b-a ∧ j < b-a ∧ (a+i,a+j) ∈ c.one := by
  simp [Code.cut,Plan.mem_pairs]
theorem cut_two {c : Code} {a b i j : ℕ} : (i,j) ∈ (c.cut a b).two ↔ i < b-a ∧ j < b-a ∧ (a+i,a+j) ∈ c.two := by
  simp [Code.cut,Plan.mem_pairs]

theorem cut_ok {c : Code} (pat : c.str.IsPattern) {n e a b : ℕ} (he : e ≤ c.size) (first : ∀ j < e, c.tall (n+1) j = false)
    (hb : b ≤ e) : (c.cut a b).ok n = true := by
  classical
  have U {i : ℕ} (h : i ∈ (c.cut a b).str.U) : i < b-a := Finset.mem_range.mp h
  have V {i : ℕ} (h : i ∈ (c.cut a b).str.U) : a+i ∈ c.str.U := Finset.mem_range.mpr (by have := U h; omega)
  refine (ok_iff n _).mpr ⟨?_,fun Y hY line => ?_⟩
  · constructor
    · intro x hx y hy r; have := pat.le₁ _ (V hx) _ (V hy) (cut_one.mp r).2.2; omega
    · intro x hx y hy r; exact cut_one.mpr ⟨U hx,U hy,pat.sub₂ _ (V hx) _ (V hy) (cut_two.mp r).2.2⟩
    · intro x hx; exact cut_one.mpr ⟨U hx,U hx,pat.refl₁ _ (V hx)⟩
    · intro x hx; exact cut_two.mpr ⟨U hx,U hx,pat.refl₂ _ (V hx)⟩
    · intro x hx y hy z hz r t
      exact cut_one.mpr ⟨U hx,U hz,pat.trans₁ _ (V hx) _ (V hy) _ (V hz) (cut_one.mp r).2.2 (cut_one.mp t).2.2⟩
    · intro x hx y hy z hz r t
      exact cut_two.mpr ⟨U hx,U hz,pat.trans₂ _ (V hx) _ (V hy) _ (V hz) (cut_two.mp r).2.2 (cut_two.mp t).2.2⟩
    · intro x hx y hy z hz l l' r
      exact cut_one.mpr ⟨U hx,U hy,pat.convex₁ _ (V hx) _ (V hy) _ (V hz) (by omega) (by omega) (cut_one.mp r).2.2⟩
    · intro x hx y hy z hz l l' r t
      exact cut_two.mpr ⟨U hx,U hy,pat.respect₂ _ (V hx) _ (V hy) _ (V hz) (by omega) (by omega) (cut_two.mp r).2.2 (cut_one.mp t).2.2⟩
  · rw [← Finset.card_image_of_injective Y (add_right_injective a)]
    refine low_before pat he first (fun y hy => ?_) fun x hx y hy l => ?_
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      have := U (hY hi)
      change a + i < e
      omega
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
      exact (cut_two.mp (line i hi j hj (by simpa using l))).2.2

/-! ### The plan between the marks -/

/-- The plan with the marks z 0, …, z (m−1) and the end z m. -/
def Code.split (c : Code) (m : ℕ) (z : ℕ → ℕ) : Plan :=
  ⟨c.cut 0 (z 0),(List.range m).map fun k => c.cut (z k + 1) (z (k+1))⟩

/-- The point of c that belongs to a point of the plan. -/
def Dot.num (z : ℕ → ℕ) : Dot → ℕ
  | .low i => i
  | .mark k => z k
  | .inner k i => z k + 1 + i
  | .tail _ => 0

def Dot.isTail : Dot → Prop
  | .tail _ => True
  | _ => False

/-- z 0, …, z (m−1) are the points u < v with u ≤₁ e, and none of them is ≤₂ a later point. -/
structure Cuts (c : Code) (e v m : ℕ) (z : ℕ → ℕ) : Prop where
  pat : c.str.IsPattern
  he : e < c.size
  hv : v ≤ e
  last : z m = v
  mono : ∀ k < m, z k < z (k+1)
  spine : ∀ u < v, (u,e) ∈ c.one ↔ ∃ k < m, z k = u
  succ : ∀ u < v, (u,e) ∈ c.one → ∀ j < c.size, u < j → (u,j) ∉ c.two
  stop : (v,e) ∈ c.one

namespace Cuts
variable {c : Code} {e v m : ℕ} {z : ℕ → ℕ} (K : Cuts c e v m z)
include K

theorem lt {i j : ℕ} (l : i < j) (h : j ≤ m) : z i < z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l|rfl
    · exact (ih l (by omega)).trans (K.mono j (by omega))
    · exact K.mono i (by omega)

theorem le {i j : ℕ} (l : i ≤ j) (h : j ≤ m) : z i ≤ z j := by
  rcases l.lt_or_eq with l|rfl
  · exact (K.lt l h).le
  · exact le_rfl

theorem lt_iff {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) : z i < z j ↔ i < j := by
  refine ⟨fun h => ?_,fun h => K.lt h hj⟩
  by_contra t
  exact absurd (K.le (not_lt.mp t) hi) (not_le.mpr h)

theorem lt_v {k : ℕ} (h : k < m) : z k < v := K.last ▸ K.lt h le_rfl

theorem next_le {k : ℕ} (h : k < m) : z (k+1) ≤ v := K.last ▸ K.le (i := k+1) h le_rfl

theorem U {u : ℕ} (h : u ≤ e) : u ∈ c.str.U := Finset.mem_range.mpr (h.trans_lt K.he)

theorem mark_one {k u : ℕ} (hk : k < m) (l : z k ≤ u) (h : u ≤ e) : (z k,u) ∈ c.one :=
  K.pat.convex₁ _ (K.U ((K.lt_v hk).le.trans K.hv)) u (K.U h) e (K.U le_rfl) l h ((K.spine _ (K.lt_v hk)).mpr ⟨k,hk,rfl⟩)

/-- A point that is no mark is not ≤₁ beyond a point s ≤₁ e. -/
theorem free {u s w : ℕ} (hu : u < v) (n : ∀ k < m, z k ≠ u) (us : u ≤ s) (sw : s ≤ w) (hs : s ≤ e) (hw : w < c.size)
    (se : (s,e) ∈ c.one) : (u,w) ∉ c.one := by
  intro r
  have mu := K.U (hu.le.trans K.hv)
  have := K.pat.trans₁ u mu s (K.U hs) e (K.U le_rfl)
    (K.pat.convex₁ u mu s (K.U hs) w (Finset.mem_range.mpr hw) us sw r) se
  obtain ⟨k,hk,e⟩ := (K.spine u hu).mp this
  exact n k hk e

theorem not_mark {k i : ℕ} (hk : k < m) (hi : z k + 1 + i < z (k+1)) : ∀ j < m, z j ≠ z k + 1 + i := by
  intro j hj e
  rcases lt_or_ge k j with l|l
  · have := K.le (i := k+1) l hj.le; omega
  · have := K.le l hk.le; omega

theorem not_first {i : ℕ} (hi : i < z 0) : ∀ j < m, z j ≠ i := by
  intro j hj e
  have := K.le (Nat.zero_le j) hj.le; omega

theorem locate {u : ℕ} (h : z 0 ≤ u) (hu : u < v) : ∃ k < m, z k ≤ u ∧ u < z (k+1) := by
  have ex : ∃ k, u < z k ∧ k ≤ m := ⟨m,K.last.symm ▸ hu,le_rfl⟩
  classical
  let k := Nat.find ex
  have s := Nat.find_spec ex
  have p : k ≠ 0 := by
    intro e
    have s := s.1
    change u < z k at s
    rw [e] at s; omega
  refine ⟨k-1,by have := s.2; change k ≤ m at this; omega,?_,?_⟩
  · by_contra t
    exact Nat.find_min ex (m := k-1) (by change k - 1 < k; omega) ⟨not_le.mp t,by have := s.2; change k ≤ m at this; omega⟩
  · have : k - 1 + 1 = k := by omega
    rw [this]; exact s.1

/-! #### The points -/

omit K in
theorem split_cell {k : ℕ} (hk : k < m) : (c.split m z).cell k = c.cut (z k + 1) (z (k+1)) := by
  simp [Plan.cell,Code.split,List.getD_eq_getElem?_getD,hk]

omit K in
theorem split_len : (c.split m z).blocks.length = m := by simp [Code.split]

omit K in
theorem mem_split {n : ℕ} {a : Dot} : a ∈ (c.split m z).dots n ↔ match a with
    | .low i => i < z 0
    | .mark k => k < m
    | .inner k i => k < m ∧ z k + 1 + i < z (k+1)
    | .tail i => i < n+2 := by
  rw [Plan.mem_dots]
  cases a with
  | low i => simp [Code.split,Code.cut]
  | mark k => simp [Code.split]
  | inner k i =>
    simp only [split_len]
    refine and_congr_right fun h => ?_
    rw [split_cell h]
    simp only [Code.cut]
    omega
  | tail i => rfl

theorem num_lt {n : ℕ} {a : Dot} (h : a ∈ (c.split m z).dots n) (t : ¬ a.isTail) : a.num z < v := by
  have h := mem_split.mp h
  cases a with
  | low i => exact h.trans_le (K.last ▸ K.le (Nat.zero_le m) le_rfl)
  | mark k => exact K.lt_v h
  | inner k i => exact h.2.trans_le (K.next_le h.1)
  | tail i => exact (t trivial).elim

theorem num_mono {n : ℕ} {a b : Dot} (ha : a ∈ (c.split m z).dots n) (hb : b ∈ (c.split m z).dots n) (ta : ¬ a.isTail)
    (tb : ¬ b.isTail) (l : a.spot n < b.spot n) : a.num z < b.num z := by
  have ha := mem_split.mp ha
  have hb := mem_split.mp hb
  cases a <;> cases b <;> simp only [Dot.isTail,not_true_eq_false,not_false_eq_true] at ta tb <;>
    simp only [Dot.spot,Spot.low_low,Spot.mark_low,Spot.mark_mark,Spot.mark_inner,Spot.inner_low,Spot.inner_mark,
      Spot.inner_inner,Nat.cast_lt] at l <;> simp only [Dot.num]
  case low.low => exact l
  case low.mark j => exact ha.trans_le (K.le (Nat.zero_le _) hb.le)
  case low.inner j i => have := K.le (Nat.zero_le _) hb.1.le; omega
  case mark.mark => exact K.lt l hb.le
  case mark.inner => have := K.le l hb.1.le; omega
  case inner.mark => exact ha.2.trans_le (K.le l hb.le)
  case inner.inner =>
    rcases l with l|⟨rfl,l⟩
    · have := K.le (Nat.succ_le_of_lt l) hb.1.le
      have := ha.2
      simp only [Nat.succ_eq_add_one] at *
      omega
    · omega

theorem num_onto {n u : ℕ} (hu : u < v) : ∃ a ∈ (c.split m z).dots n, ¬ a.isTail ∧ a.num z = u := by
  rcases lt_or_ge u (z 0) with l|l
  · exact ⟨.low u,mem_split.mpr l,id,rfl⟩
  · obtain ⟨k,hk,a,b⟩ := K.locate l hu
    rcases a.lt_or_eq with a|a
    · exact ⟨.inner k (u - z k - 1),mem_split.mpr ⟨hk,by omega⟩,id,by simp only [Dot.num]; omega⟩
    · exact ⟨.mark k,mem_split.mpr hk,id,a⟩

/-- **The points before v keep their numbers.** -/
theorem dot_num {n u : ℕ} (hu : u < v) : u < ((c.split m z).dots n).length ∧ ¬ ((c.split m z).dot n u).isTail ∧
    ((c.split m z).dot n u).num z = u := by
  classical
  let C := c.split m z
  let A : List Dot := (List.range C.low.size).map .low ++ (List.range C.blocks.length).flatMap (fun k =>
    .mark k :: (List.range (C.cell k).size).map (.inner k))
  let T : List Dot := (List.range (n+2)).map .tail
  have e : C.dots n = A ++ T := (List.append_assoc _ _ _).symm
  have nt : ∀ a ∈ A, ¬ a.isTail := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h; exact id
    · obtain ⟨k,-,h⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp h with rfl|h
      · exact id
      · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h; exact id
  have mA {a : Dot} (ha : a ∈ A) : a ∈ C.dots n := e ▸ List.mem_append_left _ ha
  have srt : (A.map (Dot.num z)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    have := (List.pairwise_append.mp (e ▸ Plan.dots_sorted n C)).1
    exact this.imp_of_mem fun ha hb l => K.num_mono (mA ha) (mA hb) (nt _ ha) (nt _ hb) l
  have mem (w : ℕ) : w ∈ A.map (Dot.num z) ↔ w ∈ List.range v := by
    rw [List.mem_range,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩; exact K.num_lt (mA ha) (nt a ha)
    · intro hw
      obtain ⟨a,ha,t,q⟩ := K.num_onto (n := n) hw
      rcases List.mem_append.mp (e ▸ ha : a ∈ A ++ T) with h|h
      · exact ⟨a,h,q⟩
      · obtain ⟨i,-,rfl⟩ := List.mem_map.mp h; exact (t trivial).elim
  have eq : A.map (Dot.num z) = List.range v := by
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => le_antisymm) (srt.imp le_of_lt) (List.pairwise_lt_range.imp le_of_lt) ?_
    exact (List.perm_ext_iff_of_nodup (srt.imp ne_of_lt) List.nodup_range).mpr mem
  have len : A.length = v := by simpa using congrArg List.length eq
  have hA : u < A.length := len ▸ hu
  have hD : u < (C.dots n).length := by rw [e,List.length_append]; omega
  have g : C.dot n u = A[u] := by
    rw [Plan.dot_get hD]
    simp only [e]
    exact List.getElem_append_left hA
  refine ⟨hD,g ▸ nt _ (List.getElem_mem hA),?_⟩
  change (C.dot n u).num z = u
  rw [g,← List.getElem_map (Dot.num z) (h := by simpa using hA)]
  simp [eq]

/-- The relations of the plan are those of c. -/
theorem rel {n : ℕ} {a b : Dot} (ha : a ∈ (c.split m z).dots n) (hb : b ∈ (c.split m z).dots n) (ta : ¬ a.isTail) (tb : ¬ b.isTail) :
    ((a.num z,b.num z) ∈ c.one ↔ (c.split m z).one a b = true) ∧ ((a.num z,b.num z) ∈ c.two ↔ (c.split m z).two a b = true) := by
  have la := K.num_lt ha ta
  have lb := K.num_lt hb tb
  have ea := la.le.trans K.hv
  have eb := lb.le.trans K.hv
  have sub (r : (a.num z,b.num z) ∈ c.two) : (a.num z,b.num z) ∈ c.one := K.pat.sub₂ _ (K.U ea) _ (K.U eb) r
  have le (r : (a.num z,b.num z) ∈ c.one) : a.num z ≤ b.num z := K.pat.le₁ _ (K.U ea) _ (K.U eb) r
  have sz : b.num z < c.size := eb.trans_lt K.he
  have sp {k : ℕ} (hk : k < m) : z k ≤ e ∧ (z k,e) ∈ c.one :=
    ⟨(K.lt_v hk).le.trans K.hv,(K.spine _ (K.lt_v hk)).mpr ⟨k,hk,rfl⟩⟩
  have none (n₁ : (a.num z,b.num z) ∉ c.one) (o : (c.split m z).one a b = false) (t : (c.split m z).two a b = false) :
      ((a.num z,b.num z) ∈ c.one ↔ (c.split m z).one a b = true) ∧ ((a.num z,b.num z) ∈ c.two ↔ (c.split m z).two a b = true) := by
    rw [o,t]
    exact ⟨iff_of_false n₁ Bool.false_ne_true,iff_of_false (fun r => n₁ (sub r)) Bool.false_ne_true⟩
  replace ha := mem_split.mp ha
  replace hb := mem_split.mp hb
  cases a <;> cases b <;> simp only [Dot.isTail,not_true_eq_false,not_false_eq_true] at ta tb <;> simp only [Dot.num] at *
  case low.low i j =>
    simp only [Plan.one,Plan.two,decide_eq_true_eq,Code.split,cut_one,cut_two,Nat.zero_add,Nat.sub_zero]
    exact ⟨⟨fun r => ⟨ha,hb,r⟩,fun r => r.2.2⟩,⟨fun r => ⟨ha,hb,r⟩,fun r => r.2.2⟩⟩
  case low.mark i k =>
    exact none (K.free la (K.not_first ha) (ha.le.trans (K.le (Nat.zero_le _) hb.le)) le_rfl (sp hb).1 sz (sp hb).2) rfl rfl
  case low.inner i k j =>
    exact none (K.free la (K.not_first ha) (ha.le.trans (K.le (Nat.zero_le _) hb.1.le)) (by omega) (sp hb.1).1 sz (sp hb.1).2) rfl rfl
  case mark.low k i =>
    exact none (fun r => by have := le r; have := K.le (Nat.zero_le k) ha.le; omega) rfl rfl
  case mark.mark k j =>
    simp only [Plan.one,Plan.two,decide_eq_true_eq]
    constructor
    · refine ⟨fun r => ?_,fun l => K.mark_one ha (K.le l hb.le) eb⟩
      by_contra t
      exact absurd (le r) (not_le.mpr (K.lt (not_le.mp t) ha.le))
    · constructor
      · intro r
        rcases (le (sub r)).lt_or_eq with l|l
        · exact (K.succ _ la (sp ha).2 _ sz l r).elim
        · by_contra t
          rcases lt_or_gt_of_ne t with t|t
          · exact (K.lt t hb.le).ne l
          · exact (K.lt t ha.le).ne' l
      · rintro rfl; exact K.pat.refl₂ _ (K.U ea)
  case mark.inner k j i =>
    simp only [Plan.one,Plan.two,decide_eq_true_eq]
    constructor
    · refine ⟨fun r => ?_,fun l => K.mark_one ha (by have := K.le l hb.1.le; omega) eb⟩
      by_contra t
      have := le r
      have := K.le (i := j+1) (j := k) (by omega) ha.le
      omega
    · refine iff_of_false (fun r => ?_) Bool.false_ne_true
      rcases (le (sub r)).lt_or_eq with l|l
      · exact K.succ _ la (sp ha).2 _ sz l r
      · exact K.not_mark hb.1 hb.2 k ha l
  case inner.low k i j =>
    exact none (fun r => by have := le r; have := K.le (Nat.zero_le k) ha.1.le; omega) rfl rfl
  case inner.mark k i j =>
    refine none (fun r => ?_) rfl rfl
    exact K.free la (K.not_mark ha.1 ha.2) (le r) le_rfl (sp hb).1 sz (sp hb).2 r
  case inner.inner k i j i' =>
    simp only [Plan.one,Plan.two,decide_eq_true_eq]
    have same (r : (z k + 1 + i,z j + 1 + i') ∈ c.one) : k = j := by
      have l := le r
      by_contra t
      rcases lt_or_gt_of_ne t with t|t
      · have := K.le (i := k+1) t hb.1.le
        exact K.free la (K.not_mark ha.1 ha.2) (s := z j) (by omega) (by omega) (sp hb.1).1 sz (sp hb.1).2 r
      · have := K.le (i := j+1) t ha.1.le
        omega
    constructor
    · constructor
      · intro r
        obtain rfl := same r
        rw [split_cell ha.1]
        exact ⟨rfl,cut_one.mpr ⟨by omega,by omega,r⟩⟩
      · rintro ⟨rfl,r⟩
        rw [split_cell ha.1] at r
        exact (cut_one.mp r).2.2
    · constructor
      · intro r
        obtain rfl := same (sub r)
        rw [split_cell ha.1]
        exact ⟨rfl,cut_two.mpr ⟨by omega,by omega,r⟩⟩
      · rintro ⟨rfl,r⟩
        rw [split_cell ha.1] at r
        exact (cut_two.mp r).2.2

end Cuts

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.Cuts.rel
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.Cuts.dot_num
