import LogicUnity.CrossRepo.RoadCrossRootOpsRunName
import LogicUnity.CrossRepo.RoadCrossRootOpsNsum

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal
private abbrev O := Ordinal.{0}
variable {x y z u v w a b : O}

theorem hsum_left (h : u < x) : hsum u y < hsum x y := (hsum_le_iff.mp le_rfl).1 u h
theorem hsum_right (h : v < y) : hsum x v < hsum x y := (hsum_le_iff.mp le_rfl).2 v h
theorem hsum_mono (h : u ≤ x) (k : v ≤ y) : hsum u v ≤ hsum x y := by
  refine le_trans (b:=hsum x v) ?_ ?_
  · rcases h.eq_or_lt with rfl|h
    exacts [le_rfl,(hsum_left h).le]
  · rcases k.eq_or_lt with rfl|k
    exacts [le_rfl,(hsum_right k).le]

/-- Below a natural sum. -/
theorem lt_hsum : z < hsum x y ↔ (∃ u < x, z ≤ hsum u y) ∨ ∃ v < y, z ≤ hsum x v := by
  rw [← not_le,hsum_le_iff]; push Not
  constructor
  · intro h
    by_cases k : ∀ u < x, hsum u y < z
    · exact .inr (h k)
    · push Not at k; exact .inl k
  · rintro (⟨u,l,e⟩|h) k
    · exact absurd (k u l) (not_lt.mpr e)
    · exact h

theorem hsum_comm (x y : O) : hsum x y = hsum y x := by
  induction x using WellFoundedLT.induction generalizing y with
  | ind x ih =>
    induction y using WellFoundedLT.induction with
    | ind y jh =>
      refine eq_of_forall_ge_iff fun z => ?_
      rw [hsum_le_iff,hsum_le_iff,and_comm]
      exact and_congr (forall₂_congr fun v l => by rw [jh v l]) (forall₂_congr fun u l => by rw [ih u l])

theorem hsum_zero (x : O) : hsum x 0 = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine eq_of_forall_ge_iff fun z => ?_
    rw [hsum_le_iff]
    constructor
    · rintro ⟨h,-⟩; exact le_of_forall_lt fun u l => by have := h u l; rwa [ih u l] at this
    · exact fun h => ⟨fun u l => by rw [ih u l]; exact l.trans_le h,fun v l => absurd l (not_lt.mpr zero_le)⟩
theorem zero_hsum (x : O) : hsum 0 x = x := by rw [hsum_comm,hsum_zero]

theorem hsum_assoc (x y z : O) : hsum (hsum x y) z = hsum x (hsum y z) := by
  induction x using WellFoundedLT.induction generalizing y z with
  | ind x ih =>
  induction y using WellFoundedLT.induction generalizing z with
  | ind y jh =>
  induction z using WellFoundedLT.induction with
  | ind z kh =>
    apply le_antisymm
    · refine hsum_le_iff.mpr ⟨fun u l => ?_,fun v l => by rw [kh v l]; exact hsum_right (hsum_right l)⟩
      rcases lt_hsum.mp l with ⟨a,l,e⟩|⟨a,l,e⟩
      · exact (hsum_mono e le_rfl).trans_lt (by rw [ih a l]; exact hsum_left l)
      · exact (hsum_mono e le_rfl).trans_lt (by rw [jh a l]; exact hsum_right (hsum_left l))
    · refine hsum_le_iff.mpr ⟨fun u l => by rw [← ih u l]; exact hsum_left (hsum_left l),fun v l => ?_⟩
      rcases lt_hsum.mp l with ⟨a,l,e⟩|⟨a,l,e⟩
      · exact (hsum_mono le_rfl e).trans_lt (by rw [← jh a l]; exact hsum_left (hsum_right l))
      · exact (hsum_mono le_rfl e).trans_lt (by rw [← kh a l]; exact hsum_right l)

theorem hsum_one (x : O) : hsum x 1 = x+1 := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine eq_of_forall_ge_iff fun z => ?_
    rw [hsum_le_iff,Order.add_one_le_iff]
    constructor
    · rintro ⟨-,h⟩; have := h 0 zero_lt_one; rwa [hsum_zero] at this
    · refine fun h => ⟨fun u l => by rw [ih u l]; exact (Order.add_one_le_of_lt l).trans_lt h,fun v l => ?_⟩
      obtain rfl := Order.lt_one_iff.mp l
      rwa [hsum_zero]

/-- Digits at `ω^d` add, as an upper bound, if the ordinals below `ω^d` are closed. -/
theorem hsum_digits (cl : ∀ r s : O, r < ω^w → s < ω^w → hsum r s < ω^w) : ∀ (x y : O) (m n : ℕ) (r s : O), r < ω^w → s < ω^w →
    x = ω^w*(m:O)+r → y = ω^w*(n:O)+s → hsum x y ≤ ω^w*((m+n : ℕ):O)+hsum r s := by
  have pp : (0:O) < ω^w := Ordinal.opow_pos _ omega0_pos
  have lower : ∀ (m : ℕ) (r u : O), r < ω^w → u < ω^w*(m:O)+r → ∃ (m' : ℕ) (r' : O), r' < ω^w ∧ u = ω^w*(m':O)+r' ∧ (m' < m ∨ m' = m ∧ r' < r) := by
    intro m r u hr hu
    have q : u/ω^w < ω := by
      refine (Ordinal.lt_mul_iff_div_lt pp.ne').mp (hu.trans ?_)
      calc ω^w*(m:O)+r < ω^w*(m:O)+ω^w := by gcongr
        _ = ω^w*((m+1 : ℕ):O) := by rw [Nat.cast_succ,mul_add_one]
        _ < ω^w*ω := mul_lt_mul_of_pos_left (natCast_lt_omega0 _) pp
    obtain ⟨m',e⟩ := lt_omega0.mp q
    have d := Ordinal.div_add_mod u (ω^w)
    rw [e] at d
    refine ⟨m',u%ω^w,Ordinal.mod_lt _ pp.ne',d.symm,?_⟩
    rcases lt_trichotomy m' m with h|h|h
    · exact .inl h
    · subst h; rw [← d] at hu; exact .inr ⟨rfl,by simpa using hu⟩
    · exfalso
      have : ω^w*((m+1 : ℕ):O) ≤ u := by
        rw [← d]
        exact (mul_le_mul_right (by exact_mod_cast h) _).trans le_self_add
      rw [Nat.cast_succ,mul_add_one] at this
      exact absurd (this.trans_lt hu) (not_lt.mpr (by gcongr))
  have up : ∀ (m m' n : ℕ) (r r' s : O), r < ω^w → r' < ω^w → s < ω^w → (m' < m ∨ m' = m ∧ r' < r) →
      ω^w*((m'+n : ℕ):O)+hsum r' s < ω^w*((m+n : ℕ):O)+hsum r s := by
    intro m m' n r r' s _ hr' hs h
    rcases h with h|⟨rfl,h⟩
    · calc _ < ω^w*((m'+n : ℕ):O)+ω^w := by gcongr; exact cl _ _ hr' hs
        _ = ω^w*((m'+n+1 : ℕ):O) := by rw [Nat.cast_succ (m'+n),mul_add_one]
        _ ≤ ω^w*((m+n : ℕ):O) := mul_le_mul_right (by exact_mod_cast (by omega)) _
        _ ≤ _ := le_self_add
    · gcongr; exact hsum_left h
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  intro y
  induction y using WellFoundedLT.induction with
  | ind y jh =>
    intro m n r s hr hs ex ey
    refine hsum_le_iff.mpr ⟨fun u l => ?_,fun v l => ?_⟩
    · obtain ⟨m',r',h',e,c⟩ := lower m r u hr (ex ▸ l)
      exact (ih u l y m' n r' s h' hs e ey).trans_lt (up m m' n r r' s hr h' hs c)
    · obtain ⟨n',s',h',e,c⟩ := lower n s v hs (ey ▸ l)
      have := up n n' m s s' r hs h' hr c
      rw [hsum_comm s' r,hsum_comm s r,Nat.add_comm n' m,Nat.add_comm n m] at this
      exact (jh v l m n' r s' hr h' ex e).trans_lt this

/-- **The ordinals below a power of ω are closed under the natural sum.** -/
theorem hsum_pow (e : O) : ∀ x y : O, x < ω^e → y < ω^e → hsum x y < ω^e := by
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro x y hx hy
    by_cases z : e = 0
    · subst z
      rw [opow_zero,Order.lt_one_iff] at hx hy ⊢
      subst hx hy; exact hsum_zero 0
    obtain ⟨c,hc,m,hm⟩ := (lt_omega0_opow z).mp hx
    obtain ⟨d,hd,n,hn⟩ := (lt_omega0_opow z).mp hy
    have g : max c d < e := max_lt hc hd
    have p1 := hm.trans_le (mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_left c d)) (m:O))
    have p2 := hn.trans_le (mul_le_mul_left (opow_le_opow_right omega0_pos (le_max_right c d)) (n:O))
    have q := hsum_digits (ih _ g) _ _ m n 0 0 (Ordinal.opow_pos _ omega0_pos) (Ordinal.opow_pos _ omega0_pos) rfl rfl
    rw [hsum_zero,add_zero,add_zero,add_zero] at q
    refine ((hsum_mono p1.le p2.le).trans q).trans_lt ?_
    exact (lt_omega0_opow z).mpr ⟨max c d,g,m+n+1,mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_succ_self _) (Ordinal.opow_pos _ omega0_pos)⟩

instance : LeftCommutative hsum := ⟨fun a b c => by rw [← hsum_assoc,hsum_comm a b,hsum_assoc]⟩

/-- **The natural sum of finitely many ordinals.** -/
noncomputable def msum (s : Multiset O) : O := s.foldr hsum 0

theorem msum_zero : msum 0 = 0 := rfl
theorem msum_cons (x : O) (s : Multiset O) : msum (x ::ₘ s) = hsum x (msum s) := Multiset.foldr_cons _ _ _ _
theorem msum_one (x : O) : msum {x} = x := by rw [← Multiset.cons_zero,msum_cons,msum_zero,hsum_zero]
theorem msum_add (s t : Multiset O) : msum (s+t) = hsum (msum s) (msum t) := by
  induction s using Multiset.induction with
  | empty => rw [zero_add,msum_zero,zero_hsum]
  | cons x s ih => rw [Multiset.cons_add,msum_cons,msum_cons,ih,hsum_assoc]

/-- Below a power of ω: finitely many summands below it. -/
theorem msum_lt_pow (e : O) (s : Multiset O) (h : ∀ x ∈ s, x < ω^e) : msum s < ω^e := by
  induction s using Multiset.induction with
  | empty => exact Ordinal.opow_pos _ omega0_pos
  | cons x s ih =>
    rw [msum_cons]
    exact hsum_pow e _ _ (h x (Multiset.mem_cons_self _ _)) (ih fun y m => h y (Multiset.mem_cons_of_mem m))

theorem replicate_ge (x : O) (n : ℕ) : x*(n:O) ≤ msum (Multiset.replicate n x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Multiset.replicate_succ,msum_cons,hsum_comm,Nat.cast_succ,mul_add_one]
    refine (add_le_add_left ih x).trans ?_
    have : ∀ y z : O, y+z ≤ hsum y z := by
      intro y z
      induction z using WellFoundedLT.induction with
      | ind z jh =>
        refine le_of_forall_lt fun c l => ?_
        rcases lt_or_ge c y with g|g
        · exact g.trans_le ((hsum_zero y).symm.le.trans (hsum_mono le_rfl zero_le))
        · obtain ⟨d,rfl⟩ := exists_add_of_le g
          have l := (add_lt_add_iff_left y).mp l
          exact (jh d l).trans_lt (hsum_right l)
    exact this _ _
/-! ## Ranks of relations -/
universe u₁
variable {S T : Type}

/-- **How a rank is found.** `f` falls at every step from a point of `C`, the steps stay in `C`, and below `f p` every ordinal is reached by one step. Then `f` is the rank:
the supremum of the successors of the ranks after one step (`Acc.rank_eq`). -/
theorem rank_of {r : S → S → Prop} {C : S → Prop} {f : S → O} (cl : ∀ {p q}, C p → r q p → C q) (lt : ∀ {p q}, C p → r q p → f q < f p)
    (co : ∀ {p z}, C p → z < f p → ∃ q, r q p ∧ z ≤ f q) (p : S) (h : C p) : ∃ a : Acc r p, a.rank = f p := by
  have key : ∀ x p, C p → f p = x → ∃ a : Acc r p, a.rank = f p := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro p h e
      have g : ∀ q, r q p → ∃ a : Acc r q, a.rank = f q := fun q s => ih (f q) (e ▸ lt h s) q (cl h s) rfl
      have a : Acc r p := ⟨p,fun q s => (g q s).1⟩
      refine ⟨a,le_antisymm ?_ (le_of_forall_lt fun z l => ?_)⟩
      · rw [a.rank_eq]
        refine Ordinal.iSup_le fun ⟨q,s⟩ => Order.succ_le_of_lt ?_
        obtain ⟨b,k⟩ := g q s
        exact k.trans_lt (lt h s)
      · obtain ⟨q,s,l⟩ := co h l
        obtain ⟨b,k⟩ := g q s
        exact (l.trans k.symm.le).trans_lt (Acc.rank_lt_of_rel a s)
  exact key _ p h rfl

/-- The rank by calls has the two properties of `rank_of`, on the accessible points. -/
noncomputable def accR (r : S → S → Prop) (p : S) : O := open Classical in if h : Acc r p then h.rank else 0
theorem accR_eq {r : S → S → Prop} (h : Acc r p) : accR r p = h.rank := dif_pos h
theorem accR_lt {r : S → S → Prop} (h : Acc r p) (s : r q p) : accR r q < accR r p := by
  rw [accR_eq h,accR_eq (h.inv s)]; exact Acc.rank_lt_of_rel h s
theorem accR_co {r : S → S → Prop} (h : Acc r p) (l : z < accR r p) : ∃ q, r q p ∧ z ≤ accR r q := by
  rw [accR_eq h,h.rank_eq] at l
  obtain ⟨⟨q,s⟩,l⟩ := Ordinal.lt_iSup_iff.mp l
  exact ⟨q,s,by rw [accR_eq (h.inv s)]; exact Order.lt_succ_iff.mp l⟩

/-- **One step of a pair**: one step of the left or of the right component. -/
inductive PairR (r : S → S → Prop) (s : T → T → Prop) : S × T → S × T → Prop
  | left {p p' : S} (q : T) : r p' p → PairR r s (p',q) (p,q)
  | right (p : S) {q q' : T} : s q' q → PairR r s (p,q') (p,q)

/-- **One step of a list**: one step of one entry. -/
inductive ListR (r : S → S → Prop) : List S → List S → Prop
  | mk (a : List S) {p q : S} (b : List S) : r q p → ListR r (a++q::b) (a++p::b)

/-- **One step of a multiset**: `p` is taken away, and finitely many points are put back, each of them one step below `p`; repetitions are allowed. -/
inductive CutR (r : S → S → Prop) : Multiset S → Multiset S → Prop
  | mk {p : S} (k m : Multiset S) : (∀ q ∈ k, r q p) → CutR r (k+m) (p ::ₘ m)

/-- The hypotheses of `rank_of` as one statement: `f` is the rank by calls on `C`. -/
structure IsRk (r : S → S → Prop) (C : S → Prop) (f : S → O) : Prop where
  cl : ∀ {p q}, C p → r q p → C q
  lt : ∀ {p q}, C p → r q p → f q < f p
  co : ∀ {p z}, C p → z < f p → ∃ q, r q p ∧ z ≤ f q

theorem IsRk.rank {r : S → S → Prop} {C : S → Prop} {f : S → O} (h : IsRk r C f) (p : S) (c : C p) : ∃ a : Acc r p, a.rank = f p := rank_of (r:=r) (C:=C) (f:=f) (fun a b => h.cl a b) (fun a b => h.lt a b) (fun a b => h.co a b) p c
theorem isRk_acc (r : S → S → Prop) : IsRk r (Acc r) (accR r) := ⟨fun h s => h.inv s,accR_lt,accR_co⟩

section
variable {r : S → S → Prop} {s : T → T → Prop} {C : S → Prop} {D : T → Prop} {f : S → O} {g : T → O}

/-- **The rank of a pair is the natural sum of the ranks.** -/
theorem IsRk.pair (h : IsRk r C f) (k : IsRk s D g) : IsRk (PairR r s) (fun p => C p.1 ∧ D p.2) (fun p => hsum (f p.1) (g p.2)) where
  cl := by rintro _ _ ⟨a,b⟩ (⟨_,e⟩|⟨_,e⟩); exacts [⟨h.cl a e,b⟩,⟨a,k.cl b e⟩]
  lt := by rintro _ _ ⟨a,b⟩ (⟨_,e⟩|⟨_,e⟩); exacts [hsum_left (h.lt a e),hsum_right (k.lt b e)]
  co := by
    rintro ⟨p,q⟩ z ⟨a,b⟩ l
    rcases lt_hsum.mp l with ⟨u,l,e⟩|⟨u,l,e⟩
    · obtain ⟨p',c,i⟩ := h.co a l
      exact ⟨(p',q),.left q c,e.trans (hsum_mono i le_rfl)⟩
    · obtain ⟨q',c,i⟩ := k.co b l
      exact ⟨(p,q'),.right p c,e.trans (hsum_mono le_rfl i)⟩

/-- The natural sum of the values of `f`. -/
noncomputable def fsum (f : S → O) (l : List S) : O := msum (Multiset.map f (l : Multiset S))
theorem fsum_nil : fsum f [] = 0 := rfl
theorem fsum_cons (p : S) (l : List S) : fsum f (p::l) = hsum (f p) (fsum f l) := by
  rw [fsum,← Multiset.cons_coe,Multiset.map_cons,msum_cons]; rfl
theorem fsum_mid (a : List S) (p : S) (b : List S) : fsum f (a++p::b) = hsum (f p) (fsum f (a++b)) := by
  rw [← fsum_cons]; unfold fsum
  rw [Multiset.coe_eq_coe.mpr List.perm_middle]

theorem lt_fsum : ∀ {l : List S}, z < fsum f l → ∃ a p b, l = a++p::b ∧ ∃ u < f p, z ≤ hsum u (fsum f (a++b)) := by
  intro l
  induction l generalizing z with
  | nil => intro l; exact absurd l (not_lt.mpr zero_le)
  | cons p l ih =>
    intro h
    rw [fsum_cons] at h
    rcases lt_hsum.mp h with ⟨u,h,e⟩|⟨v,h,e⟩
    · exact ⟨[],p,l,rfl,u,h,e⟩
    · obtain ⟨a,q,b,rfl,u,i,j⟩ := ih h
      refine ⟨p::a,q,b,rfl,u,i,e.trans ((hsum_mono le_rfl j).trans ?_)⟩
      rw [List.cons_append,fsum_cons,← hsum_assoc,hsum_comm _ u,hsum_assoc]

/-- **The rank of a finite list is the natural sum of the ranks.** -/
theorem IsRk.list (h : IsRk r C f) : IsRk (ListR r) (fun l => ∀ p ∈ l, C p) (fsum f) where
  cl := by
    rintro _ _ a ⟨x,y,e⟩ q m
    rcases List.mem_append.mp m with m|m
    · exact a _ (List.mem_append_left _ m)
    · rcases List.mem_cons.mp m with rfl|m
      · exact h.cl (a _ (by simp)) e
      · exact a _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  lt := by
    rintro _ _ a ⟨x,y,e⟩
    rw [fsum_mid,fsum_mid]; exact hsum_left (h.lt (a _ (by simp)) e)
  co := by
    intro l z a i
    obtain ⟨x,p,y,rfl,u,j,e⟩ := lt_fsum i
    obtain ⟨q,c,i⟩ := h.co (a p (by simp)) j
    exact ⟨_,.mk x y c,by rw [fsum_mid]; exact e.trans (hsum_mono i le_rfl)⟩

/-- The natural sum of the powers `ω^(f p)`. -/
noncomputable def psum (f : S → O) (m : Multiset S) : O := msum (m.map fun p => ω^f p)
theorem psum_cons (p : S) (m : Multiset S) : psum f (p ::ₘ m) = hsum (ω^f p) (psum f m) := by rw [psum,Multiset.map_cons,msum_cons]; rfl
theorem psum_add (k m : Multiset S) : psum f (k+m) = hsum (psum f k) (psum f m) := by rw [psum,Multiset.map_add,msum_add]; rfl

theorem lt_psum {m : Multiset S} : z < psum f m → ∃ p n, m = p ::ₘ n ∧ ∃ u < ω^f p, z ≤ hsum u (psum f n) := by
  induction m using Multiset.induction generalizing z with
  | empty => intro l; exact absurd l (not_lt.mpr zero_le)
  | cons p m ih =>
    intro h
    rw [psum_cons] at h
    rcases lt_hsum.mp h with ⟨u,h,e⟩|⟨v,h,e⟩
    · exact ⟨p,m,rfl,u,h,e⟩
    · obtain ⟨q,n,rfl,u,i,j⟩ := ih h
      refine ⟨q,p ::ₘ n,Multiset.cons_swap _ _ _,u,i,e.trans ((hsum_mono le_rfl j).trans ?_)⟩
      rw [psum_cons,← hsum_assoc,hsum_comm _ u,hsum_assoc]

/-- **The rank of a multiset, if a point is replaced by finitely many points below it, is the natural sum of the powers `ω^rank`.** -/
theorem IsRk.cut (h : IsRk r C f) : IsRk (CutR r) (fun m => ∀ p ∈ m, C p) (psum f) where
  cl := by
    rintro _ _ a ⟨k,m,e⟩ q i
    rcases Multiset.mem_add.mp i with i|i
    · exact h.cl (a _ (Multiset.mem_cons_self _ _)) (e q i)
    · exact a _ (Multiset.mem_cons_of_mem i)
  lt := by
    rintro _ _ a ⟨k,m,e⟩
    rw [psum_add,psum_cons]
    refine hsum_left (msum_lt_pow _ _ fun x i => ?_)
    obtain ⟨q,j,rfl⟩ := Multiset.mem_map.mp i
    exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (h.lt (a _ (Multiset.mem_cons_self _ _)) (e q j))
  co := by
    intro m z a i
    obtain ⟨p,n,rfl,u,j,e⟩ := lt_psum i
    have cp := a p (Multiset.mem_cons_self _ _)
    suffices ∃ k : Multiset S, (∀ q ∈ k, r q p) ∧ u ≤ psum f k by
      obtain ⟨k,b,l⟩ := this
      exact ⟨_,.mk k n b,by rw [psum_add]; exact e.trans (hsum_mono l le_rfl)⟩
    by_cases z0 : f p = 0
    · rw [z0,opow_zero,Order.lt_one_iff] at j
      exact ⟨0,by simp,by rw [j]; exact zero_le⟩
    obtain ⟨c,l,n,b⟩ := (lt_omega0_opow z0).mp j
    obtain ⟨q,s,l⟩ := h.co cp l
    refine ⟨Multiset.replicate n q,fun x i => by rw [Multiset.eq_of_mem_replicate i]; exact s,?_⟩
    rw [psum,Multiset.map_replicate]
    exact (b.le.trans (mul_le_mul_left (opow_le_opow_right omega0_pos l) _)).trans (replicate_ge _ _)
end
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
