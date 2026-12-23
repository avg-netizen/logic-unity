import LogicUnity.CrossRepo.RoadCrossRootOpsRunName
import LogicUnity.CrossRepo.RoadCrossRootOpsNsum
import LogicUnity.CrossRepo.RoadCrossRootOpsHardy

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

variable {P Q : Pat} {i j : ℕ}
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

/-! ## Tapes -/

/-- **A call that lowers the rank**: rules 2 and 5 as long as they apply, then rule 3, or rule 4 with any number `n`. -/
def CallS (Q P : Pat) : Prop := ∃ k i, (Raw.case (tie k P) = .successor ∨ Raw.case (tie k P) = .limit) ∧ rawStep (tie k P) i = some Q

/-- **A walk that lowers the rank**: any number of calls, by any rules, to a tape of smaller rank. -/
def DropS (Q P : Pat) : Prop := Reaches P Q ∧ ∃ x y, HasRankRaw P x ∧ HasRankRaw Q y ∧ y < x

/-- The rank of a tape as a function; 0 if there is none. -/
noncomputable def rkT (P : Pat) : O := open Classical in if h : Ranked P then h.choose else 0
theorem rkT_eq (r : HasRankRaw P x) : rkT P = x := by
  have h : Ranked P := ⟨x,r⟩
  rw [rkT,dif_pos h]; exact hasRankRaw_unique h.choose_spec r
theorem rkT_spec (h : Ranked P) : HasRankRaw P (rkT P) := by obtain ⟨x,r⟩ := h; rwa [rkT_eq r]

theorem tie_rank : ∀ (k : ℕ) {P : Pat}, HasRankRaw P x → HasRankRaw (tie k P) x ∧ Reaches P (tie k P) := by
  intro k
  induction k with
  | zero => exact fun r => ⟨r,.refl _⟩
  | succ k ih =>
    intro P r
    have h : HasRankRaw (tie1 P) x ∧ Reaches P (tie1 P) := by
      cases r with
      | zero c => have t : tie1 P = P := by simp only [tie1,c]
                  rw [t]; exact ⟨.zero c,.refl _⟩
      | del c r => have t : tie1 P = P.dropLast := by simp only [tie1,c]
                   rw [t]; exact ⟨r,.call ⟨0,by simp [rawStep,c]⟩⟩
      | succ c r => have t : tie1 P = P := by simp only [tie1,c]
                    rw [t]; exact ⟨.succ c r,.refl _⟩
      | lim f q c e r => have t : tie1 P = P := by simp only [tie1,c]
                         rw [t]; exact ⟨.lim f q c e r,.refl _⟩
      | @trans _ q _ c m r => have t : tie1 P = q := by simp only [tie1,c,m,Option.getD_some]
                              rw [t]; exact ⟨r,.call ⟨0,by simp [rawStep,c,m]⟩⟩
    obtain ⟨a,b⟩ := ih h.1
    exact ⟨a,h.2.trans b⟩

theorem CallS.path (h : CallS Q P) (r : Ranked P) : Reaches P Q := by
  obtain ⟨k,i,-,e⟩ := h; obtain ⟨x,r⟩ := r
  exact (tie_rank k r).2.trans (.call ⟨i,e⟩)

/-- **In the cones of roots: the rank by calls that lower the rank is the rank.** -/
theorem call_rk : IsRk CallS Root rkT where
  cl := fun h s => h.reached (s.path h.ranked)
  lt := by
    rintro P Q h ⟨k,i,c,e⟩
    obtain ⟨x,r⟩ := h.ranked
    obtain ⟨rk,w⟩ := tie_rank k r
    obtain ⟨y,s⟩ := ((h.reached w).child e).ranked
    rw [rkT_eq r,rkT_eq s]
    exact ((h.reached w).strict_iff e rk s).mpr (by rcases c with c|c <;> rw [c] <;> decide)
  co := by
    intro P z h l
    obtain ⟨x,r⟩ := h.ranked
    rw [rkT_eq r] at l
    obtain ⟨k,⟨c1,c2⟩,w,q⟩ := tie_stop r
    cases c : Raw.case (tie k P) with
    | M => exact absurd c c1
    | del => exact absurd c c2
    | zero => cases q with
      | zero _ => exact absurd l (not_lt.mpr zero_le)
      | del h _ | succ h _ | trans h _ _ | lim _ _ h _ _ => rw [c] at h; cases h
    | successor => cases q with
      | @succ _ a _ s => exact ⟨(tie k P).dropLast,⟨k,0,.inl c,by simp [rawStep,c]⟩,by rw [rkT_eq s]; exact Order.lt_add_one_iff.mp l⟩
      | zero h | del h _ | trans h _ _ | lim _ _ h _ _ => rw [c] at h; cases h
    | limit =>
      obtain ⟨n,A,a,e,ra,l⟩ := calls_sup c q l
      exact ⟨A,⟨k,n,.inr c,e⟩,by rw [rkT_eq ra]; exact l.le⟩

/-- **For every ranked tape: the rank by walks that lower the rank is the rank.** -/
theorem drop_rk : IsRk DropS Ranked rkT where
  cl := fun _ s => by obtain ⟨-,x,y,-,q,-⟩ := s; exact ⟨y,q⟩
  lt := fun _ s => by obtain ⟨-,x,y,p,q,l⟩ := s; rwa [rkT_eq p,rkT_eq q]
  co := by
    have key : ∀ {P : Pat} {x : O}, HasRankRaw P x → ∀ z < x, ∃ Q y, Reaches P Q ∧ HasRankRaw Q y ∧ z ≤ y ∧ y < x := by
      intro P x r
      induction r with
      | zero _ => exact fun z l => absurd l (not_lt.mpr zero_le)
      | @del p _ c d ih => intro z l; obtain ⟨Q,y,w,h⟩ := ih z l; exact ⟨Q,y,(Reaches.call ⟨0,by simp [rawStep,c]⟩).trans w,h⟩
      | @succ p a c d ih => exact fun z l => ⟨_,a,.call ⟨0,by simp [rawStep,c]⟩,d,Order.lt_add_one_iff.mp l,Order.lt_add_one_iff.mpr le_rfl⟩
      | @lim p f q c m s ih =>
        intro z l
        obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l
        have w : Reaches p (q n) := .call ⟨n,by simp only [rawStep,c]; exact m n⟩
        rcases (Ordinal.le_iSup f n).lt_or_eq with g|g
        · exact ⟨_,_,w,s n,h.le,g⟩
        · obtain ⟨Q,y,v,a,b,d⟩ := ih n z h
          exact ⟨Q,y,w.trans v,a,b,g ▸ d⟩
      | @trans p q _ c m d ih => intro z l; obtain ⟨Q,y,w,h⟩ := ih z l; exact ⟨Q,y,(Reaches.call ⟨0,by simp [rawStep,c,m]⟩).trans w,h⟩
    intro P z h l
    obtain ⟨x,r⟩ := h
    rw [rkT_eq r] at l
    obtain ⟨Q,y,w,q,a,b⟩ := key r z l
    exact ⟨Q,⟨w,x,y,r,q,b⟩,by rwa [rkT_eq q]⟩

/-- **Two tapes, all rules, every `n`.** Rules 2 and 5 count as steps here, so the rank of one tape by these steps is `accR`, not `HasRankRaw`. -/
theorem pair_all (p : Ranked P) (q : Ranked Q) :
    ∃ h : Acc (PairR (StepR rawStep) (StepR rawStep)) (P,Q), h.rank = hsum (accR (StepR rawStep) P) (accR (StepR rawStep) Q) := by
  obtain ⟨x,p⟩ := p; obtain ⟨y,q⟩ := q
  exact ((isRk_acc _).pair (isRk_acc _)).rank (P,Q) ⟨raw_calls_accessible p,raw_calls_accessible q⟩

/-- **Two tapes in cones of roots, calls that lower the rank: the rank of the pair is the natural sum of the ranks.** -/
theorem pair_call (p : Root P) (q : Root Q) (r : HasRankRaw P x) (s : HasRankRaw Q y) : ∃ h : Acc (PairR CallS CallS) (P,Q), h.rank = hsum x y := by
  obtain ⟨h,e⟩ := (call_rk.pair call_rk).rank (P,Q) ⟨p,q⟩
  exact ⟨h,by rw [e]; simp only [rkT_eq r,rkT_eq s]⟩

/-- **Any two ranked tapes, walks that lower the rank.** -/
theorem pair_drop (r : HasRankRaw P x) (s : HasRankRaw Q y) : ∃ h : Acc (PairR DropS DropS) (P,Q), h.rank = hsum x y := by
  obtain ⟨h,e⟩ := (drop_rk.pair drop_rk).rank (P,Q) ⟨⟨x,r⟩,⟨y,s⟩⟩
  exact ⟨h,by rw [e]; simp only [rkT_eq r,rkT_eq s]⟩

/-- **Finite lists of tapes in cones of roots.** -/
theorem list_call (l : List Pat) (h : ∀ P ∈ l, Root P) : ∃ a : Acc (ListR CallS) l, a.rank = fsum rkT l := call_rk.list.rank l h
theorem list_drop (l : List Pat) (h : ∀ P ∈ l, Ranked P) : ∃ a : Acc (ListR DropS) l, a.rank = fsum rkT l := drop_rk.list.rank l h
/-- All rules as steps. -/
theorem list_all (l : List Pat) (h : ∀ P ∈ l, Ranked P) : ∃ a : Acc (ListR (StepR rawStep)) l, a.rank = fsum (accR (StepR rawStep)) l :=
  (isRk_acc _).list.rank l fun P m => by obtain ⟨x,r⟩ := h P m; exact raw_calls_accessible r

/-- **Multisets of tapes in cones of roots**: a tape is replaced by finitely many of its calls. The rank is the natural sum of the `ω^rank`. -/
theorem cut_call (m : Multiset Pat) (h : ∀ P ∈ m, Root P) : ∃ a : Acc (CutR CallS) m, a.rank = psum rkT m := call_rk.cut.rank m h
theorem cut_drop (m : Multiset Pat) (h : ∀ P ∈ m, Ranked P) : ∃ a : Acc (CutR DropS) m, a.rank = psum rkT m := drop_rk.cut.rank m h
theorem cut_all (m : Multiset Pat) (h : ∀ P ∈ m, Ranked P) : ∃ a : Acc (CutR (StepR rawStep)) m, a.rank = psum (accR (StepR rawStep)) m :=
  (isRk_acc _).cut.rank m fun P m => by obtain ⟨x,r⟩ := h P m; exact raw_calls_accessible r
/-- One tape. -/
theorem cut_one (h : Root P) (r : HasRankRaw P x) : ∃ a : Acc (CutR CallS) {P}, a.rank = ω^x := by
  obtain ⟨a,e⟩ := cut_call {P} fun Q m => by rw [Multiset.mem_singleton.mp m]; exact h
  exact ⟨a,by rw [e,psum,Multiset.map_singleton,msum_one,rkT_eq r]⟩

/-- **All rules count more**: the rank is at most the rank by all steps. -/
theorem rk_le_all (r : HasRankRaw P x) : x ≤ accR (StepR rawStep) P := by
  induction r with
  | zero _ => exact zero_le
  | del c r ih => exact ih.trans (accR_lt (raw_calls_accessible (.del c r)) ⟨0,by simp [rawStep,c]⟩).le
  | succ c r ih => exact Order.add_one_le_iff.mpr (ih.trans_lt (accR_lt (raw_calls_accessible (.succ c r)) ⟨0,by simp [rawStep,c]⟩))
  | lim f q c m s ih => exact Ordinal.iSup_le fun n => (ih n).trans (accR_lt (raw_calls_accessible (.lim f q c m s)) ⟨n,by simp only [rawStep,c]; exact m n⟩).le
  | trans c m r ih => exact ih.trans (accR_lt (raw_calls_accessible (.trans c m r)) ⟨0,by simp [rawStep,c,m]⟩).le

/-! ## Names -/

namespace CNam
/-- The natural sum of a list of names. -/
def nsumL (l : List CNam) : CNam := l.foldr nsum 0
theorem ord_nsumL (l : List CNam) : (nsumL l).ord = fsum ord l := by
  induction l with
  | nil => exact ord_zero
  | cons a l ih => rw [nsumL,List.foldr_cons,ord_nsum,← nsumL,ih,fsum_cons]
end CNam
open CNam

/-- **Two tapes of the chain cones: the rank of the pair is the name `nsum`**, and `tapeC` of it is one tape with this rank. -/
theorem pair_name {a b : CNam} (p : Reaches (family epsStep i) P) (q : Reaches (family epsStep j) Q) (r : HasRankRaw P a.ord) (s : HasRankRaw Q b.ord) :
    ∃ h : Acc (PairR CallS CallS) (P,Q), h.rank = (nsum a b).ord ∧ HasRankRaw (tapeC (nsum a b)) h.rank := by
  obtain ⟨h,e⟩ := pair_call ((rootAt epsilon_jump i).1.reached p) ((rootAt epsilon_jump j).1.reached q) r s
  rw [← ord_nsum] at e
  exact ⟨h,e,by rw [e]; exact tapeC_rank _⟩

/-- **Multisets of tapes with ranks below the height**: the rank of the multiset is the rank of one tape of `OrdK`. The name exists; no program is given for it. -/
theorem cut_name (m : Multiset Pat) (h : ∀ P ∈ m, Root P ∧ rkT P < height εF) :
    ∃ (a : Acc (CutR CallS) m) (u : CNam), a.rank = u.ord ∧ HasRankRaw (tapeC u) a.rank := by
  obtain ⟨a,e⟩ := cut_call m fun P i => (h P i).1
  have l : psum rkT m < height εF := by
    rw [← height_pow]
    refine msum_lt_pow _ _ fun x i => ?_
    obtain ⟨P,w,rfl⟩ := Multiset.mem_map.mp i
    exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (h P w).2
  obtain ⟨u,hu⟩ := ord_onto l
  exact ⟨a,u,by rw [e,hu],by rw [e,← hu]; exact tapeC_rank u⟩

/-- **With finite ranks it is computed**: a tape of rank `k` counts `ω^k`. -/
theorem cut_powW (l : List (Pat × ℕ)) (h : ∀ p ∈ l, Root p.1 ∧ HasRankRaw p.1 (p.2 : O)) :
    ∃ a : Acc (CutR CallS) ((l.map Prod.fst : List Pat) : Multiset Pat), a.rank = (nsumL (l.map fun p => powW p.2)).ord := by
  obtain ⟨a,e⟩ := cut_call ((l.map Prod.fst : List Pat) : Multiset Pat) fun P m => by
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp m); exact (h p i).1
  refine ⟨a,e.trans ?_⟩
  rw [ord_nsumL,psum,fsum,Multiset.map_coe,Multiset.map_coe,List.map_map,List.map_map]
  congr 2
  refine List.map_congr_left fun p i => ?_
  simp only [Function.comp,rkT_eq (h p i).2,ord_powW,opow_natCast]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
