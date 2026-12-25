import LogicUnity.CrossRepo.RoadDisplayWidth

/-!
# What the proof of `ranked_of_display` uses

Notation: `first v k` is the list `v 0, …, v (k-1)`; a *shape* is a pair (length, step).

* `Weak S R v` (one system, one sequence): the first `k` points are a fact at step `l` for every
  shape `(k,l)` in `R`, and for every finite set `Y` below `v 0` there is a point `y` between `Y`
  and `v 0` such that the facts of shape in `R` stay facts when `v 0, v 1, …` move to
  `y, v 0, …` and `Y` is fixed.  No fact outside `R` and no order of the points `v` is asked for.
* `weak_of_fact`: one fact on `m + 1` points at step 1 gives this motion for all shapes of length
  at most `m`.
* `Weak.long`: it gives, for every `N`, a list of `N` points below `v 0` on which all shapes of
  `R` are facts.
* `cert_of_long`: such a list certifies every valid tape with at most `N - 2` rows whose shapes
  are in `R`.
* `HasDisplay n → HasWeak n → HasLong n → HasCert n → WidthRanked n` (the first for `n ≥ 2`).
* `weak_four`, `long_four`: at width four the axioms on completion and on limit rows are empty,
  so only reflection is left.
-/

namespace LogicUnity.CrossRepo.DisplayWidth
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RawBLPWellFormed RawCallOrder RawMacroLeaves ReflectionCertificates ReflectionCompletion
open LogicUnity.CrossRepo.BOPath.Interval
open JointPinsFullDemandReduction
private abbrev O := Ordinal.{0}

variable {Ω : Type*} [LinearOrder Ω] {S : Sys Ω} {R Q : ℕ → ℕ → Prop} {v : ℕ → Ω}
variable {n m k l N : ℕ} {P : Pat}

/-- The first `k` points. -/
def first (v : ℕ → Ω) (k : ℕ) : List Ω := (List.range k).map v

omit [LinearOrder Ω] in
@[simp] theorem first_length : (first v k).length = k := by simp [first]

structure Weak (S : Sys Ω) (R : ℕ → ℕ → Prop) (v : ℕ → Ω) : Prop where
  short : ∀ k l, R k l → S.Fact (first v k) l
  shift : ∀ Y : Finset Ω, (∀ z ∈ Y, z < v 0) → ∃ y, (∀ z ∈ Y, z < y) ∧ y < v 0 ∧
    ∀ (B : List Ω) (k l : ℕ), B.Pairwise (· < ·) → (∀ b ∈ B, b ∈ Y) → R (B.length + (k+1)) l →
      S.Fact (B ++ first v (k+1)) l → S.Fact (B ++ y :: first v k) l

theorem Weak.mono (h : Weak S R v) (sub : ∀ k l, Q k l → R k l) : Weak S Q v :=
  ⟨fun k l q => h.short k l (sub k l q), fun Y lo => by
    obtain ⟨y,a,b,c⟩ := h.shift Y lo
    exact ⟨y,a,b,fun B k l p i q => c B k l p i (sub _ _ q)⟩⟩

/-- One fact on `m + 1` points at step 1 gives the motion for all shapes of length `≤ m`. -/
theorem weak_of_fact (hm : 2 ≤ m) (inc : ∀ i j, i < j → j ≤ m → v i < v j)
    (full : S.Fact (first v (m+1)) 1) (short : ∀ k l, R k l → k ≤ m ∧ S.Fact (first v k) l) :
    Weak S R v := by
  classical
  refine ⟨fun k l r => (short k l r).2, fun Y lo => ?_⟩
  have full' : S.Fact (first v m ++ [v m]) 1 := by
    simpa only [first, List.range_succ, List.map_append, List.map_singleton] using full
  let F : Finset Ω := Y ∪ (first v m).toFinset
  have memv : ∀ i, i < m → v i ∈ F := fun i hi =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have ge0 : ∀ i, i ≤ m → v 0 ≤ v i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | p
    · exact le_rfl
    · exact (inc _ _ p hi).le
  have below : ∀ y ∈ F, y < v m := by
    intro y hy
    rcases Finset.mem_union.mp hy with h | h
    · exact (lo y h).trans (inc _ _ (by omega) le_rfl)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact inc _ _ (List.mem_range.mp hi) le_rfl
  obtain ⟨h, mono, fix, pin, keep⟩ := S.reflect _ _ _ full' F below
  have fixy : ∀ y ∈ Y, h y = y := fun y hy => fix y (Finset.mem_union_left _ hy) (by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact (lo y hy).trans_le (ge0 i (List.mem_range.mp hi).le))
  have shift : ∀ i, i+1 < m → h (v (i+1)) = v i := fun i hi =>
    pin i _ _ (by simp [first, show i < m by omega]) (by simp [first, hi]) (memv _ hi)
  refine ⟨h (v 0), fun z hz => ?_, ?_, ?_⟩
  · have := mono _ (Finset.mem_union_left _ hz) _ (memv 0 (by omega)) (lo z hz)
    rwa [fixy z hz] at this
  · have := mono _ (memv 0 (by omega)) _ (memv 1 (by omega)) (inc _ _ one_pos (by omega))
    rwa [shift 0 (by omega)] at this
  · intro B k l _ sub r f
    have len := (short _ _ r).1
    have inF : ∀ y ∈ B ++ first v (k+1), y ∈ F := by
      intro y hy
      rcases List.mem_append.mp hy with h1 | h1
      · exact Finset.mem_union_left _ (sub y h1)
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
        exact memv i (by have := List.mem_range.mp hi; omega)
    have img := keep _ _ f inF
    have e : (B ++ first v (k+1)).map h = B ++ h (v 0) :: first v k := by
      rw [List.map_append, List.map_congr_left (fun c hc => fixy c (sub c hc)), List.map_id']
      congr 1
      simp only [first, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq, true_and]
      refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.mp hi
      exact shift i (by omega)
    rwa [e] at img

/-- All increasing lists from `ys` with a shape in `R` are facts. -/
def Full (S : Sys Ω) (R : ℕ → ℕ → Prop) (ys : List Ω) : Prop :=
  ys.Pairwise (· < ·) ∧ ∀ (B : List Ω) (l : ℕ), B.Pairwise (· < ·) → (∀ b ∈ B, b ∈ ys) →
    R B.length l → S.Fact B l

/-- The invariant: lists from `ys` followed by first points. -/
def Inv (S : Sys Ω) (R : ℕ → ℕ → Prop) (v : ℕ → Ω) (ys : List Ω) : Prop :=
  ∀ (B : List Ω) (k l : ℕ), B.Pairwise (· < ·) → (∀ b ∈ B, b ∈ ys) → R (B.length + k) l →
    S.Fact (B ++ first v k) l

theorem Weak.chain (h : Weak S R v) (N : ℕ) : ∃ ys : List Ω, ys.length = N ∧
    ys.Pairwise (· < ·) ∧ (∀ y ∈ ys, y < v 0) ∧ Inv S R v ys := by
  classical
  induction N with
  | zero =>
    refine ⟨[], rfl, .nil, by simp, fun B k l _ sub r => ?_⟩
    have e : B = [] := List.eq_nil_iff_forall_not_mem.mpr fun b hb => by simpa using sub b hb
    subst e
    simpa using h.short k l (by simpa using r)
  | succ N ih =>
    obtain ⟨ys, len, pw, lo, I⟩ := ih
    obtain ⟨y, gt, lt, keep⟩ := h.shift ys.toFinset fun z hz => lo z (List.mem_toFinset.mp hz)
    have gt' : ∀ z ∈ ys, z < y := fun z hz => gt z (List.mem_toFinset.mpr hz)
    refine ⟨ys ++ [y], by simp [len], ?_, ?_, ?_⟩
    · exact List.pairwise_append.mpr ⟨pw, List.pairwise_singleton _ _, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; exact gt' a ha⟩
    · intro z hz
      rcases List.mem_append.mp hz with a | a
      · exact lo z a
      · rw [List.mem_singleton.mp a]; exact lt
    · intro B k l pB sub r
      by_cases hy : y ∈ B
      · obtain ⟨B0, B1, rfl⟩ := List.append_of_mem hy
        have p := List.pairwise_append.mp pB
        have old : ∀ c ∈ B0, c ∈ ys := by
          intro c hc
          rcases List.mem_append.mp (sub c (by simp [hc])) with a | a
          · exact a
          · exact absurd (p.2.2 c hc y (by simp)) (by rw [List.mem_singleton.mp a]; exact lt_irrefl _)
        have e : B1 = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
          have q := (List.pairwise_cons.mp p.2.1).1 c hc
          rcases List.mem_append.mp (sub c (by simp [hc])) with a | a
          · exact lt_asymm q (gt' c a)
          · rw [List.mem_singleton.mp a] at q; exact lt_irrefl _ q
        subst e
        have r' : R (B0.length + (k+1)) l := by
          have : (B0 ++ [y]).length + k = B0.length + (k+1) := by simp; omega
          rwa [this] at r
        have := keep B0 k l p.1 (fun b hb => List.mem_toFinset.mpr (old b hb)) r'
          (I B0 (k+1) l p.1 old r')
        simpa using this
      · refine I B k l pB (fun b hb => ?_) r
        rcases List.mem_append.mp (sub b hb) with a | a
        · exact a
        · exact absurd (List.mem_singleton.mp a ▸ hb) hy

theorem Weak.long (h : Weak S R v) (N : ℕ) :
    ∃ ys : List Ω, ys.length = N ∧ (∀ y ∈ ys, y < v 0) ∧ Full S R ys := by
  obtain ⟨ys, len, pw, lo, I⟩ := h.chain N
  exact ⟨ys, len, lo, pw, fun B l p s r => by simpa [first] using I B 0 l p s (by simpa using r)⟩

/-- A long list certifies the tapes with shapes in `R`. -/
theorem cert_of_long {ys : List Ω} (f : Full S R ys) (len : P.length + 2 ≤ ys.length) (w : Valid P)
    (sh : ∀ r ∈ P, R r.1.length r.2) :
    ∃ θ : ℕ → Ω, Cert S P θ ∧ ∀ i, i < ys.length → θ i ∈ ys := by
  have ne : 0 < ys.length := by omega
  let θ : ℕ → Ω := fun i => ys.getD i (ys[0])
  have val : ∀ i (h : i < ys.length), θ i = ys[i] := fun i h => by simp [θ, h]
  have mem : ∀ i, i < ys.length → θ i ∈ ys := fun i h => by rw [val i h]; exact List.getElem_mem _
  have inc : ∀ i j, i < j → j ≤ P.length + 1 → θ i < θ j := by
    intro i j ij hj
    rw [val i (by omega), val j (by omega)]
    exact List.pairwise_iff_getElem.mp f.1 i j (by omega) (by omega) ij
  refine ⟨θ, ⟨inc, fun r hr => ?_⟩, mem⟩
  obtain ⟨i, j, rfl⟩ := List.getElem_of_mem hr
  have tag := w.rows i j
  have top : ∀ x ∈ P[i].1, x ≤ P.length + 1 := fun x hx => (tag.entry_le hx).trans (by omega)
  refine f.2 _ _ (List.pairwise_map.mpr
    (tag.increasing.imp_of_mem fun {a b} _ hb ab => inc a b ab (top b hb))) ?_ (by simpa using sh _ hr)
  intro b hb
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  exact mem x (by have := top x hx; omega)

/-! ### By width -/

/-- The shapes that occur in valid tapes of width at most `n`. -/
def Legal (n k l : ℕ) : Prop := 3 ≤ k ∧ k ≤ n ∧ StepAllowed k l

/-- The weak display: facts of the legal shapes on the first points, at most `n` of them, and one
fact on `m + 1` points at step 1, `m ≥ n`; completion only as far as certificates need it. -/
def HasWeak (n : ℕ) : Prop := ∃ (S : Sys O) (v : ℕ → O) (m : ℕ), ChainImage S ∧ n ≤ m ∧ 2 ≤ m ∧
  (∀ i j, i < j → j ≤ m → v i < v j) ∧ S.Fact (first v (m+1)) 1 ∧
  ∀ k l, Legal n k l → S.Fact (first v k) l

/-- Lists of every finite length on which all legal shapes of length at most `n` are facts. -/
def HasLong (n : ℕ) : Prop := ∀ N, ∃ (S : Sys O) (ys : List O), ChainImage S ∧ ys.length = N ∧
  Full S (Legal n) ys

theorem HasWeak.mono (h : HasWeak n) (l : k ≤ n) : HasWeak k := by
  obtain ⟨S,v,m,c,a,b,i,f,s⟩ := h
  exact ⟨S,v,m,c,l.trans a,b,i,f,fun p q r => s p q ⟨r.1,r.2.1.trans l,r.2.2⟩⟩

theorem HasLong.mono (h : HasLong n) (l : k ≤ n) : HasLong k := fun N => by
  obtain ⟨S,ys,c,e,p,f⟩ := h N
  exact ⟨S,ys,c,e,p,fun B q a b r => f B q a b ⟨r.1,r.2.1.trans l,r.2.2⟩⟩

theorem HasWeak.long (h : HasWeak n) : HasLong n := fun N => by
  obtain ⟨S,v,m,c,a,b,i,f,s⟩ := h
  obtain ⟨ys,e,_,g⟩ := (weak_of_fact b i f fun k l r => ⟨r.2.1.trans a,s k l r⟩).long N
  exact ⟨S,ys,c,e,g⟩

/-- Every valid tape of width at most `n` has a certificate, each in a system of its own. -/
def HasCert (n : ℕ) : Prop := ∀ P, Valid P → (∀ r ∈ P, r.1.length ≤ n) →
  ∃ (S : Sys O) (θ : ℕ → O), ChainImage S ∧ Cert S P θ

theorem HasLong.cert (h : HasLong n) : HasCert n := by
  intro P w b
  obtain ⟨S,ys,c,e,f⟩ := h (P.length+2)
  obtain ⟨θ,d,_⟩ := cert_of_long f e.ge w fun r hr => by
    obtain ⟨i,j,rfl⟩ := List.getElem_of_mem hr
    exact ⟨(w.rows i j).nontrivial,b _ hr,(w.rows i j).step⟩
  exact ⟨S,θ,c,d⟩

theorem HasCert.ranked (h : HasCert n) : WidthRanked n := by
  intro P w b
  obtain ⟨S,θ,c,d⟩ := h P w b
  exact ranked_of_chainCert S c w d

/-- **Long lists give a rank to every valid tape of width at most `n`.** -/
theorem ranked_of_long (h : HasLong n) : WidthRanked n := h.cert.ranked

/-- **A weak display gives a rank to every valid tape of width at most `n`.** -/
theorem ranked_of_weak (h : HasWeak n) : WidthRanked n := ranked_of_long h.long

theorem legal_bounds (h : Legal n k l) : 0 < l ∧ l < k := by
  obtain ⟨a,-,o|e|b⟩ := h
  · omega
  · omega
  · rcases b.2.2 with h|h <;> omega

/-- A display is a weak display. -/
theorem HasDisplay.weak (h : HasDisplay n) (hn : 2 ≤ n) : HasWeak n := by
  obtain ⟨T,v,d⟩ := h
  exact ⟨T.toSys,RoadRankB.pt v,n,T.chainImage,le_rfl,hn,fun _ _ => RoadRankB.pt_lt d,
    RoadRankB.init_fact d le_rfl one_pos (by omega),
    fun k l r => RoadRankB.init_fact d (r.2.1.trans (Nat.le_succ _)) (legal_bounds r).1 (legal_bounds r).2⟩

/-! ### The converse questions -/

def WeakConverse (n : ℕ) : Prop := WidthRanked n → HasWeak n
def LongConverse (n : ℕ) : Prop := WidthRanked n → HasLong n
def CertConverse (n : ℕ) : Prop := WidthRanked n → HasCert n

theorem converse_chain (hn : 2 ≤ n) : (Converse n → WeakConverse n) ∧
    (WeakConverse n → LongConverse n) ∧ (LongConverse n → CertConverse n) :=
  ⟨fun h w => (h w).weak hn,fun h w => (h w).long,fun h w => (h w).cert⟩

theorem weakConverse_iff : WeakConverse n ↔ (WidthRanked n ↔ HasWeak n) :=
  ⟨fun h => ⟨h,ranked_of_weak⟩,fun h => h.mp⟩

theorem weakConverse_four (l : n ≤ 4) : WeakConverse n ↔ HasWeak n :=
  ⟨fun h => h (width_four.mono l),fun h _ => h⟩

/-! ### Width four: only reflection is left -/

/-- The reflection axiom of `Sys` alone. -/
def Reflects (A : List Ω → ℕ → Prop) : Prop :=
  ∀ (xs : List Ω) (top : Ω) (l : ℕ), A (xs ++ [top]) l → ∀ F : Finset Ω, (∀ y ∈ F, y < top) →
    ∃ h : Ω → Ω, (∀ y ∈ F, ∀ z ∈ F, y < z → h y < h z) ∧
      (∀ y ∈ F, (∀ z ∈ xs, y < z) → h y = y) ∧
      (∀ i a b, xs[i]? = some a → xs[i + l]? = some b → b ∈ F → h b = a) ∧
      (∀ ys m, A ys m → (∀ y ∈ ys, y ∈ F) → A (ys.map h) m)

/-- A reflecting relation, cut down to its facts at step 1, is a system; no axiom on completion
or on limit rows is left to satisfy. -/
def Reflects.sys {A : List Ω → ℕ → Prop} (h : Reflects A) : ImageSys Ω :=
  .ofNoSuitable
    { Fact := fun xs l => A xs l ∧ l = 1
      reflect := fun xs top l f F lt => by
        obtain ⟨g,a,b,c,d⟩ := h xs top l f.1 F lt
        exact ⟨g,a,b,c,fun ys m k s => ⟨d ys m k.1 s,k.2⟩⟩
      pointer := fun _ _ _ _ _ _ _ f => absurd f.2 (by decide) }
    fun _ _ f _ => f.2 ▸ one_lt_two

theorem legal_four : Legal 4 k l ↔ (k = 3 ∨ k = 4) ∧ l = 1 := by
  unfold Legal StepAllowed
  omega

/-- At width four a weak display is a reflecting relation with three (kinds of) facts. -/
theorem weak_four : HasWeak 4 ↔ ∃ (A : List O → ℕ → Prop) (v : ℕ → O) (m : ℕ), Reflects A ∧ 4 ≤ m ∧
    (∀ i j, i < j → j ≤ m → v i < v j) ∧
    A (first v (m+1)) 1 ∧ A (first v 3) 1 ∧ A (first v 4) 1 := by
  constructor
  · rintro ⟨S,v,m,-,a,-,i,f,s⟩
    exact ⟨S.Fact,v,m,S.reflect,a,i,f,s 3 1 (legal_four.mpr (by simp)),s 4 1 (legal_four.mpr (by simp))⟩
  · rintro ⟨A,v,m,r,a,i,f,g,h⟩
    refine ⟨r.sys.toSys,v,m,r.sys.chainImage,a,by omega,i,⟨f,rfl⟩,fun k l q => ?_⟩
    obtain ⟨rfl|rfl,rfl⟩ := legal_four.mp q
    · exact ⟨g,rfl⟩
    · exact ⟨h,rfl⟩

/-- The same for long lists. -/
theorem long_four : HasLong 4 ↔ ∀ N, ∃ (A : List O → ℕ → Prop) (ys : List O), Reflects A ∧
    ys.length = N ∧ ys.Pairwise (· < ·) ∧
    ∀ B : List O, B.Pairwise (· < ·) → (∀ b ∈ B, b ∈ ys) → B.length = 3 ∨ B.length = 4 → A B 1 := by
  constructor
  · intro h N
    obtain ⟨S,ys,-,e,p,f⟩ := h N
    exact ⟨S.Fact,ys,S.reflect,e,p,fun B a b c => f B 1 a b (legal_four.mpr ⟨c,rfl⟩)⟩
  · intro h N
    obtain ⟨A,ys,r,e,p,f⟩ := h N
    refine ⟨r.sys.toSys,ys,r.sys.chainImage,e,p,fun B l a b q => ?_⟩
    obtain ⟨c,rfl⟩ := legal_four.mp q
    exact ⟨f B a b c,rfl⟩

end LogicUnity.CrossRepo.DisplayWidth

#print axioms LogicUnity.CrossRepo.DisplayWidth.weak_of_fact
#print axioms LogicUnity.CrossRepo.DisplayWidth.ranked_of_weak
#print axioms LogicUnity.CrossRepo.DisplayWidth.HasDisplay.weak
#print axioms LogicUnity.CrossRepo.DisplayWidth.converse_chain
#print axioms LogicUnity.CrossRepo.DisplayWidth.weak_four
#print axioms LogicUnity.CrossRepo.DisplayWidth.long_four
