import LogicUnity.CrossRepo.RoadCrossRootUniqFlat

/-!
# CROSS-ROOT: where the pointers of a canonical tape go

`Pt X`: in the rows `X` (first number 4), (1) a node row over a node row `(c, a)` occurs only if the row after
`(c, a)` is the stub of `c, a`; (2) a node row over the head `[c, e, a, a+1]` of a letter comes before the next head
over the same `c, e`. `tapeD_pt`: every tape written by `tapeD` has this property. `Pt.emb`: it passes to
literal tapes inside.
-/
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
variable {T : ℕ → Pat} {X Y Z V P Q : Pat} {i j k n a b l : ℕ}

def Nr (a b : ℕ) : List ℕ × ℕ := ([0,1,2,a,b,b+1],3)
def Kr (c e x : ℕ) : List ℕ × ℕ := ([c,e,x,x+1],1)

theorem node_nr (h : 0 < a) (b : ℕ) : nodeRow a b = Nr a b := by
  unfold nodeRow; rw [if_neg (by omega)]; rfl

theorem nr_inj {a b a' b' : ℕ} (h : Nr a b = Nr a' b') : a = a' ∧ b = b' := by
  unfold Nr at h
  simp only [Prod.mk.injEq,List.cons.injEq] at h
  omega

theorem kr_inj {c e x c' e' x' : ℕ} (h : Kr c e x = Kr c' e' x') : c = c' ∧ e = e' ∧ x = x' := by
  unfold Kr at h
  simp only [Prod.mk.injEq,List.cons.injEq] at h
  omega

theorem nr_kr (a b c e x : ℕ) : Nr a b ≠ Kr c e x := fun h => by
  have := congrArg Prod.snd h
  exact absurd this (by decide : (3:ℕ) ≠ 1)

/-- The conditions for one row. -/
structure Ok1 (X : Pat) (i : ℕ) : Prop where
  lab : ∀ a b, X[i]? = some (Nr a b) → b = 4+i ∧ a < 4+i ∧ 3 ≤ a
  up : ∀ a b c, X[i]? = some (Nr a b) → 4 ≤ a → X[a-4]? = some (Nr c a) → X[a-3]? = some (Kr c a (a+1))
  last : ∀ a b c e, X[i]? = some (Nr a b) → 4 ≤ a → X[a-4]? = some (Kr c e a) →
    ∀ k, a-4 < k → k < i → X[k]? ≠ some (Kr c e (k+4))
  base : ∀ c e x, X[i]? = some (Kr c e x) → 3 ≤ c

def Pt (X : Pat) : Prop := ∀ i, Ok1 X i

theorem Pt.nil : Pt [] := fun i => by constructor <;> intros <;> simp_all

/-- A row that is neither a node row nor a head. -/
def Other (r : List ℕ × ℕ) : Prop := (∀ a b, r ≠ Nr a b) ∧ ∀ c e x, r ≠ Kr c e x

theorem ok_append (h : Ok1 X i) (l : i < X.length) : Ok1 (X ++ Y) i := by
  have g : ∀ k, k ≤ i → (X ++ Y)[k]? = X[k]? := fun k q => List.getElem?_append_left (by omega)
  have g0 := g i le_rfl
  constructor
  · intro a b q; exact h.lab a b (g0 ▸ q)
  · intro a b c q p r
    rw [g0] at q
    have := (h.lab a b q).2.1
    rw [g _ (by omega)] at r
    rw [g _ (by omega)]
    exact h.up a b c q p r
  · intro a b c e q p r k k1 k2
    rw [g0] at q
    have := (h.lab a b q).2.1
    rw [g _ (by omega)] at r
    rw [g _ (by omega)]
    exact h.last a b c e q p r k k1 k2
  · intro c e x q; exact h.base c e x (g0 ▸ q)

theorem pt_append (h : Pt X) (k : ∀ i, i < Y.length → Ok1 (X ++ Y) (X.length+i)) : Pt (X ++ Y) := by
  intro i
  by_cases l : i < X.length
  · exact ok_append (h i) l
  · by_cases m : i - X.length < Y.length
    · have := k _ m
      rwa [Nat.add_sub_of_le (not_lt.mp l)] at this
    · have e : (X ++ Y)[i]? = none := List.getElem?_eq_none (by rw [List.length_append]; omega)
      constructor <;> intros <;> simp_all

theorem pt_snoc {r : List ℕ × ℕ} (h : Pt X) (k : Ok1 (X ++ [r]) X.length) : Pt (X ++ [r]) :=
  pt_append h fun i l => by
    obtain rfl : i = 0 := by simpa using l
    exact k

theorem last_get (X : Pat) (r : List ℕ × ℕ) : (X ++ [r])[X.length]? = some r := by simp

theorem pt_other {r : List ℕ × ℕ} (h : Pt X) (o : Other r) : Pt (X ++ [r]) := by
  refine pt_snoc h ?_
  have g := last_get X r
  constructor
  · intro a b q; rw [g] at q; exact absurd (Option.some.inj q) (o.1 a b)
  · intro a b _ q; rw [g] at q; exact absurd (Option.some.inj q) (o.1 a b)
  · intro a b _ _ q; rw [g] at q; exact absurd (Option.some.inj q) (o.1 a b)
  · intro c e x q; rw [g] at q; exact absurd (Option.some.inj q) (o.2 c e x)

theorem pt_head {c e x : ℕ} (h : Pt X) (l : 3 ≤ c) : Pt (X ++ [Kr c e x]) := by
  refine pt_snoc h ?_
  have g := last_get X (Kr c e x)
  constructor
  · intro a b q; rw [g] at q; exact absurd (Option.some.inj q).symm (nr_kr _ _ _ _ _)
  · intro a b _ q; rw [g] at q; exact absurd (Option.some.inj q).symm (nr_kr _ _ _ _ _)
  · intro a b _ _ q; rw [g] at q; exact absurd (Option.some.inj q).symm (nr_kr _ _ _ _ _)
  · intro c' e' x' q; rw [g] at q; rw [← (kr_inj (Option.some.inj q)).1]; exact l

/-- A node row over the root of the block, over a row of another kind, or over the last head. -/
theorem pt_node (h : Pt X) (l : 3 ≤ a) (m : a < 4+X.length)
    (u : 4 ≤ a → ∀ c, X[a-4]? ≠ some (Nr c a))
    (v : 4 ≤ a → ∀ c e, X[a-4]? = some (Kr c e a) → ∀ k, a-4 < k → X[k]? ≠ some (Kr c e (k+4))) :
    Pt (X ++ [Nr a (4+X.length)]) := by
  refine pt_snoc h ?_
  have g := last_get X (Nr a (4+X.length))
  have g' : ∀ k, k < X.length → (X ++ [Nr a (4+X.length)])[k]? = X[k]? := fun k q => List.getElem?_append_left q
  constructor
  · intro a' b q
    rw [g] at q
    obtain ⟨rfl,rfl⟩ := nr_inj (Option.some.inj q)
    exact ⟨rfl,m,l⟩
  · intro a' b c q p r
    rw [g] at q
    obtain ⟨rfl,rfl⟩ := nr_inj (Option.some.inj q)
    rw [g' _ (by omega)] at r
    exact absurd r (u p c)
  · intro a' b c e q p r k k1 k2
    rw [g] at q
    obtain ⟨rfl,rfl⟩ := nr_inj (Option.some.inj q)
    rw [g' _ (by omega)] at r
    rw [g' _ k2]
    exact v p c e r k k1
  · intro c e x q; rw [g] at q; exact absurd (Option.some.inj q) (nr_kr _ _ _ _ _)

/-! ## Renaming -/

theorem ren_nr {r : List ℕ × ℕ} (l : 3 ≤ a) (m : a ≤ 3+b) {x y : ℕ} (h : mapRow (ju a b) r = Nr x y) :
    ∃ x' y', r = Nr x' y' ∧ x = ju a b x' ∧ y = ju a b y' := by
  obtain ⟨r,k⟩ := r
  obtain ⟨h,rfl⟩ := Prod.mk.inj h
  rcases r with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,_|⟨x4,_|⟨x5,_|⟨x6,r⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,reduceCtorEq,and_false,and_true] at h
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨x3,x4,?_,h3.symm,h4.symm⟩
  have e0 : x0 = 0 := by unfold ju at h0; split_ifs at h0 <;> omega
  have e1 : x1 = 1 := by unfold ju at h1; split_ifs at h1 <;> omega
  have e2 : x2 = 2 := by unfold ju at h2; split_ifs at h2 <;> omega
  have e5 : x5 = x4+1 := by unfold ju at h4 h5; split_ifs at h4 h5 <;> omega
  rw [e0,e1,e2,e5]; rfl

theorem ren_kr {r : List ℕ × ℕ} (l : 3 ≤ a) (m : a ≤ 3+b) {c e x : ℕ} (h : mapRow (ju a b) r = Kr c e x) :
    ∃ c' e' x', r = Kr c' e' x' ∧ c = ju a b c' ∧ e = ju a b e' ∧ x = ju a b x' := by
  obtain ⟨r,k⟩ := r
  obtain ⟨h,rfl⟩ := Prod.mk.inj h
  rcases r with _|⟨x0,_|⟨x1,_|⟨x2,_|⟨x3,_|⟨x4,r⟩⟩⟩⟩⟩ <;>
    simp only [List.map_cons,List.map_nil,List.cons.injEq,reduceCtorEq,and_false,and_true] at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  refine ⟨x0,x1,x2,?_,h0.symm,h1.symm,h2.symm⟩
  have e3 : x3 = x2+1 := by unfold ju at h2 h3; split_ifs at h2 h3 <;> omega
  rw [e3]; rfl

theorem ju_inj (l : 3 ≤ a) (m : a ≤ 3+b) {x y : ℕ} (h : ju a b x = ju a b y) : x = y := by
  unfold ju at h; split_ifs at h <;> omega

theorem ren_nr_eq (x : ℕ) {y : ℕ} (hy : 4 ≤ y) : mapRow (ju a b) (Nr x y) = Nr (ju a b x) (y+b) := by
  simp [mapRow,Nr,ju,show ¬ y < 3 by omega,show ¬ y = 3 by omega,show ¬ y+1 < 3 by omega,
    show ¬ y+1 = 3 by omega]; omega

theorem ren_kr_eq (c e : ℕ) {x : ℕ} (hx : 4 ≤ x) : mapRow (ju a b) (Kr c e x) = Kr (ju a b c) (ju a b e) (x+b) := by
  simp [mapRow,Kr,ju,show ¬ x < 3 by omega,show ¬ x = 3 by omega,show ¬ x+1 < 3 by omega,
    show ¬ x+1 = 3 by omega]; omega

theorem ju_ge (h : 4 ≤ k) : ju a b k = k+b := by unfold ju; split_ifs <;> omega

/-- **Placing a block**: only the node rows over its root have to be looked at. -/
theorem pt_ren (hZ : Pt Z) (hY : Pt Y) (l : 3 ≤ a) (m : a ≤ 3+Z.length)
    (R : ∀ i b, Y[i]? = some (Nr 3 b) → 4 ≤ a →
      let W := Z ++ Y.map (mapRow (ju a Z.length))
      (∀ c, W[a-4]? = some (Nr c a) → W[a-3]? = some (Kr c a (a+1))) ∧
      ∀ c e, W[a-4]? = some (Kr c e a) → ∀ k, a-4 < k → k < Z.length+i → W[k]? ≠ some (Kr c e (k+4))) :
    Pt (Z ++ Y.map (mapRow (ju a Z.length))) := by
  have g : ∀ k, (Z ++ Y.map (mapRow (ju a Z.length)))[Z.length+k]? = (Y[k]?).map (mapRow (ju a Z.length)) := by
    intro k
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,List.getElem?_map]
  have node : ∀ {i x y : ℕ}, (Z ++ Y.map (mapRow (ju a Z.length)))[Z.length+i]? = some (Nr x y) →
      ∃ x', Y[i]? = some (Nr x' (4+i)) ∧ x = ju a Z.length x' ∧ y = 4+(Z.length+i) ∧ x' < 4+i ∧ 3 ≤ x' := by
    intro i x y q
    rw [g] at q
    obtain ⟨r,hr,q⟩ := Option.map_eq_some_iff.mp q
    obtain ⟨x',y',rfl,e1,e2⟩ := ren_nr l m q
    obtain ⟨rfl,h2,h3⟩ := (hY i).lab x' y' hr
    exact ⟨x',hr,e1,by rw [e2,ju_ge (by omega)]; omega,h2,h3⟩
  refine pt_append hZ fun i _ => ⟨?_,?_,?_,?_⟩
  · intro x y q
    obtain ⟨x',_,rfl,rfl,h2,h3⟩ := node q
    refine ⟨rfl,?_⟩
    unfold ju; split_ifs <;> omega
  · intro x y c q p r
    obtain ⟨x',hr,rfl,rfl,h2,h3⟩ := node q
    by_cases e : x' = 3
    · subst e
      have : ju a Z.length 3 = a := by simp [ju]
      rw [this] at r p ⊢
      exact (R i _ hr p).1 c r
    · have x4 : 4 ≤ x' := by omega
      rw [ju_ge x4] at r p ⊢
      rw [show x'+Z.length-4 = Z.length+(x'-4) by omega] at r
      obtain ⟨c',hr',rfl,-,-,-⟩ := node r
      rw [show 4+(x'-4) = x' by omega] at hr'
      have := (hY i).up x' _ c' hr x4 hr'
      rw [show x'+Z.length-3 = Z.length+(x'-3) by omega,g,this,Option.map_some,ren_kr_eq _ _ (by omega),
        ju_ge x4]
      congr 2; omega
  · intro x y c e q p r k k1 k2
    obtain ⟨x',hr,rfl,rfl,h2,h3⟩ := node q
    by_cases e' : x' = 3
    · subst e'
      have : ju a Z.length 3 = a := by simp [ju]
      rw [this] at r p k1
      exact (R i _ hr p).2 c e r k k1 k2
    · have x4 : 4 ≤ x' := by omega
      rw [ju_ge x4] at r p k1
      rw [show x'+Z.length-4 = Z.length+(x'-4) by omega,g] at r
      obtain ⟨r1,hr1,r⟩ := Option.map_eq_some_iff.mp r
      obtain ⟨c1,e1,x1,rfl,ec,ee,ex⟩ := ren_kr l m r
      obtain rfl : x1 = x' := ju_inj l m (by rw [← ex,ju_ge x4])
      obtain ⟨k',rfl⟩ := Nat.exists_eq_add_of_le (show Z.length ≤ k by omega)
      intro t
      rw [g] at t
      obtain ⟨r2,hr2,t⟩ := Option.map_eq_some_iff.mp t
      obtain ⟨c2,e2,x2,rfl,fc,fe,fx⟩ := ren_kr l m t
      obtain rfl : c1 = c2 := ju_inj l m (ec.symm.trans fc)
      obtain rfl : e1 = e2 := ju_inj l m (ee.symm.trans fe)
      obtain rfl : x2 = k'+4 := ju_inj l m (by rw [← fx,ju_ge (by omega)]; omega)
      exact (hY i).last _ _ _ _ hr x4 hr1 k' (by omega) (by omega) hr2
  · intro c e x q
    rw [g] at q
    obtain ⟨r1,hr1,q⟩ := Option.map_eq_some_iff.mp q
    obtain ⟨c1,e1,x1,rfl,rfl,-,-⟩ := ren_kr l m q
    have := (hY i).base _ _ _ hr1
    unfold ju; split_ifs <;> omega

/-- **The property passes to a literal tape inside**, for rows with the right number. -/
theorem Pt.emb (h : Pt X) (e : Emb V X) (v : V[0]? = some (Nr 3 4)) (q : V[i]? = some (Nr a (4+i)))
    (p : 4 ≤ a) :
    (∀ c, V[a-4]? = some (Nr c a) → V[a-3]? = some (Kr c a (a+1))) ∧
    ∀ c e, V[a-4]? = some (Kr c e a) → ∀ k, a-4 < k → k < i → V[k]? ≠ some (Kr c e (k+4)) := by
  obtain ⟨a0,b,l,m,s,t,e⟩ := e
  have g : ∀ {k r}, V[k]? = some r → X[s.length+k]? = some (mapRow (ju a0 b) r) := by
    intro k r q
    have lk : k < V.length := (List.getElem?_eq_some_iff.mp q).1
    rw [← e,List.append_assoc,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa using lk),List.getElem?_map,q]; rfl
  have q0 := g v
  rw [ren_nr_eq _ (by omega)] at q0
  obtain rfl : b = s.length := by have := (h _).lab _ _ q0; omega
  have q1 := g q
  rw [ren_nr_eq _ (by omega),ju_ge p] at q1
  have la := (h _).lab _ _ q1
  have li : i < V.length := (List.getElem?_eq_some_iff.mp q).1
  constructor
  · intro c r
    have r1 := g r
    rw [ren_nr_eq _ p] at r1
    have u := (h _).up _ _ _ q1 (by omega) (by rw [show a+s.length-4 = s.length+(a-4) by omega]; exact r1)
    have w : V[a-3]? = some V[a-3] := List.getElem?_eq_getElem (by omega)
    have w1 := g w
    rw [show s.length+(a-3) = a+s.length-3 by omega,u] at w1
    obtain ⟨c',e',x',k1,k2,k3,k4⟩ := ren_kr l m (Option.some.inj w1).symm
    have z1 := ju_inj l m k2
    have z2 : a = e' := ju_inj l m ((ju_ge p).trans k3)
    have z3 : a+1 = x' := ju_inj l m (by rw [ju_ge (by omega),← k4]; omega)
    rw [w,k1,z1,← z2,← z3]
  · intro c e r k k1 k2 t
    have r1 := g r
    have t1 := g t
    rw [ren_kr_eq _ _ p] at r1
    rw [ren_kr_eq _ _ (by omega)] at t1
    exact (h _).last _ _ _ _ q1 (by omega) (by rw [show a+s.length-4 = s.length+(a-4) by omega]; exact r1)
      (s.length+k) (by omega) (by omega) (by rw [t1]; congr 2; omega)

/-! ## Steps -/

/-- `j` is the last head over the root. -/
structure Hdd (Z : Pat) (j : ℕ) : Prop where
  pt : Pt Z
  big : 4 < j
  head : Z[j-4]? = some (Kr 3 4 j)
  only : ∀ k, j-4 < k → Z[k]? ≠ some (Kr 3 4 (k+4))

theorem slot4 (U : Pat) : slot U = 4+U.length := by rw [slot_eq]

theorem Hdd.len (h : Hdd Z j) : j-4 < Z.length := (List.getElem?_eq_some_iff.mp h.head).1

theorem stub_kr (j : ℕ) : BOGainMultiplication.stub j = Kr 3 4 j := rfl

theorem op_start (h : Pt Z) (l : 0 < Z.length) : Hdd (Z ++ [BOGainMultiplication.stub (slot Z)]) (slot Z) := by
  have s := slot4 Z
  refine ⟨by rw [stub_kr]; exact pt_head h le_rfl,by omega,?_,fun k q => ?_⟩
  · rw [show slot Z - 4 = Z.length by omega,stub_kr]; exact last_get _ _
  · rw [List.getElem?_eq_none (by rw [List.length_append,List.length_singleton]; omega)]
    exact fun q => by cases q

theorem op_app {W : Pat} (h : Hdd Z j) (p : Pt (Z ++ W)) (o : ∀ i, W[i]? ≠ some (Kr 3 4 (Z.length+i+4))) :
    Hdd (Z ++ W) j := by
  have l := h.len
  refine ⟨p,h.big,by rw [List.getElem?_append_left l]; exact h.head,fun k q => ?_⟩
  by_cases m : k < Z.length
  · rw [List.getElem?_append_left m]; exact h.only k q
  · have := o (k-Z.length)
    rwa [List.getElem?_append_right (not_lt.mp m),show k+4 = Z.length+(k-Z.length)+4 by omega]

theorem op_other {r : List ℕ × ℕ} (h : Hdd Z j) (o : Other r) : Hdd (Z ++ [r]) j := by
  refine op_app h (pt_other h.pt o) fun i q => ?_
  cases i with
  | zero => exact o.2 _ _ _ (Option.some.inj q)
  | succ i => cases q

theorem op_node (h : Hdd Z j) : Hdd (Z ++ [nodeRow j (slot Z)]) j := by
  have l := h.len
  have b := h.big
  rw [node_nr (by omega),slot4]
  refine op_app h (pt_node h.pt (by omega) (by omega) (fun _ c q => ?_) fun _ c e q k k1 => ?_) fun i q => ?_
  · rw [h.head] at q; exact nr_kr _ _ _ _ _ (Option.some.inj q).symm
  · rw [h.head] at q
    obtain ⟨rfl,rfl,_⟩ := kr_inj (Option.some.inj q)
    exact h.only k k1
  · cases i with
    | zero => exact nr_kr _ _ _ _ _ (Option.some.inj q)
    | succ i => cases q

/-- A block over the head, or over a row of another kind. -/
theorem op_ren (h : Hdd Z j) (hY : Pt Y) (l : 5 ≤ a) (m : a ≤ 3+Z.length)
    (o : a = j ∨ ∃ r, Z[a-4]? = some r ∧ Other r) :
    Hdd (Z ++ Y.map (mapRow (ju a Z.length))) j := by
  have lj := h.len
  have hj := h.big
  have no : ∀ i, (Y.map (mapRow (ju a Z.length)))[i]? ≠ some (Kr 3 4 (Z.length+i+4)) := by
    intro i q
    rw [List.getElem?_map] at q
    obtain ⟨r,hr,q⟩ := Option.map_eq_some_iff.mp q
    obtain ⟨c,e,x,rfl,k1,-,-⟩ := ren_kr (by omega) m q
    have := (hY i).base _ _ _ hr
    unfold ju at k1; split_ifs at k1 <;> omega
  refine op_app h (pt_ren h.pt hY (by omega) m fun i b _ _ => ?_) no
  dsimp only
  have ga : ∀ {W : Pat}, (Z ++ W)[a-4]? = Z[a-4]? := List.getElem?_append_left (by omega)
  rw [ga]
  rcases o with rfl|⟨r,hr,o⟩
  · refine ⟨fun c q => ?_,fun c e q k k1 _ => ?_⟩
    · rw [h.head] at q; exact absurd (Option.some.inj q).symm (nr_kr _ _ _ _ _)
    · rw [h.head] at q
      obtain ⟨rfl,rfl,_⟩ := kr_inj (Option.some.inj q)
      by_cases z : k < Z.length
      · rw [List.getElem?_append_left z]; exact h.only k k1
      · rw [List.getElem?_append_right (not_lt.mp z),show k+4 = Z.length+(k-Z.length)+4 by omega]
        exact no _
  · refine ⟨fun c q => ?_,fun c e q => ?_⟩
    · rw [hr] at q; exact absurd (Option.some.inj q) (o.1 _ _)
    · rw [hr] at q; exact absurd (Option.some.inj q) (o.2 _ _ _)

theorem relabel_ju (p d : ℕ) (Y : Pat) : relabel p d Y = Y.map (mapRow (ju (3+min p d) d)) := by
  have e : ju (3+min p d) d = jump p d := by
    funext x; simp only [ju,jump,sh]; split_ifs <;> omega
  rw [e]; rfl

/-- A step whose rows can follow any block. -/
def Stg (T : ℕ → Pat) : Prop := ∀ Z, Pt Z → 0 < Z.length → Hdd (Z ++ T (slot Z)) (slot Z)

theorem stp_eps : Stg epsStep := by
  intro Z h l
  have a := op_node (op_start h l)
  have e : slot (Z ++ [BOGainMultiplication.stub (slot Z)]) = slot Z + 1 := by
    rw [slot4,slot4,List.length_append,List.length_singleton]; omega
  rw [e,List.append_assoc] at a
  exact a

theorem stp_placed (h : Stg T) (hY : Pt Y) : Stg (Product.placed T Y) := by
  intro Z hZ l
  have a := h Z hZ l
  have s := slot4 Z
  have n := a.len
  rw [List.length_append] at n
  have b := op_ren a hY (a:=slot Z) (by omega) (by rw [List.length_append]; omega) (.inl rfl)
  rw [Product.placed,relabel_ju,← List.append_assoc]
  rw [List.length_append] at b
  rw [show 3+min (slot Z-3) (slot Z-4+(T (slot Z)).length) = slot Z by omega,
    show slot Z-4+(T (slot Z)).length = Z.length+(T (slot Z)).length by omega]
  exact b

theorem other_back (j k : ℕ) : Other (Product.back j k) :=
  ⟨fun _ _ h => absurd (congrArg Prod.snd h) (by decide : (2:ℕ) ≠ 3),
    fun _ _ _ h => absurd (congrArg Prod.snd h) (by decide : (2:ℕ) ≠ 1)⟩

theorem other_read (j p k : ℕ) : Other (Product.readAt j p k) := by
  refine ⟨fun a b h => ?_,fun _ _ _ h => absurd (congrArg Prod.snd h) (by decide : (3:ℕ) ≠ 1)⟩
  have := congrArg (fun r : List ℕ × ℕ => r.1.getD 0 7) h
  exact absurd this (by decide : (3:ℕ) ≠ 0)

theorem slot_snoc (U : Pat) (r : List ℕ × ℕ) : slot (U ++ [r]) = slot U + 1 := by
  rw [slot4,slot4,List.length_append,List.length_singleton]; omega

/-- A block over the last row, which is of another kind. -/
theorem op_over {r : List ℕ × ℕ} {W : Pat} (h : Hdd ((Z ++ [r]) ++ W) j) (o : Other r) (hY : Pt Y) (l : 0 < Z.length)
    {p d : ℕ} (hp : p = slot Z - 3) (hd : d = ((Z ++ [r]) ++ W).length) :
    Hdd (((Z ++ [r]) ++ W) ++ relabel p d Y) j := by
  subst hp hd
  have s := slot4 Z
  have e : 3+min (slot Z-3) ((Z ++ [r]) ++ W).length = slot Z := by
    simp only [List.length_append,List.length_singleton]; omega
  rw [relabel_ju,e]
  refine op_ren h hY (by omega) (by simp only [List.length_append,List.length_singleton]; omega)
    (.inr ⟨r,?_,o⟩)
  rw [show slot Z-4 = Z.length by omega,List.getElem?_append_left (by simp)]
  exact last_get _ _

theorem op_at (h : Hdd Z j) (hP : Pt P) : Hdd (Z ++ Product.atBlock P j (slot Z)) j := by
  have l : 0 < Z.length := lt_of_le_of_lt (Nat.zero_le _) h.len
  have a := op_node (op_other h (other_back j (slot Z)))
  have b := op_node (op_other a (other_read j (slot Z) (slot Z+2)))
  have c := op_over (r:=Product.readAt j (slot Z) (slot Z+2)) b (other_read _ _ _) hP (by simp)
    (p:=slot Z+2-3) (d:=slot Z+2-4+2) (by rw [slot_snoc,slot_snoc]) (by
      have := slot4 Z; simp only [List.length_append,List.length_singleton]; omega)
  have s1 := slot_snoc Z (Product.back j (slot Z))
  have s3 : slot (((Z ++ [Product.back j (slot Z)]) ++ [nodeRow j (slot (Z ++ [Product.back j (slot Z)]))]) ++
      [Product.readAt j (slot Z) (slot Z+2)]) = slot Z+2+1 := by simp only [slot_snoc]
  rw [s3,s1] at c
  simpa only [Product.atBlock,Product.extendBy,Product.pairAt,Product.placed,Product.arityPair,
    List.append_assoc,List.cons_append,List.nil_append,List.length_cons,List.length_nil] using c

theorem stp_ins (h : Stg T) (hP : Pt P) (hQ : Pt Q) : Stg (Product.inscribe (Product.atBlock P) Q T) := by
  intro Z hZ l
  have a := h Z hZ l
  have s := slot4 Z
  have sT : slot (Z ++ T (slot Z)) = slot Z + (T (slot Z)).length := by
    rw [slot4,slot4,List.length_append]; omega
  have b := op_at a hP
  rw [sT] at b
  have e : ∃ W, Product.atBlock P (slot Z) (slot Z+(T (slot Z)).length) =
      Product.back (slot Z) (slot Z+(T (slot Z)).length) :: W := ⟨_,rfl⟩
  obtain ⟨W,e⟩ := e
  have n := a.len
  rw [List.length_append] at n
  have t : Product.inscribe (Product.atBlock P) Q T (slot Z) = T (slot Z) ++
      (Product.atBlock P (slot Z) (slot Z+(T (slot Z)).length) ++ relabel (slot Z+(T (slot Z)).length-3)
        (slot Z+(T (slot Z)).length-4+(Product.atBlock P (slot Z) (slot Z+(T (slot Z)).length)).length) Q) := rfl
  rw [t]
  rw [e] at b ⊢
  have c := op_over (Z:=Z ++ T (slot Z)) (r:=Product.back (slot Z) (slot Z+(T (slot Z)).length)) (W:=W)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using b) (other_back _ _) hQ
    (by rw [List.length_append]; omega) (p:=slot Z+(T (slot Z)).length-3)
    (d:=slot Z+(T (slot Z)).length-4+(Product.back (slot Z) (slot Z+(T (slot Z)).length) :: W).length)
    (by rw [sT]) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using c

theorem stp_large (h : Stg T) : Stg (Product.largeRows T) := by
  intro Z hZ l
  have a := h Z hZ l
  have sT : slot (Z ++ T (slot Z)) = slot Z + (T (slot Z)).length := by
    rw [slot4,slot4,List.length_append]; omega
  have b := op_at a .nil
  rw [sT] at b
  have c := op_node (op_other b (other_read (slot Z) (slot Z+(Product.attach Product.pairAt T (slot Z)).length)
    (slot Z+(Product.attach (Product.atBlock []) T (slot Z)).length)))
  have e : slot ((Z ++ T (slot Z)) ++ Product.atBlock [] (slot Z) (slot Z+(T (slot Z)).length) ++
      [Product.readAt (slot Z) (slot Z+(Product.attach Product.pairAt T (slot Z)).length)
        (slot Z+(Product.attach (Product.atBlock []) T (slot Z)).length)]) =
      slot Z + (Product.movePosition T (slot Z)).length := by
    simp only [slot4,Product.movePosition,Product.attach,List.length_append]; omega
  rw [e] at c
  simpa only [Product.largeRows,capStep,Product.movePosition,Product.attach,List.append_assoc] using c

theorem stp_lifted : ∀ (i : ℕ) {T : ℕ → Pat}, Stg T → Stg (lifted T i)
  | 0, _, h => h
  | i+1, T, h => by
    rw [show lifted T (i+1) = Product.largeRows (lifted T i) from Function.iterate_succ_apply' _ _ _]
    exact stp_large (stp_lifted i h)

/-! ## Products and cuts -/

theorem ju_sh (d : ℕ) : ju 3 d = sh 4 d := by
  funext x; simp only [ju,sh]; split_ifs <;> omega

theorem pt_mul (h : Pt X) (k : Pt Y) : Pt (product X Y) := by
  have e : product X Y = X ++ Y.map (mapRow (ju 3 X.length)) := by rw [ju_sh]; rfl
  rw [e]
  exact pt_ren h k le_rfl (by omega) fun _ _ _ l => absurd l (by decide)

theorem pt_copies (h : Pt X) : ∀ k, Pt (RawTransientClosure.copies 4 X k)
  | 0 => .nil
  | k+1 => by rw [copies_step]; exact pt_mul (pt_copies h k) h

theorem pt_atom : Pt atomRows :=
  pt_node (X:=[]) (a:=3) .nil le_rfl (by simp) (fun h => absurd h (by decide)) fun h => absurd h (by decide)

/-- A block over the first row of another one, which carries a stub. -/
theorem pt_layer {t : Pat} (h : Pt X) (k : Pt Y) (e : X = Nr 3 4 :: t)
    (o : Y = [] ∨ t[0]? = some (Kr 3 4 5)) : Pt (layer 1 X Y) := by
  have l : 0 < X.length := by rw [e]; simp
  have e1 : layer 1 X Y = X ++ Y.map (mapRow (ju 4 X.length)) := by
    rw [layer,relabel_ju,show 3+min 1 X.length = 4 by omega]
  rw [e1]
  refine pt_ren h k (by decide) (by omega) fun i b q _ => ?_
  rcases o with rfl|o
  · cases q
  have t0 : 0 < t.length := (List.getElem?_eq_some_iff.mp o).1
  dsimp only
  have g0 : (X ++ Y.map (mapRow (ju 4 X.length)))[4-4]? = some (Nr 3 4) := by
    rw [List.getElem?_append_left (by omega),e]; rfl
  have g1 : (X ++ Y.map (mapRow (ju 4 X.length)))[4-3]? = some (Kr 3 4 5) := by
    rw [List.getElem?_append_left (by rw [e,List.length_cons]; omega),e]; exact o
  rw [g0,g1]
  refine ⟨fun c q => ?_,fun c e q => absurd (Option.some.inj q) (nr_kr _ _ _ _ _)⟩
  obtain ⟨rfl,_⟩ := nr_inj (Option.some.inj q)
  rfl

theorem tower_form : ∀ k, Pt (smallTower k) ∧ ∃ t, smallTower k = Nr 3 4 :: t ∧ (0 < k → t[0]? = some (Kr 3 4 5))
  | 0 => by
    have e : smallTower 0 = atomRows := by rw [smallTower,sequence_zero]
    rw [e]; exact ⟨pt_atom,[],rfl,fun h => absurd h (Nat.lt_irrefl 0)⟩
  | k+1 => by
    obtain ⟨p,t,e,h⟩ := tower_form k
    rw [smallTower_step,ready]
    refine ⟨by rw [stub_kr]; exact pt_head p le_rfl,t ++ [BOGainMultiplication.stub (slot (smallTower k))],
      by rw [e]; rfl,fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos k with z|z
    · subst z
      have e0 : smallTower 0 = atomRows := by rw [smallTower,sequence_zero]
      rw [e0] at e ⊢
      obtain rfl : t = [] := by
        have := congrArg List.length e
        simpa [atomRows] using this
      rfl
    · have := h z
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]; exact this

theorem pt_cutP {S : ONote → Pat} {k : ℕ} {d : ONote} (hS : ∀ z, Pt (S z)) (z0 : k = 0 → ∀ z, S z = []) :
    ∀ z, Pt (Calc.cutP S (smallTower k) d z)
  | .zero => .nil
  | .oadd g m r => by
    obtain ⟨p,t,e,h⟩ := tower_form k
    unfold Calc.cutP
    split
    · exact hS _
    · exact pt_mul (pt_copies (pt_layer p (hS _) e ((Nat.eq_zero_or_pos k).imp (fun q => z0 q _) h)) m)
        (pt_cutP hS z0 r)

theorem pt_cutT : ∀ k z, Pt (Calc.cutT k z)
  | 0, _ => .nil
  | k+1, z => pt_cutP (pt_cutT k) (fun q _ => by subst q; rfl) z

theorem pt_cut (f : ONote) : Pt (cutOf f) := pt_cutT _ _

/-! ## The canonical tapes -/

theorem pt_factor : Pt factorRows := by
  have a := (op_start pt_atom (by decide)).pt
  have b := pt_other (r:=BOGainLimit.rooted 6) a
    ⟨fun _ _ h => absurd (congrArg Prod.snd h) (by decide : (2:ℕ) ≠ 3),
      fun _ _ _ h => absurd (congrArg Prod.snd h) (by decide : (2:ℕ) ≠ 1)⟩
  have c := pt_head (c:=5) (e:=6) (x:=7) b (by decide)
  refine pt_node (a:=6) c (by decide) (by decide) (fun _ c q => ?_) fun _ c e q => ?_
  · exact absurd (congrArg Prod.snd (Option.some.inj q)) (by decide : (2:ℕ) ≠ 3)
  · exact absurd (congrArg Prod.snd (Option.some.inj q)) (by decide : (2:ℕ) ≠ 1)

mutual
theorem pt_blkE : ∀ w : Expr, Pt (blkE w)
  | .seed => by rw [blkE]; exact pt_factor
  | .move i u v s => by
    have hu := pt_blkE u
    have t : Stg (stp i (blkE u) (blkE v)) := stp_ins (stp_lifted i stp_eps) hu (pt_blkE v)
    rw [blkE]
    exact pt_blkS s t (t _ hu (blkE_block u).2).pt (by
      rw [List.length_append]; exact Nat.add_pos_left (blkE_block u).2 _)
theorem pt_blkS : ∀ (c : Cnf) {T : ℕ → Pat} {U : Pat}, Stg T → Pt U → 0 < U.length → Pt (blkS T U c)
  | [], _, _, _, h, _ => by rw [blkS]; exact h
  | (none,e)::t, _, _, s, h, l => by
    rw [blkS]
    exact pt_blkS t s (stp_placed s (pt_cut _) _ h l).pt (by rw [List.length_append]; exact Nat.add_pos_left l _)
  | (some w,e)::t, _, _, s, h, l => by
    rw [blkS]
    exact pt_blkS t s (stp_placed s (pt_mul (pt_blkE w) (pt_cut _)) _ h l).pt (by
      rw [List.length_append]; exact Nat.add_pos_left l _)
end

theorem pt_low : ∀ (o : ONote) {U : Pat}, Pt U → 0 < U.length → Pt (lowS U o)
  | .zero, _, h, _ => h
  | .oadd e n a, U, h, l => by
    have k : ∀ m : ℕ, Pt ((fun U => U ++ Product.placed epsStep (cutOf e) (slot U))^[m] U) ∧
        0 < ((fun U => U ++ Product.placed epsStep (cutOf e) (slot U))^[m] U).length := by
      intro m
      induction m with
      | zero => exact ⟨h,l⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨(stp_placed stp_eps (pt_cut _) _ ih.1 ih.2).pt,by
          rw [List.length_append]; exact Nat.add_pos_left ih.2 _⟩
    rw [lowS]
    exact pt_low a (k n).1 (k n).2

/-- **Every canonical tape has the property.** -/
theorem tapeD_pt (D : Desc) : Pt (tapeD D) := by
  have a : Pt (Product.advance atomRows) := (stp_eps atomRows pt_atom (by decide)).pt
  cases D with
  | low f => exact pt_low f.1 a (by decide)
  | idx c => exact pt_blkS c stp_eps a (by decide)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
