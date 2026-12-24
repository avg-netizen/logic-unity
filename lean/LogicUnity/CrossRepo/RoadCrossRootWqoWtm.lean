import LogicUnity.CrossRepo.RoadCrossRootOpsBlock
/-!
# CROSS-ROOT: terms for the ranks of the wider class

`At`: epsilon numbers. `sd` is the seed, `ix c` the epsilon number with index `c`, `mv i p q c` the point number `c` of the step with stage `i`, position `p`
and coefficient `q`. `Tm`: sums of powers of ω over them. The index `c` is any term, where a description of the recursive class (`Desc`) allows only sums of `ω^(e+f)` with
one epsilon number `e` and `f < ε₀`.
* `cmpA_spec`, `cmpTA_spec`, `cmpT_spec`: exact comparison of normal terms.
* `At.inj`, `Tm.inj`: normal terms with the same value are equal.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
namespace Wide
variable {x y a b s r : O}

mutual
inductive At
  | sd
  | ix (c : Tm)
  | mv (i : ℕ) (p q : At) (c : Tm)
  deriving DecidableEq
inductive Tm
  | z
  | pw (e r : Tm)
  | at (a : At) (r : Tm)
  deriving DecidableEq
end

mutual
noncomputable def At.val : At → O
  | .sd => coreBound
  | .ix c => ε_ c.val
  | .mv i p q c => sectionAfter (stage εF i) p.val q.val c.val
noncomputable def Tm.val : Tm → O
  | .z => 0
  | .pw e r => (ω:O)^e.val + r.val
  | .at a r => a.val + r.val
end

mutual
/-- Normal: no epsilon number is written as a power, no fixed point as an index. -/
def At.Nf : At → Prop
  | .sd => True
  | .ix c => c.Nf ∧ ε_ c.val ≠ c.val
  | .mv i p q c => p.Nf ∧ q.Nf ∧ c.Nf ∧ coreBound ≤ p.val ∧ q.val < sectionAfter (stage εF i) p.val q.val c.val ∧
      c.val < sectionAfter (stage εF i) p.val q.val c.val
def Tm.Nf : Tm → Prop
  | .z => True
  | .pw e r => e.Nf ∧ r.Nf ∧ r.val < (ω:O)^(e.val+1) ∧ (ω:O)^e.val ≠ e.val
  | .at a r => a.Nf ∧ r.Nf ∧ r.val < (ω:O)^(a.val+1)
end

mutual
def At.wt : At → ℕ
  | .sd => 1
  | .ix c => 1 + c.wt
  | .mv _ p q c => 1 + p.wt + q.wt + c.wt
def Tm.wt : Tm → ℕ
  | .z => 0
  | .pw e r => 1 + e.wt + r.wt
  | .at a r => 1 + a.wt + r.wt
end

/-! ## Epsilon numbers -/

theorem At.val_eps : ∀ a : At, (ω:O)^a.val = a.val
  | .sd => by rw [At.val]; exact core_power
  | .ix c => by rw [At.val]; exact eps_fix _
  | .mv i p q c => by
    have j := support epsilon_jump i
    rw [At.val]
    exact j.eps.atLevel j.normal _ _ _

theorem At.val_pos (a : At) : 0 < a.val := by
  refine pos_iff_ne_zero.mpr fun h => ?_
  have := a.val_eps
  rw [h,opow_zero] at this
  exact one_ne_zero this

theorem At.one_lt (a : At) : 1 < a.val := by
  refine lt_of_le_of_ne (Order.one_le_iff_pos.mpr a.val_pos) fun h => ?_
  have := a.val_eps
  rw [← h,opow_one] at this
  exact one_lt_omega0.ne' this

theorem At.ix_fix (c : Tm) : (At.ix c).val = ε_ c.val := by rw [At.val]

/-- A point of an inscribed step is a fixed point of the epsilon function. -/
theorem point_fix {i : ℕ} (hb : 0 < b) (o : 1 < y) (h : y ∈ Set.range (level a (stage εF i) b)) : ε_ y = y := by
  have g := epsilon_jump
  have ji := support g i
  rcases Nat.eq_zero_or_pos i with rfl|h0
  · exact base_fix_of_sec a ji.normal (ji.eps.pos 0) hb h
  · have q := lower_fixed (i:=0) g hb h (a':=0) (b':=1) (.inl h0) (zero_lt_one.trans o) o
    have j0 := support g 0
    exact base_fix_of_sec 0 j0.normal (j0.eps.pos 0) zero_lt_one ⟨y,q⟩

theorem At.mv_mem (i : ℕ) (p q : At) (c : Tm) : (At.mv i p q c).val ∈ Set.range (level p.val (stage εF i) q.val) := by
  have j := support epsilon_jump i
  rw [At.val]
  exact ((section_tail j.normal j.eps _ _ _).mp ⟨c.val,rfl⟩).2

theorem At.mv_gt (i : ℕ) (p q : At) (c : Tm) : p.val < (At.mv i p q c).val := by
  have j := support epsilon_jump i
  rw [At.val]
  exact ((section_tail j.normal j.eps _ _ _).mp ⟨c.val,rfl⟩).1

theorem At.sd_fix : ε_ At.sd.val = At.sd.val := by rw [At.val]; exact core_fixed
theorem At.mv_fix (i : ℕ) (p q : At) (c : Tm) : ε_ (At.mv i p q c).val = (At.mv i p q c).val :=
  point_fix q.val_pos (At.one_lt _) (At.mv_mem i p q c)

theorem Tm.val_eq_zero {t : Tm} (h : t.val = 0) : t = .z := by
  cases t with
  | z => rfl
  | pw e r => rw [Tm.val] at h; exact absurd h (((opow_pos _ omega0_pos).trans_le le_self_add).ne')
  | «at» a r => rw [Tm.val] at h; exact absurd h ((a.val_pos.trans_le le_self_add).ne')

theorem Tm.pos_of {t : Tm} (h : t ≠ .z) : 0 < t.val := pos_iff_ne_zero.mpr fun e => h (val_eq_zero e)

/-! ## Comparison -/

def nilO : Tm → Ordering
  | .z => .eq
  | _ => .gt

mutual
def cA : ℕ → At → At → Ordering
  | 0, _, _ => .eq
  | _+1, .sd, .sd => .eq
  | _+1, .sd, .mv _ _ _ _ => .lt
  | _+1, .mv _ _ _ _, .sd => .gt
  | k+1, .ix c, .ix d => cTT k c d
  | k+1, .ix c, .sd => cT k c .sd
  | k+1, .ix c, .mv i p q d => cT k c (.mv i p q d)
  | k+1, .sd, .ix c => (cT k c .sd).swap
  | k+1, .mv i p q d, .ix c => (cT k c (.mv i p q d)).swap
  | k+1, .mv i p q c, .mv j p' q' d =>
    let u := At.mv i p q c
    let v := At.mv j p' q' d
    let l := match cA k p v with
      | .lt => (match cA k q v with
        | .gt => .gt
        | .eq => nilO c
        | .lt => cT k c v)
      | _ => .gt
    let r := match cA k p' u with
      | .lt => (match cA k q' u with
        | .gt => .gt
        | .eq => nilO d
        | .lt => cT k d u)
      | _ => .gt
    if i < j then l else if j < i then Ordering.swap r else match cA k p p' with
      | .lt => l
      | .gt => Ordering.swap r
      | .eq => match cA k q q' with
        | .lt => cT k c v
        | .gt => (cT k d u).swap
        | .eq => cTT k c d
/-- A term against an epsilon number. -/
def cT : ℕ → Tm → At → Ordering
  | 0, _, _ => .eq
  | _+1, .z, _ => .lt
  | k+1, .pw e _, a => cT k e a
  | k+1, .at b r, a => match cA k b a with
    | .eq => nilO r
    | o => o
def cTT : ℕ → Tm → Tm → Ordering
  | 0, _, _ => .eq
  | _+1, .z, .z => .eq
  | _+1, .z, .pw _ _ => .lt
  | _+1, .z, .at _ _ => .lt
  | _+1, .pw _ _, .z => .gt
  | _+1, .at _ _, .z => .gt
  | k+1, .pw e r, .pw e' r' => (cTT k e e').then (cTT k r r')
  | k+1, .pw e _, .at a _ => cT k e a
  | k+1, .at a _, .pw e _ => (cT k e a).swap
  | k+1, .at a r, .at b s => (cA k a b).then (cTT k r s)
end

theorem swap_spec {o : Ordering} (h : o.Compares y x) : o.swap.Compares x y := compares_swap h

theorem lift_eps {o : Ordering} (h : o.Compares x y) : o.Compares (ε_ x) (ε_ y) := by
  have m := epsilon_jump.normal.strictMono
  cases o with
  | lt => exact m h
  | eq => exact congrArg εF h
  | gt => exact m h

/-- The comparison of a point with a fixed point `y` of its step. -/
theorem dia_spec {i : ℕ} {p q : At} {c : Tm} {y : O} {o1 o2 o3 : Ordering} (h1 : o1.Compares p.val y) (h2 : o2.Compares q.val y)
    (h3 : o3.Compares c.val y) (fx : p.val < y → Diag p.val (stage εF i) y = y) :
    Ordering.Compares (match (generalizing := false) o1 with
      | .lt => (match (generalizing := false) o2 with
        | .gt => .gt
        | .eq => nilO c
        | .lt => o3)
      | _ => .gt) (At.mv i p q c).val y := by
  have j := support epsilon_jump i
  have pu := At.mv_gt i p q c
  cases o1 with
  | eq => exact (show p.val = y from h1) ▸ pu
  | gt => exact (show y < p.val from h1).trans pu
  | lt =>
    have h1 : p.val < y := h1
    have w := sectionAfter_cmp_of_diag j.normal j.eps h1 (fx h1) (b:=q.val) (c:=c.val)
    rw [At.val]
    cases o2 with
    | gt => exact w.1 h2
    | eq =>
      have h2 : q.val = y := h2
      cases c with
      | z => exact (w.2.1 h2).1 (by rw [Tm.val])
      | pw e r => exact (w.2.1 h2).2 (Tm.pos_of (by simp))
      | «at» e r => exact (w.2.1 h2).2 (Tm.pos_of (by simp))
    | lt =>
      have w := w.2.2 h2
      cases o3 with
      | lt => exact w.1 h3
      | eq => exact w.2.1 h3
      | gt => exact w.2.2 h3

theorem dia_stage {i j : ℕ} (h : i < j) (p' q' : At) (d : Tm) (l : a < (At.mv j p' q' d).val) :
    Diag a (stage εF i) (At.mv j p' q' d).val = (At.mv j p' q' d).val := by
  have jj := support epsilon_jump j
  have fx := base_fix_of_sec p'.val jj.normal (jj.eps.pos 0) q'.val_pos (At.mv_mem j p' q' d)
  exact (stage_large_mem epsilon_jump h ⟨_,fx⟩).2 _ l

theorem dia_pos {i : ℕ} (p' q' : At) (d : Tm) (h : a < p'.val) :
    Diag a (stage εF i) (At.mv i p' q' d).val = (At.mv i p' q' d).val := by
  have jj := support epsilon_jump i
  have fx := sec_fix p'.val jj.normal (jj.eps.pos 0) q'.val_pos (At.mv_mem i p' q' d)
  rw [sec_zero_coef] at fx
  exact fx.2 _ h

/-- A point of the larger coefficient is fixed for the smaller one. -/
theorem coef_fix {i : ℕ} {p p' q q' : At} (d : Tm) (hp : p.val = p'.val) (hq : q.val < q'.val) :
    sectionAfter (stage εF i) p.val q.val (At.mv i p' q' d).val = (At.mv i p' q' d).val := by
  have jj := support epsilon_jump i
  have fx := (sec_fix p'.val jj.normal (jj.eps.pos 0) hq (At.mv_mem i p' q' d)).1
  rw [hp]
  exact sectionAfter_eq_self_of_sec_fix jj.normal jj.eps (At.mv_gt i p' q' d) fx

theorem mono_spec {f : O → O} (m : StrictMono f) {o : Ordering} (h : o.Compares x y) : o.Compares (f x) (f y) := by
  cases o with
  | lt => exact m h
  | eq => exact congrArg f h
  | gt => exact m h

theorem c_spec : ∀ k : ℕ,
    (∀ u v : At, u.Nf → v.Nf → u.wt + v.wt < k → (cA k u v).Compares u.val v.val) ∧
    (∀ (t : Tm) (v : At), t.Nf → v.Nf → t.wt + v.wt < k → (cT k t v).Compares t.val v.val) ∧
    (∀ t t' : Tm, t.Nf → t'.Nf → t.wt + t'.wt < k → (cTT k t t').Compares t.val t'.val)
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k+1 => by
    obtain ⟨iA,iT,iTT⟩ := c_spec k
    refine ⟨fun u v hu hv l => ?_,fun t v ht hv l => ?_,fun t t' ht ht' l => ?_⟩
    · -- an index against a fixed point
      have ixv : ∀ {c : Tm} {v : At}, (At.ix c).Nf → v.Nf → ε_ v.val = v.val → c.wt + v.wt < k → (cT k c v).Compares (At.ix c).val v.val := by
        intro c v hc hv fx l
        have q := lift_eps (iT c v hc.1 hv l)
        rw [fx] at q
        rw [At.ix_fix]; exact q
      cases u with
      | sd => cases v with
        | sd => exact rfl
        | ix c =>
          rw [cA]
          simp only [At.wt] at l
          exact swap_spec (ixv hv hu At.sd_fix (by simp only [At.wt]; omega))
        | mv i p q d =>
          have h4 := hv.2.2.2.1
          rw [cA]
          change At.sd.val < _
          rw [show At.sd.val = coreBound by rw [At.val]]
          exact h4.trans_lt (At.mv_gt i p q d)
      | ix c => cases v with
        | sd =>
          rw [cA]
          simp only [At.wt] at l
          exact ixv hu hv At.sd_fix (by simp only [At.wt]; omega)
        | ix d =>
          rw [cA,At.ix_fix,At.ix_fix]
          simp only [At.wt] at l
          exact lift_eps (iTT c d hu.1 hv.1 (by omega))
        | mv i p q d =>
          rw [cA]
          simp only [At.wt] at l
          exact ixv hu hv (At.mv_fix i p q d) (by simp only [At.wt]; omega)
      | mv i p q c => cases v with
        | sd =>
          have h4 := hu.2.2.2.1
          rw [cA]
          change At.sd.val < _
          rw [show At.sd.val = coreBound by rw [At.val]]
          exact h4.trans_lt (At.mv_gt i p q c)
        | ix d =>
          rw [cA]
          simp only [At.wt] at l
          exact swap_spec (ixv hv hu (At.mv_fix i p q c) (by simp only [At.wt]; omega))
        | mv j p' q' d =>
          have hu' := hu; have hv' := hv
          obtain ⟨np,nq,nc,_,_,_⟩ := hu
          obtain ⟨np',nq',nd,_,_,_⟩ := hv
          have wu : (At.mv i p q c).wt = 1 + p.wt + q.wt + c.wt := by rw [At.wt]
          have wv : (At.mv j p' q' d).wt = 1 + p'.wt + q'.wt + d.wt := by rw [At.wt]
          rw [wu,wv] at l
          have L := dia_spec (i:=i) (q:=q) (iA p _ np hv' (by omega)) (iA q _ nq hv' (by omega)) (iT c _ nc hv' (by omega))
          have R := dia_spec (i:=j) (q:=q') (iA p' _ np' hu' (by omega)) (iA q' _ nq' hu' (by omega)) (iT d _ nd hu' (by omega))
          rw [cA]
          split_ifs with h1 h2
          · exact L fun w => dia_stage h1 p' q' d w
          · exact swap_spec (R fun w => dia_stage h2 p q c w)
          · obtain rfl : i = j := by omega
            have P := iA p p' np np' (by omega)
            have Q := iA q q' nq nq' (by omega)
            have jj := support epsilon_jump i
            cases e : cA k p p' with
            | lt => rw [e] at P; exact L fun _ => dia_pos p' q' d P
            | gt => rw [e] at P; exact swap_spec (R fun _ => dia_pos p q c P)
            | eq =>
              rw [e] at P
              have P : p.val = p'.val := P
              cases e' : cA k q q' with
              | lt =>
                rw [e'] at Q
                have w := mono_spec (section_normal jj.normal jj.eps p.val q.val).strictMono (iT c _ nc hv' (by omega))
                rw [coef_fix d P Q] at w
                dsimp only
                rw [At.val]; exact w
              | gt =>
                rw [e'] at Q
                have w := mono_spec (section_normal jj.normal jj.eps p'.val q'.val).strictMono (iT d _ nd hu' (by omega))
                rw [coef_fix c P.symm Q] at w
                dsimp only
                refine swap_spec ?_
                rw [At.val]; exact w
              | eq =>
                rw [e'] at Q
                have w := mono_spec (section_normal jj.normal jj.eps p.val q.val).strictMono (iTT c d nc nd (by omega))
                rw [At.val,At.val,← P,← (show q.val = q'.val from Q)]; exact w
    · have ve := v.val_eps
      cases t with
      | z => rw [cT,Tm.val]; exact v.val_pos
      | pw e r =>
        obtain ⟨ne,nr,lr,nx⟩ := ht
        rw [Tm.wt] at l
        have q := iT e v ne hv (by omega)
        rw [cT,Tm.val]
        cases c : cT k e v with
        | lt =>
          rw [c] at q
          have w := lt_by_head (t:=0) q lr
          rwa [ve,add_zero] at w
        | eq =>
          rw [c] at q
          have q : e.val = v.val := q
          exact absurd (by rw [q,ve]) nx
        | gt =>
          rw [c] at q
          exact (show v.val < e.val from q).trans_le ((right_le_opow _ one_lt_omega0).trans le_self_add)
      | «at» b r =>
        obtain ⟨nb,nr,lr⟩ := ht
        rw [Tm.wt] at l
        have q := iA b v nb hv (by omega)
        rw [cT,Tm.val]
        cases c : cA k b v with
        | lt =>
          rw [c] at q
          have w := lt_by_head (t:=0) q lr
          rwa [ve,b.val_eps,add_zero] at w
        | eq =>
          rw [c] at q
          have q : b.val = v.val := q
          rw [← q]
          cases r with
          | z => change b.val + Tm.z.val = _; rw [Tm.val,add_zero]
          | pw e s => exact lt_add_of_pos_right _ (Tm.pos_of (by simp))
          | «at» e s => exact lt_add_of_pos_right _ (Tm.pos_of (by simp))
        | gt => rw [c] at q; exact (show v.val < b.val from q).trans_le le_self_add
    · -- a power against an epsilon number with a rest
      have pa : ∀ {e r : Tm} {b : At} {s : Tm}, (Tm.pw e r).Nf → (Tm.at b s).Nf → e.wt + b.wt < k →
          (cT k e b).Compares (Tm.pw e r).val (Tm.at b s).val := by
        intro e r b s h h' l
        obtain ⟨ne,nr,lr,nx⟩ := h
        obtain ⟨nb,ns,ls⟩ := h'
        have q := iT e b ne nb l
        rw [Tm.val,Tm.val]
        cases c : cT k e b with
        | lt =>
          rw [c] at q
          have w := lt_by_head (t:=s.val) q lr
          rwa [b.val_eps] at w
        | eq =>
          rw [c] at q
          have q : e.val = b.val := q
          exact absurd (by rw [q,b.val_eps]) nx
        | gt =>
          rw [c] at q
          have w := lt_by_head (t:=r.val) q ls
          rwa [b.val_eps] at w
      have two : ∀ {x x' s s' : O} {o o' : Ordering}, o.Compares x x' → o'.Compares s s' → s < (ω:O)^(x+1) → s' < (ω:O)^(x'+1) →
          (o.then o').Compares ((ω:O)^x+s) ((ω:O)^x'+s') := by
        intro x x' s s' o o' p q l l'
        cases o with
        | lt => exact lt_by_head p l
        | gt => exact lt_by_head p l'
        | eq =>
          obtain rfl : x = x' := p
          cases o' with
          | lt => exact add_lt_add_right (show s < s' from q) _
          | eq => exact congrArg _ (show s = s' from q)
          | gt => exact add_lt_add_right (show s' < s from q) _
      cases t with
      | z => cases t' with
        | z => exact rfl
        | pw e r => rw [cTT,show Tm.z.val = 0 by rw [Tm.val]]; exact Tm.pos_of (by simp)
        | «at» a r => rw [cTT,show Tm.z.val = 0 by rw [Tm.val]]; exact Tm.pos_of (by simp)
      | pw e r => cases t' with
        | z => rw [cTT,show Tm.z.val = 0 by rw [Tm.val]]; exact Tm.pos_of (by simp)
        | pw e' r' =>
          simp only [Tm.wt] at l
          rw [cTT,Tm.val,Tm.val]
          exact two (iTT e e' ht.1 ht'.1 (by omega)) (iTT r r' ht.2.1 ht'.2.1 (by omega)) ht.2.2.1 ht'.2.2.1
        | «at» a r' => simp only [Tm.wt] at l; rw [cTT]; exact pa ht ht' (by omega)
      | «at» a r => cases t' with
        | z => rw [cTT,show Tm.z.val = 0 by rw [Tm.val]]; exact Tm.pos_of (by simp)
        | pw e' r' => simp only [Tm.wt] at l; rw [cTT]; exact swap_spec (pa ht' ht (by omega))
        | «at» a' r' =>
          simp only [Tm.wt] at l
          have w := two (iA a a' ht.1 ht'.1 (by omega)) (iTT r r' ht.2.1 ht'.2.1 (by omega)) ht.2.2 ht'.2.2
          rw [a.val_eps,a'.val_eps] at w
          rw [cTT,Tm.val,Tm.val]; exact w

/-- **Exact comparison.** -/
def cmpA (a b : At) : Ordering := cA (a.wt+b.wt+1) a b
def cmpTA (t : Tm) (a : At) : Ordering := cT (t.wt+a.wt+1) t a
def cmpT (t s : Tm) : Ordering := cTT (t.wt+s.wt+1) t s
theorem cmpA_spec {a b : At} (h : a.Nf) (k : b.Nf) : (cmpA a b).Compares a.val b.val := (c_spec _).1 a b h k (Nat.lt_succ_self _)
theorem cmpTA_spec {t : Tm} {a : At} (h : t.Nf) (k : a.Nf) : (cmpTA t a).Compares t.val a.val := (c_spec _).2.1 t a h k (Nat.lt_succ_self _)
theorem cmpT_spec {t s : Tm} (h : t.Nf) (k : s.Nf) : (cmpT t s).Compares t.val s.val := (c_spec _).2.2 t s h k (Nat.lt_succ_self _)
theorem cmpT_lt {t s : Tm} (h : t.Nf) (k : s.Nf) : cmpT t s = .lt ↔ t.val < s.val := (cmpT_spec h k).eq_lt
theorem cmpT_eq {t s : Tm} (h : t.Nf) (k : s.Nf) : cmpT t s = .eq ↔ t.val = s.val := (cmpT_spec h k).eq_eq
theorem cmpA_lt {t s : At} (h : t.Nf) (k : s.Nf) : cmpA t s = .lt ↔ t.val < s.val := (cmpA_spec h k).eq_lt
theorem cmpA_eq {t s : At} (h : t.Nf) (k : s.Nf) : cmpA t s = .eq ↔ t.val = s.val := (cmpA_spec h k).eq_eq
theorem cmpA_gt {t s : At} (h : t.Nf) (k : s.Nf) : cmpA t s = .gt ↔ s.val < t.val := (cmpA_spec h k).eq_gt
theorem cmpTA_lt {t : Tm} {s : At} (h : t.Nf) (k : s.Nf) : cmpTA t s = .lt ↔ t.val < s.val := (cmpTA_spec h k).eq_lt

/-! ## Uniqueness -/

/-- A normal point is not a fixed point of its own step with smaller data. -/
theorem mv_low {i : ℕ} {p q : At} {c : Tm} (h : (At.mv i p q c).Nf) (e : (At.mv i p q c).val = y)
    (fx : p.val < y → Diag p.val (stage εF i) y = y) : False := by
  have j := support epsilon_jump i
  have pu := At.mv_gt i p q c
  obtain ⟨_,_,_,_,hq,hc⟩ := h
  rw [← At.val,e] at hq hc
  rw [e] at pu
  have w := ((sectionAfter_cmp_of_diag j.normal j.eps pu (fx pu) (b:=q.val) (c:=c.val)).2.2 hq).1 hc
  rw [At.val] at e
  exact absurd e w.ne

theorem mv_coef {i : ℕ} {p p' q q' : At} {c d : Tm} (h : (At.mv i p q c).Nf) (e : (At.mv i p q c).val = (At.mv i p' q' d).val)
    (hp : p.val = p'.val) (hq : q.val < q'.val) : False := by
  have jj := support epsilon_jump i
  have w := coef_fix (i:=i) d hp hq
  obtain ⟨_,_,_,_,_,hc⟩ := h
  rw [← At.val,e] at hc
  have l := (section_normal jj.normal jj.eps p.val q.val).strictMono hc
  rw [w,← e,At.val] at l
  exact lt_irrefl _ l

theorem ix_ne {c : Tm} (h : (At.ix c).Nf) (fx : ε_ y = y) : (At.ix c).val ≠ y := by
  intro e
  rw [At.ix_fix] at e
  have q : c.val = y := epsilon_jump.normal.strictMono.injective (e.trans fx.symm)
  exact h.2 (e.trans q.symm)

theorem head_inj {x y s t : O} (p : s < (ω:O)^(x+1)) (q : t < (ω:O)^(y+1)) (e : (ω:O)^x+s = (ω:O)^y+t) : x = y ∧ s = t := by
  have eq : x = y := by
    rcases lt_trichotomy x y with l|l|l
    · exact absurd e (lt_by_head l p).ne
    · exact l
    · exact absurd e (lt_by_head l q).ne'
  subst eq
  exact ⟨rfl,add_left_cancel e⟩

mutual
/-- **Normal terms with the same value are equal.** -/
theorem At.inj : ∀ (a b : At), a.Nf → b.Nf → a.val = b.val → a = b
  | .sd, .sd, _, _, _ => rfl
  | .sd, .ix c, _, k, e => absurd e.symm (ix_ne k At.sd_fix)
  | .ix c, .sd, h, _, e => absurd e (ix_ne h At.sd_fix)
  | .ix c, .mv i p q d, h, _, e => absurd e (ix_ne h (At.mv_fix i p q d))
  | .mv i p q d, .ix c, _, k, e => absurd e.symm (ix_ne k (At.mv_fix i p q d))
  | .sd, .mv i p q d, _, k, e => by
    have l := k.2.2.2.1.trans_lt (At.mv_gt i p q d)
    rw [← e,At.val] at l; exact absurd l (lt_irrefl _)
  | .mv i p q d, .sd, h, _, e => by
    have l := h.2.2.2.1.trans_lt (At.mv_gt i p q d)
    rw [e,At.val] at l; exact absurd l (lt_irrefl _)
  | .ix c, .ix d, h, k, e => by
    rw [At.ix_fix,At.ix_fix] at e
    rw [Tm.inj c d h.1 k.1 (epsilon_jump.normal.strictMono.injective e)]
  | .mv i p q c, .mv j p' q' d, h, k, e => by
    rcases lt_trichotomy i j with l|rfl|l
    · exact (mv_low h e fun w => dia_stage l p' q' d w).elim
    swap
    · exact (mv_low k e.symm fun w => dia_stage l p q c w).elim
    rcases lt_trichotomy p.val p'.val with l|hp|l
    · exact (mv_low h e fun _ => dia_pos p' q' d l).elim
    swap
    · exact (mv_low k e.symm fun _ => dia_pos p q c l).elim
    rcases lt_trichotomy q.val q'.val with l|hq|l
    · exact (mv_coef h e hp l).elim
    swap
    · exact (mv_coef k e.symm hp.symm l).elim
    have jj := support epsilon_jump i
    obtain rfl := At.inj p p' h.1 k.1 hp
    obtain rfl := At.inj q q' h.2.1 k.2.1 hq
    rw [At.val,At.val] at e
    rw [Tm.inj c d h.2.2.1 k.2.2.1 ((section_normal jj.normal jj.eps p.val q.val).strictMono.injective e)]
theorem Tm.inj : ∀ (s t : Tm), s.Nf → t.Nf → s.val = t.val → s = t
  | .z, .z, _, _, _ => rfl
  | .z, .pw e r, _, _, h => (Tm.val_eq_zero (h.symm.trans (by rw [Tm.val]))).symm
  | .z, .at a r, _, _, h => (Tm.val_eq_zero (h.symm.trans (by rw [Tm.val]))).symm
  | .pw e r, .z, _, _, h => Tm.val_eq_zero (h.trans (by rw [Tm.val]))
  | .at a r, .z, _, _, h => Tm.val_eq_zero (h.trans (by rw [Tm.val]))
  | .pw e r, .pw e' r', h, k, q => by
    rw [Tm.val,Tm.val] at q
    obtain ⟨x,y⟩ := head_inj h.2.2.1 k.2.2.1 q
    rw [Tm.inj e e' h.1 k.1 x,Tm.inj r r' h.2.1 k.2.1 y]
  | .pw e r, .at a s, h, k, q => by
    rw [Tm.val,Tm.val,← a.val_eps] at q
    obtain ⟨x,_⟩ := head_inj h.2.2.1 k.2.2 q
    exact absurd (by rw [x,a.val_eps]) h.2.2.2
  | .at a s, .pw e r, h, k, q => by
    rw [Tm.val,Tm.val,← a.val_eps] at q
    obtain ⟨x,_⟩ := head_inj h.2.2 k.2.2.1 q
    exact absurd (by rw [← x,a.val_eps]) k.2.2.2
  | .at a s, .at b t, h, k, q => by
    rw [Tm.val,Tm.val,← a.val_eps,← b.val_eps] at q
    obtain ⟨x,y⟩ := head_inj h.2.2 k.2.2 q
    rw [At.inj a b h.1 k.1 x,Tm.inj s t h.2.1 k.2.1 y]
end

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
