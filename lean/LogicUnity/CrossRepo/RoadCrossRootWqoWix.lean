import LogicUnity.CrossRepo.RoadCrossRootWqoWar
/-!
# CROSS-ROOT: the index of an epsilon number of the wider class relative to a step
`SK`: the ε-step (`none`) or an inscribed step. `idx`: the index of an atom, up to one step (`idx_spec`). `outA k a d`: the epsilon number
`d` places after `a` in the step `k`, normal and exact for infinite `d` (`outA_spec`).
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
variable {x y a b s r z m : O} {i j : ℕ} {p q p' q' u v : At} {c d : Tm}

/-- The key of a step; `none` is the ε-step. -/
abbrev SK := Option (ℕ × At × At)
noncomputable def gf : SK → O → O
  | none => εF
  | some (i,p,q) => level p.val (stage εF i) q.val
structure KNf (p q : At) : Prop where
  pos : p.Nf
  coef : q.Nf
  lp : coreBound ≤ p.val
  lq : coreBound ≤ q.val
def SNf : SK → Prop
  | none => True
  | some (_,p,q) => KNf p q

/-- The order of the steps. -/
def KLe (i : ℕ) (p q : At) (j : ℕ) (p' q' : At) : Prop := i < j ∨ (i = j ∧ p.val < p'.val) ∨ (i = j ∧ p.val = p'.val ∧ q.val < q'.val)
def kltB (i : ℕ) (p q : At) (j : ℕ) (p' q' : At) : Bool :=
  decide (i < j) || (decide (i = j) && (cmpA p p' == .lt || (decide (p = p') && cmpA q q' == .lt)))
theorem klt_iff (np : p.Nf) (nq : q.Nf) (np' : p'.Nf) (nq' : q'.Nf) : kltB i p q j p' q' = true ↔ KLe i p q j p' q' := by
  simp only [kltB,KLe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,cmpA_lt np np',cmpA_lt nq nq']
  constructor
  · rintro (h|⟨h,h'|⟨h',h''⟩⟩)
    · exact .inl h
    · exact .inr (.inl ⟨h,h'⟩)
    · exact .inr (.inr ⟨h,by rw [h'],h''⟩)
  · rintro (h|⟨h,h'⟩|⟨h,h',h''⟩)
    · exact .inl h
    · exact .inr ⟨h,.inl h'⟩
    · exact .inr ⟨h,.inr ⟨At.inj _ _ np np' h',h''⟩⟩
theorem kle_total (np : p.Nf) (nq : q.Nf) (np' : p'.Nf) (nq' : q'.Nf) (ne : ¬ (i = j ∧ p = p' ∧ q = q')) :
    KLe i p q j p' q' ∨ KLe j p' q' i p q := by
  unfold KLe
  rcases lt_trichotomy i j with h|h|h
  · exact .inl (.inl h)
  swap
  · exact .inr (.inl h)
  rcases lt_trichotomy p.val p'.val with h1|h1|h1
  · exact .inl (.inr (.inl ⟨h,h1⟩))
  swap
  · exact .inr (.inr (.inl ⟨h.symm,h1⟩))
  rcases lt_trichotomy q.val q'.val with h2|h2|h2
  · exact .inl (.inr (.inr ⟨h,h1,h2⟩))
  · exact absurd ⟨h,At.inj _ _ np np' h1,At.inj _ _ nq nq' h2⟩ ne
  · exact .inr (.inr (.inr ⟨h.symm,h1.symm,h2⟩))

/-! ## The index -/

/-- The larger of two terms. -/
def tmax (s t : Tm) : Tm := if cmpT s t = .lt then t else s

mutual
/-- The number of points of the step up to an atom, less one. -/
def idA (i : ℕ) (p q : At) : At → Tm
  | .sd => .z
  | .ix c => idT i p q c
  | .mv j p' q' c =>
    let a := At.mv j p' q' c
    if cmpA a p != .gt then .z else
    if i = j ∧ p = p' ∧ q = q' then c else
    if kltB i p q j p' q' = true then (if cmpA q a == .lt then .at a .z else .z) else
      tmax (tmax (idA i p q p') (idA i p q q')) (idT i p q c)
/-- The same for the largest epsilon number up to a term. -/
def idT (i : ℕ) (p q : At) : Tm → Tm
  | .z => .z
  | .pw e _ => idT i p q e
  | .at a _ => idA i p q a
end

/-- `t` is the offset, or one less. -/
structure Near (S : O → O) (z : O) (t : Tm) : Prop where
  nf : t.Nf
  lo : t.val ≤ offset S z
  hi : offset S z ≤ t.val+1

theorem near_congr {S : O → O} {t : Tm} (h : Near S m t) (e : ∀ c, S c ≤ z ↔ S c ≤ m) : Near S z t := by
  have q := offset_congr e
  exact ⟨h.nf,by rw [q]; exact h.lo,by rw [q]; exact h.hi⟩

theorem near_zero {S : O → O} (n : IsNormal S) (h : z < S 0) : Near S z .z := by
  refine ⟨nz_z,?_,?_⟩ <;> rw [offset_zero n h,vz]
  exact zero_le

theorem tmax_nf {s t : Tm} (h : s.Nf) (k : t.Nf) : (tmax s t).Nf ∧ (tmax s t).val = max s.val t.val := by
  unfold tmax
  split_ifs with c
  · exact ⟨k,(max_eq_right ((cmpT_lt h k).mp c).le).symm⟩
  · exact ⟨h,(max_eq_left (not_lt.mp fun l => c ((cmpT_lt h k).mpr l))).symm⟩

theorem near_max {S : O → O} (n : IsNormal S) {s t : Tm} (h : Near S x s) (k : Near S y t) : Near S (max x y) (tmax s t) := by
  obtain ⟨a,b⟩ := tmax_nf h.nf k.nf
  have e : offset S (max x y) = max (offset S x) (offset S y) := (offset_mono n).map_max
  refine ⟨a,?_,?_⟩ <;> rw [e,b]
  · exact max_le_max h.lo k.lo
  · rw [← max_add_add_right]; exact max_le_max h.hi k.hi

theorem sec_mem (i : ℕ) (p q : At) (x : O) : p.val < sectionAfter (stage εF i) p.val q.val x ∧
    sectionAfter (stage εF i) p.val q.val x ∈ Set.range (level p.val (stage εF i) q.val) := by
  have jj := support epsilon_jump i
  exact (section_tail jj.normal jj.eps _ _ _).mp ⟨x,rfl⟩

theorem mem_eps (h : s ∈ Set.range (level a (stage εF i) b)) : (ω:O)^s = s := by
  have jj := support epsilon_jump i
  obtain ⟨y,rfl⟩ := h
  exact jj.eps.atLevel jj.normal _ _ y
theorem one_lt_eps (h : (ω:O)^s = s) : 1 < s := one_lt_omega0.trans_le (epsilon_ge h)

/-- The index of an atom that is a point of a larger step. -/
theorem big_key (h : KLe i p q j p' q') (a : p.val < (At.mv j p' q' c).val) :
    Diag p.val (stage εF i) (At.mv j p' q' c).val = (At.mv j p' q' c).val ∨
      (q.val < (At.mv j p' q' c).val ∧ sectionAfter (stage εF i) p.val q.val (At.mv j p' q' c).val = (At.mv j p' q' c).val) := by
  rcases h with h|⟨rfl,h⟩|⟨rfl,h,h'⟩
  · exact .inl (dia_stage h p' q' c a)
  · exact .inl (dia_pos p' q' c h)
  · have jj := support epsilon_jump i
    exact .inr ⟨h'.trans_le (reach_coeff jj.normal jj.eps (At.mv_mem i p' q' c)),coef_fix c h h'⟩

theorem big_near (na : (At.mv j p' q' c).Nf) (h : KLe i p q j p' q') (a : p.val < (At.mv j p' q' c).val) :
    (q.val < (At.mv j p' q' c).val → Near (sectionAfter (stage εF i) p.val q.val) (At.mv j p' q' c).val (.at (.mv j p' q' c) .z)) ∧
    (¬ q.val < (At.mv j p' q' c).val → Near (sectionAfter (stage εF i) p.val q.val) (At.mv j p' q' c).val .z) := by
  have jj := support epsilon_jump i
  have nS := section_normal jj.normal jj.eps p.val q.val
  have one : offset (sectionAfter (stage εF i) p.val q.val) (At.mv j p' q' c).val = (At.mv j p' q' c).val + 1 →
      Near (sectionAfter (stage εF i) p.val q.val) (At.mv j p' q' c).val (.at (.mv j p' q' c) .z) := fun e =>
    ⟨nf_atom na,by rw [e,vat]; exact le_self_add,by rw [e,vat]⟩
  rcases big_key h a with e|⟨l,e⟩
  · obtain ⟨d1,d2,d3⟩ := diag_index jj.normal jj.eps (b:=q.val) a e
    refine ⟨fun l => one (d1 l),fun l => ?_⟩
    rcases (not_lt.mp l).eq_or_lt with l|l
    · refine ⟨nz_z,?_,?_⟩ <;> rw [d2 l.symm,vz]
      · exact zero_le
      · rw [zero_add]
    · refine ⟨nz_z,?_,?_⟩ <;> rw [d3 l,vz]
      exact zero_le
  · exact ⟨fun _ => one (offset_fixed nS e),fun n => absurd l n⟩

mutual
theorem idA_spec (k : KNf p q) : ∀ (a : At), a.Nf → Near (sectionAfter (stage εF i) p.val q.val) a.val (idA i p q a)
  | .sd, _ => by
    have jj := support epsilon_jump i
    refine near_zero (section_normal jj.normal jj.eps _ _) ?_
    rw [At.val]
    exact k.lp.trans_lt (sec_mem i p q 0).1
  | .ix c, h => by
    rw [idA]
    refine near_congr (idT_spec k c h.1) fun x => ?_
    obtain ⟨g,m⟩ := sec_mem i p q x
    have fx := point_fix q.val_pos (one_lt_eps (mem_eps m)) m
    rw [At.ix_fix]
    constructor
    · intro l
      rw [← fx] at l
      exact epsilon_jump.normal.strictMono.le_iff_le.mp l
    · intro l
      exact l.trans epsilon_jump.normal.strictMono.le_apply
  | .mv j p' q' c, h => by
    have jj := support epsilon_jump i
    have nS := section_normal jj.normal jj.eps p.val q.val
    have cp := cmpA_gt h k.pos
    have hh := h
    obtain ⟨np',nq',nc,_,lq,lc⟩ := h
    rw [← At.val] at lq lc
    rw [idA]
    split_ifs with h1 h2 h3 h4
    · refine near_zero nS (lt_of_le_of_lt ?_ (sec_mem i p q 0).1)
      rw [bne_iff_ne,ne_eq,cp,not_lt] at h1
      exact h1
    · obtain ⟨rfl,rfl,rfl⟩ := h2
      have e := offset_point nS c.val
      rw [← At.val] at e
      exact ⟨nc,by rw [e]; exact le_self_add,by rw [e]⟩
    · have a := cp.mp (by simpa using h1)
      exact (big_near hh ((klt_iff k.pos k.coef np' nq').mp h3) a).1 ((cmpA_lt k.coef hh).mp (by simpa using h4))
    · have a := cp.mp (by simpa using h1)
      exact (big_near hh ((klt_iff k.pos k.coef np' nq').mp h3) a).2 fun l => h4 (by simpa using (cmpA_lt k.coef hh).mpr l)
    · have lt := (kle_total (i:=i) (j:=j) k.pos k.coef np' nq' h2).resolve_left fun l => h3 ((klt_iff k.pos k.coef np' nq').mpr l)
      have w := near_max nS (near_max nS (idA_spec k p' np') (idA_spec k q' nq')) (idT_spec k c nc)
      refine near_congr w fun x => ?_
      obtain ⟨g,m⟩ := sec_mem i p q x
      have j' := support epsilon_jump j
      constructor
      · intro l
        rw [le_max_iff,le_max_iff]
        by_contra t
        push Not at t
        have fx := lower_fixed epsilon_jump q.val_pos m lt t.1.1 t.1.2
        rw [At.val] at l
        exact absurd ((point_le_head j'.normal j'.eps fx t.1.1 (mem_eps m) c.val).mp l) (not_le.mpr t.2)
      · intro l
        rw [le_max_iff,le_max_iff] at l
        rcases l with (l|l)|l
        · exact l.trans (At.mv_gt j p' q' c).le
        · exact l.trans lq.le
        · exact l.trans lc.le
theorem idT_spec (k : KNf p q) : ∀ (c : Tm), c.Nf → Near (sectionAfter (stage εF i) p.val q.val) c.val (idT i p q c)
  | .z, _ => by
    have jj := support epsilon_jump i
    refine near_zero (section_normal jj.normal jj.eps _ _) ?_
    rw [vz]
    exact zero_le.trans_lt (sec_mem i p q 0).1
  | .pw e r, h => by
    rw [idT]
    refine near_congr (idT_spec k e h.1) fun x => ?_
    have es := mem_eps (sec_mem i p q x).2
    rw [tp_spec h es,tp_spec h.1 es,tp]
  | .at a r, h => by
    rw [idT]
    refine near_congr (idA_spec k a h.1) fun x => ?_
    have es := mem_eps (sec_mem i p q x).2
    rw [tp_spec h es,tp]
    exact ⟨fun ⟨b,q,l⟩ => by obtain rfl := Option.some.inj q; exact l,fun l => ⟨_,rfl,l⟩⟩
end

/-- The index in the ε-step. -/
def idE : At → Tm
  | .ix c => c
  | a => .at a .z

theorem idE_spec : ∀ {a : At}, a.Nf → (idE a).Nf ∧ offset εF a.val = (idE a).val + 1
  | .sd,h => ⟨nf_atom h,by rw [show idE .sd = .at .sd .z from rfl,vat]; exact offset_fixed epsilon_jump.normal At.sd_fix⟩
  | .ix c,h => ⟨h.1,by rw [At.ix_fix]; exact offset_point epsilon_jump.normal c.val⟩
  | .mv i p q c,h => ⟨nf_atom h,by rw [show idE (.mv i p q c) = .at (.mv i p q c) .z from rfl,vat]; exact offset_fixed epsilon_jump.normal (At.mv_fix i p q c)⟩

/-! ## The value at an index -/

/-- `ε_c`. -/
def mkI (c : Tm) : At := match c with
  | .at .sd .z => .sd
  | .at (.mv i p q d) .z => .mv i p q d
  | _ => .ix c

theorem mkI_spec (h : c.Nf) : (mkI c).Nf ∧ (mkI c).val = ε_ c.val := by
  unfold mkI
  split
  · exact ⟨trivial,by rw [vat,At.sd_fix]⟩
  next i p q d => exact ⟨h.1,by rw [vat,At.mv_fix]⟩
  next n1 n2 =>
    refine ⟨⟨h,fun e => ?_⟩,At.ix_fix c⟩
    obtain ⟨a,rfl⟩ := Tm.eps_form h (by rw [← e]; exact eps_fix _)
    cases a with
    | sd => exact n1 rfl
    | ix d =>
      rw [vat,At.ix_fix] at e
      exact h.1.2 (epsilon_jump.normal.strictMono.injective e)
    | mv i p q d => exact n2 _ _ _ _ rfl

/-- The point number `c` of an inscribed step. -/
def mkM (i : ℕ) (p q : At) (c : Tm) : At := match c with
  | .at (.mv j p' q' d) .z => let a := At.mv j p' q' d
    if cmpA p a = .lt ∧ cmpA q a = .lt ∧ kltB i p q j p' q' = true then a else .mv i p q c
  | _ => .mv i p q c

theorem mkM_spec (k : KNf p q) (h : c.Nf) (pc : 0 < c.val) :
    (mkM i p q c).Nf ∧ (mkM i p q c).val = sectionAfter (stage εF i) p.val q.val c.val := by
  have jj := support epsilon_jump i
  have nS := section_normal jj.normal jj.eps p.val q.val
  -- the coefficient is below every later point
  have lq : q.val < sectionAfter (stage εF i) p.val q.val c.val :=
    (reach_coeff jj.normal jj.eps (sec_mem i p q 0).2).trans_lt (nS.strictMono pc)
  have go : sectionAfter (stage εF i) p.val q.val c.val ≠ c.val → (At.mv i p q c).Nf ∧ (At.mv i p q c).val =
      sectionAfter (stage εF i) p.val q.val c.val := fun ne =>
    ⟨⟨k.pos,k.coef,h,k.lp,lq,lt_of_le_of_ne nS.strictMono.le_apply ne.symm⟩,by rw [At.val]⟩
  have bad : sectionAfter (stage εF i) p.val q.val c.val = c.val → ∃ j p' q' d, c = .at (.mv j p' q' d) .z ∧
      p.val < (At.mv j p' q' d).val ∧ q.val < (At.mv j p' q' d).val ∧ KLe i p q j p' q' := by
    intro e
    obtain ⟨g,m⟩ := sec_mem i p q c.val
    rw [e] at g m lq
    have es := mem_eps m
    have fx := point_fix q.val_pos (one_lt_eps es) m
    obtain ⟨a,rfl⟩ := Tm.eps_form h es
    rw [vat] at g m lq fx e es
    cases a with
    | sd => rw [At.val] at g; exact absurd k.lp (not_le.mpr g)
    | ix d => exact absurd rfl (ix_ne h.1 fx)
    | mv j p' q' d =>
      refine ⟨j,p',q',d,rfl,g,lq,?_⟩
      have hh := h.1
      obtain ⟨np',nq',nc,_,lq',lc⟩ := h.1
      rw [← At.val] at lq' lc
      by_cases same : i = j ∧ p = p' ∧ q = q'
      · obtain ⟨rfl,rfl,rfl⟩ := same
        have e' : sectionAfter (stage εF i) p.val q.val (At.mv i p q d).val = sectionAfter (stage εF i) p.val q.val d.val := by
          rw [e,At.val]
        exact absurd (nS.strictMono.injective e') lc.ne'
      · refine (kle_total k.pos k.coef np' nq' same).resolve_right fun lt => ?_
        have j' := support epsilon_jump j
        have f' := lower_fixed epsilon_jump q.val_pos m lt (At.mv_gt j p' q' d) lq'
        have w := (point_le_head j'.normal j'.eps f' (At.mv_gt j p' q' d) es d.val).mp (by rw [At.val])
        exact absurd w (not_le.mpr lc)
  unfold mkM
  split
  next j p' q' d =>
    have np := h.1
    dsimp only
    split_ifs with t
    · refine ⟨np,?_⟩
      have a := (cmpA_lt k.pos np).mp t.1
      have b := (cmpA_lt k.coef np).mp t.2.1
      rw [vat]
      rcases big_key ((klt_iff k.pos k.coef np.1 np.2.1).mp t.2.2) a with e|e
      · exact (((sectionAfter_cmp_of_diag jj.normal jj.eps (b:=q.val) (c:=(At.mv j p' q' d).val) a e).2.2 b).2.1 rfl).symm
      · exact e.2.symm
    · refine go fun e => t ?_
      obtain ⟨j1,p1,q1,d1,eq,a,b,l⟩ := bad e
      injection eq with eq _
      injection eq with e1 e2 e3 e4
      subst e1 e2 e3 e4
      exact ⟨(cmpA_lt k.pos np).mpr a,(cmpA_lt k.coef np).mpr b,(klt_iff k.pos k.coef np.1 np.2.1).mpr l⟩
  next n =>
    refine go fun e => ?_
    obtain ⟨j1,p1,q1,d1,eq,_⟩ := bad e
    exact n _ _ _ _ eq

/-- The epsilon number `d` places after `a` in the step `k`. -/
def outA : SK → At → Tm → At
  | none, a, d => mkI (add (idE a) d)
  | some (i,p,q), a, d => mkM i p q (add (idA i p q a) d)

/-- **The rank of a row, in terms.** -/
theorem outA_spec : ∀ {k : SK} {a : At} {d : Tm}, SNf k → a.Nf → d.Nf → ω ≤ d.val →
    (outA k a d).Nf ∧ (outA k a d).val = gf k (offset (gf k) a.val + d.val)
  | none,a,d,_,ha,hd,om => by
    obtain ⟨n,e⟩ := idE_spec ha
    obtain ⟨n',e'⟩ := add_spec n hd
    obtain ⟨n'',e''⟩ := mkI_spec n'
    refine ⟨n'',?_⟩
    change (mkI _).val = ε_ (offset εF a.val + d.val)
    rw [e'',e',e,add_assoc,Ordinal.one_add_of_omega0_le om]
  | some (i,p,q),a,d,hk,ha,hd,om => by
    have jj := support epsilon_jump i
    have N := idA_spec (i:=i) hk a ha
    obtain ⟨n',e'⟩ := add_spec N.nf hd
    have pd := omega0_pos.trans_le om
    obtain ⟨n'',e''⟩ := mkM_spec (i:=i) hk n' (by rw [e']; exact pd.trans_le le_add_self)
    refine ⟨n'',?_⟩
    change (mkM i p q _).val = level p.val (stage εF i) q.val (offset (level p.val (stage εF i) q.val) a.val + d.val)
    rw [rank_via_section jj.normal jj.eps q.val_pos a.val om,e'',e']
    congr 1
    refine le_antisymm (add_le_add_left N.lo _) ((add_le_add_left N.hi _).trans_eq ?_)
    rw [add_assoc,Ordinal.one_add_of_omega0_le om]

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
