import LogicUnity.CrossRepo.RoadCrossRootComposeRTape
/-!
# The literal block of a term is in place under the first chain root
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace Tm

theorem lift4 (p q : ℕ) (X : Pat) : liftAt 4 p (liftAt 4 q X) = liftAt 4 (q+p) X := by
  simp only [liftAt,List.map_map]
  refine List.map_congr_left fun r _ => ?_
  have e : sh 4 p ∘ sh 4 q = sh 4 (q+p) := by
    funext i; simp only [Function.comp_apply,sh]; split_ifs <;> omega
  simp only [Function.comp_apply,mapRow,List.map_map,e]

theorem product_assoc (U V W : Pat) :
    product (product U V) W = product U (product V W) := by
  simp only [product,lift_append,lift4,List.append_assoc,List.length_append,Above.lift_len]
  rw [Nat.add_comm U.length V.length]

theorem copies_step (U : Pat) (k : ℕ) :
    RawTransientClosure.copies 4 U (k+1) = product (RawTransientClosure.copies 4 U k) U := by
  simp only [product,liftAt,RawTransientClosure.copies_len,RawTransientClosure.copies]

structure Lib (U : Pat) (x : O) : Prop where
  block : Block U (ω^x)
  cuts : ∀ ⦃t⦄, Nf t → val t < x → InPlace U (Calc.initial (pTape t))

theorem rep_tape {e r : Tm} (h : Nf e) (k : Nf r) (l : val r < ω^(val e+1)) : ∀ n,
    pTape (rep e n r) = product (RawTransientClosure.copies 4 (sT e) n) (pTape r) := by
  intro n
  induction n generalizing r with
  | zero =>
    simp only [rep,RawTransientClosure.copies,product,liftAt,List.nil_append,List.length_nil]
    exact ((List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)).symm
  | succ n ih =>
    have sw : ∀ n, rep e (n+1) r = rep e n (cons e r) := by
      intro n
      induction n with
      | zero => rfl
      | succ n jh => rw [rep,jh]; rfl
    have c := nf_cons h k l
    rw [sw,ih c (head_lt l),pTape_cons c h,copies_step,product_assoc]

/-- Cuts below finitely many copies of a summand block. -/
theorem copies_cuts {e : Tm} (h : Nf e) (b : Block (sT e) (ω^((ω:O)^val e)))
    (p : ∀ ⦃t⦄, Nf t → val t < ω^val e → InPlace (sT e) (Calc.initial (pTape t))) :
    ∀ (k : ℕ) ⦃t⦄, Nf t → val t < ω^val e*(k:O) →
      InPlace (RawTransientClosure.copies 4 (sT e) k) (Calc.initial (pTape t)) := by
  intro k
  have bk : ∀ k : ℕ, Block (RawTransientClosure.copies 4 (sT e) k) (ω^((ω:O)^val e*(k:O))) := by
    intro k
    induction k with
    | zero => simpa [RawTransientClosure.copies] using unit
    | succ k ih =>
      rw [copies_step,Nat.cast_succ,mul_add_one,opow_add]
      exact ih.mul b
  induction k with
  | zero => intro t _ l; exact absurd l (by simp)
  | succ k ih =>
    intro t n l
    rw [copies_step]
    rcases lt_or_ge (val t) (ω^val e*(k:O)) with q|q
    · exact .pre (List.prefix_append ..) (ih n q)
    have a := Ordinal.add_sub_cancel_of_le q
    have small : val t-ω^val e*(k:O) < ω^val e := by
      rw [Nat.cast_succ,mul_add_one] at l
      exact lt_of_add_lt_add_left (a.trans_lt l)
    -- the remainder is a term: cut the first copies off
    have peel : ∀ (k : ℕ) {t : Tm}, Nf t → ω^val e*(k:O) ≤ val t →
        val t < ω^(val e+1) → ∃ r, Nf r ∧ ω^val e*(k:O)+val r = val t := by
      intro k t n q _
      obtain ⟨m,ek⟩ := rep_spec h (r:=z) trivial (opow_pos _ omega0_pos) k
      have ev : val (rep e k z) = ω^val e*(k:O) := by rw [ek.1]; simp [val]
      obtain ⟨u,v⟩ := sub_spec n m (ev ▸ q)
      exact ⟨_,u,by rw [←ev,v]⟩
    have up : val t < ω^(val e+1) := by
      refine l.trans ?_
      rw [opow_add_one]
      exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (opow_pos _ omega0_pos)
    obtain ⟨r,nr,er⟩ := peel k n q up
    have rs : val r < ω^val e := by
      have : val r = val t-ω^val e*(k:O) := add_left_cancel (er.trans a.symm)
      rwa [this]
    have rl : val r < ω^(val e+1) := rs.trans
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one _))
    obtain ⟨nt,et,_⟩ := rep_spec h nr rl k
    obtain rfl := val_inj n nt (by rw [et,er])
    rw [rep_tape h nr rl k]
    have w := InPlace.layered (pivot:=0) (bk k) (p nr rs) b
    rwa [layer_mul,initial_product] at w

/-- Cuts below a layer over a base. -/
theorem layer_cuts {g : Option NONote} {n : ℕ} (hg : Low g) (lib : Lib (tow g n) (tv g n))
    {y : O} (hy : y ≤ tv g n) (yp : y ≤ powerLimit) {V : Pat} (q : Lib V y) :
    ∀ ⦃t⦄, Nf t → val t < tv g n*ω^y → InPlace (layer 1 (tow g n) V) (Calc.initial (pTape t)) := by
  have l := tow_pos g n
  induction y using Ordinal.limitRecOn generalizing V with
  | zero =>
    intro t h v
    have a := q.block
    rw [opow_zero] at a
    have e : V = [] := by
      by_contra c
      exact lt_irrefl _ (a.large (List.length_pos_iff.mpr c))
    rw [e,layer_nil]
    exact lib.cuts h (by simpa using v)
  | add_one y ih =>
    intro t h v
    have y1 : y < y+1 := lt_add_one y
    obtain ⟨s,ns,rfl⟩ := term_exists (y1.trans_le yp)
    have d := q.cuts ns y1
    have bs := pTape_block ns (y1.trans_le yp)
    have qs : Lib (pTape s) (val s) := ⟨bs,fun r nr lr => initial_below q.block bs
      (pTape_block nr (lr.trans (y1.trans_le yp))) d.forget (q.cuts nr (lr.trans y1))
      ((opow_lt_opow_iff_right one_lt_omega0).mpr lr)⟩
    -- the summand whose block is this layer
    obtain ⟨nT,vT⟩ := eT_spec g n
    obtain ⟨ne,ve⟩ := add_spec nT ns
    have loc : Loc g n (add (eT g n) s) := by
      refine ⟨ve ▸ le_self_add,?_⟩
      rw [ve,eT_next]
      exact add_lt_add_right (y1.trans_le hy) _
    have es := sT_eq ne ns loc ve
    have pw : (ω:O)^val (add (eT g n) s) = tv g n*ω^val s := by rw [ve,opow_add,vT]
    have bl : Block (layer 1 (tow g n) (pTape s)) (ω^(tv g n*ω^val s)) := by
      have := lib.block.opow bs l
      rwa [←opow_mul] at this
    rw [opow_add_one,←mul_assoc,←iSup_mul_natCast] at v
    obtain ⟨k,m⟩ := Ordinal.lt_iSup_iff.mp v
    have cc := copies_cuts ne (by rw [es,pw]; exact bl)
      (by rw [es,pw]; exact ih (y1.le.trans hy) (y1.le.trans yp) qs) k h (by rw [pw]; exact m)
    rw [es] at cc
    have w := InPlace.layered (pivot:=1) lib.block d q.block
    rw [pow_initial l] at w
    exact w.trans ((fourth_copy bl (by simp only [layer,List.length_append]; omega) k).trans cc)
  | limit y lim ih =>
    intro t h v
    have norm := (isNormal_mul_right (tv_pos g n)).comp (isNormal_opow one_lt_omega0)
    obtain ⟨ξ,lt,m⟩ := (norm.lt_iff_exists_lt lim).mp v
    obtain ⟨s,ns,rfl⟩ := term_exists (lt.trans_le yp)
    have d := q.cuts ns lt
    have bs := pTape_block ns (lt.trans_le yp)
    have qs : Lib (pTape s) (val s) := ⟨bs,fun r nr lr => initial_below q.block bs
      (pTape_block nr (lr.trans (lt.trans_le yp))) d.forget (q.cuts nr (lr.trans lt))
      ((opow_lt_opow_iff_right one_lt_omega0).mpr lr)⟩
    exact (InPlace.layered lib.block d.forget q.block).trans
      (ih _ lt (lt.le.trans hy) (lt.le.trans yp) qs h m)

/-- The towers stay below the limit. -/
theorem tv_limit {g : Option NONote} (h : Low g) : ∀ n, tv g n < powerLimit
  | 0 => by
    cases g with
    | none => exact one_lt_omega0.trans (omega0_lt_epsilon _)
    | some f => exact base_step.normal.strictMono h
  | n+1 => powerLimit_mul (tv_limit h n) (powerLimit_omega (tv_limit h n))

theorem tow_lib {g : Option NONote} (h : Low g) (b : Lib (bot g) (bv g)) :
    ∀ n, Lib (tow g n) (tv g n)
  | 0 => b
  | n+1 => ⟨tow_block h (n+1),fun _ nt lt => inplace_stub (tow_block h n) (tow_pos g n)
      (layer_cuts h (tow_lib h b n) le_rfl (tv_limit h n).le (tow_lib h b n) nt lt)⟩

theorem lib_omega : Lib (bot none) (bv none) := by
  refine ⟨bot_block trivial,fun t _ l => ?_⟩
  obtain rfl := val_eq_zero (Order.lt_one_iff.mp l)
  exact .refl _

theorem tow_none (n : ℕ) : tow none n = smallTower n := by
  induction n with
  | zero => rw [smallTower,sequence_zero]; rfl
  | succ n ih => rw [smallTower_step,←ih]; rfl

theorem tow_run (g : Option NONote) (n : ℕ) : tow g n = diagonalRun (bot g) n := by
  induction n with
  | zero => rw [diagonalRun,sequence_zero]; rfl
  | succ n ih => rw [diagonalRun_step (show 0 < (bot g).length from tow_pos g 0),←ih]; rfl

/-- **In place.** The literal block of a normal term below the limit, with its initial node, is
in place under the first chain root. -/
theorem pTape_place {t : Tm} (h : Nf t) (l : val t < powerLimit) :
    InPlace factorRows (Calc.initial (pTape t)) := by
  suffices ∀ a : O, a ≤ (ω:O)^ω → ∀ ⦃t⦄, Nf t → val t < ε_ a →
      InPlace factorRows (Calc.initial (pTape t)) from this _ le_rfl h l
  intro a
  have zero : ∀ ⦃t⦄, Nf t → val t < ε₀ → InPlace factorRows (Calc.initial (pTape t)) := by
    intro t h l
    have e : top t = none := (top_spec h).unique (h:=none) l
    have b := below_tow h
    rw [e] at b
    exact (tow_none _ ▸ tower_in_factor _).trans ((tow_lib (g:=none) trivial lib_omega (sz t)).cuts h b)
  induction a using Ordinal.limitRecOn with
  | zero => exact fun _ => zero
  | add_one a ih =>
    intro la t h l
    have la' : a < (ω:O)^ω := (lt_add_one a).trans_le la
    have ih := ih la'.le
    rcases lt_or_ge (val t) (ε_ a) with q|q
    · exact ih h q
    have small : (ω:O)^ω < ε₀ :=
      ((isNormal_opow one_lt_omega0).strictMono (omega0_lt_epsilon 0)).trans_eq (eps_fix 0)
    obtain ⟨f,rfl⟩ := note_exists (la'.trans small)
    have e : top t = some f := (top_spec h).unique (h:=some f) ⟨q,l⟩
    have low : Low (some f) := la'
    obtain ⟨bU,dU⟩ := eps_base (f:=f) la'
    have pU : 0 < (bot (some f)).length := tow_pos (some f) 0
    have inU : InPlace factorRows (bot (some f)) := dU.trans (.pre (by
      unfold Product.advance closeAt
      rw [List.append_assoc]
      exact List.prefix_append ..) (.refl _))
    have lib : Lib (bot (some f)) (bv (some f)) := by
      refine ⟨bot_block low,fun s ns ls => ?_⟩
      have lp : val s < powerLimit := ls.trans (base_step.normal.strictMono la')
      exact initial_below factor_block bU (pTape_block ns lp) inU (ih ns ls)
        (((opow_lt_opow_iff_right one_lt_omega0).mpr ls).trans_eq (eps_fix _))
    have b := below_tow h
    rw [e] at b
    have w := (tow_lib low lib (sz t)).cuts h b
    rw [tow_run] at w
    exact dU.trans (inplace_close (bU.diagonal_rank pU) (by simp) pU (sz t)
      (.pre (sequence_mono ((Nat.le_succ _).trans (Nat.lt_two_pow_self (n:=sz t+1)).le)) w))
  | limit a lim ih =>
    intro la t h l
    obtain ⟨b,lb,m⟩ := (base_step.normal.lt_iff_exists_lt lim).mp l
    exact ih b lb (lb.le.trans la) h m

end Tm
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.pTape_place
