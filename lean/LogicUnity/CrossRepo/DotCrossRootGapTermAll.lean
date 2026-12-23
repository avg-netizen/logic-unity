import LogicUnity.CrossRepo.DotCrossRootGapAll
import LogicUnity.CrossRepo.RoadCrossRootComposeRCompare
import LogicUnity.CrossRepo.RoadCrossRootSymJoint
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootGapTerm
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Compose.Tm
open PointerCover.Stack BOPath.Successor Mixed.Normal Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {U V W : Pat} {x y : O}

noncomputable def gapLimit : O := ε_ ε₀

theorem gapLimit_fixed : (ω:O)^gapLimit=gapLimit := eps_fix _

theorem gapLimit_add {x y : O} (p : x<gapLimit) (q : y<gapLimit) : x+y<gapLimit :=
  (isPrincipal_add_omega0_opow gapLimit (p.trans_eq gapLimit_fixed.symm)
    (q.trans_eq gapLimit_fixed.symm)).trans_eq gapLimit_fixed

theorem gapLimit_omega {x : O} (p : x<gapLimit) : (ω:O)^x<gapLimit :=
  ((isNormal_opow one_lt_omega0).strictMono p).trans_eq gapLimit_fixed

theorem gapLimit_mul {x y : O} (p : x<gapLimit) (q : y<gapLimit) : x*y<gapLimit := by
  have h := isPrincipal_mul_omega0_opow_opow gapLimit
  rw [gapLimit_fixed,gapLimit_fixed] at h
  exact h p q

theorem all_low : ∀ {t : Tm}, Nf t → val t < gapLimit
  | .z,_ => epsilon_pos _
  | .pw e r,h => gapLimit_add (gapLimit_omega (all_low h.1)) (all_low h.2.1)
  | .ep f r,h => gapLimit_add (base_step.normal.strictMono (note_small f.1)) (all_low h.1)

def botG : Option NONote → Pat
  | none => atomRows
  | some f => DotCrossRootGapCompile.tape f

def LowG : Option NONote → Prop
  | none => True
  | some f => f.repr<ε₀

def towG (g : Option NONote) : ℕ → Pat
  | 0 => botG g
  | n+1 => RoadCrossRoot.Calc.ready (towG g n)

theorem eps_baseG {f : NONote} (_ : f.repr<ε₀) :
    Block (botG (some f)) (ε_ f.repr) ∧
    InPlace factorRows (Product.advance (botG (some f))) :=
  DotCrossRootGapCompile.tape_spare f

theorem term_existsG {x : O} (l : x < gapLimit) : ∃ t, Nf t ∧ val t = x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases eq_or_ne x 0 with rfl|nz
    · exact ⟨z,trivial,rfl⟩
    by_cases fx : (ω:O)^x = x
    · have e : ∃ a, ε_ a = x := by
        obtain ⟨a,h⟩ := (mem_range_deriv (isNormal_opow one_lt_omega0)).mpr fx
        exact ⟨a,(epsilon_eq_deriv _).trans h⟩
      obtain ⟨a,rfl⟩ := e
      have la : a < ε₀ := base_step.normal.strictMono.lt_iff_lt.mp l
      obtain ⟨f,rfl⟩ := note_exists la
      exact ⟨ep f z,nf_atom f,val_atom f⟩
    · set e := Ordinal.log ω x with he
      have lo : (ω:O)^e ≤ x := opow_log_le_self _ nz
      have hi : x < (ω:O)^(e+1) := lt_opow_succ_log_self one_lt_omega0 x
      have ex : e < x := by
        rcases ((right_le_opow e one_lt_omega0).trans lo).lt_or_eq with h|h
        · exact h
        · exact absurd (le_antisymm (by rwa [h] at lo) (right_le_opow x one_lt_omega0)) fx
      obtain ⟨r,hr⟩ : ∃ r, ω^e+r = x := ⟨x-ω^e,Ordinal.add_sub_cancel_of_le lo⟩
      have rx : r < x := by
        refine lt_of_le_of_ne (hr ▸ le_add_self) fun q => ?_
        rw [q] at hr
        have w := (add_eq_right_iff_mul_omega0_le).mp hr
        rw [←opow_add_one] at w
        exact w.not_gt hi
      obtain ⟨te,ne,ve⟩ := ih e ex (ex.trans l)
      obtain ⟨tr,nr,vr⟩ := ih r rx (rx.trans l)
      exact ⟨cons te tr,nf_cons ne nr (by rw [ve,vr]; exact rx.trans hi),by rw [val_cons,ve,vr,hr]⟩

theorem bot_blockG {g : Option NONote} (h : LowG g) : Block (botG g) (ω^bv g) := by
  cases g with
  | none => rw [bv,opow_one]; exact atom_block
  | some f => rw [bv,eps_fix]; exact (eps_baseG h).1

theorem bot_frontG (g : Option NONote) : fronted (botG g) := by
  cases g with
  | none => exact List.prefix_refl _
  | some f => exact DotCrossRootGapEmit.block_fronted (DotCrossRootGapCompile.tape_ok f).1 (List.IsPrefix.length_le (rootZero_front.trans (DotCrossRootGapEmit.emit_prefix _ _)))

theorem tow_posG (g : Option NONote) : ∀ n, 0 < (towG g n).length
  | 0 => List.IsPrefix.length_le (bot_frontG g)
  | n+1 => by simp [towG,Calc.ready]

theorem tow_blockG {g : Option NONote} (h : LowG g) : ∀ n, Block (towG g n) (ω^tv g n)
  | 0 => bot_blockG h
  | n+1 => powerBody_block (d:=true) (tow_blockG h n) (tow_blockG h n) (tow_posG g n) (fun _ => rfl)

def pTG : ℕ → Tm → Pat
  | 0,_ => []
  | _+1,z => []
  | k+1,ep f r => product (botG (some f)) (pTG k r)
  | k+1,pw e r =>
    let g := top e
    let n := findN g e (sz e) 0
    product (layer 1 (towG g n) (pTG k (sub e (eT g n)))) (pTG k r)

/-- **The literal block of rank ω^val t.** -/
def pTapeG (t : Tm) : Pat := pTG (sz t) t

theorem pT_stableG : ∀ k {t : Tm}, sz t ≤ k → ∀ m, sz t ≤ m → pTG k t = pTG m t := by
  intro k
  induction k with
  | zero =>
    intro t h m _
    cases t with
    | z => cases m <;> rfl
    | pw e r => simp [sz] at h
    | ep f r => simp [sz] at h
  | succ k ih =>
    intro t h m l
    cases m with
    | zero => cases t with
      | z => rfl
      | pw e r => simp [sz] at l
      | ep f r => simp [sz] at l
    | succ m =>
      cases t with
      | z => rfl
      | pw e r =>
        simp only [sz] at h l
        simp only [pTG]
        have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
        rw [ih (by omega) m (by omega),ih (t:=r) (by omega) m (by omega)]
      | ep f r =>
        simp only [sz] at h l
        simp only [pTG]
        rw [ih (by omega) m (by omega)]

/-- The block of the summand ω^e. -/
def sTG (e : Tm) : Pat :=
  let g := top e
  let n := findN g e (sz e) 0
  layer 1 (towG g n) (pTapeG (sub e (eT g n)))

theorem sT_eqG {g : Option NONote} {n : ℕ} {e s : Tm} (h : Nf e) (k : Nf s) (l : Loc g n e)
    (v : val e = val (eT g n)+val s) : sTG e = layer 1 (towG g n) (pTapeG s) := by
  have eg := (top_spec h).unique l.zone
  have w := loc_find h
  unfold sTG
  dsimp only
  rw [eg] at w ⊢
  rw [w.unique l]
  obtain ⟨a,b⟩ := sub_spec h (eT_spec g n).1 l.1
  rw [val_inj a k (add_left_cancel (b.trans v))]

theorem sT_atomG (f : NONote) : sTG (ep f z) = botG (some f) := by
  have l : Loc (some f) 0 (ep f z) := ⟨le_rfl,eT_mono (some f) (Nat.zero_lt_one)⟩
  rw [sT_eqG (s:=z) (nf_atom f) trivial l (by simp [eT,val])]
  exact layer_nil _ _

theorem pTape_consG {e r : Tm} (h : Nf (cons e r)) (he : Nf e) :
    pTapeG (cons e r) = product (sTG e) (pTapeG r) := by
  by_cases x : (ω:O)^val e = val e
  · obtain ⟨f,rfl⟩ := eps_form he x
    rw [sT_atomG]
    rfl
  · have c : cons e r = pw e r := by
      unfold cons
      split
      · exact absurd (by simp [val]) x
      · rfl
    rw [c]
    have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
    show pTG (sz e+sz r+1) (pw e r) = _
    simp only [pTG,sTG,pTapeG]
    rw [pT_stableG _ (by omega) (sz (sub e _)) le_rfl,pT_stableG _ (t:=r) (by omega) (sz r) le_rfl]

/-- Every index in a term below the new limit lies below ε₀. -/
theorem low_topG {t : Tm} (h : Nf t) (l : val t < gapLimit) : LowG (top t) := by
  have w := top_spec h
  cases q : top t with
  | none => trivial
  | some f =>
    rw [q] at w
    exact base_step.normal.strictMono.lt_iff_lt.mp (w.1.trans_lt l)

theorem sT_blockG {e : Tm} (h : Nf e) (l : val e < gapLimit)
    (b : Block (pTapeG (sub e (eT (top e) (findN (top e) e (sz e) 0))))
      (ω^val (sub e (eT (top e) (findN (top e) e (sz e) 0))))) : Block (sTG e) (ω^((ω:O)^val e)) := by
  have w := loc_find h
  obtain ⟨_,v⟩ := sub_spec h (eT_spec _ _).1 w.1
  have c := (tow_blockG (low_topG h l) (findN (top e) e (sz e) 0)).opow b (tow_posG _ _)
  rw [←opow_mul,←(eT_spec _ _).2,←opow_add,v] at c
  exact c

theorem pTape_blockG : ∀ {t : Tm}, Nf t → val t < gapLimit → Block (pTapeG t) (ω^val t) := by
  suffices ∀ k {t : Tm}, sz t ≤ k → Nf t → val t < gapLimit → Block (pTapeG t) (ω^val t) from
    fun {_} h l => this _ le_rfl h l
  intro k
  induction k with
  | zero =>
    intro t s h l
    cases t with
    | z => rw [val,opow_zero]; exact unit
    | pw e r => simp [sz] at s
    | ep f r => simp [sz] at s
  | succ k ih =>
    intro t s h l
    cases t with
    | z => rw [val,opow_zero]; exact unit
    | ep f r =>
      simp only [sz] at s
      have a : LowG (some f) := low_topG h l
      have b := ih (by omega) h.1 (lt_of_le_of_lt le_add_self l)
      have c := (bot_blockG a).mul b
      rw [bv,←opow_add] at c
      have e := pTape_consG (e:=ep f z) (r:=r) h (nf_atom f)
      rw [sT_atomG] at e
      rw [show ep f r = cons (ep f z) r from rfl,e]
      exact c
    | pw e r =>
      simp only [sz] at s
      have le : val e < gapLimit := lt_of_le_of_lt
        ((right_le_opow _ one_lt_omega0).trans le_self_add) l
      have b := ih (by omega) h.2.1 (lt_of_le_of_lt le_add_self l)
      have w := loc_find h.1
      obtain ⟨n₀,v⟩ := sub_spec h.1 (eT_spec _ _).1 w.1
      have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
      have c := (sT_blockG h.1 le (ih (by omega) n₀ (lt_of_le_of_lt (v ▸ le_add_self) le))).mul b
      rw [←opow_add] at c
      have q : cons e r = pw e r := (nf_split h rfl).1.symm
      rw [←q,pTape_consG (q ▸ h) h.1,val_cons]
      exact c

structure LibG (U : Pat) (x : O) : Prop where
  block : Block U (ω^x)
  cuts : ∀ ⦃t⦄, Nf t → val t < x → InPlace U (Calc.initial (pTapeG t))

theorem rep_tapeG {e r : Tm} (h : Nf e) (k : Nf r) (l : val r < ω^(val e+1)) : ∀ n,
    pTapeG (Tm.rep e n r) = product (RawTransientClosure.copies 4 (sTG e) n) (pTapeG r) := by
  intro n
  induction n generalizing r with
  | zero =>
    simp only [Tm.rep,RawTransientClosure.copies,product,liftAt,List.nil_append,List.length_nil]
    exact ((List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)).symm
  | succ n ih =>
    have sw : ∀ n, Tm.rep e (n+1) r = Tm.rep e n (cons e r) := by
      intro n
      induction n with
      | zero => rfl
      | succ n jh => rw [Tm.rep,jh]; rfl
    have c := nf_cons h k l
    rw [sw,ih c (head_lt l),pTape_consG c h,copies_step,product_assoc]

/-- Cuts below finitely many copies of a summand block. -/
theorem copies_cutsG {e : Tm} (h : Nf e) (b : Block (sTG e) (ω^((ω:O)^val e)))
    (p : ∀ ⦃t⦄, Nf t → val t < ω^val e → InPlace (sTG e) (Calc.initial (pTapeG t))) :
    ∀ (k : ℕ) ⦃t⦄, Nf t → val t < ω^val e*(k:O) →
      InPlace (RawTransientClosure.copies 4 (sTG e) k) (Calc.initial (pTapeG t)) := by
  intro k
  have bk : ∀ k : ℕ, Block (RawTransientClosure.copies 4 (sTG e) k) (ω^((ω:O)^val e*(k:O))) := by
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
      have ev : val (Tm.rep e k z) = ω^val e*(k:O) := by rw [ek.1]; simp [val]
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
    rw [rep_tapeG h nr rl k]
    have w := InPlace.layered (pivot:=0) (bk k) (p nr rs) b
    rwa [layer_mul,initial_product] at w

/-- Cuts below a layer over a base. -/
theorem layer_cutsG {g : Option NONote} {n : ℕ} (hg : LowG g) (lib : LibG (towG g n) (tv g n))
    {y : O} (hy : y ≤ tv g n) (yp : y ≤ gapLimit) {V : Pat} (q : LibG V y) :
    ∀ ⦃t⦄, Nf t → val t < tv g n*ω^y → InPlace (layer 1 (towG g n) V) (Calc.initial (pTapeG t)) := by
  have l := tow_posG g n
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
    obtain ⟨s,ns,rfl⟩ := term_existsG (y1.trans_le yp)
    have d := q.cuts ns y1
    have bs := pTape_blockG ns (y1.trans_le yp)
    have qs : LibG (pTapeG s) (val s) := ⟨bs,fun r nr lr => initial_below q.block bs
      (pTape_blockG nr (lr.trans (y1.trans_le yp))) d.forget (q.cuts nr (lr.trans y1))
      ((opow_lt_opow_iff_right one_lt_omega0).mpr lr)⟩
    -- the summand whose block is this layer
    obtain ⟨nT,vT⟩ := eT_spec g n
    obtain ⟨ne,ve⟩ := add_spec nT ns
    have loc : Loc g n (add (eT g n) s) := by
      refine ⟨ve ▸ le_self_add,?_⟩
      rw [ve,eT_next]
      exact add_lt_add_right (y1.trans_le hy) _
    have es := sT_eqG ne ns loc ve
    have pw : (ω:O)^val (add (eT g n) s) = tv g n*ω^val s := by rw [ve,opow_add,vT]
    have bl : Block (layer 1 (towG g n) (pTapeG s)) (ω^(tv g n*ω^val s)) := by
      have := lib.block.opow bs l
      rwa [←opow_mul] at this
    rw [opow_add_one,←mul_assoc,←iSup_mul_natCast] at v
    obtain ⟨k,m⟩ := Ordinal.lt_iSup_iff.mp v
    have cc := copies_cutsG ne (by rw [es,pw]; exact bl)
      (by rw [es,pw]; exact ih (y1.le.trans hy) (y1.le.trans yp) qs) k h (by rw [pw]; exact m)
    rw [es] at cc
    have w := InPlace.layered (pivot:=1) lib.block d q.block
    rw [pow_initial l] at w
    exact w.trans ((fourth_copy bl (by simp only [layer,List.length_append]; omega) k).trans cc)
  | limit y lim ih =>
    intro t h v
    have norm := (isNormal_mul_right (tv_pos g n)).comp (isNormal_opow one_lt_omega0)
    obtain ⟨ξ,lt,m⟩ := (norm.lt_iff_exists_lt lim).mp v
    obtain ⟨s,ns,rfl⟩ := term_existsG (lt.trans_le yp)
    have d := q.cuts ns lt
    have bs := pTape_blockG ns (lt.trans_le yp)
    have qs : LibG (pTapeG s) (val s) := ⟨bs,fun r nr lr => initial_below q.block bs
      (pTape_blockG nr (lr.trans (lt.trans_le yp))) d.forget (q.cuts nr (lr.trans lt))
      ((opow_lt_opow_iff_right one_lt_omega0).mpr lr)⟩
    exact (InPlace.layered lib.block d.forget q.block).trans
      (ih _ lt (lt.le.trans hy) (lt.le.trans yp) qs h m)

/-- The towers stay below the limit. -/
theorem tv_limitG {g : Option NONote} (h : LowG g) : ∀ n, tv g n < gapLimit
  | 0 => by
    cases g with
    | none => exact one_lt_omega0.trans (omega0_lt_epsilon _)
    | some f => exact base_step.normal.strictMono h
  | n+1 => gapLimit_mul (tv_limitG h n) (gapLimit_omega (tv_limitG h n))

theorem tow_libG {g : Option NONote} (h : LowG g) (b : LibG (botG g) (bv g)) :
    ∀ n, LibG (towG g n) (tv g n)
  | 0 => b
  | n+1 => ⟨tow_blockG h (n+1),fun _ nt lt => inplace_stub (tow_blockG h n) (tow_posG g n)
      (layer_cutsG h (tow_libG h b n) le_rfl (tv_limitG h n).le (tow_libG h b n) nt lt)⟩

theorem lib_omegaG : LibG (botG none) (bv none) := by
  refine ⟨bot_blockG trivial,fun t _ l => ?_⟩
  obtain rfl := val_eq_zero (Order.lt_one_iff.mp l)
  exact .refl _

theorem tow_noneG (n : ℕ) : towG none n = smallTower n := by
  induction n with
  | zero => rw [smallTower,sequence_zero]; rfl
  | succ n ih => rw [smallTower_step,←ih]; rfl

theorem tow_runG (g : Option NONote) (n : ℕ) : towG g n = diagonalRun (botG g) n := by
  induction n with
  | zero => rw [diagonalRun,sequence_zero]; rfl
  | succ n ih => rw [diagonalRun_step (show 0 < (botG g).length from tow_posG g 0),←ih]; rfl

/-- **In place.** The literal block of a normal term below the limit, with its initial node, is
in place under the first chain root. -/
theorem pTape_placeG {t : Tm} (h : Nf t) (l : val t < gapLimit) :
    InPlace factorRows (Calc.initial (pTapeG t)) := by
  suffices ∀ a : O, a ≤ ε₀ → ∀ ⦃t⦄, Nf t → val t < ε_ a →
      InPlace factorRows (Calc.initial (pTapeG t)) from this _ le_rfl h l
  intro a
  have zero : ∀ ⦃t⦄, Nf t → val t < ε₀ → InPlace factorRows (Calc.initial (pTapeG t)) := by
    intro t h l
    have e : top t = none := (top_spec h).unique (h:=none) l
    have b := below_tow h
    rw [e] at b
    exact (tow_noneG _ ▸ tower_in_factor _).trans ((tow_libG (g:=none) trivial lib_omegaG (sz t)).cuts h b)
  induction a using Ordinal.limitRecOn with
  | zero => exact fun _ => zero
  | add_one a ih =>
    intro la t h l
    have la' : a < ε₀ := (lt_add_one a).trans_le la
    have ih := ih la'.le
    rcases lt_or_ge (val t) (ε_ a) with q|q
    · exact ih h q
    obtain ⟨f,rfl⟩ := note_exists la'
    have e : top t = some f := (top_spec h).unique (h:=some f) ⟨q,l⟩
    have low : LowG (some f) := la'
    obtain ⟨bU,dU⟩ := eps_baseG (f:=f) la'
    have pU : 0 < (botG (some f)).length := tow_posG (some f) 0
    have inU : InPlace factorRows (botG (some f)) := dU.trans (.pre (by
      unfold Product.advance closeAt
      rw [List.append_assoc]
      exact List.prefix_append ..) (.refl _))
    have lib : LibG (botG (some f)) (bv (some f)) := by
      refine ⟨bot_blockG low,fun s ns ls => ?_⟩
      have lp : val s < gapLimit := ls.trans (base_step.normal.strictMono la')
      exact initial_below factor_block bU (pTape_blockG ns lp) inU (ih ns ls)
        (((opow_lt_opow_iff_right one_lt_omega0).mpr ls).trans_eq (eps_fix _))
    have b := below_tow h
    rw [e] at b
    have w := (tow_libG low lib (sz t)).cuts h b
    rw [tow_runG] at w
    exact dU.trans (inplace_close (bU.diagonal_rank pU) (by simp) pU (sz t)
      (.pre (sequence_mono ((Nat.le_succ _).trans (Nat.lt_two_pow_self (n:=sz t+1)).le)) w))
  | limit a lim ih =>
    intro la t h l
    obtain ⟨b,lb,m⟩ := (base_step.normal.lt_iff_exists_lt lim).mp l
    exact ih b lb (lb.le.trans la) h m

def digsG : Tm → Digits
  | z => []
  | pw e r => push (pTapeG e) (digsG r)
  | ep f r => push (pTapeG (ep f z)) (digsG r)

theorem digs_fitsG : ∀ {t : Tm}, Nf t → val t < gapLimit →
    Fits factorRows (digsG t) (val t) ∧ NonemptyDigits (digsG t)
  | z,_,_ => ⟨.nil _,by simp [digsG,NonemptyDigits]⟩
  | pw e r,h,l => by
    obtain ⟨a,b⟩ := digs_fitsG h.2.1 (lt_of_le_of_lt le_add_self l)
    have le : val e < gapLimit := lt_of_le_of_lt
      ((right_le_opow _ one_lt_omega0).trans le_self_add) l
    exact push_fits a b (pTape_blockG h.1 le) (pTape_placeG h.1 le) h.2.2.1
  | ep f r,h,l => by
    obtain ⟨a,b⟩ := digs_fitsG h.1 (lt_of_le_of_lt le_add_self l)
    have le : val (ep f z) < gapLimit := by
      rw [val_atom]; exact lt_of_le_of_lt le_self_add l
    have w := push_fits a b (pTape_blockG (nf_atom f) le) (pTape_placeG (nf_atom f) le)
      (by rw [val_atom]; exact h.2)
    rw [val_atom,eps_fix] at w
    exact w

/-- **The walk name of a term.** -/
def termNameG (T : ℕ → Pat) (fuel : ℕ) (t : Tm) : Option CutAddr :=
  endpointE T fuel (base++sumRows (digsG t))

theorem termNameG_sound (g : Jumps T F) {t : Tm} {fuel : ℕ} {i : CutAddr} (h : Nf t)
    (l : val t < gapLimit) (e : termNameG T fuel t = some i) : denotesE T i (val t) :=
  endpointE_rank g e (digs_fitsG h l).1.body.rank

theorem termNameG_halts (g : Jumps T F) {t : Tm} (h : Nf t) (l : val t < gapLimit) :
    ∃ N, ∀ fuel, N ≤ fuel → (termNameG T fuel t).isSome = true := by
  have f : Fits (ceilingRows T 0) (digsG t) (val t) :=
    (digs_fitsG h l).1.liftTo (.pre (List.prefix_append ..) (.refl _))
  exact endpointE_halts g (Walk.Fits.tape_reach g f)


theorem name_every_term {t : Tm} (h : Nf t) : Some' fun fuel => termNameG epsStep fuel t :=
  termNameG_halts epsilon_jump h (all_low h)

def sampleTerm : Tm := Tm.pow (Tm.add (.ep DotCrossRootGapJoint.gapSample .z) DotCrossRootGapCompile.oneT)

theorem sampleTerm_nf : Nf sampleTerm := (pow_spec (add_spec (nf_atom _) DotCrossRootGapCompile.oneT_ok.1).1).1

theorem sampleTerm_above : powerLimit < val sampleTerm := by
  have h := (add_spec (nf_atom DotCrossRootGapJoint.gapSample) DotCrossRootGapCompile.oneT_ok.1).2
  rw [val_atom,DotCrossRootGapCompile.oneT_ok.2] at h
  unfold sampleTerm
  rw [(pow_spec (add_spec (nf_atom _) DotCrossRootGapCompile.oneT_ok.1).1).2,h]
  rw [opow_add_one,eps_fix]
  exact DotCrossRootGapJoint.sample_in_gap.trans_le (Ordinal.le_mul_left _ omega0_pos)

set_option maxRecDepth 8192 in
theorem sampleTerm_run : (termNameG epsStep 100 sampleTerm).map (fun a=>(a.1,a.2.length))=some (0,23) := by decide
#print axioms sampleTerm_run

#print axioms term_existsG
#print axioms pTape_blockG
#print axioms pTape_placeG
#print axioms termNameG_sound
#print axioms name_every_term
end LogicUnity.CrossRepo.DotCrossRootGapTerm

namespace LogicUnity.CrossRepo.DotCrossRootGapTermParse
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open BOGainMultiplication (stub)
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Compose RoadCrossRoot.Compose.Tm
open DotCrossRootGapTerm DotCrossRootGapScalar DotCrossRootGapLift
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {U V W : Pat} {A B C : Tm}

/-- Convert an ordinary Cantor term to a normal note, rejecting
epsilon atoms instead of pretending that they are small. -/
def noteOf : Tm → Option NONote
  | .z => some 0
  | .pw e r => (noteOf e).bind fun a => (noteOf r).map fun b => PointerCover.Stack.pow a+b
  | .ep _ _ => none

theorem noteOf_sound : ∀ {t : Tm} {f : NONote}, noteOf t=some f → f.repr=val t
  | .z,f,h => by obtain rfl := Option.some.inj h; rfl
  | .pw e r,f,h => by
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [NONote.repr_add,PointerCover.Stack.repr_pow,noteOf_sound ha,noteOf_sound hb,val]
  | .ep _ _,_,h => by cases h

theorem noteOf_halts : ∀ {t : Tm}, val t<ε₀ → (noteOf t).isSome=true
  | .z,_ => rfl
  | .pw e r,h => by
    have le : val e<ε₀ := ((right_le_opow _ one_lt_omega0).trans le_self_add).trans_lt h
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (noteOf_halts le)
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (noteOf_halts (lt_of_le_of_lt le_add_self h))
    rw [noteOf,ha,Option.bind_some,hb];rfl
  | .ep f r,h => False.elim (((base_step.normal.monotone (zero_le : 0≤f.repr)).trans le_self_add).not_gt h)

def absorbedIndex (A B : Tm) : Option Tm :=
  match A with
  | .ep f .z => if B=.z then none else (noteOf (sub B DotCrossRootGapCompile.oneT)).map
      (fun e => .ep (f+PointerCover.Stack.pow e) .z)
  | _ => none

def fullIndex (A B : Tm) : Option Tm :=
  match A with
  | .ep f .z => (noteOf B).map (fun e => .ep (f+PointerCover.Stack.pow e) .z)
  | _ => none

theorem fullIndex_sound (h : fullIndex A B=some C) (p : Tm.Reads V A) (q : Tm.Reads W B) :
    Tm.Reads (V++placed epsStep W (slot V)) C := by
  unfold fullIndex at h
  split at h
  next f =>
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨nf_atom _,?_⟩
    have a := p.2
    rw [val_atom,eps_fix] at a
    have b := q.2
    rw [←noteOf_sound he] at b
    have w := epsilon_add a b
    rw [val_atom,eps_fix,NONote.repr_add,PointerCover.Stack.repr_pow]
    exact w
  next => cases h

theorem absorbedIndex_sound (h : absorbedIndex A B=some C)
    (p : Tm.Reads V A) (q : Tm.Reads W B) :
    Tm.Reads (V++seg W (slot V)) C := by
  unfold absorbedIndex at h
  split at h
  next f =>
    split at h
    next => cases h
    next bz =>
      obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
      have pos : 0<val B := pos_iff_ne_zero.mpr fun z=>bz (val_eq_zero z)
      obtain ⟨n,v⟩ := sub_spec q.1 DotCrossRootGapCompile.oneT_ok.1
        (DotCrossRootGapCompile.oneT_ok.2.symm ▸ Order.one_le_iff_pos.mpr pos)
      rw [DotCrossRootGapCompile.oneT_ok.2,←noteOf_sound he] at v
      have b := q.2
      rw [←v,opow_add,opow_one] at b
      have a := p.2
      rw [val_atom,eps_fix] at a
      have vl : 0<V.length := by
        by_contra! bad
        obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bad)
        exact (one_lt_omega0.trans (omega0_lt_epsilon f.repr)).ne' (hasRankRaw_unique a.rank unit.rank)
      have w := lift_act (opow_pos e.repr omega0_pos) b a vl
      refine ⟨nf_atom _,?_⟩
      rw [val_atom,eps_fix,NONote.repr_add,PointerCover.Stack.repr_pow]
      exact w
  next => cases h

/-- The two new literal inverse cuts (ordinary and absorbed epsilon
segments) inspect only the tape split and its reindexing. -/
def extraCut (rec : Pat → Option Tm) (U : Pat) (i : ℕ) : Option Tm :=
  let V := U.take i
  let R := U.drop i
  let j := slot V
  let W₁ := unlayer (j-3) (i+1) (R.drop 1)
  let W₂ := unlayer (j-3) (i+2) (R.drop 2)
  if 0 < i ∧ i < U.length then
    (if U=V++seg W₁ j then (rec V).bind fun A=>(rec W₁).bind fun B=>absorbedIndex A B else none).orElse
    fun _=>if U=V++placed epsStep W₂ j then (rec V).bind fun A=>(rec W₂).bind fun B=>fullIndex A B else none
  else none

theorem extraCut_sound {rec : Pat → Option Tm} (r : ∀ {U A},rec U=some A→Tm.Reads U A)
    {i : ℕ} (h : extraCut rec U i=some A) : Tm.Reads U A := by
  unfold extraCut at h
  dsimp only at h
  split at h
  next _ =>
    rcases orElse_cases h with h|h
    · split at h
      next e =>
        obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
        rw [e]
        exact absorbedIndex_sound h (r ha) (r hb)
      next => cases h
    · split at h
      next e =>
        obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
        rw [e]
        exact fullIndex_sound h (r ha) (r hb)
      next => cases h
  next => cases h

def cutAtG (rec : Pat → Option Tm) (U : Pat) (i : ℕ) : Option Tm :=
  (cutAt rec U i).orElse fun _=>extraCut rec U i

theorem cutAtG_sound {rec : Pat → Option Tm} (r : ∀ {U A},rec U=some A→Tm.Reads U A)
    {i : ℕ} (h : cutAtG rec U i=some A) : Tm.Reads U A := by
  rcases orElse_cases h with h|h
  · exact cutAt_reads r h
  · exact extraCut_sound r h

/-- The reader includes the older deterministic parser, with the new
cuts and recursive treatment of composed blocks as a fallback. -/
def expoG (leaf : Pat → Option Tm) : ℕ → Pat → Option Tm
  | 0,_ => none
  | k+1,U =>
    (expo leaf (k+1) U).orElse fun _=>
      ((selfAlt (expoG leaf k) U).orElse fun _=>nextAlt (expoG leaf k) U).orElse
      fun _=>firstSome (cutAtG (expoG leaf k) U) U.length

theorem expoG_reads {leaf : Pat → Option Tm} (r : Sound leaf) :
    ∀ k {U A}, expoG leaf k U=some A → Tm.Reads U A
  | 0,_,_,h => by cases h
  | k+1,U,A,h => by
    have ih := @expoG_reads leaf r k
    unfold expoG at h
    rcases orElse_cases h with h|h
    · exact expo_reads r _ h
    rcases orElse_cases h with h|h
    · rcases orElse_cases h with h|h
      · unfold selfAlt at h
        split at h
        next e =>
          obtain ⟨B,p,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [e.2];exact (ih p).self e.1
        next => cases h
      · unfold nextAlt at h
        split at h
        next e =>
          obtain ⟨B,p,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [e.2];exact nextTm_spec (ih p) e.1
        next => cases h
    · obtain ⟨i,h⟩ := firstSome_some h
      exact cutAtG_sound (fun h=>ih h) h

#print axioms noteOf_sound
#print axioms absorbedIndex_sound
#print axioms expoG_reads

def ExG (L : Pat → Option Tm) (U : Pat) : Prop :=
  ∀ k, U.length<k → (expoG L k U).isSome=true

theorem ExG.old {L : Pat → Option Tm} (h : Ex L U) : ExG L U := by
  rintro (_|k) l
  · omega
  unfold expoG
  exact orElse_left (h _ l)

theorem ExG.alts {L : Pat → Option Tm}
    (h : ∀ k,U.length≤k→
      (selfAlt (expoG L k) U).isSome=true ∨
      (nextAlt (expoG L k) U).isSome=true ∨
      (firstSome (cutAtG (expoG L k) U) U.length).isSome=true) : ExG L U := by
  rintro (_|k) l
  · omega
  unfold expoG
  apply orElse_right
  rcases h k (by omega) with p|p|p
  · exact orElse_left (orElse_left p)
  · exact orElse_left (orElse_right p)
  · exact orElse_right p

theorem ExG.self {L : Pat → Option Tm} (h : ExG L V) (n : V≠[]) :
    ExG L (Calc.ready V) := ExG.alts fun k l=>.inl (by
  have e : (Calc.ready V).dropLast=V := by simp [Calc.ready]
  rw [selfAlt,e,if_pos ⟨n,rfl⟩,Option.isSome_map]
  exact h k (by simp only [Calc.ready,List.length_append,List.length_singleton] at l;omega))

theorem ExG.next {L : Pat → Option Tm} (h : ExG L V) (n : V≠[]) :
    ExG L (Product.advance V) := ExG.alts fun k l=>.inr (.inl (by
  have ln : (Product.advance V).length=V.length+2 := by simp [Product.advance,closeAt]
  have e : (Product.advance V).take ((Product.advance V).length-2)=V := by
    rw [ln];simp [Product.advance,closeAt]
  rw [nextAlt,e,if_pos ⟨n,rfl⟩,Option.isSome_map]
  exact h k (by omega)))

theorem ExG.cut {L : Pat → Option Tm} {i : ℕ} (l : i<U.length)
    (h : ∀ k,U.length≤k→(cutAtG (expoG L k) U i).isSome=true) : ExG L U :=
  ExG.alts fun k m=>.inr (.inr (firstSome_hits (h k m) l))

theorem ExG.mul {L : Pat → Option Tm} (h : ExG L V) (j : ExG L W) : ExG L (product V W) := by
  rcases eq_or_ne V [] with rfl|v
  · have e : product [] W = W := by
      simp only [product,liftAt,List.nil_append,List.length_nil]
      exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
    rwa [e]
  rcases eq_or_ne W [] with rfl|w
  · rwa [show product V [] = V by simp [product,liftAt]]
  have vp := List.length_pos_iff.mpr v
  have wp := List.length_pos_iff.mpr w
  rw [←layer_mul]
  have ln := Tm.lay_len 0 V W
  obtain ⟨p,q⟩ := lay_parts 0 V W
  refine ExG.cut (i:=V.length) (by omega) fun k l => ?_
  unfold cutAtG
  apply orElse_left
  unfold cutAt
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,p,q]
  refine orElse_left (orElse_left ?_)
  rw [if_pos layer_mul]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  rw [ha,hb]; rfl

theorem ExG.power {L : Pat → Option Tm} (h : ExG L V) (j : ExG L W) (v : V ≠ []) : ExG L (layer 1 V W) := by
  rcases eq_or_ne W [] with rfl|w
  · rwa [layer_nil]
  have vp := List.length_pos_iff.mpr v
  have wp := List.length_pos_iff.mpr w
  have ln := Tm.lay_len 1 V W
  obtain ⟨p,q⟩ := lay_parts 1 V W
  refine ExG.cut (i:=V.length) (by omega) fun k l => ?_
  unfold cutAtG
  apply orElse_left
  unfold cutAt
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,p,q]
  refine orElse_left (orElse_right ?_)
  rw [if_pos rfl]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  rw [ha,hb]; rfl


theorem ExG.absorb {L : Pat → Option Tm} (s : Sound L)
    (read : ∀ k U A, expoG L k U=some A→Tm.Reads U A)
    (h : ExG L V) (j : ExG L W) {a b : O}
    (v : Block V (ε_ a)) (w : Block W b) (bl : 1<b) (bu : b<ε₀) :
    ExG L (V++seg W (slot V)) := by
  have vp : 0<V.length := by
    by_contra! no
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero no)
    exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne' (hasRankRaw_unique v.rank unit.rank)
  have wp : 0<W.length := by
    by_contra! no
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero no)
    exact bl.ne' (hasRankRaw_unique w.rank unit.rank)
  have ln : (V++seg W (slot V)).length=V.length+(1+W.length) := by
    simp [seg,Product.placed,t0,relabel];omega
  have ps : seg W (slot V)=[stub (slot V)]++relabel (slot V-3) (V.length+1) W := by
    simp [seg,Product.placed,t0,slot_eq]
  have t : (V++seg W (slot V)).take V.length=V := by simp
  have d : unlayer (slot V-3) (V.length+1)
      (((V++seg W (slot V)).drop V.length).drop 1)=W := by
    rw [List.drop_left,ps,show (1:ℕ)=([stub (slot V)]:Pat).length from rfl,List.drop_left]
    exact unlayer_relabel _ _ _
  refine ExG.cut (i:=V.length) (by omega) fun k m=>?_ 
  unfold cutAtG
  apply orElse_right
  unfold extraCut
  dsimp only
  rw [if_pos ⟨vp,by omega⟩,t,d]
  apply orElse_left
  rw [if_pos rfl]
  obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp (h k (by omega))
  obtain ⟨B,hb⟩ := Option.isSome_iff_exists.mp (j k (by omega))
  have ra := read k V A ha
  have rb := read k W B hb
  have av := ra.unique (x:=ε_ a) (by rw [eps_fix];exact v)
  obtain ⟨f,rfl⟩ := eps_form ra.1 (by rw [av,eps_fix])
  have bv := hasRankRaw_unique rb.2.rank w.rank
  have Bp : 0<val B := by
    by_contra! n
    have e : val B=0 := le_antisymm n zero_le
    rw [e,opow_zero] at bv
    exact bl.ne bv
  have Bsmall : val B<ε₀ := ((right_le_opow _ one_lt_omega0).trans_eq bv).trans_lt bu
  have Bne : B≠.z := fun e=> Bp.ne' (by rw [e];rfl)
  obtain ⟨nz,ez⟩ := sub_spec rb.1 DotCrossRootGapCompile.oneT_ok.1
    (DotCrossRootGapCompile.oneT_ok.2.symm ▸ Order.one_le_iff_pos.mpr Bp)
  have suble : val (sub B DotCrossRootGapCompile.oneT) ≤ val B := by
    calc
      val (sub B DotCrossRootGapCompile.oneT) ≤ val DotCrossRootGapCompile.oneT + val (sub B DotCrossRootGapCompile.oneT) := le_add_self
      _ = val B := ez
  have subsmall := suble.trans_lt Bsmall
  obtain ⟨f',hf'⟩ := Option.isSome_iff_exists.mp (noteOf_halts subsmall)
  rw [ha,hb,Option.bind_some,Option.bind_some,absorbedIndex,if_neg Bne,hf'];rfl

/-- Repetition of an absorbed segment is parsed using the new inverse,
not a scan over terms. -/
theorem run_absorb {L : Pat → Option Tm} (s : Sound L) (h : ExG L U) {a x : O}
    (b : Block U (ε_ a)) (xp : 0<x) (w : Block W (ω*x)) (ws : ω*x<ε₀) (j : ExG L W) :
    ∀ n, ExG L (Product.sequence U (seg W (slot U)) n) ∧
      Block (Product.sequence U (seg W (slot U)) n) (ε_ (a+x*(n:O))) := by
  have up : 0<U.length := by
    by_contra! bad
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bad)
    exact (one_lt_omega0.trans (omega0_lt_epsilon a)).ne' (hasRankRaw_unique b.rank unit.rank)
  have act := lift_act xp w
  have S := seg_segment W
  intro n
  induction n with
  | zero => simpa [sequence_zero] using And.intro h b
  | succ n ih =>
    refine ⟨?_,S.repeat_rank act b up (n+1)⟩
    rw [S.repeat_step up n]
    exact ExG.absorb s (fun k U A h=>expoG_reads s k h) ih.1 j ih.2 w
      (one_lt_omega0.trans_le (Ordinal.le_mul_left _ xp)) ws

theorem digit_ex {L : Pat → Option Tm} (s : Sound L) {e : ONote} (n : e.NF) :
    ExG L (DotCrossRootGapCompile.digitBlock e) := by
  unfold DotCrossRootGapCompile.digitBlock
  exact ExG.old (pTape_ex s (add_spec DotCrossRootGapCompile.oneT_ok.1 (ofNote_spec n).1).1)

theorem emit_exG {L : Pat → Option Tm} (s : Sound L) :
    ∀ (o : ONote) {U : Pat} {a : O}, o.NF → ExG L U → Block U (ε_ a) →
      ExG L (DotCrossRootGapEmit.emit U (DotCrossRootGapCompile.digits o))
  | .zero,_,_,_,h,_ => h
  | .oadd e n c,_,_,nf,h,b => by
    obtain ⟨wv,_⟩ := DotCrossRootGapCompile.digitBlock_ok nf.fst
    have ws : (ω:O)*ω^e.repr<ε₀ := by
      have q := isPrincipal_mul_omega0_opow_opow (ε₀:O)
      rw [eps_fix 0,eps_fix 0] at q
      exact q (omega0_lt_epsilon 0)
        (((isNormal_opow one_lt_omega0).strictMono (note_small e)).trans_eq (eps_fix 0))
    obtain ⟨p,q⟩ := run_absorb s h b (opow_pos e.repr omega0_pos) wv ws (digit_ex s nf.fst) n
    exact emit_exG s c nf.snd p q

theorem tow_exG {L : Pat → Option Tm} (s : Sound L) (g : Option NONote) : ∀ n, ExG L (towG g n)
  | 0 => by
    cases g with
    | none => exact ExG.old atom_ex
    | some f => exact emit_exG s f.1 f.2 (ExG.old Ex.zero) rootZero_block
  | n+1 => (tow_exG s g n).self (List.length_pos_iff.mp (tow_posG g n))

theorem pTape_exG {L : Pat → Option Tm} (s : Sound L) {t : Tm} (h : Nf t) : ExG L (pTapeG t) := by
  suffices ∀ k {t : Tm}, sz t ≤ k → Nf t → ExG L (pTapeG t) from this _ le_rfl h
  intro k
  induction k with
  | zero =>
    intro t l h
    cases t with
    | z => exact ExG.old Ex.nil
    | pw e r => simp [sz] at l
    | ep f r => simp [sz] at l
  | succ k ih =>
    intro t l h
    cases t with
    | z => exact ExG.old Ex.nil
    | ep f r =>
      simp only [sz] at l
      have e := pTape_consG (e:=ep f z) (r:=r) h (nf_atom f)
      rw [sT_atomG] at e
      rw [show ep f r = cons (ep f z) r from rfl,e]
      exact (tow_exG s (some f) 0).mul (ih (by omega) h.1)
    | pw e r =>
      simp only [sz] at l
      have w := loc_find h.1
      have n₀ := (sub_spec h.1 (eT_spec _ _).1 w.1).1
      have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
      have q : cons e r = pw e r := (nf_split h rfl).1.symm
      rw [←q,pTape_consG (q ▸ h) h.1]
      exact ((tow_exG s _ _).power (ih (by omega) n₀) (List.length_pos_iff.mp (tow_posG _ _))).mul
        (ih (by omega) h.2.1)

#print axioms pTape_exG
end LogicUnity.CrossRepo.DotCrossRootGapTermParse

namespace LogicUnity.CrossRepo.DotCrossRootGapTermInverse
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Compose RoadCrossRoot.Compose.Tm RoadCrossRoot.Walk
open DotCrossRootGapTerm DotCrossRootGapTermParse
open PointerCover.Stack Mixed.Normal Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ → Pat} {F : O → O} {X B U : Pat} {x b : O} {A : Tm}

/-- From actual named ordinal digits to a canonical normal term. This
reads their literal blocks, not an enumeration of candidate terms. -/
def fromDigits : Digits → Option Tm
  | [] => some .z
  | (X,k)::ds =>
    (expoG (fun _=>none) (X.length+1) X).bind fun a=>
      (fromDigits ds).map fun r=>Tm.add (Tm.rep a k .z) r

theorem fromDigits_sound {ds : Digits} {t : Tm} (r : Fits B ds x)
    (h : fromDigits ds=some t) : Nf t ∧ val t=x := by
  induction r generalizing t with
  | nil B =>
    obtain rfl := Option.some.inj h
    exact ⟨trivial,rfl⟩
  | @cons B X x y k ds b d r ih =>
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp h
    have rd := expoG_reads (leaf:=fun _=>none) none_sound _ ha
    obtain ⟨nc,vc⟩ := ih hc
    have rank := hasRankRaw_unique rd.2.rank b.rank
    obtain ⟨s,v,_⟩ := rep_spec rd.1 (r:=Tm.z) trivial (opow_pos _ omega0_pos) k
    obtain ⟨nf,eq⟩ := add_spec s nc
    exact ⟨nf,by rw [eq,v,rank,vc];simp [val]⟩

theorem fromDigits_halts (g : Jumps T F) {n : ℕ} {ds : Digits} (r : Fits B ds x)
    (p : NonemptyDigits ds) (within : InPlace (ceilingRows T n) B)
    (l : x<gapLimit) : (fromDigits ds).isSome=true := by
  induction r with
  | nil => rfl
  | @cons B X x y k ds b d r ih =>
    have kp := p (X,k) List.mem_cons_self
    have le : x≤x*(k:O)+y := (Ordinal.le_mul_left _ (by exact_mod_cast kp)).trans le_self_add
    obtain ⟨c,rfl⟩ := (RankLinked.ofBlock b).power
    have cl : c<gapLimit := ((right_le_opow _ one_lt_omega0).trans le).trans_lt l
    obtain ⟨u,nu,rfl⟩ := term_existsG cl
    have e : X=pTapeG u := initial_unique (ceiling_block (support g n)) b (pTape_blockG nu cl)
      (within.trans d) (.pre (List.prefix_append ..) (pTape_placeG nu cl))
    have a : (expoG (fun _=>none) (X.length+1) X).isSome=true := by
      rw [e]
      exact pTape_exG none_sound nu _ (Nat.lt_succ_self _)
    have tail := ih (fun d h=>p d (List.mem_cons_of_mem _ h)) (within.trans d.forget)
      (lt_of_le_of_lt le_add_self l)
    obtain ⟨A,ha⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨R,hr⟩ := Option.isSome_iff_exists.mp tail
    rw [fromDigits,ha,Option.bind_some,hr];rfl

def readOrdinalG (T : ℕ→Pat) (fuel : ℕ) (i : CutAddr) : Option Tm :=
  (digitsOf T (i.1+1) fuel i).bind fun r=>fromDigits r.1

theorem readOrdinalG_sound (g : Jumps T F) {i : CutAddr} {fuel : ℕ} {A : Tm}
    (d : denotesE T i x) (h : readOrdinalG T fuel i=some A) : Nf A ∧ val A=x := by
  obtain ⟨r,e,h⟩ := Option.bind_eq_some_iff.mp h
  exact fromDigits_sound (digitsOf_sound g d (below_root g d (Nat.lt_succ_self _)) e).fits h

theorem readOrdinalG_settles (g : Jumps T F) {i : CutAddr}
    (d : denotesE T i x) (l : x<gapLimit) : ∃ A, Settles (fun fuel=>readOrdinalG T fuel i) A ∧ Nf A ∧ val A=x := by
  have lr := below_root g d (Nat.lt_succ_self _)
  obtain ⟨N,⟨ds,w⟩,h⟩ := digitsOf_halts g d lr
  have f := digitsOf_sound g d lr (h N le_rfl)
  obtain ⟨A,e⟩ := Option.isSome_iff_exists.mp (fromDigits_halts g f.fits f.pos (.refl _) l)
  have same : Settles (fun fuel=>readOrdinalG T fuel i) A := by
    refine ⟨N,fun n hn=>?_⟩
    change readOrdinalG T n i = some A
    unfold readOrdinalG
    rw [h n hn,Option.bind_some,e]
  exact ⟨A,same,fromDigits_sound f.fits e⟩

/-- Decode any accepted power name by its uniquely determined leading
exponent, at the enlarged bound. -/
def readNameG (T : ℕ → Pat) (fuel : ℕ) (i : CutAddr) : Option Tm :=
  (digitsOf T (i.1+1) fuel i).bind fun r => match r.1 with
    | [] => none
    | (X,_)::_ => expoG (fun _ => none) (X.length+1) X

theorem readNameG_sound (g : Jumps T F) {i : CutAddr} {fuel : ℕ} (d : denotesE T i (ω^x))
    (h : readNameG T fuel i = some A) : Nf A ∧ val A = x := by
  obtain ⟨r,e,h⟩ := Option.bind_eq_some_iff.mp h
  have f := digitsOf_sound g d (below_root g d (Nat.lt_succ_self _)) e
  obtain ⟨ds,w⟩ := r
  cases ds with
  | nil => cases h
  | cons p ds =>
    obtain ⟨X,k⟩ := p
    have rd := expoG_reads (fun h => none_sound h) _ h
    refine ⟨rd.1,?_⟩
    have fits := f.fits
    have kp := f.pos (X,k) List.mem_cons_self
    generalize hx : (ω:O)^x = v at fits
    dsimp only at fits
    cases fits with
    | @cons _ _ x₁ y₁ _ _ b t q =>
      obtain rfl := hasRankRaw_unique rd.2.rank b.rank
      have lo : (ω:O)^val A ≤ ω^x := by
        rw [hx]
        exact (Ordinal.le_mul_left _ (by exact_mod_cast (show 0<k from kp))).trans le_self_add
      have hi : (ω:O)^x < ω^(val A+1) := by
        rw [hx,opow_add_one]
        refine (add_lt_add_right (q.lt b) _).trans_le ?_
        rw [←mul_add_one]
        exact mul_le_mul_right (by exact_mod_cast (natCast_lt_omega0 (k+1)).le) _
      exact le_antisymm ((opow_le_opow_iff_right one_lt_omega0).mp lo)
        (Order.lt_add_one_iff.mp ((opow_lt_opow_iff_right one_lt_omega0).mp hi))

theorem readNameG_settles (g : Jumps T F) {i : CutAddr} (d : denotesE T i (ω^x))
    (l : x < gapLimit) : ∃ A, Settles (fun f => readNameG T f i) A := by
  have lr := below_root g d (Nat.lt_succ_self _)
  obtain ⟨N,⟨ds,w⟩,h⟩ := digitsOf_halts g d lr
  have f := digitsOf_sound g d lr (h N le_rfl)
  suffices ∃ A, ∀ (X : Pat) (k : ℕ) (r : Digits), ds = (X,k)::r →
      expoG (fun _ => none) (X.length+1) X = some A by
    obtain ⟨A,hA⟩ := this
    refine ⟨A,N,fun n hn => ?_⟩
    dsimp only [readNameG]
    rw [h n hn,Option.bind_some]
    cases ds with
    | nil =>
      have q := f.fits
      generalize hx : (ω:O)^x = v at q
      cases q
      exact absurd hx (opow_pos _ omega0_pos).ne'
    | cons p r => exact hA p.1 p.2 r rfl
  cases ds with
  | nil => exact ⟨z,fun _ _ _ e => by cases e⟩
  | cons p r =>
    obtain ⟨X,k⟩ := p
    have kp := f.pos (X,k) List.mem_cons_self
    have fits := f.fits
    generalize hx : (ω:O)^x = v at fits
    cases fits with
    | @cons _ _ x₁ y₁ _ _ b t q =>
      obtain ⟨c,rfl⟩ := (RankLinked.ofBlock b).power
      have lo : (ω:O)^c ≤ ω^x := by
        rw [hx]
        exact (Ordinal.le_mul_left _ (by exact_mod_cast (show 0<k from kp))).trans le_self_add
      have cl : c < gapLimit := ((opow_le_opow_iff_right one_lt_omega0).mp lo).trans_lt l
      obtain ⟨u,nu,rfl⟩ := term_existsG cl
      have eq : X = pTapeG u := initial_unique (PointerCover.Stack.ceiling_block (PointerCover.Stack.support g (i.1+1))) b
        (pTape_blockG nu cl) t (.pre (List.prefix_append ..) (pTape_placeG nu cl))
      subst eq
      obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp
        (pTape_exG (L:=fun _ => none) none_sound nu _ (Nat.lt_succ_self _))
      refine ⟨A,fun X' k' r' e => ?_⟩
      obtain ⟨e1,_⟩ := List.cons.inj e
      obtain ⟨rfl,_⟩ := Prod.mk.inj e1
      exact hA

/-- The treatment of a block that is only reachable from a chain root. -/
def pathLeafG (T : ℕ → Pat) (fuel : ℕ) (U : Pat) : Option Tm :=
  if U.all formOK then (endpointE T fuel (stem++U)).bind (readNameG T fuel) else none

theorem pathLeafG_sound (g : Jumps T F) (fuel : ℕ) : Sound (pathLeafG T fuel) := by
  intro U A h
  unfold pathLeafG at h
  split at h
  next a =>
    obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,b,x,r,d⟩ := endpointE_sound g e
    have bl : Block U x := ⟨links_iff.mp a,b,r⟩
    obtain ⟨c,rfl⟩ := (RankLinked.ofBlock bl).power
    obtain ⟨p,q⟩ := readNameG_sound g d h
    exact ⟨p,q ▸ bl⟩
  next => cases h

theorem pathLeafG_halts (g : Jumps T F) {n : ℕ} (l : Linked U) (r : Reaches (family T n) (stem++U))
    (h : HasRankRaw (stem++U) x) (b : x < gapLimit) :
    ∃ N, ∀ fuel, N ≤ fuel → (pathLeafG T fuel U).isSome = true := by
  have bl : Block U x := ⟨l,(rootAt g n).1.reached r,h⟩
  obtain ⟨c,rfl⟩ := (RankLinked.ofBlock bl).power
  obtain ⟨i,s,d⟩ := endpointE_settles g r h
  obtain ⟨A,t⟩ := readNameG_settles g d ((right_le_opow c one_lt_omega0).trans_lt b)
  obtain ⟨N,u⟩ := s.bind (q:=fun f i => readNameG T f i) t
  refine ⟨N,fun f hf => ?_⟩
  rw [pathLeafG,if_pos (links_iff.mpr l),show (endpointE T f (stem++U)).bind (readNameG T f) = some A
    from u f hf]
  rfl


theorem roundtrip {t : Tm} (nf : Nf t) {fuel : ℕ} {i : CutAddr}
    (h : termNameG epsStep fuel t=some i) :
    Settles (fun f=>readOrdinalG epsStep f i) t := by
  have d := termNameG_sound epsilon_jump nf (all_low nf) h
  obtain ⟨A,s,p,e⟩ := readOrdinalG_settles epsilon_jump d (all_low nf)
  obtain rfl := val_inj p nf e
  exact s

-- Interpreter regression for the full name-to-term round trip.
-- Its general correctness and eventual return are kernel theorems above.
#eval ((termNameG epsStep 100 sampleTerm).bind (readOrdinalG epsStep 100)).map
  (fun t=>decide (t=sampleTerm))

#print axioms fromDigits_halts
#print axioms readOrdinalG_settles
#print axioms readNameG_settles
#print axioms roundtrip
end LogicUnity.CrossRepo.DotCrossRootGapTermInverse

namespace LogicUnity.CrossRepo.DotCrossRootGapTermAssembly
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Product
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Compose RoadCrossRoot.Compose.Tm RoadCrossRoot.Walk
open RoadCrossRoot.Joint
open DotCrossRootGapTerm DotCrossRootGapTermParse DotCrossRootGapScalar
open DotCrossRootGapJoint
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {U V W P : Pat} {a b : O} {A : Tm}

def lowLeaf (fuel : ℕ) (U : Pat) : Option Tm :=
  (symD fuel (U.length+1) U).bind fun D=>match D with
    | .low f => some (.ep f .z)
    | .tail _ _ => none

theorem lowLeaf_sound (fuel : ℕ) : Tm.Sound (lowLeaf fuel) := by
  intro U A e
  obtain ⟨D,h,d⟩ := Option.bind_eq_some_iff.mp e
  have p := symD_sound _ h
  cases D with
  | tail w s => cases d
  | low f =>
    obtain rfl := Option.some.inj d
    refine ⟨nf_atom _,?_⟩
    rw [val_atom,eps_fix]
    exact p.block

theorem lowLeaf_halts {f : NONote} (h : SymBase U) (r : Calc.Reads U (.low f)) :
    ∃ N,∀ fuel,N≤fuel→ExG (lowLeaf fuel) U := by
  obtain ⟨N,e⟩ := h.found
  refine ⟨N,fun fuel hf=>?_⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (e fuel hf _ (Nat.lt_succ_self _))
  have p := symD_sound _ hD
  obtain rfl := p.unique r p.block.rank ((hasRankRaw_unique p.block.rank r.block.rank).symm ▸ r.block.rank)
  exact ExG.old (Ex.leaf (by rw [lowLeaf,hD];rfl))

/-- The new raw assembled class is syntactic: arbitrary normal-term
blocks, described low epsilon blocks, and literal arithmetic and
epsilon instruction forms. None of its constructors says that the
translator succeeds. -/
inductive AssemblyG : Pat → Prop
  | term (t : Tm) (nf : Nf t) : AssemblyG (pTapeG t)
  | sym {U : Pat} {f : NONote} (h : SymBase U) (r : Calc.Reads U (.low f)) : AssemblyG U
  | product {V W : Pat} (v : AssemblyG V) (w : AssemblyG W) : AssemblyG (Product.product V W)
  | power {V W : Pat} (v : AssemblyG V) (w : AssemblyG W) (n : V≠[]) : AssemblyG (layer 1 V W)
  | self {V : Pat} (v : AssemblyG V) (n : V≠[]) : AssemblyG (ready V)
  | next {V : Pat} (v : AssemblyG V) (n : V≠[]) : AssemblyG (Product.advance V)
  | absorb {V W : Pat} {a b : O} (v : AssemblyG V) (w : AssemblyG W)
      (vb : Block V (ε_ a)) (wb : Block W b) (lo : 1<b) (hi : b<ε₀) :
      AssemblyG (V++seg W (slot V))

theorem AssemblyG.ex (h : AssemblyG U) : ∃ N,∀ fuel,N≤fuel→ExG (lowLeaf fuel) U := by
  induction h with
  | term t nf => exact ⟨0,fun f _=>pTape_exG (lowLeaf_sound f) nf⟩
  | sym h r => exact lowLeaf_halts h r
  | product _ _ p q =>
    obtain ⟨N,h⟩ := p
    obtain ⟨M,k⟩ := q
    exact ⟨max N M,fun f hf=>(h f (by omega)).mul (k f (by omega))⟩
  | power _ _ n p q =>
    obtain ⟨N,h⟩ := p
    obtain ⟨M,k⟩ := q
    exact ⟨max N M,fun f hf=>(h f (by omega)).power (k f (by omega)) n⟩
  | self _ n p =>
    obtain ⟨N,h⟩ := p
    exact ⟨N,fun f hf=>(h f hf).self n⟩
  | next _ n p =>
    obtain ⟨N,h⟩ := p
    exact ⟨N,fun f hf=>(h f hf).next n⟩
  | absorb _ _ vb wb lo hi p q =>
    obtain ⟨N,h⟩ := p
    obtain ⟨M,k⟩ := q
    exact ⟨max N M,fun f hf=>ExG.absorb (lowLeaf_sound f)
      (fun k U A e=>expoG_reads (lowLeaf_sound f) k e)
      (h f (by omega)) (k f (by omega)) vb wb lo hi⟩

theorem AssemblyG.valid (h : AssemblyG U) : Valid (stem++U) := by
  obtain ⟨N,e⟩ := h.ex
  obtain ⟨A,p⟩ := Option.isSome_iff_exists.mp (e N le_rfl _ (Nat.lt_succ_self _))
  exact (expoG_reads (lowLeaf_sound N) _ p).2.root.valid

/-- Convert a literal assembled block into the new canonical term,
then into an accepted name. -/
def blockG (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P=stem++P.drop 3 then
    (expoG (lowLeaf fuel) ((P.drop 3).length+1) (P.drop 3)).bind fun A =>
      termNameG epsStep fuel (Tm.pow A)
  else none

theorem blockG_sound {fuel : ℕ} {i : CutAddr} (h : blockG fuel P=some i) :
    ∃ x, HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold blockG at h
  split at h
  next e =>
    obtain ⟨A,p,h⟩ := Option.bind_eq_some_iff.mp h
    have r := expoG_reads (lowLeaf_sound fuel) _ p
    obtain ⟨n,v⟩ := pow_spec r.1
    have rk := r.2.rank
    rw [←e] at rk
    refine ⟨_,rk,?_⟩
    rw [←v]
    exact termNameG_sound epsilon_jump n (all_low n) h
  next => cases h

theorem blockG_settles (h : AssemblyG U) : Some' fun fuel=>blockG fuel (stem++U) := by
  obtain ⟨N,e⟩ := h.ex
  obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp (e N le_rfl _ (Nat.lt_succ_self _))
  have r := expoG_reads (lowLeaf_sound N) _ hA
  obtain ⟨M,m⟩ := name_every_term (pow_spec r.1).1
  refine ⟨max N M,fun f hf=>?_⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp (e f (by omega) _ (Nat.lt_succ_self _))
  have s := expoG_reads (lowLeaf_sound f) _ hD
  have z := val_inj s.1 r.1 (s.unique r.2)
  subst D
  have d : (stem++U).drop 3=U := rfl
  change (blockG f (stem++U)).isSome=true
  rw [blockG,d,if_pos rfl,hD,Option.bind_some]
  exact m f (by omega)

def GapAssembly (P : Pat) : Prop := ∃ U,P=stem++U ∧ AssemblyG U

def clauseG : Clause := fun f P => (blockG f P).orElse fun _=>
  (symC' f P).orElse fun _=>ofCode allCode13 f P

theorem clauseG_sound : SoundOn Low clauseG := by
  intro P n i l h
  rcases Tm.orElse_cases h with h|h
  · exact blockG_sound h
  rcases Tm.orElse_cases h with h|h
  · exact symC'_sound h
  · exact ofCode_sound all_law13 l h

def WideG (P : Pat) : Prop :=
  GapAssembly P ∨ (∃ U,P=stem++U ∧ SymBase U) ∨ (Raw.case P=.limit ∧ Covered13 P)

theorem clauseG_settles : SettlesOn (fun P=>Valid P ∧ Low P ∧ WideG P) clauseG := by
  rintro P ⟨v,l,h|h|⟨c,k⟩⟩
  · obtain ⟨U,rfl,h⟩ := h
    obtain ⟨N,e⟩ := blockG_settles h
    exact ⟨N,fun n hn=>orElse_left (e n hn)⟩
  · obtain ⟨U,rfl,h⟩ := h
    obtain ⟨N,e⟩ := symC'_settles h
    exact ⟨N,fun n hn=>orElse_right (orElse_left (e n hn))⟩
  · obtain ⟨N,e⟩ := ofCode_settles all_law13 blind13 (P:=P) ⟨v,l,c,k⟩
    exact ⟨N,fun n hn=>orElse_right (orElse_right (e n hn))⟩

def nameJG : ℕ→Pat→Option CutAddr := nameJ clauseG

theorem nameJG_sound {f : ℕ} {i : CutAddr} (l : Low P) (h : nameJG f P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound low_closed clauseG_sound l h

theorem nameJG_total {x : O} (h : JointInput WideG P) (t : Target P x) :
    ∃ N,∀ fuel,N≤fuel→∃ i,nameJG fuel P=some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed clauseG_sound clauseG_settles (low_leaves h low) low
  refine ⟨N,fun n hn=>?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_,y,r,d⟩ := nameJG_sound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

/-- An actual noncanonical assembly whose leading ω is absorbed in
its rank. The compiler does not rely on this tape itself being a
canonical block. -/
def redundant : Pat := Product.product atomRows (pTapeG sampleTerm)

theorem redundant_assembly : AssemblyG redundant := by
  have atom : pTapeG DotCrossRootGapCompile.oneT=atomRows := by decide
  rw [redundant,←atom]
  exact .product (.term _ DotCrossRootGapCompile.oneT_ok.1) (.term _ sampleTerm_nf)

theorem redundant_rank : Block redundant ((ω:O)^val sampleTerm) := by
  have q := atom_block.mul (pTape_blockG sampleTerm_nf (all_low sampleTerm_nf))
  have l : (ω:O)≤val sampleTerm := (omega0_lt_epsilon (ω^ω)).le.trans sampleTerm_above.le
  have e : (ω:O)*ω^val sampleTerm=ω^val sampleTerm := by
    calc
      ω*ω^val sampleTerm=ω^1*ω^val sampleTerm := by rw [opow_one]
      _=ω^(1+val sampleTerm) := (opow_add _ _ _).symm
      _=ω^val sampleTerm := by rw [one_add_of_omega0_le l]
  rw [e] at q
  exact q

theorem redundant_not_initial :
    ¬ InPlace factorRows (initial redundant) := by
  intro bad
  have e := initial_unique factor_block redundant_rank
    (pTape_blockG sampleTerm_nf (all_low sampleTerm_nf)) bad
    (pTape_placeG sampleTerm_nf (all_low sampleTerm_nf))
  have sz := congrArg List.length e
  simp [redundant,Product.product,Above.lift_len,atomRows] at sz

#eval (blockG 120 (stem++redundant)).map (fun a=>(a.1,a.2.length))

#print axioms redundant_not_initial
#print axioms AssemblyG.ex
#print axioms blockG_settles
#print axioms nameJG_total
end LogicUnity.CrossRepo.DotCrossRootGapTermAssembly

namespace LogicUnity.CrossRepo.DotCrossRootGapTermArithmetic
open Ordinal RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Compose RoadCrossRoot.Compose.Tm RoadCrossRoot.Walk
open BOPath BOPath.Above BOPath.Above.Product
open DotCrossRootGapTerm DotCrossRootGapTermParse DotCrossRootGapTermInverse
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {T : ℕ→LogicUnity.TrackA.Raw.Pat} {F : O→O} {x : O} {i j : CutAddr} {fuel : ℕ}

/-- The two operations previously missing at the larger interval.
They act on any accepted name, not just the newly printed ones. -/
def omegaPowerG (T : ℕ→LogicUnity.TrackA.Raw.Pat) (fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  (readOrdinalG T fuel i).bind fun a=>termNameG T fuel (Tm.pow a)

def epsilonG (T : ℕ→LogicUnity.TrackA.Raw.Pat) (fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  (readOrdinalG T fuel i).bind fun a=>(noteOf a).bind fun f=>termNameG T fuel (.ep f .z)

def indexG (T : ℕ→LogicUnity.TrackA.Raw.Pat) (fuel : ℕ) (i : CutAddr) : Option CutAddr :=
  (readOrdinalG T fuel i).bind fun a=>match a with
    | .ep f .z => termNameG T fuel (ofNote f.1)
    | _ => none

theorem omegaPowerG_sound (g : Jumps T F) (d : denotesE T i x)
    (h : omegaPowerG T fuel i=some j) : denotesE T j (ω^x) := by
  obtain ⟨a,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nf,v⟩ := readOrdinalG_sound g d e
  obtain ⟨n,w⟩ := pow_spec nf
  have q := termNameG_sound g n (all_low n) h
  rwa [w,v] at q

theorem omegaPowerG_total (g : Jumps T F) (d : denotesE T i x) (l : x<gapLimit) :
    Some' fun f=>omegaPowerG T f i := by
  obtain ⟨a,⟨N,s⟩,nf,v⟩ := readOrdinalG_settles g d l
  have n := (pow_spec nf).1
  obtain ⟨M,m⟩ := termNameG_halts g n (all_low n)
  refine ⟨max N M,fun f hf=>?_⟩
  dsimp only
  have sr : readOrdinalG T f i=some a := s f (by omega)
  rw [omegaPowerG,sr,Option.bind_some]
  exact m f (by omega)

theorem epsilonG_sound (g : Jumps T F) (d : denotesE T i x)
    (h : epsilonG T fuel i=some j) : denotesE T j (ε_ x) := by
  obtain ⟨a,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f,p,h⟩ := Option.bind_eq_some_iff.mp h
  have v := (noteOf_sound p).trans (readOrdinalG_sound g d e).2
  have q := termNameG_sound g (nf_atom f) (all_low (nf_atom f)) h
  rwa [val_atom,v] at q

theorem epsilonG_total (g : Jumps T F) (d : denotesE T i x) (l : x<ε₀) :
    Some' fun f=>epsilonG T f i := by
  obtain ⟨a,⟨N,s⟩,nf,v⟩ := readOrdinalG_settles g d (l.trans_le
    (base_step.normal.monotone (show (0:O)≤ε₀ from zero_le)))
  obtain ⟨f,p⟩ := Option.isSome_iff_exists.mp (noteOf_halts (v ▸ l))
  have n := nf_atom f
  obtain ⟨M,m⟩ := termNameG_halts g n (all_low n)
  refine ⟨max N M,fun k hk=>?_⟩
  dsimp only
  have sr : readOrdinalG T k i=some a := s k (by omega)
  rw [epsilonG,sr,Option.bind_some,p,Option.bind_some]
  exact m k (by omega)

theorem indexG_sound (g : Jumps T F) (d : denotesE T i (ε_ x))
    (h : indexG T fuel i=some j) : denotesE T j x := by
  unfold indexG at h
  obtain ⟨a,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nf,v⟩ := readOrdinalG_sound g d e
  split at h
  next f =>
    have v' : f.repr=x := (base_step.normal.strictMono.injective (by simpa [val_atom] using v))
    obtain ⟨n,w⟩ := ofNote_spec f.2
    have q := termNameG_sound g n (all_low n) h
    rw [w] at q
    change denotesE T j f.repr at q
    rwa [v'] at q
  next => cases h

theorem indexG_total (g : Jumps T F) (d : denotesE T i (ε_ x)) (l : x<ε₀) :
    Some' fun f=>indexG T f i := by
  obtain ⟨a,⟨N,s⟩,nf,v⟩ := readOrdinalG_settles g d (base_step.normal.strictMono l)
  obtain ⟨f,rfl⟩ := eps_form nf (by rw [v,eps_fix])
  obtain ⟨n,w⟩ := ofNote_spec f.2
  obtain ⟨M,m⟩ := termNameG_halts g n (all_low n)
  refine ⟨max N M,fun k hk=>?_⟩
  dsimp only
  have sr : readOrdinalG T k i=some (.ep f .z) := s k (by omega)
  rw [indexG,sr,Option.bind_some]
  exact m k (by omega)

#print axioms omegaPowerG_total
#print axioms epsilonG_total
#print axioms indexG_total
end LogicUnity.CrossRepo.DotCrossRootGapTermArithmetic
