import LogicUnity.CrossRepo.RoadCrossRootComposeRIndex
/-!
# The literal block of a term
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

/-! ## Bases: the towers over ω and over an epsilon block -/

def epsDig : ONote → Digits
  | .zero => []
  | .oadd e n a => (finitePowerBlocks ((natOf e).getD 0),n) :: epsDig a

theorem natOf_total {o : ONote} (h : o.NF) (l : o.repr < ω) : ∃ k, natOf o = some k := by
  cases o with
  | zero => exact ⟨0,rfl⟩
  | oadd e n a =>
    have ez : e.repr = 0 := by
      by_contra q
      have w := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr q))
      rw [opow_one] at w
      have v : (ω:O)^e.repr ≤ (ONote.oadd e n a).repr :=
        (Ordinal.le_mul_left _ (by exact_mod_cast n.pos)).trans le_self_add
      exact (w.trans v).not_gt l
    haveI := h.fst
    haveI := h.snd
    haveI : ONote.NF 0 := ONote.NF.zero
    have e0 : e = 0 := ONote.repr_inj.mp (by simpa using ez)
    have a0 : a = 0 := by
      have w := h.snd'.repr_lt
      rw [ez,opow_zero] at w
      exact ONote.repr_inj.mp (by simpa using w)
    subst e0; subst a0
    exact ⟨n,rfl⟩

theorem finite_initial (k : ℕ) : Calc.initial (finitePowerBlocks k) = finitePowerBlocks (k+1) := by
  have b : slot (finitePowerBlocks k)=4+k := by
    simp [slot_eq,finitePowerBlocks,RawTransientClosure.copies_len,atomRows]
  rw [Calc.initial,b,finitePowerBlocks,finitePowerBlocks,RawTransientClosure.copies]
  change _ = _ ++ Above.liftAt 4 (1*k) [nodeRow 3 4]
  rw [one_mul,lift_row (by decide) (by decide) (by decide)]
  simp [sh]

theorem epsDig_fits : ∀ {o : ONote} (i : ℕ), o.NF → o.repr < ω^(i:O) →
    Fits (finitePowerBlocks i) (epsDig o) o.repr
  | .zero,i,_,_ => .nil _
  | .oadd e n a,i,h,l => by
    have lo : (ω:O)^e.repr ≤ (ONote.oadd e n a).repr :=
      (Ordinal.le_mul_left _ (by exact_mod_cast n.pos)).trans le_self_add
    have ei := (opow_lt_opow_iff_right one_lt_omega0).mp (lo.trans_lt l)
    obtain ⟨k,hk⟩ := natOf_total h.fst (ei.trans (natCast_lt_omega0 i))
    have ke := natOf_repr hk
    rw [ke] at ei
    have ki : k < i := by exact_mod_cast ei
    have t := epsDig_fits k h.snd (by rw [←ke]; exact h.snd'.repr_lt)
    have c := Fits.cons (B:=finitePowerBlocks i) (k:=n) (finitePowerBlocks_rank k)
      (by rw [finite_initial]; exact .pre (copies_mono ki _ _) (.refl _)) t
    rw [epsDig,hk,Option.getD_some,ONote.repr,ke]
    exact c

def bot : Option NONote → Pat
  | none => atomRows
  | some f => epsilonBody (epsDig f.1)

/-- The index lies below ω^ω. -/
def Low : Option NONote → Prop
  | none => True
  | some f => f.repr < (ω:O)^ω

theorem eps_base {f : NONote} (l : f.repr < (ω:O)^ω) :
    Block (epsilonBody (epsDig f.1)) (ε_ f.repr) ∧
    InPlace factorRows (Product.advance (epsilonBody (epsDig f.1))) := by
  obtain ⟨a,t,k⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨i,rfl⟩ := lt_omega0.mp t
  have w := epsilonBody_block (epsDig_fits i f.2 k) (finitePowerBlocks_rank i)
  exact ⟨w.1,(fixedPair_covers i).trans w.2⟩

noncomputable def bv : Option NONote → O
  | none => 1
  | some f => ε_ f.repr

def tow (g : Option NONote) : ℕ → Pat
  | 0 => bot g
  | n+1 => Calc.ready (tow g n)

noncomputable def tv (g : Option NONote) : ℕ → O
  | 0 => bv g
  | n+1 => tv g n*ω^tv g n

def eT (g : Option NONote) : ℕ → Tm
  | 0 => match g with | none => z | some f => ep f z
  | n+1 => add (eT g n) (pow (eT g n))

theorem eT_spec (g : Option NONote) : ∀ n, Nf (eT g n) ∧ ω^val (eT g n) = tv g n
  | 0 => by
    cases g with
    | none => exact ⟨trivial,by simp [eT,val,tv,bv]⟩
    | some f => exact ⟨nf_atom f,by simp [eT,tv,bv]⟩
  | n+1 => by
    obtain ⟨a,b⟩ := eT_spec g n
    obtain ⟨c,d⟩ := pow_spec a
    obtain ⟨u,v⟩ := add_spec a c
    exact ⟨u,by rw [eT,v,d,opow_add,b]; rfl⟩

theorem eT_next (g : Option NONote) (n : ℕ) : val (eT g (n+1)) = val (eT g n)+tv g n := by
  obtain ⟨a,b⟩ := eT_spec g n
  obtain ⟨c,d⟩ := pow_spec a
  rw [eT,(add_spec a c).2,d,b]

theorem tv_pos (g : Option NONote) (n : ℕ) : 0 < tv g n := by
  rw [←(eT_spec g n).2]; exact opow_pos _ omega0_pos

theorem eT_mono (g : Option NONote) : StrictMono fun n => val (eT g n) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [eT_next]; exact lt_add_of_pos_right _ (tv_pos g n)

theorem bot_block {g : Option NONote} (h : Low g) : Block (bot g) (ω^bv g) := by
  cases g with
  | none => rw [bv,opow_one]; exact atom_block
  | some f => rw [bv,eps_fix]; exact (eps_base h).1

theorem bot_front (g : Option NONote) : fronted (bot g) := by
  cases g with
  | none => exact List.prefix_refl _
  | some f => exact epsilonBody_front _

theorem tow_pos (g : Option NONote) : ∀ n, 0 < (tow g n).length
  | 0 => List.IsPrefix.length_le (bot_front g)
  | n+1 => by simp [tow,Calc.ready]

theorem tow_block {g : Option NONote} (h : Low g) : ∀ n, Block (tow g n) (ω^tv g n)
  | 0 => bot_block h
  | n+1 => powerBody_block (d:=true) (tow_block h n) (tow_block h n) (tow_pos g n) (fun _ => rfl)

/-! ## The tape -/

def findN (g : Option NONote) (e : Tm) : ℕ → ℕ → ℕ
  | 0,n => n
  | k+1,n => if cmp e (eT g (n+1)) = .lt then n else findN g e k (n+1)

def pT : ℕ → Tm → Pat
  | 0,_ => []
  | _+1,z => []
  | k+1,ep f r => product (bot (some f)) (pT k r)
  | k+1,pw e r =>
    let g := top e
    let n := findN g e (sz e) 0
    product (layer 1 (tow g n) (pT k (sub e (eT g n)))) (pT k r)

/-- **The literal block of rank ω^val t.** -/
def pTape (t : Tm) : Pat := pT (sz t) t

theorem pT_stable : ∀ k {t : Tm}, sz t ≤ k → ∀ m, sz t ≤ m → pT k t = pT m t := by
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
        simp only [pT]
        have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
        rw [ih (by omega) m (by omega),ih (t:=r) (by omega) m (by omega)]
      | ep f r =>
        simp only [sz] at h l
        simp only [pT]
        rw [ih (by omega) m (by omega)]

/-- The block of the summand ω^e. -/
def sT (e : Tm) : Pat :=
  let g := top e
  let n := findN g e (sz e) 0
  layer 1 (tow g n) (pTape (sub e (eT g n)))

def Loc (g : Option NONote) (n : ℕ) (e : Tm) : Prop :=
  val (eT g n) ≤ val e ∧ val e < val (eT g (n+1))

theorem findN_spec {g : Option NONote} {e : Tm} (h : Nf e) : ∀ k n,
    val (eT g n) ≤ val e → val e < val (eT g (n+k+1)) → Loc g (findN g e k n) e
  | 0,n,a,b => ⟨a,b⟩
  | k+1,n,a,b => by
    unfold findN
    split_ifs with c
    · exact ⟨a,(cmp_lt h (eT_spec g _).1).mp c⟩
    · refine findN_spec h k (n+1) ?_ (by convert b using 4; omega)
      exact not_lt.mp fun l => c ((cmp_lt h (eT_spec g _).1).mpr l)

theorem Loc.unique {g : Option NONote} {e : Tm} {n m : ℕ} (a : Loc g n e) (b : Loc g m e) :
    n = m := by
  have key : ∀ {n m : ℕ}, Loc g n e → Loc g m e → n ≤ m := by
    intro n m a b
    by_contra! l
    exact (((eT_mono g).monotone (Nat.succ_le_of_lt l)).trans a.1).not_gt b.2
  exact le_antisymm (key a b) (key b a)

theorem low_eT (g : Option NONote) : val (eT g 0) ≤ bv g := by
  cases g <;> simp [eT,val,bv]

theorem tv_ge (g : Option NONote) : ∀ n, bv g ≤ tv g n
  | 0 => le_rfl
  | n+1 => (tv_ge g n).trans (Ordinal.le_mul_left _ (opow_pos _ omega0_pos))

theorem climb_tow (g : Option NONote) {a : O} {n : ℕ} (h : a < tv g n) :
    (ω:O)^(a+1) ≤ tv g (n+1) :=
  (opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr h)).trans
    (Ordinal.le_mul_right _ (tv_pos g n))

/-- A term lies below the tower of its own size. -/
theorem below_tow : ∀ {t : Tm}, Nf t → val t < tv (top t) (sz t)
  | z,_ => by simp [val,top,sz,tv,bv]
  | pw e r,h => by
    have l : val (pw e r) < ω^(val e+1) := by
      have := head_lt h.2.2.1
      rwa [val_cons] at this
    refine (l.trans_le (climb_tow _ (below_tow h.1))).trans_le ?_
    have mono : Monotone (tv (top e)) := monotone_nat_of_le_succ fun n =>
      Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
    exact mono (by simp [sz])
  | ep f r,h => by
    have l : val (ep f r) < ω^(ε_ f.repr+1) := by
      have := lt_by_head (t:=0) (lt_add_one (ε_ f.repr)) h.2
      rwa [eps_fix,add_zero] at this
    have mono : Monotone (tv (some f)) := monotone_nat_of_le_succ fun n =>
      Ordinal.le_mul_left _ (opow_pos _ omega0_pos)
    refine lt_of_lt_of_le l (le_trans ?_ (mono (show 1 ≤ sz (ep f r) by simp [sz])))
    show _ ≤ ε_ f.repr*ω^ε_ f.repr
    have one : (ω:O)^(ε_ f.repr+1) = ε_ f.repr*ω := by rw [opow_add_one,eps_fix]
    rw [one,eps_fix]
    exact mul_le_mul_right (omega0_lt_epsilon _).le _

theorem loc_find {e : Tm} (h : Nf e) : Loc (top e) (findN (top e) e (sz e) 0) e := by
  refine findN_spec h _ 0 ?_ ?_
  · have t := top_spec h
    cases q : top e with
    | none => simp [eT,val]
    | some f => rw [q] at t; simpa [eT] using t.1
  · rw [Nat.zero_add,eT_next]
    exact (below_tow h).trans_le le_add_self

/-- The zone of an epsilon tower. -/
theorem Loc.zone {g : Option NONote} {n : ℕ} {e : Tm} (h : Loc g n e) : Zone g (val e) := by
  have stay : ∀ a : O, bv g < ε_ a → ∀ n, val (eT g n) < ε_ a ∧ tv g n < ε_ a := by
    intro a b n
    induction n with
    | zero => exact ⟨(low_eT g).trans_lt b,b⟩
    | succ n ih =>
      have x : val (eT g (n+1)) < ε_ a := by
        rw [eT_next]
        have p := isPrincipal_add_omega0_opow (ε_ a)
        rw [eps_fix] at p
        exact p ih.1 ih.2
      exact ⟨x,by
        rw [←(eT_spec g (n+1)).2]
        exact ((opow_lt_opow_iff_right one_lt_omega0).mpr x).trans_eq (eps_fix a)⟩
  cases g with
  | none => exact h.2.trans (stay 0 (one_lt_omega0.trans (omega0_lt_epsilon 0)) _).1
  | some f =>
    refine ⟨?_,h.2.trans (stay _ (base_step.normal.strictMono (lt_add_one _)) _).1⟩
    have := ((eT_mono (some f)).monotone (Nat.zero_le n)).trans h.1
    simpa [eT] using this

/-- **The block of a summand depends only on its place in a tower.** -/
theorem sT_eq {g : Option NONote} {n : ℕ} {e s : Tm} (h : Nf e) (k : Nf s) (l : Loc g n e)
    (v : val e = val (eT g n)+val s) : sT e = layer 1 (tow g n) (pTape s) := by
  have eg := (top_spec h).unique l.zone
  have w := loc_find h
  unfold sT
  dsimp only
  rw [eg] at w ⊢
  rw [w.unique l]
  obtain ⟨a,b⟩ := sub_spec h (eT_spec g n).1 l.1
  rw [val_inj a k (add_left_cancel (b.trans v))]

theorem layer_nil (U : Pat) (j : ℕ) : layer j U [] = U := by simp [layer,relabel]

theorem sT_atom (f : NONote) : sT (ep f z) = bot (some f) := by
  have l : Loc (some f) 0 (ep f z) := ⟨le_rfl,eT_mono (some f) (Nat.zero_lt_one)⟩
  rw [sT_eq (s:=z) (nf_atom f) trivial l (by simp [eT,val])]
  exact layer_nil _ _

theorem pTape_cons {e r : Tm} (h : Nf (cons e r)) (he : Nf e) :
    pTape (cons e r) = product (sT e) (pTape r) := by
  by_cases x : (ω:O)^val e = val e
  · obtain ⟨f,rfl⟩ := eps_form he x
    rw [sT_atom]
    rfl
  · have c : cons e r = pw e r := by
      unfold cons
      split
      · exact absurd (by simp [val]) x
      · rfl
    rw [c]
    have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
    show pT (sz e+sz r+1) (pw e r) = _
    simp only [pT,sT,pTape]
    rw [pT_stable _ (by omega) (sz (sub e _)) le_rfl,pT_stable _ (t:=r) (by omega) (sz r) le_rfl]

/-- Every index in a term below the limit lies below ω^ω. -/
theorem low_top {t : Tm} (h : Nf t) (l : val t < powerLimit) : Low (top t) := by
  have w := top_spec h
  cases q : top t with
  | none => trivial
  | some f =>
    rw [q] at w
    exact base_step.normal.strictMono.lt_iff_lt.mp (w.1.trans_lt l)

theorem sT_block {e : Tm} (h : Nf e) (l : val e < powerLimit)
    (b : Block (pTape (sub e (eT (top e) (findN (top e) e (sz e) 0))))
      (ω^val (sub e (eT (top e) (findN (top e) e (sz e) 0))))) : Block (sT e) (ω^((ω:O)^val e)) := by
  have w := loc_find h
  obtain ⟨_,v⟩ := sub_spec h (eT_spec _ _).1 w.1
  have c := (tow_block (low_top h l) (findN (top e) e (sz e) 0)).opow b (tow_pos _ _)
  rw [←opow_mul,←(eT_spec _ _).2,←opow_add,v] at c
  exact c

theorem pTape_block : ∀ {t : Tm}, Nf t → val t < powerLimit → Block (pTape t) (ω^val t) := by
  suffices ∀ k {t : Tm}, sz t ≤ k → Nf t → val t < powerLimit → Block (pTape t) (ω^val t) from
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
      have a : Low (some f) := low_top h l
      have b := ih (by omega) h.1 (lt_of_le_of_lt le_add_self l)
      have c := (bot_block a).mul b
      rw [bv,←opow_add] at c
      have e := pTape_cons (e:=ep f z) (r:=r) h (nf_atom f)
      rw [sT_atom] at e
      rw [show ep f r = cons (ep f z) r from rfl,e]
      exact c
    | pw e r =>
      simp only [sz] at s
      have le : val e < powerLimit := lt_of_le_of_lt
        ((right_le_opow _ one_lt_omega0).trans le_self_add) l
      have b := ih (by omega) h.2.1 (lt_of_le_of_lt le_add_self l)
      have w := loc_find h.1
      obtain ⟨n₀,v⟩ := sub_spec h.1 (eT_spec _ _).1 w.1
      have a := sub_sz e (eT (top e) (findN (top e) e (sz e) 0))
      have c := (sT_block h.1 le (ih (by omega) n₀ (lt_of_le_of_lt (v ▸ le_add_self) le))).mul b
      rw [←opow_add] at c
      have q : cons e r = pw e r := (nf_split h rfl).1.symm
      rw [←q,pTape_cons (q ▸ h) h.1,val_cons]
      exact c

end Tm
end LogicUnity.CrossRepo.RoadCrossRoot.Compose

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.pTape_block
