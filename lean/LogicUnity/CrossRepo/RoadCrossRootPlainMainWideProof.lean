import LogicUnity.CrossRepo.RoadCrossRootPlainMainTreesFrom
import LogicUnity.CrossRepo.RoadCrossRootWqoWrd
import LogicUnity.CrossRepo.RoadCrossRootWqoWnew
import LogicUnity.CrossRepo.RoadCrossRootWqoYall

/-! # The wider blocks: `WideBlock` is `WideT` of the library -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open Order (IsNormal)
open BOPath.Above.Product (epsilon_jump level epsStep slot)
open PointerCover.Stack PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
set_option autoImplicit false
open Alexander313.Carlson (coreBound)

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {n i j : ℕ} {x y z z' p q v f r : O} {a b : At} {k k' : SK} {c d e : Tm} {U : Tape}

/-! ## Translation -/

mutual
def trB : Bl → WTree
  | .leaf U => .leaf U
  | .mul A B => .mul (trB A) (trB B)
  | .pow A B => .pow (trB A) (trB B)
  | .slf A => .self (trB A)
  | .stub B => .stub (trB B)
  | .row B w => .comp (trB B) (trW w)
  | .big B X w => .over (trB B) (trB X) (trW w)
def trS : Wide.St → WJump
  | .eps => .eps
  | .ins i p q => .ins i (trB p) (trB q)
def trW : Ww → WWord
  | .st s => .one (trS s)
  | .cat a b => .cat (trW a) (trW b)
  | .cp a => .cap (trW a)
  | .ov a X => .ovr (trW a) (trB X)
  | .mk a p v => .mk (trW a) (p.map toD) v
end
mutual
def unB : WTree → Bl
  | .leaf U => .leaf U
  | .mul A B => .mul (unB A) (unB B)
  | .pow A B => .pow (unB A) (unB B)
  | .self A => .slf (unB A)
  | .stub B => .stub (unB B)
  | .comp B w => .row (unB B) (unW w)
  | .over B X w => .big (unB B) (unB X) (unW w)
def unS : WJump → Wide.St
  | .eps => .eps
  | .ins i p q => .ins i (unB p) (unB q)
def unW : WWord → Ww
  | .one s => .st (unS s)
  | .cat a b => .cat (unW a) (unW b)
  | .cap a => .cp (unW a)
  | .ovr a X => .ov (unW a) (unB X)
  | .mk a p v => .mk (unW a) (p.map ofD) v
end
mutual
theorem tr_unB : ∀ B : WTree, trB (unB B) = B
  | .leaf U => by rw [unB,trB]
  | .mul A B => by rw [unB,trB,tr_unB A,tr_unB B]
  | .pow A B => by rw [unB,trB,tr_unB A,tr_unB B]
  | .self A => by rw [unB,trB,tr_unB A]
  | .stub B => by rw [unB,trB,tr_unB B]
  | .comp B w => by rw [unB,trB,tr_unB B,tr_unW w]
  | .over B X w => by rw [unB,trB,tr_unB B,tr_unB X,tr_unW w]
theorem tr_unS : ∀ s : WJump, trS (unS s) = s
  | .eps => by rw [unS,trS]
  | .ins i p q => by rw [unS,trS,tr_unB p,tr_unB q]
theorem tr_unW : ∀ w : WWord, trW (unW w) = w
  | .one s => by rw [unW,trW,tr_unS s]
  | .cat a b => by rw [unW,trW,tr_unW a,tr_unW b]
  | .cap a => by rw [unW,trW,tr_unW a]
  | .ovr a X => by rw [unW,trW,tr_unW a,tr_unB X]
  | .mk a p v => by rw [unW,trW,tr_unW a,to_ofD]
end

/-! ## Data of jumps -/

noncomputable def kw (k : SK) : JumpData := k.map fun k => (k.1,k.2.1.val,k.2.2.val)
theorem fn_kw (k : SK) : (kw k).fn = gf k := by
  cases k with
  | none => rfl
  | some k => exact veb_fam _ _ _
theorem gf_normal (k : SK) : IsNormal (gf k) := by
  cases k with
  | none => exact epsilon_jump.normal
  | some k => exact lev_normal _ _ _
theorem kw_inj (g : SNf k) (g' : SNf k') (h : kw k = kw k') : k = k' := by
  cases k with
  | none => cases k' with
    | none => rfl
    | some _ => cases h
  | some k => cases k' with
    | none => cases h
    | some k' =>
      obtain ⟨i,u,v⟩ := k
      obtain ⟨i',u',v'⟩ := k'
      have h := Option.some.inj h
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      obtain ⟨a,b⟩ := Prod.mk.inj h
      have g : KNf _ _ := g
      have g' : KNf _ _ := g'
      rw [At.inj _ _ g.pos g'.pos a,At.inj _ _ g.coef g'.coef b]

theorem before_kw (g : SNf (some (i,a,b))) {a' b' : At} (g' : SNf (some (j,a',b'))) :
    kltB i a b j a' b' = true ↔ (kw (some (i,a,b))).Before (kw (some (j,a',b'))) := by
  have g : KNf _ _ := g
  have g' : KNf _ _ := g'
  rw [klt_iff g.pos g.coef g'.pos g'.coef]
  change KLe _ _ _ _ _ _ ↔ (_ ∨ _ ∧ (_ ∨ _ ∧ _))
  unfold KLe
  constructor
  · rintro (h|⟨h,h'⟩|⟨h,h',h''⟩)
    exacts [.inl h,.inr ⟨h,.inl h'⟩,.inr ⟨h,.inr ⟨h',h''⟩⟩]
  · rintro (h|⟨h,h'|⟨h',h''⟩⟩)
    exacts [.inl h,.inr (.inl ⟨h,h'⟩),.inr (.inr ⟨h,h',h''⟩)]

theorem maxS_eq {a' b' : At} : maxS (some (i,a,b)) (some (j,a',b')) = if kltB i a b j a' b' = true then some (j,a',b') else some (i,a,b) := rfl
theorem larger_kw {k₁ k₂ : SK} (g : SNf k₁) (g' : SNf k₂) {s : JumpData} : Larger (kw k₁) (kw k₂) s ↔ kw (maxS k₁ k₂) = s := by
  unfold Larger
  rcases k₁ with _|⟨i,a,b⟩ <;> rcases k₂ with _|⟨j,a',b'⟩
  · exact ⟨fun h => (h.resolve_left fun h => h.1).2.symm,fun h => .inr ⟨id,h.symm⟩⟩
  · exact ⟨fun h => (h.resolve_right fun h => h.1 trivial).2.symm,fun h => .inl ⟨trivial,h.symm⟩⟩
  · exact ⟨fun h => (h.resolve_left fun h => h.1).2.symm,fun h => .inr ⟨id,h.symm⟩⟩
  · have q := before_kw g g'
    rw [maxS_eq]
    by_cases h : kltB i a b j a' b' = true
    · rw [if_pos h]
      exact ⟨fun l => (l.resolve_right fun l => l.1 (q.mp h)).2.symm,fun l => .inl ⟨q.mp h,l.symm⟩⟩
    · rw [if_neg h]
      exact ⟨fun l => (l.resolve_left fun l => h (q.mpr l.1)).2.symm,fun l => .inr ⟨fun l => h (q.mpr l),l.symm⟩⟩
theorem max_nf {k₁ k₂ : SK} (g : SNf k₁) (g' : SNf k₂) : SNf (maxS k₁ k₂) := by
  rcases k₁ with _|⟨i,a,b⟩ <;> rcases k₂ with _|⟨j,a',b'⟩ <;> try assumption
  rw [maxS_eq]; split
  exacts [g',g]

/-! ## Amounts -/

theorem und_iff {a p q w : At} (na : a.Nf) (np : p.Nf) (nq : q.Nf) (nw : w.Nf) : und a p q w = true ↔ Under a.val p.val q.val w.val := by
  unfold und Under
  rw [Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,cmpA_lt nw np,cmpA_lt nw nq,bne_iff_ne,ne_eq,cmpA_gt nw na,not_lt]
theorem undO_iff {a p q : At} (na : a.Nf) (np : p.Nf) (nq : q.Nf) (nc : c.Nf) : undO a p q (tp c) = true ↔
    ∀ v, ω^v = v → v ≤ c.val → Under a.val p.val q.val v := by
  constructor
  · intro h v hv le
    obtain ⟨w,e,le⟩ := (tp_spec nc hv).mp le
    rw [e] at h
    rcases (und_iff na np nq (tp_nf nc e).1).mp h with h|h|h
    · exact .inl (le.trans h)
    · exact .inr (.inl (le.trans_lt h))
    · exact .inr (.inr (le.trans_lt h))
  · intro h
    cases e : tp c with
    | none => rfl
    | some w =>
      obtain ⟨nw,le⟩ := tp_nf nc e
      exact (und_iff na np nq nw).mpr (h _ w.val_eps le)

theorem counts_kw (na : a.Nf) (g : SNf k) (g' : SNf k') (nc : c.Nf) :
    Counts a.val (kw k) (kw k') c.val y ↔ ∃ d, absS a k k' c = some d ∧ d.val = y := by
  by_cases e : k = k'
  · subst e
    rw [absS_same]
    constructor
    · rintro (⟨_,rfl⟩|⟨_,l,_⟩)
      · exact ⟨c,rfl,rfl⟩
      · rcases k with _|⟨n,u,v⟩
        · exact absurd l id
        · rcases l with l|⟨_,l|⟨_,l⟩⟩ <;> exact absurd l (lt_irrefl _)
    · rintro ⟨d,h,rfl⟩
      exact .inl ⟨rfl,by rw [Option.some.inj h]⟩
  have ne : kw k' ≠ kw k := fun h => e (kw_inj g' g h).symm
  have low : Wide.lowB a k k' c = true ↔ (kw k').Before (kw k) ∧ ∀ n p q, kw k = some (n,p,q) →
      (∀ n' p' q', kw k' = some (n',p',q') → Under a.val p q p' ∧ Under a.val p q q') ∧ ∀ v, ω^v = v → v ≤ c.val → Under a.val p q v := by
    rcases k with _|⟨i,p,q⟩
    · exact iff_of_false (fun h => by cases h) (by rintro ⟨h,_⟩; cases k' <;> exact h)
    have g0 := g
    have g : KNf _ _ := g
    rcases k' with _|⟨j,p',q'⟩
    · rw [Wide.lowB,undO_iff na g.pos g.coef nc]
      constructor
      · exact fun h => ⟨trivial,fun _ _ _ e => by cases e; exact ⟨fun _ _ _ h => (by cases h),h⟩⟩
      · exact fun h => (h.2 _ _ _ rfl).2
    · have g0' := g'
      have g' : KNf _ _ := g'
      rw [Wide.lowB,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,undO_iff na g.pos g.coef nc,und_iff na g.pos g.coef g'.pos,und_iff na g.pos g.coef g'.coef,
        before_kw g0' g0]
      constructor
      · exact fun h => ⟨h.1,fun _ _ _ e => by cases e; exact ⟨fun _ _ _ h' => by cases h'; exact h.2.1,h.2.2⟩⟩
      · exact fun h => ⟨h.1,(h.2 _ _ _ rfl).1 _ _ _ rfl,(h.2 _ _ _ rfl).2⟩
  unfold Counts absS
  rw [if_neg e,← low]
  constructor
  · rintro (⟨h,_⟩|⟨rfl,l⟩)
    · exact absurd h ne
    · rw [if_pos l]; exact ⟨.z,rfl,vz⟩
  · rintro ⟨d,h,rfl⟩
    split at h
    next l => cases h; exact .inr ⟨vz,l⟩
    · cases h

theorem absS_nf (nc : c.Nf) (h : absS a k k' c = some d) : d.Nf := by
  unfold absS at h
  split_ifs at h
  · exact Option.some.inj h ▸ nc
  · exact Option.some.inj h ▸ nz_z

/-! ## Exponents -/

theorem pow_inj {x y : O} : (ω:O)^x = ω^y ↔ x = y := (isNormal_opow one_lt_omega0).strictMono.injective.eq_iff

/-- ω^e is an epsilon number exactly if the term is one atom. -/
theorem atom_iff (h : e.Nf) : ω^((ω:O)^e.val) = ω^e.val ↔ ∃ a, e = .at a .z := by
  rw [pow_inj]
  constructor
  · intro q
    obtain ⟨a,ha,le⟩ := (tp_spec h q).mp le_rfl
    obtain ⟨na,le'⟩ := tp_nf h ha
    exact ⟨a,Tm.inj _ _ h (nf_atom na) (by rw [vat]; exact le_antisymm le le')⟩
  · rintro ⟨a,rfl⟩; rw [vat]; exact a.val_eps

theorem nz_iff (_ : e.Nf) : (ω:O)^e.val ≠ 1 ↔ 0 < e.val := by
  rw [← opow_zero ω,ne_eq,pow_inj,pos_iff_ne_zero]

theorem let_iff (h : e.Nf) : letB (some e) = true ↔ (ω:O)^e.val ≠ 1 ∧ ((ω:O)^e.val < ε₀ ∨ C ≤ ω^e.val) := by
  have cf : (ω:O)^coreBound = coreBound := by
    have := At.sd.val_eps; rwa [At.val] at this
  have a : (ω:O)^e.val < ε₀ ↔ e.val < ε₀ := by
    conv_lhs => rw [← Compose.Tm.eps_fix 0]
    exact opow_lt_opow_iff_right one_lt_omega0
  have b : C ≤ ω^e.val ↔ coreBound ≤ e.val := by
    rw [C_eq]
    conv_lhs => rw [← cf]
    exact opow_le_opow_iff_right one_lt_omega0
  rw [letB,Bool.and_eq_true,Bool.or_eq_true,Gen.Wide.small_iff h,large_iff h,a,b,nz_iff h,decide_eq_true_eq]
  refine and_congr_left fun _ => ?_
  rw [pos_iff_ne_zero]
  refine not_congr ⟨fun q => by rw [q,vz],fun q => Tm.inj _ _ h nz_z (q.trans vz.symm)⟩

theorem fin_iff (g : SNf k) (na : a.Nf) (nc : c.Nf) : (ω ≤ c.val ∧ Nth (kw k).fn a.val c.val z) ↔ ∃ e, finT k a c = some e ∧ ω^e.val = z := by
  unfold finT
  by_cases h : cmpT c omT = .lt
  · rw [if_neg (by simp [h])]
    refine iff_of_false (fun l => absurd l.1 (not_le.mpr ?_)) (by rintro ⟨_,h,_⟩; cases h)
    rw [← om_spec.2]; exact (cmpT_lt nc om_spec.1).mp h
  · rw [if_pos (by simpa using h)]
    have om : ω ≤ c.val := by rw [← om_spec.2]; exact not_lt.mp fun l => h ((cmpT_lt nc om_spec.1).mpr l)
    obtain ⟨_,v⟩ := outA_spec g na nc om
    rw [fn_kw,nth_iff (gf_normal k),← v]
    constructor
    · rintro ⟨_,rfl⟩; exact ⟨_,rfl,by rw [vat,At.val_eps]⟩
    · rintro ⟨e,h,rfl⟩; cases h; exact ⟨om,by rw [vat,At.val_eps]⟩

/-! ## Rows -/

theorem sp_rows (s : Wide.St) (h : 3 < j) : (toJ s.sp).rows j = s.sp.step j := by
  cases s with
  | eps => rw [Wide.St.sp,toJ,Jump.rows,step_eps h]
  | ins i p q => rw [Wide.St.sp,toJ,Jump.rows,toT,toT,Tree.rows,Tree.rows,step_ins h,Tr.rows,Tr.rows]

theorem wd_rows : ∀ (w : Ww), w.wf = true → (∀ j > 3, (toW w.wd).rows j = w.wd.den j) ∧
    ∀ p : List Dir, ∀ j > 3, (toW w.wd).cut (p.map toD) j = w.wd.mkpos p j
  | .st s, _ => ⟨fun j h => by rw [Ww.wd,toW,Word.rows,sp_rows s h,rows_one],fun p j _ => by simp [Ww.wd,toW,Word.cut,Wd.mkpos]⟩
  | .cat a b, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨ra,ca⟩ := wd_rows a h.1
    obtain ⟨rb,cb⟩ := wd_rows b h.2
    refine ⟨fun j h => ?_,fun p j h => ?_⟩
    · rw [Ww.wd,toW,Word.rows,ra j h,rb _ (by omega),rows_cat]
    · rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.wd,toW,List.map_nil,List.map_cons,toD,Word.cut,Wd.mkpos]
      · rw [ra j h]
      · exact ca p j h
      · rw [ra j h]; exact cb p _ (by omega)
  | .cp a, h => by
    rw [Ww.wf] at h
    obtain ⟨ra,ca⟩ := wd_rows a h
    refine ⟨fun j h => by rw [Ww.wd,toW,Word.rows,ra j h,rows_cap (by omega)],fun p j h => ?_⟩
    rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.wd,toW,List.map_nil,List.map_cons,toD,Word.cut,Wd.mkpos]
    exact ca p j h
  | .ov a X, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨ra,ca⟩ := wd_rows a h.1
    exact ⟨fun j h => by rw [Ww.wd,toW,Word.rows,ra j h,rows_ovr h],fun p j _ => by simp [Ww.wd,toW,Word.cut,Wd.mkpos]⟩
  | .mk a p v, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨ra,ca⟩ := wd_rows a h.1
    refine ⟨fun j l => ?_,fun q j l => ?_⟩
    · rw [Ww.wd,toW,Word.rows,ra j l,ca p j l,rows_mk (by rw [Ww.wd_dS]; exact h.2) ((show 0 < j by omega).trans_le (mkpos_ge _ p j))]
    · rcases q with _|⟨_|_|_|_,q⟩ <;> simp only [Ww.wd,toW,List.map_nil,List.map_cons,toD,Word.cut,Wd.mkpos]
      exact ca p j l

theorem nz_ex {B : Bl} (h : nzT B.ex = some e) : B.ex = some e ∧ B.rows ≠ [] := by
  obtain ⟨h,p⟩ := nzT_some h
  exact ⟨h,(bl_head h (by rintro rfl; rw [vz] at p; exact absurd p (lt_irrefl _))).2⟩

mutual
theorem wrows_B : ∀ (B : Bl) {e : Tm}, B.ex = some e → (trB B).rows = B.rows
  | .leaf U, e, _ => by rw [trB,WTree.rows,Bl.rows]
  | .mul A B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,_⟩ := Option.map_eq_some_iff.mp h
    rw [trB,WTree.rows,wrows_B A ha,wrows_B B hb,Bl.rows,product_eq]
  | .pow A B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,ne⟩ := nz_ex ha
    rw [trB,WTree.rows,wrows_B A ha,wrows_B B hb,Bl.rows,layer_eq ne]
  | .slf A, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,_⟩ := Option.map_eq_some_iff.mp h
    rw [trB,WTree.rows,wrows_B A (nz_ex ha).1,Bl.rows,ready_eq]
  | .stub B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,_⟩ := Option.map_eq_some_iff.mp h
    have r := rows_stub (.leaf B.rows 0)
    rw [Tr.rows] at r
    simp only [Tr.rows] at r
    rw [trB,WTree.rows,wrows_B B (atm_some ha),Bl.rows,Tree.rows,Tree.rows,r]
  | .row B w, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    have wf := (Bool.and_eq_true_iff.mp t).1
    rw [trB,WTree.rows,wrows_B B (atm_some ha),wrows_W w wf,(wd_rows w wf).1 _ (next_gt _),w.wd_den,Bl.rows,next_eq]
  | .big B X w, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    have wf := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1).1
    rw [trB,WTree.rows,wrows_B B (atm_some ha),wrows_W w wf,(wd_rows w wf).1 _ (next_gt _),w.wd_den,Bl.rows,next_eq]
theorem wrows_S : ∀ (s : Wide.St) {k : SK}, s.key = some k → (trS s).jump = toJ s.sp
  | .eps, k, _ => by rw [trS,WJump.jump,Wide.St.sp,toJ]
  | .ins i p q, k, h => by
    rw [Wide.St.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [trS,WJump.jump,wrows_B p (atL_some hu).1,wrows_B q (atL_some hv).1,Wide.St.sp,toJ,toT,toT]
theorem wrows_W : ∀ (w : Ww), w.wf = true → (trW w).word = toW w.wd
  | .st s, h => by
    rw [Ww.wf] at h
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h
    rw [trW,WWord.word,wrows_S s hk,Ww.wd,toW]
  | .cat a b, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    rw [trW,WWord.word,wrows_W a h.1,wrows_W b h.2,Ww.wd,toW]
  | .cp a, h => by
    rw [Ww.wf] at h
    rw [trW,WWord.word,wrows_W a h,Ww.wd,toW,toJ]
  | .ov a X, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨e,he,_⟩ := letB_some h.2
    rw [trW,WWord.word,wrows_W a h.1,wrows_B X he,Ww.wd,toW,toJ]
  | .mk a p v, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    rw [trW,WWord.word,wrows_W a h.1,Ww.wd,toW,toJ]
end

theorem has_B {X : Tape} : ∀ (B : Bl) {e : Tm}, B.ex = some e → ((trB B).Has X ↔ B.has X = true)
  | .mul A B, e, h => by
    have r := wrows_B _ h
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,_⟩ := Option.map_eq_some_iff.mp h
    rw [trB] at r ⊢
    rw [WTree.Has,r,has_B A ha,has_B B hb,Bl.has,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  | .pow A B, e, h => by
    have r := wrows_B _ h
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,_⟩ := Option.map_eq_some_iff.mp h
    rw [trB] at r ⊢
    rw [WTree.Has,r,has_B A (nz_ex ha).1,has_B B hb,Bl.has,Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  | .slf A, e, h => by
    have r := wrows_B _ h
    rw [Bl.ex] at h
    obtain ⟨a,ha,_⟩ := Option.map_eq_some_iff.mp h
    rw [trB] at r ⊢
    rw [WTree.Has,r,has_B A (nz_ex ha).1,Bl.has,Bool.or_eq_true,decide_eq_true_eq]
  | .leaf U, e, h | .stub B, e, h | .row B w, e, h | .big B Y w, e, h => by
    have r := wrows_B _ h
    rw [trB] at r ⊢
    rw [WTree.Has,r,Bl.has,decide_eq_true_eq] <;> simp
theorem has_W {X : Tape} : ∀ (w : Ww), w.wf = true → ((trW w).Has X ↔ w.has X = true)
  | .st .eps, h => by simp [trW,trS,WWord.Has,Ww.has,Wide.St.has]
  | .st (.ins i p q), h => by
    rw [Ww.wf] at h
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h
    rw [Wide.St.key] at hk
    obtain ⟨u,hu,hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp hk
    rw [trW,trS,WWord.Has,wrows_B p (atL_some hu).1,wrows_B q (atL_some hv).1,Ww.has,Wide.St.has,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  | .cat a b, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    rw [trW,WWord.Has,has_W a h.1,has_W b h.2,Ww.has,Bool.or_eq_true]
  | .cp a, h => by
    rw [Ww.wf] at h
    rw [trW,WWord.Has,has_W a h,Ww.has]
  | .ov a Y, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨e,he,_⟩ := letB_some h.2
    rw [trW,WWord.Has,has_W a h.1,has_B Y he,Ww.has,Bool.or_eq_true]
  | .mk a p v, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    rw [trW,WWord.Has,has_W a h.1,Ww.has]

/-! ## Ranks -/

/-- What is to be shown for a block. -/
def RankOK (B : Bl) : Prop := ∀ z, (trB B).Rank z ↔ ∃ e, B.ex = some e ∧ ω^e.val = z
theorem RankOK.atom {B : Bl} (h : RankOK B) : ((trB B).Rank x ∧ ω^x = x) ↔ ∃ a, B.ex = some (.at a .z) ∧ a.Nf ∧ a.val = x := by
  constructor
  · rintro ⟨r,q⟩
    obtain ⟨e,he,rfl⟩ := (h _).mp r
    have ne := (Bl.reads B he).1
    obtain ⟨a,rfl⟩ := (atom_iff ne).mp q
    exact ⟨a,he,ne.1,by rw [vat,a.val_eps]⟩
  · rintro ⟨a,he,na,rfl⟩
    exact ⟨(h _).mpr ⟨_,he,by rw [vat,a.val_eps]⟩,a.val_eps⟩
theorem RankOK.large {B : Bl} (h : RankOK B) : ((trB B).Rank x ∧ ω^x = x ∧ C ≤ x) ↔ ∃ a, atL B.ex = some a ∧ a.val = x := by
  rw [← and_assoc,h.atom]
  constructor
  · rintro ⟨⟨a,he,na,rfl⟩,l⟩
    refine ⟨a,?_,rfl⟩
    rw [he]; change (if _ then _ else _) = _
    rw [if_pos]
    rw [large_iff (nf_atom na),vat,← C_eq]; exact l
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨he,l⟩ := atL_some ha
    have na := (Bl.reads B he).1
    rw [large_iff na,vat,← C_eq] at l
    exact ⟨⟨a,he,na.1,rfl⟩,l⟩

/-- What is to be shown for a word. -/
structure WordsOK (w : Ww) : Prop where
  top : ∀ t, (trW w).Top t ↔ ∃ k, w.top = some k ∧ kw k = t
  amt : ∀ {a k c}, a.Nf → SNf k → ((trW w).Amt a.val (kw k) c ↔ w.wf = true ∧ ∃ d, w.inc a k = some d ∧ d.Nf ∧ d.val = c)
  last : ∀ {k}, SNf k → ((trW w).Last (kw k) ↔ w.fin k = true)
  hit : ∀ X, w.wf = true → ((trW w).Shows X ↔ w.hit X = true)

theorem top_last {w : Ww} (h : ∀ t, (trW w).Top t ↔ ∃ k, w.top = some k ∧ kw k = t) (g : SNf k) : (trW w).Top (kw k) ↔ decide (w.top = some k) = true := by
  rw [h,decide_eq_true_eq]
  constructor
  · rintro ⟨k',h,e⟩; rw [h,kw_inj (Ww.jumps w h).1 g e]
  · exact fun h => ⟨k,h,rfl⟩

/-- The amount of a word under a closing row. -/
theorem close_iff {w : Ww} (h : WordsOK w) (na : a.Nf) (g : SNf k) {m : Tm} (nm : m.Nf) {y : O} (ey : (ω:O)^m.val = y) {c : O} :
    (∃ u x, (trW w).Top u ∧ (trW w).Amt a.val u x ∧ x ≠ 0 ∧ Counts a.val (kw k) u (x*y) c) ↔
    w.wf = true ∧ ∃ d, (w.top.bind fun k' => (nzT (w.inc a k')).bind fun c => absS a k k' (mulPow c m)) = some d ∧ d.Nf ∧ d.val = c := by
  subst ey
  constructor
  · rintro ⟨u,x,ht,hx,nz,hc⟩
    obtain ⟨k',ht',rfl⟩ := (h.top _).mp ht
    clear ht; have ht := ht'
    have g' := (Ww.jumps w ht).1
    obtain ⟨wf,d,hi,nd,rfl⟩ := (h.amt na g').mp hx
    have p := pos_iff_ne_zero.mpr nz
    obtain ⟨n,v⟩ := mulPow_spec nd nm p
    rw [← v] at hc
    obtain ⟨d',a',rfl⟩ := (counts_kw na g g' n).mp hc
    exact ⟨wf,d',by rw [ht,Option.bind_some,hi,nzT_pos p,Option.bind_some,a'],absS_nf n a',rfl⟩
  · rintro ⟨wf,d',a',_,rfl⟩
    obtain ⟨k',ht,a'⟩ := Option.bind_eq_some_iff.mp a'
    obtain ⟨d,hi,a'⟩ := Option.bind_eq_some_iff.mp a'
    obtain ⟨hi,p⟩ := nzT_some hi
    have g' := (Ww.jumps w ht).1
    have nd := Ww.inc_nf w hi
    obtain ⟨n,v⟩ := mulPow_spec nd nm p
    exact ⟨_,_,(h.top _).mpr ⟨k',ht,rfl⟩,(h.amt na g').mpr ⟨wf,d,hi,nd,rfl⟩,p.ne',by rw [← v]; exact (counts_kw na g g' n).mpr ⟨d',a',rfl⟩⟩

theorem bridge_leaf : (Composed (BlocksZ RecBlock) U ∧ PlainRank (stem ++ U) z) ↔ ∃ e, (Bl.leaf U).ex = some e ∧ ω^e.val = z := by
  rw [recBlock_eq,blocksP_iff,stem_eq]
  constructor
  · rintro ⟨h,r⟩
    obtain ⟨A,q⟩ := Option.isSome_iff_exists.mp (expQ_iff.mpr h)
    have ex : (Bl.leaf U).ex = some (ofT A) := by rw [Bl.ex,q]; rfl
    have b := (Bl.reads _ ex).2
    rw [Bl.rows] at b
    exact ⟨_,ex,Raw.hasRankRaw_unique b.rank ((plainRank_iff (valid_iff.mpr b.root.valid)).mp r)⟩
  · rintro ⟨e,ex,rfl⟩
    obtain ⟨ne,b⟩ := Bl.reads _ ex
    rw [Bl.rows] at b
    exact ⟨((leaf_ex ne).mp ex).1,(plainRank_iff (valid_iff.mpr b.root.valid)).mpr b.rank⟩

mutual
theorem wrank_B : ∀ B : Bl, RankOK B
  | .leaf U, z => by rw [trB,WTree.Rank]; exact bridge_leaf
  | .mul A B, z => by
    have rA := wrank_B A
    have rB := wrank_B B
    rw [trB,WTree.Rank,Bl.ex]
    constructor
    · rintro ⟨x,y,hx,hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (rA _).mp hx
      obtain ⟨b,hb,rfl⟩ := (rB _).mp hy
      exact ⟨_,by rw [ha,Option.bind_some,hb]; rfl,by rw [(add_spec (Bl.reads A ha).1 (Bl.reads B hb).1).2,opow_add]⟩
    · rintro ⟨e,h,rfl⟩
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_,_,(rA _).mpr ⟨a,ha,rfl⟩,(rB _).mpr ⟨b,hb,rfl⟩,by rw [(add_spec (Bl.reads A ha).1 (Bl.reads B hb).1).2,opow_add]⟩
  | .pow A B, z => by
    have rA := wrank_B A
    have rB := wrank_B B
    rw [trB,WTree.Rank,Bl.ex]
    constructor
    · rintro ⟨x,y,hx,hy,n1,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (rA _).mp hx
      obtain ⟨b,hb,rfl⟩ := (rB _).mp hy
      have na := (Bl.reads A ha).1
      have p := (nz_iff na).mp n1
      exact ⟨_,by rw [ha,nzT_pos p,Option.bind_some,hb]; rfl,by rw [(mulPow_spec na (Bl.reads B hb).1 p).2,opow_mul]⟩
    · rintro ⟨e,h,rfl⟩
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ha,p⟩ := nzT_some ha
      have na := (Bl.reads A ha).1
      exact ⟨_,_,(rA _).mpr ⟨a,ha,rfl⟩,(rB _).mpr ⟨b,hb,rfl⟩,(nz_iff na).mpr p,by rw [(mulPow_spec na (Bl.reads B hb).1 p).2,opow_mul]⟩
  | .slf A, z => by
    have rA := wrank_B A
    rw [trB,WTree.Rank,Bl.ex]
    constructor
    · rintro ⟨x,hx,n1,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (rA _).mp hx
      have na := (Bl.reads A ha).1
      have p := (nz_iff na).mp n1
      exact ⟨_,by rw [ha,nzT_pos p]; rfl,by rw [(mulPow_spec na na p).2,opow_mul]⟩
    · rintro ⟨e,h,rfl⟩
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨ha,p⟩ := nzT_some ha
      have na := (Bl.reads A ha).1
      exact ⟨_,(rA _).mpr ⟨a,ha,rfl⟩,(nz_iff na).mpr p,by rw [(mulPow_spec na na p).2,opow_mul]⟩
  | .stub B, z => by
    have rB := wrank_B B
    have key : ∀ {a : At}, a.Nf → ∀ {i : O}, a.val = ε_ i → (ω:O)^(Tm.at (outA none a towT) .z).val = ε_ (i+ω^(ω:O)) := by
      intro a na i ha
      obtain ⟨t,t'⟩ := tow_spec
      have om : ω ≤ (ω:O)^(ω:O) := by
        conv_lhs => rw [← opow_one ω]
        exact opow_le_opow_right omega0_pos one_lt_omega0.le
      obtain ⟨_,q⟩ := outA_spec (k:=none) trivial na t (by rw [t']; exact om)
      rw [vat,At.val_eps,q,ha,t']
      change ε_ (offset εF (ε_ i) + _) = _
      have o : offset εF (ε_ i) = i+1 := offset_point epsilon_jump.normal i
      rw [o,add_assoc,Ordinal.one_add_of_omega0_le om]
    rw [trB,WTree.Rank,Bl.ex]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨a,ha,na,e⟩ := rB.atom.mp ⟨hi,Compose.Tm.eps_fix i⟩
      exact ⟨_,by rw [ha]; rfl,key na e⟩
    · rintro ⟨e,h,rfl⟩
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
      have ha := atm_some ha
      have na := (Bl.reads B ha).1.1
      obtain ⟨p',q'⟩ := idE_spec na
      have e0 : a.val = ε_ (idE a).val := by
        cases a with
        | sd => rw [show idE .sd = .at .sd .z from rfl,vat]; exact At.sd_fix.symm
        | ix c => exact At.ix_fix c
        | mv i p1 q1 c => rw [show idE (.mv i p1 q1 c) = .at (.mv i p1 q1 c) .z from rfl,vat]; exact (At.mv_fix i p1 q1 c).symm
      exact ⟨_,e0 ▸ (rB.atom.mpr ⟨a,ha,na,rfl⟩).1,key na e0⟩
  | .row B w, z => by
    have rB := wrank_B B
    have rw' := wrank_W w
    rw [trB,WTree.Rank,Bl.ex]
    constructor
    · rintro ⟨x,s,c,hx,ex,ht,hl,hm,om,hz⟩
      obtain ⟨a,ha,na,rfl⟩ := rB.atom.mp ⟨hx,ex⟩
      obtain ⟨k,ht',rfl⟩ := (rw'.top _).mp ht
      clear ht; have ht := ht'
      have g := (Ww.jumps w ht).1
      obtain ⟨wf,d,hi,nd,rfl⟩ := (rw'.amt na g).mp hm
      obtain ⟨e,he,hz⟩ := (fin_iff g na nd).mp ⟨om,hz⟩
      refine ⟨e,?_,hz⟩
      rw [ha,show atm (some (Tm.at a .z)) = some a from rfl,Option.bind_some,ht,Option.bind_some,if_pos (by rw [wf,(rw'.last g).mp hl]; rfl),hi,Option.bind_some,he]
    · rintro ⟨e,h,rfl⟩
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k,ht,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      swap
      · cases h
      next t =>
      obtain ⟨wf,fi⟩ := Bool.and_eq_true_iff.mp t
      obtain ⟨d,hi,h⟩ := Option.bind_eq_some_iff.mp h
      have ha := atm_some ha
      have na := (Bl.reads B ha).1.1
      have g := (Ww.jumps w ht).1
      have nd := Ww.inc_nf w hi
      obtain ⟨hx,ex⟩ := rB.atom.mpr ⟨a,ha,na,rfl⟩
      obtain ⟨om,hz⟩ := (fin_iff g na nd).mpr ⟨e,h,rfl⟩
      exact ⟨_,_,_,hx,ex,(rw'.top _).mpr ⟨k,ht,rfl⟩,(rw'.last g).mpr fi,(rw'.amt na g).mpr ⟨wf,d,hi,nd,rfl⟩,om,hz⟩
  | .big B X w, z => by
    have rB := wrank_B B
    have rX := wrank_B X
    have rw' := wrank_W w
    rw [trB,WTree.Rank,Bl.ex]
    constructor
    · rintro ⟨b,x,s,c,hy,eb,hx,ex,le,hs,ht,hl,hm,om,hz⟩
      obtain ⟨b,hb,nb,rfl⟩ := rB.atom.mp ⟨hy,eb⟩
      obtain ⟨a,ha,na,rfl⟩ := rX.atom.mp ⟨hx,ex⟩
      obtain ⟨k,ht',rfl⟩ := (rw'.top _).mp ht
      clear ht; have ht := ht'
      have g := (Ww.jumps w ht).1
      obtain ⟨wf,d,hi,nd,rfl⟩ := (rw'.amt na g).mp hm
      obtain ⟨e,he,hz⟩ := (fin_iff g na nd).mp ⟨om,hz⟩
      rw [wrows_B X ha,rw'.hit _ wf] at hs
      refine ⟨e,?_,hz⟩
      have q : (cmpA b a != .gt) = true := by rw [bne_iff_ne,ne_eq,cmpA_gt nb na,not_lt]; exact le
      rw [hb,ha,show atm (some (Tm.at a .z)) = some a from rfl,show atm (some (Tm.at b .z)) = some b from rfl,Option.bind_some,Option.bind_some,ht,
        Option.bind_some,if_pos (by rw [wf,(rw'.last g).mp hl,hs,q]; rfl),hi,Option.bind_some,he]
    · rintro ⟨e,h,rfl⟩
      obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨k,ht,h⟩ := Option.bind_eq_some_iff.mp h
      split at h
      swap
      · cases h
      next t =>
      obtain ⟨t,le⟩ := Bool.and_eq_true_iff.mp t
      obtain ⟨t,hs⟩ := Bool.and_eq_true_iff.mp t
      obtain ⟨wf,fi⟩ := Bool.and_eq_true_iff.mp t
      obtain ⟨d,hi,h⟩ := Option.bind_eq_some_iff.mp h
      have ha := atm_some ha
      have hb := atm_some hb
      have na := (Bl.reads X ha).1.1
      have nb := (Bl.reads B hb).1.1
      have g := (Ww.jumps w ht).1
      have nd := Ww.inc_nf w hi
      obtain ⟨hx,ex⟩ := rX.atom.mpr ⟨a,ha,na,rfl⟩
      obtain ⟨hy,ey⟩ := rB.atom.mpr ⟨b,hb,nb,rfl⟩
      obtain ⟨om,hz⟩ := (fin_iff g na nd).mpr ⟨e,h,rfl⟩
      rw [bne_iff_ne,ne_eq,cmpA_gt nb na,not_lt] at le
      exact ⟨_,_,_,_,hy,ey,hx,ex,le,by rw [wrows_B X ha]; exact (rw'.hit _ wf).mpr hs,(rw'.top _).mpr ⟨k,ht,rfl⟩,(rw'.last g).mpr fi,
        (rw'.amt na g).mpr ⟨wf,d,hi,nd,rfl⟩,om,hz⟩
theorem wrank_S : ∀ (s : Wide.St) (t : JumpData), (trS s).Is t ↔ ∃ k, s.key = some k ∧ kw k = t
  | .eps, t => by
    rw [trS,WJump.Is,Wide.St.key]
    exact ⟨fun h => ⟨none,rfl,h.symm⟩,fun ⟨k,h,e⟩ => by cases h; exact e.symm⟩
  | .ins i P Q, t => by
    have rP := wrank_B P
    have rQ := wrank_B Q
    rw [trS,WJump.Is,Wide.St.key]
    constructor
    · rintro ⟨p,q,hp,ep,lp,hq,eq,lq,rfl⟩
      obtain ⟨a,ha,rfl⟩ := rP.large.mp ⟨hp,ep,lp⟩
      obtain ⟨b,hb,rfl⟩ := rQ.large.mp ⟨hq,eq,lq⟩
      exact ⟨some (i,a,b),by rw [ha,Option.bind_some,hb]; rfl,rfl⟩
    · rintro ⟨k,h,rfl⟩
      obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hp,ep,lp⟩ := rP.large.mpr ⟨a,ha,rfl⟩
      obtain ⟨hq,eq,lq⟩ := rQ.large.mpr ⟨b,hb,rfl⟩
      exact ⟨_,_,hp,ep,lp,hq,eq,lq,rfl⟩
theorem wrank_W : ∀ (w : Ww), WordsOK w
  | .st s => by
    have rs := wrank_S s
    have sn : ∀ {k}, s.key = some k → SNf k := fun h => (Ww.jumps (.st s) (by rw [Ww.top]; exact h)).1
    refine ⟨fun t => by rw [trW,WWord.Top,Ww.top]; exact rs t,fun {a k c} na g => ?_,fun {k} g => ?_,fun X _ => by simp [trW,WWord.Shows,Ww.hit]⟩
    · rw [trW,WWord.Amt,Ww.wf,Ww.inc]
      constructor
      · rintro ⟨u,hu,hc⟩
        obtain ⟨k',hk,rfl⟩ := (rs _).mp hu
        rw [← one_spec.2] at hc
        obtain ⟨d,h,rfl⟩ := (counts_kw na g (sn hk) one_spec.1).mp hc
        exact ⟨by rw [hk]; rfl,d,by rw [hk,Option.bind_some,h],absS_nf one_spec.1 h,rfl⟩
      · rintro ⟨_,d,h,_,rfl⟩
        obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
        refine ⟨_,(rs _).mpr ⟨k',hk,rfl⟩,?_⟩
        rw [← one_spec.2]
        exact (counts_kw na g (sn hk) one_spec.1).mpr ⟨d,h,rfl⟩
    · rw [trW,WWord.Last,Ww.fin,rs,decide_eq_true_eq]
      exact ⟨fun ⟨k',h,e⟩ => by rw [h,kw_inj (sn h) g e],fun h => ⟨k,h,rfl⟩⟩
  | .cat a b => by
    have ra := wrank_W a
    have rb := wrank_W b
    refine ⟨fun t => ?_,fun {x k c} na g => ?_,fun {k} g => by rw [trW,WWord.Last,Ww.fin]; exact rb.last g,fun X _ => by simp [trW,WWord.Shows,Ww.hit]⟩
    · rw [trW,WWord.Top,Ww.top]
      constructor
      · rintro ⟨u,v,hu,hv,l⟩
        obtain ⟨k₁,h₁,rfl⟩ := (ra.top _).mp hu
        obtain ⟨k₂,h₂,rfl⟩ := (rb.top _).mp hv
        exact ⟨_,by rw [h₁,Option.bind_some,h₂]; rfl,(larger_kw (Ww.jumps a h₁).1 (Ww.jumps b h₂).1).mp l⟩
      · rintro ⟨k,h,rfl⟩
        obtain ⟨k₁,h₁,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨k₂,h₂,rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨_,_,(ra.top _).mpr ⟨k₁,h₁,rfl⟩,(rb.top _).mpr ⟨k₂,h₂,rfl⟩,(larger_kw (Ww.jumps a h₁).1 (Ww.jumps b h₂).1).mpr rfl⟩
    · rw [trW,WWord.Amt,Ww.wf,Ww.inc,Bool.and_eq_true]
      constructor
      · rintro ⟨u,v,hu,hv,rfl⟩
        obtain ⟨w₁,d₁,h₁,n₁,rfl⟩ := (ra.amt na g).mp hu
        obtain ⟨w₂,d₂,h₂,n₂,rfl⟩ := (rb.amt na g).mp hv
        obtain ⟨n,v⟩ := add_spec n₁ n₂
        exact ⟨⟨w₁,w₂⟩,_,by rw [h₁,Option.bind_some,h₂]; rfl,n,v⟩
      · rintro ⟨⟨w₁,w₂⟩,d,h,_,rfl⟩
        obtain ⟨d₁,h₁,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨d₂,h₂,rfl⟩ := Option.map_eq_some_iff.mp h
        have n₁ := Ww.inc_nf a h₁
        have n₂ := Ww.inc_nf b h₂
        exact ⟨_,_,(ra.amt na g).mpr ⟨w₁,d₁,h₁,n₁,rfl⟩,(rb.amt na g).mpr ⟨w₂,d₂,h₂,n₂,rfl⟩,(add_spec n₁ n₂).2⟩
  | .cp a => by
    have ra := wrank_W a
    refine ⟨fun t => by rw [trW,WWord.Top,Ww.top]; exact ra.top t,fun {x k c} na g => ?_,fun {k} g => by
      rw [trW,WWord.Last,Ww.fin]; exact top_last ra.top g,fun X h => ?_⟩
    · rw [trW,WWord.Amt,Ww.wf,Ww.inc]
      exact close_iff ra na g one_spec.1 (by rw [one_spec.2,opow_one])
    · rw [Ww.wf] at h
      rw [trW,WWord.Shows,Ww.hit]; exact has_W a h
  | .ov a Y => by
    have ra := wrank_W a
    have rY := wrank_B Y
    refine ⟨fun t => by rw [trW,WWord.Top,Ww.top]; exact ra.top t,fun {x k c} na g => ?_,fun {k} g => by
      rw [trW,WWord.Last,Ww.fin]; exact top_last ra.top g,fun X h => ?_⟩
    · rw [trW,WWord.Amt,Ww.wf,Ww.inc,Bool.and_eq_true]
      constructor
      · rintro ⟨u,y,r,h1,h2,h3,hr,l1,l2,h4⟩
        obtain ⟨e,he,rfl⟩ := (rY _).mp hr
        have ne := (Bl.reads Y he).1
        obtain ⟨wf,d,hd,nd,hv⟩ := (close_iff ra na g ne rfl).mp ⟨u,y,h1,h2,h3,h4⟩
        refine ⟨⟨wf,by rw [he]; exact (let_iff ne).mpr ⟨l1,l2⟩⟩,d,?_,nd,hv⟩
        rw [he]; exact hd
      · rintro ⟨⟨wf,le⟩,d,hd,nd,hv⟩
        obtain ⟨e,he,_⟩ := letB_some le
        have ne := (Bl.reads Y he).1
        rw [he] at hd le
        obtain ⟨u,y,h1,h2,h3,h4⟩ := (close_iff ra na g ne rfl).mpr ⟨wf,d,hd,nd,hv⟩
        obtain ⟨l1,l2⟩ := (let_iff ne).mp le
        exact ⟨u,y,_,h1,h2,h3,(rY _).mpr ⟨e,he,rfl⟩,l1,l2,h4⟩
    · rw [Ww.wf,Bool.and_eq_true] at h
      obtain ⟨e,he,_⟩ := letB_some h.2
      have ne := (Bl.reads Y he).1
      rw [trW,WWord.Shows,Ww.hit,has_W a h.1,has_B Y he,Bool.or_eq_true,Bool.and_eq_true]
      refine or_congr_right ?_
      rw [and_comm]
      refine and_congr_left fun _ => ?_
      constructor
      · intro q
        have q := q _ ((rY _).mpr ⟨e,he,rfl⟩)
        rw [ne_eq,atom_iff ne] at q
        cases hh : atm Y.ex with
        | none => rfl
        | some a => exact absurd ⟨a,Option.some.inj (he.symm.trans (atm_some hh))⟩ q
      · intro q r hr
        obtain ⟨e',he',rfl⟩ := (rY _).mp hr
        rw [ne_eq,atom_iff (Bl.reads Y he').1]
        rintro ⟨a,rfl⟩
        rw [he'] at q; cases q
  | .mk a p v => by
    have ra := wrank_W a
    refine ⟨fun t => by rw [trW,WWord.Top,Ww.top]; exact ra.top t,fun {x k c} na g => ?_,fun {k} g => by
      rw [trW,WWord.Last,Ww.fin]; exact top_last ra.top g,fun X h => ?_⟩
    · rw [trW,WWord.Amt,Ww.wf,Ww.inc,Bool.and_eq_true]
      have ev : ∀ m r : ℕ, (ω:O)^(rpT (r+v) m).val = ω^tow (ω^((r+v+1 : ℕ):O)) m := fun m r => by rw [(rpT_spec _ _).2,rpN_repr,← tow_eq]
      constructor
      · rintro ⟨u,y,m,r,h1,h2,h3,hm,h4⟩
        obtain ⟨wf,d,hd,nd,hv⟩ := (close_iff ra na g (rpT_spec (r+v) m).1 (ev m r)).mp ⟨u,y,h1,h2,h3,h4⟩
        rw [wrows_W a wf,data_to,Ww.wd_dS] at hm
        exact ⟨⟨wf,by rw [hm]; rfl⟩,d,by rw [hm]; exact hd,nd,hv⟩
      · rintro ⟨⟨wf,hm⟩,d,hd,nd,hv⟩
        obtain ⟨⟨m,r⟩,hm⟩ := Option.isSome_iff_exists.mp hm
        rw [hm] at hd
        obtain ⟨u,y,h1,h2,h3,h4⟩ := (close_iff ra na g (rpT_spec (r+v) m).1 (ev m r)).mpr ⟨wf,d,hd,nd,hv⟩
        exact ⟨u,y,m,r,h1,h2,h3,by rw [wrows_W a wf,data_to,Ww.wd_dS,hm],h4⟩
    · rw [Ww.wf,Bool.and_eq_true] at h
      rw [trW,WWord.Shows,Ww.hit]; exact has_W a h.1
end

/-- **The wider blocks of the library are the blocks `WideBlock`.** -/
theorem wideBlock_iff : WideBlock U ↔ WideT U := by
  constructor
  · rintro ⟨B,z,h,rfl⟩
    rw [← tr_unB B] at h ⊢
    obtain ⟨e,he,_⟩ := (wrank_B _ _).mp h
    exact ⟨unB B,(wrows_B _ he).symm,by rw [he]; rfl⟩
  · rintro ⟨B,rfl,h⟩
    obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp h
    exact ⟨trB B,_,(wrank_B B _).mpr ⟨e,he,rfl⟩,wrows_B B he⟩
theorem wideBlock_eq : WideBlock = WideT := funext fun _ => propext wideBlock_iff

/-- **The rank of a wider tree is the rank of the tape "stem and rows"**, and there is no other. -/
theorem wide_rank {B : WTree} (h : B.Rank z) : Valid (stem ++ B.rows) ∧ ∀ x, PlainRank (stem ++ B.rows) x ↔ x = z := by
  rw [← tr_unB B] at h ⊢
  obtain ⟨e,he,rfl⟩ := (wrank_B _ _).mp h
  have b := (Bl.reads _ he).2
  rw [wrows_B _ he,stem_eq]
  have v := valid_iff.mpr b.root.valid
  refine ⟨v,fun x => ?_⟩
  rw [plainRank_iff v]
  exact ⟨fun a => Raw.hasRankRaw_unique a b.rank,fun a => a ▸ b.rank⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.wideBlock_iff
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Plain.wide_rank
