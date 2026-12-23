import LogicUnity.CrossRepo.RoadCrossRootSameNorm

/-!
# CROSS-ROOT: the class without `ptr`, `nst` and `hi`

`one_pointer` rewrites a described word without these constructors and keeps the rows. Here the rewritten word also
gets an amount: `plain_top` marks the closings of such a word anew without bringing the constructors back, and
`plain_row` gives every closed row over a described base as a described tree whose last word is plain.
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
variable {D : Desc} {c : Cnf}

section
variable {a a' : Wd} {s : Sp} {k : SKey}

theorem Top.cap (t : Top D a a' s k c) (s0 : Sp) : Top D (.cap s0 a) (.cap s a') s k (cnfMulPow c nOne) := by
  have g := (s.jumps t.key).1
  refine ⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,t.sum.mul _,fun k' g' lt => ?_,rfl,
    fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],opAmt_mul nOne_pos c⟩⟩
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
      absorbS_low g' g t.small (t.sum.mul _).lead lt]

theorem Top.inn (t : Top D a a' s k c) (s0 : Sp) : Top D (.inn s0 a) (.inn s a') s k (cnfMulPow c omegaNote) := by
  have g := (s.jumps t.key).1
  refine ⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,t.sum.mul _,fun k' g' lt => ?_,rfl,
    fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],opAmt_mul omega_pos_note c⟩⟩
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,absorbS_same g]
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne,
      absorbS_low g' g t.small (t.sum.mul _).lead lt]

theorem Top.ovr {X : Pat} {n : ℕ} {f : NONote} (t : Top D a a' s k c) (s0 : Sp) (hf : smallG n X = some f)
    (f0 : f ≠ 0) : Top D (.ovr s0 a X n) (.ovr s a' X n) s k (cnfMulPow c f) := by
  have g := (s.jumps t.key).1
  have ne : ¬ (c.isEmpty = true ∨ f = 0) := not_or.mpr ⟨t.sum.ne,f0⟩
  refine ⟨by rw [Wd.den,Wd.den,t.den],t.has,t.key,t.small,?_,t.sum.mul _,fun k' g' lt => ?_,rfl,
    fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],opAmt_mul (small_pos f0) c⟩⟩
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,hf,Option.bind_some,if_neg ne,absorbS_same g]
  · rw [Wd.inc,t.key,Option.bind_some,t.inc,Option.bind_some,hf,Option.bind_some,if_neg ne,
      absorbS_low g' g t.small (t.sum.mul _).lead lt]

theorem Top.cut {p : List Dir} {m : ℕ × ℕ} (t : Top D a a' s k c) (s0 : Sp) (v : ℕ) (hm : a.dS p = some m)
    (hd : a'.dS p = some m) (hp : ∀ j, a'.mkpos p j = a.mkpos p j) :
    Top D (.mk s0 a p v) (.mk s a' p v) s k (cnfMulPow c (rpN m.1 (m.2+v))) := by
  have g := (s.jumps t.key).1
  have q : ∀ k', Wd.inc (.mk s a' p v) D k' = absorbS D k' k (cnfMulPow c (rpN m.1 (m.2+v))) := fun k' => by
    rw [Wd.inc,hd,Option.bind_some,t.key,Option.bind_some,t.inc,Option.bind_some,if_neg t.sum.ne]
  refine ⟨?_,fun X => by simp only [Wd.has]; exact t.has X,t.key,t.small,?_,t.sum.mul _,fun k' g' lt => ?_,rfl,
    fun _ => ⟨by rw [Wd.fin,key_fin t.key,sameS_refl g],opAmt_mul (small_pos (rpN_ne m.1 (m.2+v))) c⟩⟩
  · funext j; rw [Wd.mk_den hd,Wd.mk_den hm,t.den,hp]
  · rw [q,absorbS_same g]
  · rw [q,absorbS_low g' g t.small (t.sum.mul _).lead lt]
end

mutual
/-- Every plain word of small steps has a sum in its largest step, and stays plain. -/
theorem plain_top : ∀ e : Wd, e.Small D → e.Plain → ∃ e' s k c, Top D e e' s k c ∧ e'.Plain
  | .one s, h, _ => by
    obtain ⟨k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.one s,s,k,_,⟨rfl,fun _ => rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => by cases q⟩,trivial⟩
    · rw [Wd.inc,hk,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,absorbS_low g' g sk l lt]
  | .put s X, h, _ => by
    obtain ⟨w,hw,k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.put s X,s,k,_,⟨rfl,fun _ => rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => by cases q⟩,trivial⟩
    · rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_low g' g sk l lt]
  | .sm s X n, h, _ => by
    obtain ⟨t,ht,k,hk,sk,l,f⟩ := h
    have g := (s.jumps hk).1
    refine ⟨.sm s X n,s,k,_,⟨rfl,fun _ => rfl,hk,sk,?_,⟨l,f,Bool.false_ne_true⟩,fun k' g' lt => ?_,rfl,
      fun q => by cases q⟩,trivial⟩
    · rw [Wd.inc,hk,Option.bind_some,ht,Option.bind_some,absorbS_same g]
    · rw [Wd.inc,hk,Option.bind_some,ht,Option.bind_some,absorbS_low g' g sk l lt]
  | .cap s0 a, h, pl => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t,q⟩ := plain_top a h pl
    exact ⟨_,_,_,_,t.cap s0,q⟩
  | .inn s0 a, h, pl => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t,q⟩ := plain_top a h pl
    exact ⟨_,_,_,_,t.inn s0,q⟩
  | .ovr s0 a X n, h, pl => by
    rw [Wd.Small] at h
    obtain ⟨⟨f,hf,f0⟩,h⟩ := h
    obtain ⟨a',s,k,c,t,q⟩ := plain_top a h pl
    exact ⟨_,_,_,_,t.ovr s0 hf f0,q⟩
  | .cat a b, h, pl => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t,q⟩ := plain_top a h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,q1⟩ := plain_top b h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,q,q1⟩
  | .mk s0 w p v, h, pl => by
    rw [Wd.Small] at h
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w',s,k,c,t,hd,hp,q⟩ := plain_same w p hm h.2 pl
    exact ⟨_,_,_,_,t.cut s0 v hm hd hp,q⟩
  | .ptr _ _ _, _, pl => absurd pl id
  | .nst _ _ _ _, _, pl => absurd pl id
  | .hi _ _ _, _, pl => absurd pl id

theorem plain_same : ∀ (e : Wd) (p : List Dir) {t : ℕ × ℕ}, e.dS p = some t → e.Small D → e.Plain →
    ∃ e' s k c, Top D e e' s k c ∧ e'.dS p = some t ∧ (∀ j, e'.mkpos p j = e.mkpos p j) ∧ e'.Plain
  | .cat a b, .l::p, t, hm, h, pl => by
    rw [Wd.Small] at h
    rw [Wd.dS] at hm
    obtain ⟨a',s,k,c,t,hd,hp,q⟩ := plain_same a p hm h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,q1⟩ := plain_top b h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dS]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q,q1⟩
  | .cap s0 a, .c::p, u, hm, h, pl => by
    rw [Wd.Small] at h
    rcases Wd.dS_cap.mp hm with ⟨hm,z⟩|hm
    · obtain ⟨a',s,k,c,t,hd,hp,q⟩ := plain_mark a p true hm h pl
      exact ⟨_,s,k,_,t.cap s0,Wd.dS_cap.mpr (.inl ⟨hd,z⟩),fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q⟩
    · obtain ⟨a',s,k,c,t,hd,hp,q⟩ := plain_same a p hm h pl
      exact ⟨_,s,k,_,t.cap s0,Wd.dS_cap.mpr (.inr hd),fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q⟩
  | .mk s0 w p v, [.s], u, hq, h, pl => by
    rw [Wd.Small] at h
    obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨w',s,k,c,t,hd,hp,q⟩ := plain_same w p hm h.2 pl
    exact ⟨_,s,k,_,t.cut s0 v hm hd hp,by rw [Wd.dS,hd]; rw [Wd.dS,hm] at hq; exact hq,
      fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q⟩
  | .one _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .put _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .sm _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .inn _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .ptr _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .ovr _ _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .nst _ _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .hi _ _ _, _, _, h, _, _ => by simp [Wd.dS] at h
  | .cat _ _, [], _, h, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .r::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .c::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cat _ _, .s::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cap _ _, [], _, h, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .l::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .r::_, _, h, _, _ => by simp [Wd.dS] at h
  | .cap _ _, .s::_, _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, [], _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .l::_, _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .r::_, _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .c::_, _, h, _, _ => by simp [Wd.dS] at h
  | .mk _ _ _ _, .s::_::_, _, h, _, _ => by simp [Wd.dS] at h

theorem plain_mark : ∀ (e : Wd) (p : List Dir) (o : Bool) {m : ℕ}, e.dep p o = some m → e.Small D → e.Plain →
    ∃ e' s k c, Top D e e' s k c ∧ e'.dep p o = some m ∧ (∀ j, e'.mkpos p j = e.mkpos p j) ∧ e'.Plain
  | .cat a b, [], o, m, hm, h, pl => by
    rw [Wd.Small] at h
    obtain ⟨a',s,k,c,t,q⟩ := plain_top a h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,q1⟩ := plain_top b h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dep] at hm ⊢; exact hm,fun j => by rw [Wd.mkpos,Wd.mkpos,t.den],q,q1⟩
  | .cat a b, .l::p, o, m, hm, h, pl => by
    rw [Wd.Small] at h
    rw [Wd.dep] at hm
    obtain ⟨a',s,k,c,t,hd,hp,q⟩ := plain_mark a p o hm h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,q1⟩ := plain_top b h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dep]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q,q1⟩
  | .cat a b, .r::p, o, m, hm, h, pl => by
    rw [Wd.Small] at h
    rw [Wd.dep] at hm
    obtain ⟨a',s,k,c,t,q⟩ := plain_top a h.1 pl.1
    obtain ⟨b',s1,k1,c1,t1,hd,hp,q1⟩ := plain_mark b p false hm h.2 pl.2
    obtain ⟨s2,k2,c2,t2,_⟩ := t.cat t1
    exact ⟨_,s2,k2,c2,t2,by rw [Wd.dep]; exact hd,fun j => by rw [Wd.mkpos,Wd.mkpos,hp,t.den],q,q1⟩
  | .cap s0 a, .c::p, o, m, hm, h, pl => by
    rw [Wd.Small] at h
    rw [Wd.dep] at hm
    obtain ⟨d,hd,e⟩ := Option.map_eq_some_iff.mp hm
    obtain ⟨a',s,k,c,t,hd',hp,q⟩ := plain_mark a p true hd h pl
    exact ⟨_,s,k,_,t.cap s0,by rw [Wd.dep,hd']; exact congrArg some e,fun j => by rw [Wd.mkpos,Wd.mkpos,hp],q⟩
  | .cat _ _, .c::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .cat _ _, .s::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .cap _ _, [], _, _, h, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .l::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .r::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .cap _ _, .s::_, _, _, h, _, _ => by simp [Wd.dep] at h
  | .one _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .put _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .sm _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .inn _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .ptr _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .ovr _ _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .nst _ _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .hi _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
  | .mk _ _ _ _, _, _, _, h, _, _ => by simp [Wd.dep] at h
end

theorem hiW_trees (s : Sp) : ∀ (m : ℕ) (w : Wd), (hiW s m w).trees = w.trees
  | 0, w => by cases w <;> rfl
  | m+1, w => by
    cases w with
    | cat a b =>
      change a.trees ++ (hiW s m b).trees = a.trees ++ b.trees
      rw [hiW_trees s m b]
    | _ => rfl

/-- The rewriting keeps parts and letters. -/
theorem norm_trees : ∀ e : Wd, e.norm.trees = e.trees
  | .cat a b => by rw [Wd.norm]; change a.norm.trees ++ b.norm.trees = a.trees ++ b.trees; rw [norm_trees a,norm_trees b]
  | .cap s a => by rw [Wd.norm]; exact norm_trees a
  | .inn s a => by rw [Wd.norm]; exact norm_trees a
  | .ptr s a b => by
    rw [Wd.norm]; change a.norm.trees ++ b.norm.trees = a.trees ++ b.trees; rw [norm_trees a,norm_trees b]
  | .ovr s a X n => by rw [Wd.norm]; exact norm_trees a
  | .nst s a b c => by
    rw [Wd.norm]
    change (hiW s 1 _).trees = (a.trees ++ b.trees) ++ c.trees
    rw [hiW_trees]
    change a.norm.trees ++ (b.norm.trees ++ c.norm.trees) = _
    rw [norm_trees a,norm_trees b,norm_trees c,List.append_assoc]
  | .hi s w N => by
    rw [Wd.norm]; split
    · change (hiW s (N+1) w.norm).trees = w.trees
      rw [hiW_trees,norm_trees w]
    · exact norm_trees w
  | .mk s w p v => by
    rw [Wd.norm]; split
    · exact norm_trees w
    · exact norm_trees w
  | .one s => rfl
  | .put s X => rfl
  | .sm s X n => rfl

/-- **An amount without the three constructors.** Over every description that bounds the parts and letters
of a described word, a plain word with the same rows has an amount in its largest step. -/
theorem plain_amount {e : Wd} (h : e.FineW) (b : Bounds D e.trees) :
    ∃ (e' : Wd) (s : Sp) (k : SKey) (c : Cnf), e'.Plain ∧ e'.den = e.den ∧ s.key = some k ∧ e'.inc D k = some c ∧ c.isEmpty ≠ true := by
  obtain ⟨e',s,k,c,t,q⟩ := plain_top e.norm (fine_small _ (norm_ok e h).fine (by rw [norm_trees]; exact b)) (norm_plain e)
  exact ⟨e',s,k,c,q,t.den.trans (funext (norm_ok e h).den),t.key,t.inc,t.sum.ne⟩

theorem norm_shut : ∀ e : Wd, e.FineW → e.shut = true → e.norm.shut = true
  | .cap s a, _, _ => by rw [Wd.norm]; rfl
  | .inn s a, _, _ => by rw [Wd.norm]; rfl
  | .ptr s a b, _, _ => by rw [Wd.norm]; rfl
  | .ovr s a X n, _, _ => by rw [Wd.norm]; rfl
  | .nst s a b c, _, _ => by rw [Wd.norm]; rfl
  | .hi s w N, h, _ => by rw [Wd.FineW] at h; rw [Wd.norm,if_pos h.1]; rfl
  | .mk s w p v, h, _ => by rw [Wd.FineW] at h; rw [Wd.norm,if_pos h.1]; rfl
  | .one _, _, q => by cases q
  | .put _ _, _, q => by cases q
  | .sm _ _ _, _, q => by cases q
  | .cat _ _, _, q => by cases q

/-- **The class does not need them**: `every_row` with a tree whose last word is plain. -/
theorem plain_row {B : Tr} {o : Op} (hB : B.desc = some D) (e : Wd) (ho : o ≠ .opn ∨ e.shut = true)
    (h : e.FineW) : ∃ (t : Tr) (s : Sp) (e' : Wd), (t = .row o B s e' ∨ ∃ X, t = .big o B X s e') ∧ e'.Plain ∧
      t.rows = opRows o B.rows (e.den (slot B.rows)) ∧ t.desc.isSome = true := by
  have ho : o ≠ .opn ∨ e.norm.shut = true := ho.imp id (norm_shut e h)
  have de := funext (norm_ok e h).den
  rw [← de]
  have rB := B.reads hB
  obtain ⟨N,okN,le,b,q⟩ := max_exists rB.ok e.norm.trees
  obtain ⟨e',s,k,c,t,pl⟩ := plain_top e.norm (fine_small _ (norm_ok e h).fine b) (norm_plain e)
  rcases q with rfl|⟨X,mX,w,hw,rfl⟩
  · refine ⟨.row o B s e',s,e',.inl rfl,pl,by rw [Tr.rows,t.den],?_⟩
    rw [Tr.desc,hB,Option.bind_some,t.key,Option.bind_some,t.inc,Option.bind_some,
      if_neg (fun q => ho.elim (fun h => h q.1) fun h => by
        rw [(t.one h).1] at q; exact Bool.noConfusion q.2)]
    exact fin_some t.small t.sum (ho.imp id fun h => (t.one h).2)
  · refine ⟨.big o B X s e',s,e',.inr ⟨X,rfl⟩,pl,by rw [Tr.rows,t.den],?_⟩
    have ld : (cmpG D (pureD w) != .gt) = true := by
      have q := cmpG_spec rB.ok okN
      cases e : cmpG D (pureD w) with
      | lt => rfl
      | eq => rfl
      | gt => rw [e] at q; exact absurd (show (pureD w).rank < D.rank from q) (not_lt.mpr le)
    rw [Tr.desc,hB,Option.bind_some,hw,Option.bind_some,t.key,Option.bind_some,t.inc,
      Option.bind_some,if_pos ⟨ho.imp id fun h => ⟨t.shut.trans h,(t.one h).1⟩,by
        rw [t.has]; exact Wd.trees_has e.norm mX,ld⟩]
    exact fin_some t.small t.sum (ho.imp id fun h => (t.one h).2)

/-- Same rows, same rank: the two descriptions agree. -/
theorem plain_rank {t t' : Tr} {D E : Desc} (h : t.rows = t'.rows) (hD : t.desc = some D) (hE : t'.desc = some E) :
    D.rank = E.rank := hasRankRaw_unique (h ▸ (t.reads hD).block.rank) (t'.reads hE).block.rank

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
