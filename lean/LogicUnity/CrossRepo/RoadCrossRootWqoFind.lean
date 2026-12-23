import LogicUnity.CrossRepo.RoadCrossRootWqoComp
/-!
# CROSS-ROOT: the amount program finds every amount, the induction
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
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' : SKey} {f h : NONote}
variable {g : Rdr}
namespace Co

theorem getD_true {o : Option Bool} (h : o.getD false = true) : o = some true := by
  rcases o with _|_|_ <;> first | rfl | cases h

theorem fl_gt (K Λ) : ∀ (C : Co) {j x : ℕ} {t : Cnf × ℕ}, C.Full → fl K Λ D C j x k = some t → j < x
  | .cat a b, j, x, t, f, h => by
    have p := Full.pos f.1 j
    rw [fl] at h
    obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · omega
    · obtain ⟨t',ht,_⟩ := Option.map_eq_some_iff.mp h
      have := fl_gt K Λ b f.2 ht; omega
  | .ov a X, j, x, t, f, h => by
    rw [fl] at h
    split at h
    · obtain ⟨t',ht,_⟩ := Option.map_eq_some_iff.mp h
      exact fl_gt K Λ a f ht
    · cases h
  | .st _, _, _, _, _, h => by simp [fl] at h
  | .mk _ _ _, _, _, _, _, h => by simp [fl] at h

theorem catN_fl0 (hg : SndR g) (ok : D.Ok) (sk : ∃ s : Sp, s.key = some k) : ∀ {A B : Co} {j : ℕ} {c d : Cnf}, 4 < j → A.Full →
    am (keyG g) (letG g) D A j k = some c → am (keyG g) (letG g) D B (j+(A.den j).length) k = some d →
      fl (keyG g) (letG g) D (catN A B) j (j+(A.den j).length) k = some (cnfAdd c d,0)
  | .cat a1 a2, B, j, c, d, hj, f, h, h' => by
    have p := Full.pos f.2 (j+(a1.den j).length)
    rw [am] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [den,List.length_append,← Nat.add_assoc] at h' ⊢
    have r := catN_fl0 hg ok sk (by omega) f.2 hy h'
    rw [catN,fl,hx,Option.bind_some,if_neg (by omega),r,Option.map_some,
      add_assoc' (am_good hg ok hj sk hx) (am_good hg ok (by omega) sk hy) (am_good hg ok (by omega) sk h')]
  | .st _, B, j, c, d, hj, f, h, h' => by change fl _ _ D (.cat _ B) j _ k = _; rw [fl,h,Option.bind_some,if_pos rfl,h']; rfl
  | .ov _ _, B, j, c, d, hj, f, h, h' => by change fl _ _ D (.cat _ B) j _ k = _; rw [fl,h,Option.bind_some,if_pos rfl,h']; rfl
  | .mk _ _ _, B, j, c, d, hj, f, h, h' => by change fl _ _ D (.cat _ B) j _ k = _; rw [fl,h,Option.bind_some,if_pos rfl,h']; rfl

theorem catN_fl (hg : SndR g) (ok : D.Ok) (sk : ∃ s : Sp, s.key = some k) (gd : Gen.Good d) : ∀ {A B : Co} {j : ℕ} {c : Cnf}, 4 < j →
    am (keyG g) (letG g) D A j k = some c → fl (keyG g) (letG g) D B (j+(A.den j).length) x k = some (d,n) → j+(A.den j).length < x →
      fl (keyG g) (letG g) D (catN A B) j x k = some (cnfAdd c d,n)
  | .cat a1 a2, B, j, c, hj, h, h', l => by
    rw [am] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [den,List.length_append,← Nat.add_assoc] at h' l
    have r := catN_fl hg ok sk gd (by omega) hy h' l
    rw [catN,fl,hx,Option.bind_some,if_neg (by omega),r,Option.map_some,
      add_assoc' (am_good hg ok hj sk hx) (am_good hg ok (by omega) sk hy) gd]
  | .st _, B, j, c, hj, h, h', l => by change fl _ _ D (.cat _ B) j _ k = _; rw [fl,h,Option.bind_some,if_neg (by omega),h']; rfl
  | .ov _ _, B, j, c, hj, h, h', l => by change fl _ _ D (.cat _ B) j _ k = _; rw [fl,h,Option.bind_some,if_neg (by omega),h']; rfl
  | .mk _ _ _, B, j, c, hj, h, h', l => by change fl _ _ D (.cat _ B) j _ k = _; rw [fl,h,Option.bind_some,if_neg (by omega),h']; rfl

theorem catN_isCat (A B : Co) : (catN A B).isCat = true := by cases A <;> rfl

/-- What the form of nested closings gives. -/
structure FComp (g : Rdr) (D : Desc) (w : Wd) (m j : ℕ) (k : SKey) (c : Cnf) (C : Co) : Prop where
  ok : C.Ok j
  can : C.canon = C
  den : ∀ s, C.den j = (hiW s m w).den j
  shape : ∃ A, C = .ov A c34
  fl : ∀ s, fl (keyG g) (letG g) D C j ((hiW s m w).mkpos (hiD m) j) k = some (c,m+1)
  tp : Tp g C j k c
  has : ∀ V x, w.has V = true → (g.tp V).bind asExpr = some x → x ∈ prt (keyG g) (letG g) C j

theorem fcomp_of (hg : ExaR g) {A B : Co} {w : Wd} {j : ℕ} (hj : 4 < j)
    (okA : A.Ok j) (cA : A.canon = A) (okB : B.Ok (j+(A.den j).length)) (cB : B.canon = B)
    (dn : ∀ s, (hiW s m w).den j = A.den j ++ B.den (j+(A.den j).length) ++ [nodeRow j (j+(A.den j ++ B.den (j+(A.den j).length)).length)])
    (hf : ∀ s, fl (keyG g) (letG g) D (catN A B) j ((hiW s m w).mkpos (hiD m) j) k = some (c,m))
    (tp : Tp g (catN A B) j k c)
    (hh : ∀ V x, w.has V = true → (g.tp V).bind asExpr = some x → x ∈ prt (keyG g) (letG g) A j ++ prt (keyG g) (letG g) B (j+(A.den j).length)) :
    ∃ C, FComp g D w m j k c C := by
  have o : (Co.ov (.cat A B) c34).Ok j := ⟨⟨okA,okB⟩,small_headed c34_small,by decide⟩
  obtain ⟨o2,d2⟩ := ok_canon hj o
  have ce : (Co.ov (.cat A B) c34).canon = .ov (catN A B) c34 := by
    rw [canon,canon,cA,cB]
    have := catN_isCat A B
    cases h : catN A B <;> rw [h] at this <;> first | rfl | cases this
  rw [ce] at o2 d2
  have ns : (catN A B).asSt = none := by
    have := catN_isCat A B
    cases h : catN A B <;> rw [h] at this <;> first | rfl | cases this
  refine ⟨_,o2,by rw [← ce,canon_canon],fun s => ?_,⟨_,rfl⟩,fun s => ?_,?_,fun V x hV hx => ?_⟩
  · rw [d2,dn,Co.den,Co.den,cap_c34 hj]
    rw [List.length_append]; have := okA.pos; omega
  · rw [Co.fl,if_pos ⟨rfl,catN_isCat A B⟩,hf]; rfl
  · obtain ⟨m',a,b⟩ := tp; exact ⟨m',by rw [top]; exact a,b⟩
  · rw [prt,catN_prt,prt]; exact List.mem_append_left _ (hh V x hV hx)

mutual
/-- **Every amount of a word is found from its rows**, for the words with the constructors that stay. -/
theorem comp (hg : ExaR g) (ok : D.Ok) (ov : Over D) : ∀ (e : Wd) {j : ℕ} {k : SKey} {c : Cnf}, e.Uses (CoreOr true) → 4 < j →
    (∃ s : Sp, s.key = some k) → e.inc D k = some c → ∃ C, Comp g D e j k c C
  | .one s, j, k, c, _, hj, sk, h => by
    have gk := sp_good sk
    have h0 := h
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    have K := keyG_of hg hj hk
    refine ⟨.st (s.step j),s.stepM.ok hj,rfl,by rw [Wd.den,Co.den],by rw [Co.am,K]; exact h,fun V x hV hx => ?_,fun r => ?_,
      fun r => (by cases r),fun p o d r => by simp [Wd.dep] at r,fun p t r => by simp [Wd.dS] at r⟩
    · rw [prt,K]; rw [Wd.has] at hV; exact key_has hg hk hV hx
    · rw [Wd.fin,key_fin hk] at r
      rw [lastK,top,K,sameS_eq gk (s.jumps hk).1 r]
  | .put s X, j, k, c, _, hj, sk, h => by
    have gk := sp_good sk
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
    have g1 := (s.jumps hk).1
    have K := keyG_of hg hj hk
    have hX := expr_headed hw
    obtain ⟨d',hd'⟩ := Option.isSome_iff_exists.mp (letG_of hg (.inr ⟨X,w,[],hw,(product_nil_right _).symm,.inl rfl⟩))
    have eI : (Wd.put s X).inc D k' = some [(some w,0)] := by rw [Wd.inc,hk,Option.bind_some,hw,Option.bind_some,absorbS_same g1]
    have dn : (Co.ov (.st (s.step j)) X.rows).den j = (Wd.put s X).den j := by rw [Wd.den,Product.placed,Co.den,Co.den]
    have aC : am (keyG g) (letG g) D (.ov (.st (s.step j)) X.rows) j k' = absorbS D k' k' d' := by
      rw [Co.am]; simp only [asSt,K,Option.bind_some,hd']
    have vC := am_value hg ok ov hj ⟨s,hk⟩ eI dn (by rw [aC,absorbS_same g1]; rfl)
    rw [aC,absorbS_same g1] at vC
    obtain rfl := Option.some.inj vC
    refine ⟨.ov (.st (s.step j)) X.rows,⟨s.stepM.ok hj,hX⟩,rfl,dn,?_,fun V x hV hx => ?_,fun r => ?_,
      fun r => (by cases r),fun p o d r => by simp [Wd.dep] at r,fun p t r => by simp [Wd.dS] at r⟩
    · rw [Co.am]; simp only [asSt,K,Option.bind_some,hd']; exact h
    · rw [prt,prt,K,hd',if_neg (by simp [asSt])]
      rw [Wd.has,Bool.or_eq_true] at hV
      rcases hV with q|q
      · exact List.mem_append_left _ (key_has hg hk q hx)
      · rw [← of_decide_eq_true q,exp_of hg hw] at hx
        obtain rfl := Option.some.inj hx
        exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [Wd.fin,key_fin hk] at r
      rw [lastK,top,K,sameS_eq gk g1 r]
  | .cat a b, j, k, c, u, hj, sk, h => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A,P⟩ := comp hg ok ov a u.2.1 hj sk hx
    obtain ⟨B,Q⟩ := comp hg ok ov b (j:=j+(A.den j).length) u.2.2 (by omega) sk hy
    have o : (Co.cat A B).Ok j := ⟨P.ok,Q.ok⟩
    obtain ⟨o2,d2⟩ := ok_canon hj o
    have ce : (Co.cat A B).canon = catN A B := by rw [canon,P.can,Q.can]
    rw [ce] at o2 d2
    have pa := P.ok.pos
    refine ⟨catN A B,o2,by rw [← ce,canon_canon],?_,catN_am hg.snd ok sk hj P.am Q.am,fun V x hV hx => ?_,fun r => ?_,
      fun r => (by cases r),fun p o d r => ?_,fun p t r => ?_⟩
    · rw [d2,Co.den,Wd.den,two,← P.den,Q.den]
    · rw [catN_prt,prt]
      rw [Wd.has,Bool.or_eq_true] at hV
      exact List.mem_append.mpr (hV.imp (fun q => P.has V x q hx) fun q => Q.has V x q hx)
    · rw [catN_lastK]; exact Q.fin (by rw [Wd.fin] at r; exact r)
    · rw [catN_dpC A B o j _ P.ok.full]
      rcases p with _|⟨_|_|_|_,p⟩
      · rw [Wd.dep] at r
        rw [dpC,Wd.mkpos,← P.den,if_neg (lt_irrefl _),if_pos rfl]; exact r
      · rw [Wd.dep] at r; rw [Wd.mkpos]
        have q := P.dep _ _ _ r
        rw [dpC,if_pos (dpC_lt A P.ok.full q).2]; exact q
      · rw [Wd.dep] at r; rw [Wd.mkpos,← P.den]
        have q := Q.dep _ _ _ r
        have l := (dpC_lt B Q.ok.full q).1
        rw [dpC,if_neg (by omega),if_neg (by omega)]; exact q
      · simp [Wd.dep] at r
      · simp [Wd.dep] at r
    · rcases p with _|⟨_|_|_|_,p⟩
      · simp [Wd.dS] at r
      · rw [Wd.dS] at r; rw [Wd.mkpos]
        have q := P.dS _ _ r
        rw [catN_ds _ _ A B j _ P.ok.full (ds_lt _ _ A P.ok.full q).2]; exact q
      · simp [Wd.dS] at r
      · simp [Wd.dS] at r
      · simp [Wd.dS] at r
  | .cap s a, j, k, c, u, hj, sk, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    have ne : x ≠ [] := fun q => ne (by rw [q]; rfl)
    obtain ⟨A,P⟩ := comp hg ok ov a u.2 hj ⟨s,hk⟩ hx
    refine ⟨_,comp_ov hg ok ov hj hk P (.one c34_small nOne_ne) (small_headed c34_small) (closed_cap hj hk hx ne)
      (mul_digit nOne_ne ne) (fun k r => getD_true (by rw [Wd.fin] at r; exact r)) (sp_good sk) (fun p o t r => ?_) (fun p t r => ?_) h⟩
    · rcases p with _|⟨_|_|_|_,p⟩ <;> try (simp [Wd.dep] at r; done)
      rw [Wd.dep] at r
      obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp r
      exact ⟨rfl,p,d,hd,rfl,by rw [Wd.mkpos]⟩
    · rcases p with _|⟨_|_|_|_,p⟩ <;> try (simp [Wd.dS] at r; done)
      exact ⟨rfl,p,by rw [Wd.mkpos],Wd.dS_cap.mp r⟩
  | .ovr s a X n, j, k, c, u, hj, sk, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨n1,f0⟩ := not_or.mp ne
    have ne : x ≠ [] := fun q => n1 (by rw [q]; rfl)
    obtain ⟨A,P⟩ := comp hg ok ov a u.2 hj ⟨s,hk⟩ hx
    exact ⟨_,comp_ov hg ok ov hj hk P (.one hf f0) (small_headed hf) (closed_ovr hk hx ne hf f0)
      (mul_digit f0 ne) (fun k r => getD_true (by rw [Wd.fin] at r; exact r)) (sp_good sk) (fun p o t r => by simp [Wd.dep] at r)
      (fun p t r => by simp [Wd.dS] at r) h⟩
  | .mk s w p v, j, k, c, u, hj, sk, h => by
    have N := Wd.nf_ok hj h
    rw [Wd.inc] at h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next n1 =>
    have ne : x ≠ [] := fun q => n1 (by rw [q]; rfl)
    obtain ⟨A,P⟩ := comp hg ok ov w u.2 hj ⟨s,hk⟩ hx
    have q := P.dS _ _ ht
    rw [Wd.nf,Wd.norm,if_pos (by rw [ht]; rfl),Wd.core,Wd.mk_den ht] at N
    have o := cut_ok hj N.1 N.2 P.ok P.den (ds_lt _ _ A P.ok.full q).1
    obtain ⟨m,tA,_,tm⟩ := am_top hg.snd (s.jumps hk).1 A hj P.am
    obtain rfl := tm ne
    refine ⟨_,comp_mk (w:=w) hg ok ov hj hk ne P.ok P.can tA o (by rw [Co.den,Wd.mk_den ht,P.den]) (.inl ⟨t,q,P.am⟩)
      (d:=cnfMulPow x (rpN t.1 (t.2+v))) (fun k => ?_) (sp_good sk) (fun V x hV hx => P.has V x (by rw [Wd.has] at hV; exact hV) hx)
      (fun k r => getD_true (by rw [Wd.fin] at r; exact r)) (fun p o => by simp [Wd.dep]) (fun p' t' r => ?_) h⟩
    · rw [Wd.inc,ht,Option.bind_some,hk,Option.bind_some,hx,Option.bind_some,if_neg n1]
    · rcases p' with _|⟨_|_|_|_,_|_⟩ <;> try (simp [Wd.dS] at r; done)
      rw [Wd.dS,ht] at r
      exact ⟨by rw [Wd.mkpos],t,q,P.am,(Option.some.inj r).symm⟩
  | .hi s w N, j, k, c, u, hj, sk, h => by
    have M := Wd.nf_ok hj h
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next n0 =>
    obtain ⟨n1,lw⟩ := not_or.mp n0
    have lw := not_not.mp lw
    have ne : x ≠ [] := fun q => n1 (by rw [q]; rfl)
    obtain ⟨A,F⟩ := flc hg ok ov w (N+1) u.2 lw hj ⟨s,hk⟩ hx
    have q := F.fl s
    have de : (Wd.hi s w N).den j = (Wd.mk s (hiW s (N+1) w) (hiD (N+1)) 0).den j := by rw [Wd.den,if_pos lw,high_mk s w N j lw]
    rw [de,Wd.nf,Wd.norm,if_pos lw,Wd.core,Wd.mk_den (hiW_dS s lw)] at M
    have o := cut_ok hj M.1 M.2 F.ok (F.den s) (fl_gt _ _ A F.ok.full q)
    obtain ⟨m,tA,_,tm⟩ := F.tp
    obtain rfl := tm ne
    obtain ⟨A,rfl⟩ := F.shape
    exact ⟨_,comp_mk (w:=w) hg ok ov hj hk ne F.ok F.can tA o (by rw [de,Co.den,Wd.mk_den (hiW_dS s lw),F.den s])
      (.inr ⟨x,N+1,rfl,rfl,(fun _ _ _ r => by cases r),q,ne⟩)
      (d:=cnfMulPow x (towN N)) (fun k => by rw [Wd.inc,hk,Option.bind_some,hx,Option.bind_some,if_neg n0]) (sp_good sk)
      (fun V x hV hx => F.has V x (by rw [Wd.has] at hV; exact hV) hx)
      (fun k r => getD_true (by rw [Wd.fin] at r; exact r)) (fun p o => by simp [Wd.dep]) (fun p' t' r => by simp [Wd.dS] at r) h⟩
  | .sm _ _ _, _, _, _, u, _, _, _ => by simp [Wd.Uses,CoreOr,Core] at u
  | .inn _ _, _, _, _, u, _, _, _ => by simp [Wd.Uses,CoreOr,Core] at u
  | .ptr _ _ _, _, _, _, u, _, _, _ => by simp [Wd.Uses,CoreOr,Core] at u
  | .nst _ _ _ _, _, _, _, u, _, _, _ => by simp [Wd.Uses,CoreOr,Core] at u
theorem flc (hg : ExaR g) (ok : D.Ok) (ov : Over D) : ∀ (w : Wd) (m : ℕ) {j : ℕ} {k : SKey} {c : Cnf}, w.Uses (CoreOr true) →
    m+1 ≤ w.wide → 4 < j → (∃ s : Sp, s.key = some k) → w.inc D k = some c → ∃ C, FComp g D w m j k c C
  | .cat a b, 0, j, k, c, u, lw, hj, sk, h => by
    have gk := sp_good sk
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A,P⟩ := comp hg ok ov a u.2.1 hj sk hx
    obtain ⟨B,Q⟩ := comp hg ok ov b (j:=j+(A.den j).length) u.2.2 (by omega) sk hy
    refine fcomp_of hg hj P.ok P.can Q.ok Q.can (fun s => ?_) (fun s => ?_)
      ((am_top hg.snd gk A hj P.am).catN hg.snd hj (am_top hg.snd gk B (by omega) Q.am)) (fun V x hV hx => ?_)
    · rw [hiW_T,hiT_zero,Wd.den,capStep,Wd.den,two,Q.den,P.den]
    · rw [hiW_T,hiT_zero,hiD,Wd.mkpos,Wd.mkpos,← P.den]
      exact catN_fl0 hg.snd ok sk hj P.ok.full P.am Q.am
    · rw [Wd.has,Bool.or_eq_true] at hV
      exact List.mem_append.mpr (hV.imp (fun q => P.has V x q hx) fun q => Q.has V x q hx)
  | .cat a b, m+1, j, k, c, u, lw, hj, sk, h => by
    have gk := sp_good sk
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A,P⟩ := comp hg ok ov a u.2.1 hj sk hx
    obtain ⟨B,Q⟩ := flc hg ok ov b m (j:=j+(A.den j).length) u.2.2 (by rw [Wd.wide] at lw; omega) (by omega) sk hy
    have gy : Gen.Good y := by
      obtain ⟨s,sk⟩ := sk
      exact (b.spec ok (s.jumps sk).1 (s.jumps sk).2 le_rfl D.rank_eps hy).good
    refine fcomp_of hg hj P.ok P.can Q.ok Q.can (fun s => ?_) (fun s => ?_)
      ((am_top hg.snd gk A hj P.am).catN hg.snd hj Q.tp) (fun V x hV hx => ?_)
    · rw [hiW,Wd.den,capStep,Wd.den,two,Q.den s,P.den]
    · rw [hiW,hiD,Wd.mkpos,Wd.mkpos,← P.den]
      have q := Q.fl s
      exact catN_fl hg.snd ok sk gy hj P.am q (fl_gt _ _ B Q.ok.full q)
    · rw [Wd.has,Bool.or_eq_true] at hV
      exact List.mem_append.mpr (hV.imp (fun q => P.has V x q hx) fun q => Q.has V x q hx)
  | .one _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .put _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .sm _ _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .cap _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .inn _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .ptr _ _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .ovr _ _ _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .nst _ _ _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .hi _ _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
  | .mk _ _ _ _, _, _, _, _, _, l, _, _, _ => absurd l (by simp [Wd.wide])
end

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
