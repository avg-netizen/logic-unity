from edlib import *
e=E('TreeSyn.lean')
e.rep("import HighFlat\n","import AnyFlat\n")
e.after("  | hi (s : Sp) (w : Wd) (N : ℕ)\n","  | mk (s : Sp) (w : Wd) (p : List Dir)\n")
e.before("/-- The number of pieces after the first, along the right side. -/","""/-- The number of new starts closed on the way to a cut; with `o`, the start of the word is not new. -/
def Wd.dep : Wd → List Dir → Bool → Option ℕ
  | .cat _ _, [], _ => some 0
  | .cat a _, .l::p, o => a.dep p o
  | .cat _ b, .r::p, _ => b.dep p false
  | .cap _ a, .c::p, o => (a.dep p true).map fun d => if o = true then d else d+1
  | _, _, _ => none
/-- The number of starts, less one, that enclose a cut inside a closed word. -/
def Wd.depT : Wd → List Dir → Option ℕ
  | .cat a _, .l::p => a.depT p
  | .cap _ a, .c::p => a.dep p true
  | _, _ => none

""")
s=e.t; i=s.index("inductive Tr"); i=s.rindex("mutual",0,i)
e.t=s[:i]+"""/-- A step on the way to a cut: into the first or second word, or under a closing row. -/
inductive Dir
  | l | r | c
  deriving DecidableEq

"""+s[i:]
e.rep("""  | .hi _ w N => if N+2 ≤ w.wide then highS w.parts (w.tl (N+1)) N else w.den
""","""  | .hi _ w N => if N+2 ≤ w.wide then highS w.parts (w.tl (N+1)) N else w.den
  | .mk _ w p => if (w.depT p).isSome = true then
      fun j => w.den j ++ [nodeRow (w.mkpos p j) (j+(w.den j).length)] else w.den
/-- The slot of the cut. -/
def Wd.mkpos : Wd → List Dir → ℕ → ℕ
  | .cat a _, [], j => j+(a.den j).length
  | .cat a _, .l::p, j => a.mkpos p j
  | .cat a b, .r::p, j => b.mkpos p (j+(a.den j).length)
  | .cap _ a, .c::p, j => a.mkpos p j
  | _, _, j => j
""")
e.after("  | _, .hi _ _ _, h => absurd h (by simp [Wd.wide])\n","  | _, .mk _ _ _, h => absurd h (by simp [Wd.wide])\n")
e.before("/-- The rows of a deep pointer over its word. -/","""theorem Wd.mk_den {s : Sp} {w : Wd} {p : List Dir} {m : ℕ} (h : w.depT p = some m) (j : ℕ) :
    (Wd.mk s w p).den j = w.den j ++ [nodeRow (w.mkpos p j) (j+(w.den j).length)] := by
  rw [Wd.den,if_pos (by rw [h]; rfl)]

theorem Wd.mk_ext (s : Sp) (w : Wd) (p : List Dir) (j : ℕ) : ∃ Z, (Wd.mk s w p).den j = w.den j ++ Z := by
  by_cases h : (w.depT p).isSome = true
  · obtain ⟨m,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,Wd.mk_den h j⟩
  · exact ⟨[],by rw [Wd.den,if_neg h,List.append_nil]⟩

""")
e.after("  | .hi _ w _ => w.has X\n","  | .mk _ w _ => w.has X\n")
e.after("  | .hi _ _ _ => true\n","  | .mk _ _ _ => true\n")
e.after("""      if c.isEmpty = true ∨ ¬ N+2 ≤ w.wide then none else absorbS D k k' (cnfMulPow c (towN N))
""","""  | .mk s w p, D, k => (w.depT p).bind fun m => s.key.bind fun k' => (w.inc D k').bind fun c =>
      if c.isEmpty = true then none else absorbS D k k' (cnfMulPow c (dpN m))
""")
e.after("  | .hi s _ _, k => (s.key.map (sameS k)).getD false\n","  | .mk s _ _, k => (s.key.map (sameS k)).getD false\n")
get="""    rw [Wd.inc] at h
    obtain ⟨n,hn,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · cases h
    next ne =>
    obtain ⟨L',b,de,pe,cl,rg⟩ := Wd.markT w p hn hc
    obtain ⟨f,mS,mV,le⟩ := Moves.cut n L' b cl
    rw [← (funext de : w.den = _)] at mS
    rw [← (funext fun j => by rw [ctS,Wd.mk_den hn,de,pe] : (Wd.mk s w p).den = ctS n L' b.1.1)] at mV
"""
e.before("/-- **Every described word acts monotonically and goes above its parts and letters in one\npass**","""  | .mk s w p, D, k, L, c, z, ok, gk, jl, dz, ez, h => by
"""+get+"""    obtain ⟨g',j'⟩ := Sp.jumps s hk
    have gc := (Wd.spec w ok g' j' dz ez hc).good
    have vv := (cnfMulPow_spec gc.sorted (dpN n)).2
    have ps := val_pos_ne ne
    rw [Wd.fin,key_fin hk]
    have x : ∀ r, z ≤ r → (ω:O)^r = r → Exact (fnS k') r (Wd.mk s w p).den (cnfVal εF
        (cnfMulPow c' (dpN n))) := fun r zr er => by
      rw [vv]
      refine pow_exact j' er (by rw [dpN_repr]; exact mV) mS (Wd.spec w ok g' j' (dz.trans zr) er hc).pass
        ps (small_ne_zero (dpN_ne n)) (cutOf_spec (dpN n)).1
    exact absorbS_spec ok gk g' jl j' dz ez (gc.mul _) (fun r zr er => (x r zr er).pass j' er
      mV.seg (by rw [vv]; exact mul_pos ps (opow_pos _ omega0_pos))) x h
""")
mv="""  | .mk s w p, D, k, c, h => by
"""+get+"""    exact ⟨_,mV,fun X ρ hX hs r er => by
      obtain ⟨c,m,l⟩ := rg hX hs r er
      exact (l.trans (le c m r)).trans ((powF_zero _ r).symm.le.trans (powF_le mS.mono mS.le zero_le r))⟩
/-- A word with a cut inside, as levels; `W` is the word before the first new level. -/
theorem Wd.mark : ∀ (e : Wd) (p : List Dir) (o : Bool) {d : ℕ} {D : Desc} {k : SKey} {c : Cnf},
    e.dep p o = some d → e.inc D k = some c → ∃ (W : Option Mw) (L : ℕ → Lvl) (b : Mw) (Is : List Itm),
      (o = true → W ≠ none) ∧ (∀ s j, (o = true → s = j) → e.den j = wr0 W j ++
        fr d L b.1.1 (j+(wr0 W j).length) ++ itR Is s (j+(wr0 W j).length+
          (fr d L b.1.1 (j+(wr0 W j).length)).length)) ∧
      (∀ j, e.mkpos p j = ct d L (j+(wr0 W j).length)) ∧ (∀ i, i < d → none ∈ (L i).2) ∧
      ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
        ∃ c : Mw, (W = some c ∨ InL d L b c ∨ some c ∈ Is) ∧ ρ ≤ c.1.2 r
  | .cat x y, [], o, d, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨f,mf,rf⟩ := Wd.moves x hu
    obtain ⟨g,mg,rg⟩ := Wd.moves y hv
    rw [Wd.dep] at hd
    obtain rfl := Option.some.inj hd
    refine ⟨some ⟨(x.den,f),mf⟩,fun _ => (⟨(x.den,f),mf⟩,[]),⟨(y.den,g),mg⟩,[],fun _ q => (by cases q),
      fun s j _ => ?_,fun j => ?_,fun i l => absurd l (Nat.not_lt_zero _),fun X ρ hX hs r er => ?_⟩
    · rw [Wd.den,itR,List.append_nil]; rfl
    · rw [Wd.mkpos]; rfl
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · exact ⟨_,.inl rfl,rf hX hs r er⟩
      · exact ⟨_,.inr (.inl (.inl rfl)),rg hX hs r er⟩
  | .cat x y, .l::p, o, d, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.dep] at hd
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark x p o hd hu
    obtain ⟨g,mg,rg'⟩ := Wd.moves y hv
    refine ⟨W,L,b,Is ++ [some ⟨(y.den,g),mg⟩],wo,fun s j q => ?_,fun j => by rw [Wd.mkpos,pe],cl,
      fun X ρ hX hs r er => ?_⟩
    · have q := de s j q
      rw [Wd.den,two,q,itR_append,itR,itR]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil]
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        exact ⟨c,m.imp id fun m => m.imp id fun m => List.mem_append_left _ m,l⟩
      · exact ⟨_,.inr (.inr (List.mem_append_right _ (List.mem_singleton_self _))),rg' hX hs r er⟩
  | .cat x y, .r::p, o, d, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.dep] at hd
    obtain ⟨f,mf,rf⟩ := Wd.moves x hu
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark y p false hd hv
    refine ⟨some (consW ⟨(x.den,f),mf⟩ W),L,b,Is,fun _ q => (by cases q),fun s j _ => ?_,fun j => ?_,cl,
      fun X ρ hX hs r er => ?_⟩
    · have q := de s (j+(x.den j).length) (fun q => by cases q)
      rw [Wd.den,two,q,wr0_cons]
      simp only [List.length_append,List.append_assoc,Nat.add_assoc]
    · rw [Wd.mkpos,pe,wr0_cons]
      simp only [List.length_append,Nat.add_assoc]
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · exact ⟨_,.inl rfl,(rf hX hs r er).trans (consW_ge _ W r).1⟩
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        rcases m with m|m
        · exact ⟨_,.inl rfl,l.trans ((consW_ge ⟨(x.den,f),mf⟩ W r).2 c m)⟩
        · exact ⟨c,.inr m,l⟩
  | .cap s a, .c::p, o, d, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.dep] at hd
    obtain ⟨d',hd',rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark a p true hd' hc
    cases o with
    | true =>
      refine ⟨W,L,b,Is ++ [none],wo,fun s j q => ?_,fun j => by rw [Wd.mkpos,pe]; rfl,cl,
        fun X ρ hX hs r er => ?_⟩
      · obtain rfl := q rfl
        have q := de s s (fun _ => rfl)
        rw [Wd.den,capStep,if_pos rfl,q,itR_append,itR,itR]
        simp only [List.length_append,List.append_assoc,Nat.add_assoc]
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        exact ⟨c,m.imp id fun m => m.imp id fun m => List.mem_append_left _ m,l⟩
    | false =>
      cases W with
      | none => exact absurd rfl (wo rfl)
      | some A =>
      rw [if_neg Bool.false_ne_true]
      refine ⟨none,consL (A,Is ++ [none]) L,b,[],fun q => (by cases q),fun s j _ => ?_,fun j => ?_,
        fun i l => ?_,fun X ρ hX hs r er => ?_⟩
      · have q := de j j (fun _ => rfl)
        exact lvl_cap q
      · rw [Wd.mkpos,pe]; rfl
      · cases i with
        | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
        | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        exact ⟨c,.inr (.inl (inL_cons m)),l⟩
"""+"".join("  | .%s, _, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd\n"%q for q in ["one _","put _ _","sm _ _ _","inn _ _","ptr _ _ _","ovr _ _ _ _","nst _ _ _ _","hi _ _ _","mk _ _ _"])+"""  | .cat _ _, .c::_, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, [], _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, .l::_, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
  | .cap _ _, .r::_, _, _, _, _, _, hd, _ => by simp [Wd.dep] at hd
/-- A word with a cut inside a closed word, as levels. -/
theorem Wd.markT : ∀ (e : Wd) (p : List Dir) {n : ℕ} {D : Desc} {k : SKey} {c : Cnf},
    e.depT p = some n → e.inc D k = some c → ∃ (L : ℕ → Lvl) (b : Mw),
      (∀ j, e.den j = fr (n+1) L b.1.1 j) ∧ (∀ j, e.mkpos p j = ct (n+1) L j) ∧
      (∀ i, i < n+1 → none ∈ (L i).2) ∧
      ∀ ⦃X : Pat⦄ ⦃ρ : O⦄, Block X ρ → e.has X = true → ∀ r, (ω:O)^r = r →
        ∃ c : Mw, InL (n+1) L b c ∧ ρ ≤ c.1.2 r
  | .cat x y, .l::p, n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.depT] at hd
    obtain ⟨L,b,de,pe,cl,rg⟩ := Wd.markT x p hd hu
    obtain ⟨g,mg,rg'⟩ := Wd.moves y hv
    refine ⟨consL ((L 0).1,(L 0).2 ++ [some ⟨(y.den,g),mg⟩]) (fun i => L (i+1)),b,fun j => ?_,
      fun j => by rw [Wd.mkpos,pe]; rfl,fun i l => ?_,fun X ρ hX hs r er => ?_⟩
    · rw [Wd.den,two,de]
      simp only [fr,consL,itR_append,itR,List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil]
    · cases i with
      | zero => exact List.mem_append_left _ (cl 0 l)
      | succ i => exact cl (i+1) l
    · rcases Bool.or_eq_true_iff.mp hs with hs|hs
      · obtain ⟨c,m,l⟩ := rg hX hs r er
        refine ⟨c,m.imp id ?_,l⟩
        rintro ⟨i,il,m⟩
        cases i with
        | zero => exact ⟨0,il,m.imp id fun m => List.mem_append_left _ m⟩
        | succ i => exact ⟨i+1,il,m⟩
      · exact ⟨_,.inr ⟨0,Nat.succ_pos _,.inr (List.mem_append_right _ (List.mem_singleton_self _))⟩,
          rg' hX hs r er⟩
  | .cap s a, .c::p, n, D, k, c, hd, h => by
    rw [Wd.inc] at h
    obtain ⟨k',hk,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c',hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.depT] at hd
    obtain ⟨W,L,b,Is,wo,de,pe,cl,rg⟩ := Wd.mark a p true hd hc
    cases W with
    | none => exact absurd rfl (wo rfl)
    | some A =>
    refine ⟨consL (A,Is ++ [none]) L,b,fun j => ?_,fun j => by rw [Wd.mkpos,pe]; rfl,fun i l => ?_,
      fun X ρ hX hs r er => ?_⟩
    · have q := de j j (fun _ => rfl)
      have t := lvl_cap (s:=s) (s0:=j) q
      simpa only [wr0,List.nil_append,itR,List.append_nil,List.length_nil,Nat.add_zero] using t
    · cases i with
      | zero => exact List.mem_append_right _ (List.mem_singleton_self _)
      | succ i => exact cl i (Nat.lt_of_succ_lt_succ l)
    · obtain ⟨c,m,l⟩ := rg hX hs r er
      exact ⟨c,inL_cons m,l⟩
"""+"".join("  | .%s, _, _, _, _, _, hd, _ => by simp [Wd.depT] at hd\n"%q for q in ["one _","put _ _","sm _ _ _","inn _ _","ptr _ _ _","ovr _ _ _ _","nst _ _ _ _","hi _ _ _","mk _ _ _"])+"""  | .cat _ _, [], _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cat _ _, .r::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cat _ _, .c::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cap _ _, [], _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cap _ _, .l::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
  | .cap _ _, .r::_, _, _, _, _, hd, _ => by simp [Wd.depT] at hd
"""
e.before("/-- The pieces of a described word act, and together reach every part and letter. -/\n",mv)
e.after("  | .hi _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])\n","  | .mk _ _ _, _, _, _, _, w, _ => absurd w (by simp [Wd.wide])\n")
sh="""  | .mk s w p, D, k, c, _, h => by
"""+get+"""    have t0 := small_ne_zero (dpN_ne n)
    rw [dpN_repr] at t0
    exact ⟨_,mV,fun X ρ hX hs r er l => by
      obtain ⟨c,m,l'⟩ := rg hX hs r er
      exact mS.pow_const t0 l (l'.trans (le c m r))⟩
"""
i=e.t.rindex("end\n\nend LogicUnity"); e.t=e.t[:i]+sh+e.t[i:]
# helper lemmas before the big mutual block of proofs
a="/-- The rows of a deep pointer over its word. -/"
e.before(a,"""def wr0 : Option Mw → ℕ → Pat
  | none, _ => []
  | some c, j => c.1.1 j

/-- A word before an optional word. -/
def consW (a : Mw) : Option Mw → Mw
  | none => a
  | some c => ⟨(Calc.two a.1.1 c.1.1,c.1.2 ∘ a.1.2),a.2.two c.2⟩

theorem wr0_cons (a : Mw) (W : Option Mw) (j : ℕ) : wr0 (some (consW a W)) j =
    a.1.1 j ++ wr0 W (j+(a.1.1 j).length) := by
  cases W with
  | none => exact (List.append_nil _).symm
  | some c => rfl

theorem consW_ge (a : Mw) (W : Option Mw) (r : O) : a.1.2 r ≤ (consW a W).1.2 r ∧
    ∀ c, W = some c → c.1.2 r ≤ (consW a W).1.2 r := by
  cases W with
  | none => exact ⟨le_rfl,fun _ q => by cases q⟩
  | some c => exact ⟨c.2.le _,fun d q => by obtain rfl := Option.some.inj q; exact c.2.mono (a.2.le r)⟩

theorem inL_cons {A : Mw} {Is : List Itm} {L : ℕ → Lvl} {b c : Mw} {d : ℕ}
    (m : some A = some c ∨ InL d L b c ∨ some c ∈ Is) : InL (d+1) (consL (A,Is ++ [none]) L) b c := by
  rcases m with m|m|m
  · exact .inr ⟨0,Nat.succ_pos _,.inl (Option.some.inj m).symm⟩
  · rcases m with m|⟨i,l,m⟩
    · exact .inl m
    · exact .inr ⟨i+1,Nat.succ_lt_succ l,m⟩
  · exact .inr ⟨0,Nat.succ_pos _,.inr (List.mem_append_left _ m)⟩

theorem lvl_cap {s : Sp} {a : Wd} {A : Mw} {Is : List Itm} {L : ℕ → Lvl} {b : ℕ → Pat} {d j s0 : ℕ}
    (q : a.den j = wr0 (some A) j ++ fr d L b (j+(wr0 (some A) j).length) ++
      itR Is j (j+(wr0 (some A) j).length+(fr d L b (j+(wr0 (some A) j).length)).length)) :
    (Wd.cap s a).den j = wr0 none j ++ fr (d+1) (consL (A,Is ++ [none]) L) b (j+(wr0 none j).length) ++
      itR [] s0 (j+(wr0 none j).length+
        (fr (d+1) (consL (A,Is ++ [none]) L) b (j+(wr0 none j).length)).length) := by
  rw [Wd.den,capStep,q]
  simp only [wr0,fr,consL,itR_append,itR,List.length_append,List.append_assoc,Nat.add_assoc,List.append_nil,
    List.nil_append,List.length_nil,Nat.add_zero]

""")
e.done()
