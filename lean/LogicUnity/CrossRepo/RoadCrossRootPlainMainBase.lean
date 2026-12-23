import LogicUnity.CrossRepo.RoadCrossRootPlainMainTrees

/-! # The constant C, the functions F_n[p,q] and the values of expressions: agreement with the library -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Plain

open LogicUnity.TrackA
open scoped Ordinal
open Ordinal
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Sec Diag sec_zero_coef sec_normal sec_pos mem_range_sec)
open BOPath.Above.Product (epsilon_jump level large_mem)
open PointerCover.Stack PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
set_option autoImplicit false
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix)
open Alexander313.Carlson (coreBound)

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
variable {n i k : ℕ} {x y z p q c v f : O}

/-- **C is the constant of the library.** -/
theorem eight_rank : PlainRank eight x ↔ x = coreBound := by
  have h := (wrank_iff.mp (WRank.start 0)).2
  have e : stem ++ cBlock = eight := by decide
  rw [e] at h
  have v : Valid eight := valid_iff.mpr (RawBLPWellFormed.valid_iff_syntax.mpr (by decide +kernel))
  rw [plainRank_iff v] at h ⊢
  exact ⟨fun a => Raw.hasRankRaw_unique a h,fun a => a ▸ h⟩
theorem C_eq : C = coreBound := by
  rw [C,show {x | PlainRank eight x} = {coreBound} from Set.ext fun x => eight_rank]
  exact csSup_singleton _

theorem enum_of {G : O → O} (h : IsNormal G) {S : Set O} (e : Set.range G = S) : enumOrd S = G := by
  subst e
  have u : ¬ BddAbove (Set.range G) := fun ⟨b,hb⟩ => by
    have a := hb ⟨b+1,rfl⟩
    exact absurd ((lt_add_one b).trans_le (h.strictMono.le_apply)) (not_lt.mpr a)
  exact (eq_enumOrd G u).mpr ⟨h.strictMono,rfl⟩

theorem veb_eq (p : O) : ∀ q, ∀ G, IsNormal G → 0 < G 0 → veb G p q = Sec p G q := by
  induction p using WellFoundedLT.induction with
  | ind p ihp =>
    intro q
    induction q using WellFoundedLT.induction with
    | ind q ihq =>
      intro G h h0
      rw [veb]
      split
      next e => rw [e,sec_zero_coef]
      next hq =>
      refine enum_of (sec_normal p h h0 q) ?_
      ext x
      rw [mem_range_sec p h h0 hq]
      refine forall₂_congr fun b hb => ?_
      rw [ihq b hb G h h0]
      refine and_congr_right fun _ => forall₂_congr fun r hr => ?_
      rw [ihp r hr x _ (sec_normal p h h0 b) (sec_pos p h h0 b)]
      rfl

theorem fam_eq (n : ℕ) : fam n = stage εF n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have g := support epsilon_jump n
    rw [fam,stage_succ]
    refine enum_of g.large.normal ?_
    ext z
    rw [large_mem g.normal g.eps,ih]
    refine and_congr_right fun _ => forall₂_congr fun r _ => ?_
    rw [veb_eq r z _ g.normal (g.eps.pos 0)]; rfl

/-- **The functions F_n[p,q] are those of the library.** -/
theorem veb_fam (n : ℕ) (p q : O) : veb (fam n) p q = level p (stage εF n) q := by
  rw [fam_eq,veb_eq p q _ (support epsilon_jump n).normal ((support epsilon_jump n).eps.pos 0)]

theorem nth_iff {G : O → O} (h : IsNormal G) : Nth G x c z ↔ z = G (offset G x + c) := by
  have s := offset_spec h x
  constructor
  · rintro ⟨o,l,rfl⟩; rw [l.unique s]
  · rintro rfl; exact ⟨_,s,rfl⟩

theorem lev_normal (n : ℕ) (p q : O) : IsNormal (level p (stage εF n) q) :=
  BOPath.Above.Product.level_normal (support epsilon_jump n).normal (support epsilon_jump n).eps p q

theorem nth_veb : Nth (veb (fam n) p q) x c z ↔ z = level p (stage εF n) q (offset (level p (stage εF n) q) x + c) := by
  rw [veb_fam,nth_iff (lev_normal n p q)]

/-! ## Values of expressions -/

theorem fine_mono {w : Expr} (h : fineB i w = true) (l : n ≤ i) : fineB n w = true := by
  cases w with
  | seed => rfl
  | move j => exact decide_eq_true (l.trans (of_decide_eq_true h))

theorem note_ex (h : f < ε₀) : ∃ g : NONote, g.repr = f := by
  obtain ⟨g,e⟩ := Compose.Tm.note_exists (h.trans_eq rfl)
  exact ⟨g,e⟩

theorem add_fine {c d : Cnf} (a : fineSumB n c = true) (b : fineSumB n d = true) : fineSumB n (cnfAdd c d) = true := by
  refine List.all_eq_true.mpr fun e m => ?_
  rcases mem_add m with h|h
  · exact List.all_eq_true.mp a e h
  · exact List.all_eq_true.mp b e h

mutual
theorem value_expr : ∀ {n : ℕ} {v : O}, Value n v → ∃ w, GoodE w ∧ fineB n w = true ∧ w.val εF = v
  | _, _, .start _ => ⟨.seed,⟨trivial,trivial,trivial⟩,rfl,C_eq.symm⟩
  | n, v, .step (i:=i) (c:=c) l a b s t => by
    obtain ⟨u,gu,fu,rfl⟩ := value_expr a
    obtain ⟨w,gw,fw,rfl⟩ := value_expr b
    obtain ⟨J,gJ,pJ,fJ,rfl⟩ := sum_expr s
    rw [nth_veb] at t
    subst t
    have hu := fineB_spec fu gu.fine
    have hw := fineB_spec fw gw.fine
    have hJ := fineSumB_spec fJ gJ
    have FJ : FineSum i J := fineSum_of hJ pJ
    by_cases ne : J = []
    · subst ne
      -- the first value above p: written as it stands, unless it is the coefficient
      have j := support epsilon_jump i
      have cl : w.val εF ≤ headVal εF i u w [] := reach_coeff j.normal j.eps (head_data epsilon_jump i u w []).2
      rcases cl.eq_or_lt with e|lt
      · exact ⟨w,gw,fine_mono fw l,e⟩
      · refine ⟨.move i u w [],⟨⟨gu.wf,gw.wf,trivial,trivial⟩,⟨⟨lt,?_⟩,gu.clean,gw.clean,trivial,trivial,trivial⟩,⟨Nat.zero_le _,hu,hw,trivial⟩⟩,
          decide_eq_true l,rfl⟩
        exact (u.val_pos epsilon_jump).trans (head_data epsilon_jump i u w []).1
    · obtain ⟨g,e⟩ := headS_spec gu gw hu hw gJ FJ pJ ne
      refine ⟨_,g,?_,e⟩
      rcases headS_or i u w J with h|⟨w',rfl,_,h⟩
      · rw [h]; exact decide_eq_true l
      · rw [h]; exact fine_mono (by simpa [fineSumB] using fJ) l
theorem sum_expr : ∀ {n : ℕ} {c : O}, Sum n c → ∃ J : Cnf, Good J ∧ Pos J ∧ fineSumB n J = true ∧ cnfVal εF J = c
  | _, _, .zero _ => ⟨[],Good.nil,fun _ m => absurd m List.not_mem_nil,rfl,rfl⟩
  | n, _, .low a b s => by
    obtain ⟨J,g,p,e,rfl⟩ := sum_expr s
    obtain ⟨o,rfl⟩ := note_ex b
    refine ⟨cnfAdd [(none,o)] J,(Good.one o).add g,Pos.add (fun e m => ?_) p,add_fine rfl e,?_⟩
    · cases List.mem_singleton.mp m; exact a
    · rw [(Good.one o).val_add g]; congr 1; exact add_zero _
  | n, _, .high a b s => by
    obtain ⟨J,g,p,e,rfl⟩ := sum_expr s
    obtain ⟨w,gw,fw,rfl⟩ := value_expr a
    obtain ⟨o,rfl⟩ := note_ex b
    refine ⟨cnfAdd [(some w,o)] J,(gw.digit o).add g,Pos.add (pos_digit w o) p,add_fine (by simpa [fineSumB] using fw) e,?_⟩
    · rw [(gw.digit o).val_add g]; congr 1; exact add_zero _
end

mutual
theorem expr_value : ∀ (w : Expr), GoodE w → ∀ {n}, fineB n w = true → Value n (w.val εF)
  | .seed, _, n, _ => by have := Value.start n; rwa [C_eq] at this
  | .move i a b s, g, n, h => by
    obtain ⟨_,fa,fb,fs⟩ := g.fine
    obtain ⟨_,ca,cb,cs,ss⟩ := g.clean
    obtain ⟨wa,wb,_,_⟩ := g.wf
    have low : ∀ {u}, Fine i u → fineB i u = true := fun {u} h => by cases u with
      | seed => rfl
      | move => exact decide_eq_true h.1
    refine .step (of_decide_eq_true h) (expr_value a ⟨wa,ca,fa.lower (Nat.zero_le _)⟩ (low fa)) (expr_value b ⟨wb,cb,fb.lower (Nat.zero_le _)⟩ (low fb))
      (cnf_sum s ⟨ss,cs,fun o e m w ow => (digs_of_fine s fs o e m w ow).lower (Nat.zero_le _)⟩ (none_pos_of_fine s fs) ?_) (nth_veb.mpr rfl)
    refine List.all_eq_true.mpr fun d m => ?_
    obtain ⟨_|u,e⟩ := d
    · rfl
    · exact low (digs_of_fine s fs _ e m u rfl)
theorem cnf_sum : ∀ (J : Cnf), Good J → Pos J → ∀ {n}, fineSumB n J = true → Sum n (cnfVal εF J)
  | [], _, _, n, _ => .zero n
  | (none,e)::t, g, p, _, h => .low (p e List.mem_cons_self) (note_lt e)
      (cnf_sum t ⟨PointerCover.Stack.cnfSorted_tail g.sorted,g.clean,fun o e m => g.fine o e (List.mem_cons_of_mem _ m)⟩ (fun e m => p e (List.mem_cons_of_mem _ m))
        (List.all_eq_true.mpr fun d m => List.all_eq_true.mp h d (List.mem_cons_of_mem _ m)))
  | (some u,e)::t, g, p, _, h => .high (expr_value u ⟨g.sorted.1.1,g.clean.1,g.fine _ _ List.mem_cons_self u rfl⟩ (List.all_eq_true.mp h _ List.mem_cons_self)) (note_lt e)
      (cnf_sum t ⟨PointerCover.Stack.cnfSorted_tail g.sorted,g.clean.2,fun o e m => g.fine o e (List.mem_cons_of_mem _ m)⟩ (fun e m => p e (List.mem_cons_of_mem _ m))
        (List.all_eq_true.mpr fun d m => List.all_eq_true.mp h d (List.mem_cons_of_mem _ m)))
end

/-- **`Value n v`: v is the value of a well-formed expression of the library whose first number is at least n.** -/
theorem value_iff : Value n v ↔ ∃ w, GoodE w ∧ fineB n w = true ∧ w.val εF = v :=
  ⟨value_expr,fun ⟨w,g,f,e⟩ => e ▸ expr_value w g f⟩
theorem sum_iff : Sum n c ↔ ∃ J : Cnf, Good J ∧ Pos J ∧ fineSumB n J = true ∧ cnfVal εF J = c :=
  ⟨sum_expr,fun ⟨J,g,p,f,e⟩ => e ▸ cnf_sum J g p f⟩
theorem fine_zero (w : Expr) : fineB 0 w = true := by cases w <;> simp [fineB]
theorem value_zero : Value 0 v ↔ ∃ w, GoodE w ∧ w.val εF = v :=
  value_iff.trans (exists_congr fun w => and_congr_right fun _ => ⟨fun h => h.2,fun h => ⟨fine_zero w,h⟩⟩)

/-- A sum of the library has no summand 1 exactly if its value is no successor. -/
theorem limit_iff {J : Cnf} (g : Good J) : Pos J ↔ ¬ ∃ d, cnfVal εF J = d+1 := by
  have lim : ∀ {e : O}, 0 < e → ∀ d, (ω:O)^e ≠ d+1 := fun {e} h d q => by
    have := isSuccLimit_opow_left isSuccLimit_omega0 h.ne'
    exact this.succ_ne d (by rw [q]; rfl)
  constructor
  · intro p
    induction J with
    | nil => rintro ⟨d,h⟩; exact absurd h.symm (Order.succ_ne_bot d)
    | cons hd t ih =>
      obtain ⟨o,e⟩ := hd
      have gt : Good t := ⟨PointerCover.Stack.cnfSorted_tail g.sorted,by cases o; exacts [g.clean,g.clean.2],fun o e m => g.fine o e (List.mem_cons_of_mem _ m)⟩
      rintro ⟨d,h⟩
      rw [cnfVal_cons] at h
      rcases t with _|⟨d',t⟩
      · rw [show cnfVal εF [] = 0 from rfl,add_zero] at h
        refine lim ?_ d h
        cases o with
        | none => exact p e List.mem_cons_self
        | some w => exact (w.val_pos epsilon_jump).trans_le le_self_add
      · refine ih gt (fun e m => p e (List.mem_cons_of_mem _ m)) ?_
        have ps : 0 < cnfVal εF (d'::t) := PointerCover.Stack.cnfVal_pos_cons εF _ _ _
        rcases zero_or_succ_or_isSuccLimit (cnfVal εF (d'::t)) with z|⟨a,z⟩|z
        · exact absurd z ps.ne'
        · exact ⟨a,z.symm⟩
        · have := (isNormal_add_right ((ω:O)^optExp εF o e)).map_isSuccLimit z
          exact absurd (by rw [h]; rfl) (this.succ_ne d)
  · intro h e m
    by_contra c
    obtain rfl : e = 0 := by
      have : e.repr = 0 := le_antisymm (not_lt.mp c) zero_le
      exact Calc.note_inj (this.trans zero_repr.symm)
    apply h
    clear h c
    induction J with
    | nil => cases m
    | cons hd t ih =>
      obtain ⟨o,e⟩ := hd
      have gt : Good t := ⟨PointerCover.Stack.cnfSorted_tail g.sorted,by cases o; exacts [g.clean,g.clean.2],fun o e m => g.fine o e (List.mem_cons_of_mem _ m)⟩
      rcases t with _|⟨d',t⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m).symm
        exact ⟨0,by rw [cnfVal_cons]; change (ω:O)^((0:NONote).repr) + 0 = _; rw [zero_repr,opow_zero,add_zero,zero_add]⟩
      · have : (none,0) ∈ d'::t := by
          rcases List.mem_cons.mp m with q|q
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
            obtain ⟨o',e'⟩ := d'
            have := PointerCover.Stack.cnfSorted_head_le g.sorted
            change optExp εF o' e' ≤ (0:NONote).repr at this
            rw [zero_repr] at this
            cases o' with
            | none =>
              have : e' = 0 := Calc.note_inj ((le_antisymm this zero_le).trans zero_repr.symm)
              rw [this]; exact List.mem_cons_self
            | some w => exact absurd ((w.val_pos epsilon_jump).trans_le (le_self_add.trans this)) (lt_irrefl _)
          · exact q
        obtain ⟨d,h⟩ := ih gt this
        exact ⟨_,by rw [cnfVal_cons,h,add_assoc]⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Plain
