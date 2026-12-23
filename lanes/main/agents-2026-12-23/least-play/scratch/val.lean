
/-! ## Bounds for the least final counter -/

/-- **From below, all tapes count**: the run of each tape alone takes `H_u(k) - k` counts of rule 3, and these add up. -/
theorem play_sum (p : PlayN s k n) : k+(s.map fun u => hardy u k-k).sum ≤ n := by
  induction p with
  | @done s k z =>
    have : (s.map fun u => hardy u k-k) = s.map fun _ => 0 := Multiset.map_congr rfl fun u m => by rw [z u m,hardy_zero]; omega
    rw [this]; simp
  | @lim u s k n h p ih => rw [Multiset.map_cons,Multiset.sum_cons] at ih ⊢; rwa [hardy_limit h]
  | @succ u s k n p ih =>
    rw [Multiset.map_cons,Multiset.sum_cons] at ih ⊢
    rw [hardy_succ]
    have : (s.map fun u => hardy u k-k).sum ≤ (s.map fun u => hardy u (k+1)-(k+1)).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun w _ => ?_
      have : hardy w k < hardy w (k+1) := hardy_strict w (Nat.lt_succ_self k)
      omega
    have := le_hardy u (k+1)
    omega
theorem least_total (s : Multiset CNam) (k : ℕ) : k+(s.map fun u => hardy u k-k).sum ≤ leastC s k := play_sum (leastC_play s k)
theorem least_one (u : CNam) (k : ℕ) : leastC {u} k = hardy u k := by
  have p : PlayN {u} k (hardy u k) := by
    have := (play_iff (cn_tapes [u])).mp (play_max (cn_tapes [u]) k)
    rwa [show nsumL [u] = u from nsum_zero u] at this
  refine leastC_eq p fun n q => ?_
  have := play_sum q
  have := le_hardy u k
  simp only [Multiset.map_singleton,Multiset.sum_singleton] at *
  omega

theorem hardy_add_nat (u : CNam) (i k : ℕ) : hardy (u+i • 1) k = hardy u (k+i) := by
  induction i generalizing k with
  | zero => rw [zero_nsmul,add_zero]; rfl
  | succ i ih => rw [succ_nsmul,← add_assoc,hardy_succ,ih]; congr 1; omega
theorem least_strip (u : CNam) (i : ℕ) (s : Multiset CNam) (k : ℕ) : leastC ((u+i • 1) ::ₘ s) k ≤ leastC (u ::ₘ s) (k+i) := by
  induction i generalizing k with
  | zero => rw [zero_nsmul,add_zero]; rfl
  | succ i ih =>
    rw [succ_nsmul,← add_assoc]
    refine (leastC_le (.succ (leastC_play _ _))).trans ((ih (k+1)).trans ?_)
    rw [Nat.add_right_comm,Nat.add_assoc]
theorem indec_limit (h : Indec p) (ne : p ≠ 1) : p.kindC = .limit := by
  cases c : p.kindC with
  | zero => exact absurd (zero_iff.mp c) h.1
  | limit => rfl
  | succ =>
    obtain ⟨w,rfl⟩ := succ_iff.mp c
    have e := parts_length.mpr h
    rw [parts_succ,List.length_append,List.length_singleton] at e
    have : w = 0 := parts_inj.mp (by rw [parts_zero]; exact List.length_eq_zero_iff.mp (by omega))
    rw [this,zero_add] at ne; exact absurd rfl ne

/-- Limit steps with the counter `k`. -/
def LimS (k : ℕ) : CNam → CNam → Prop := Relation.ReflTransGen fun u v => u.kindC = .limit ∧ v = fs u k
theorem least_lims (h : LimS k u v) (s : Multiset CNam) : leastC (u ::ₘ s) k = leastC (v ::ₘ s) k := by
  induction h with
  | refl => rfl
  | tail _ h ih => obtain ⟨g,rfl⟩ := h; rw [ih,least_lim g]
theorem least_lims_rep (h : LimS k u v) : ∀ m (s : Multiset CNam), leastC (Multiset.replicate m u+s) k = leastC (Multiset.replicate m v+s) k
  | 0,s => by simp
  | m+1,s => by
    rw [Multiset.replicate_succ,Multiset.replicate_succ,Multiset.cons_add,Multiset.cons_add,least_lims h,← Multiset.add_cons,← Multiset.add_cons,least_lims_rep h m]

/-- **Below every limit `a` the descent comes to `c + 2^(k+1)` with `c` zero or a limit**, by limit steps only, with the same `c` for a second index `j ≥ k`. -/
theorem limit_tail (h : a.kindC = .limit) (l : k ≤ j) : ∃ c, (c = 0 ∨ c.kindC = .limit) ∧ c < a ∧ LimS k a (c+2^(k+1) • 1) ∧ Down j a (c+2^(j+1) • 1) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨u,p,hp,cp,gu,ea,pa,fa⟩ := last_part h
    have a0 := (limit_iff.mp h).1
    by_cases w : p = (1:CNam).mulW
    · have st : ∀ n, Down n a (u+2^(n+1) • 1) := fun n => by have := step_up a0 (le_refl n); rwa [fa,w,fs_omega] at this
      refine ⟨u,?_,by rw [ea]; nth_rw 1 [← add_zero u]; exact add_lt_iff.mpr hp.pos,.single ⟨h,by rw [fa,w,fs_omega]⟩,st j⟩
      cases c : u.kindC with
      | zero => exact .inl (zero_iff.mp c)
      | limit => exact .inr rfl
      | succ =>
        obtain ⟨v,rfl⟩ := succ_iff.mp c
        have := gu 1 (by rw [parts_succ]; simp)
        rw [w] at this; exact absurd indec_one.lt_mulW (not_lt.mpr this)
    · have lim : (fs p k).kindC = .limit := by
        by_cases q : ∃ q, Indec q ∧ p = q.mulW
        · obtain ⟨q,hq,rfl⟩ := q
          have : 2^(k+1) = (2^(k+1)-1)+1 := (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm
          rw [fs_mulW_indec hq,this,succ_nsmul,kind_add _ hq.1]
          exact indec_limit hq fun e => w (by rw [e])
        · push Not at q
          refine indec_limit (fs_indec hp cp q k) fun e => ?_
          have := fs_low cp k
          rw [e,rowsC_one] at this
          have : 2 ≤ 2^(k+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=k); omega
          omega
      have lt := fs_lt a0 k
      obtain ⟨c,c1,c2,d,e⟩ := ih (fs a k) lt (by rw [fa,kind_add _ (limit_iff.mp lim).1]; exact lim)
      exact ⟨c,c1,c2.trans lt,.head ⟨h,rfl⟩ d,(step_up a0 l).trans e⟩

/-- **Many tapes of one rank cost little.** `m ≤ 2^l` tapes whose rank `a` is a limit: the least final counter is at most `H_a(k+l) - l`. -/
theorem least_copies (h : a = 0 ∨ a.kindC = .limit) (hm : m ≤ 2^l) (k : ℕ) : leastC (Multiset.replicate m a) k+l ≤ hardy a (k+l) := by
  induction a using WellFoundedLT.induction generalizing k with
  | ind a ih =>
    rcases h with rfl|h
    · have := leastC_le (.done (s:=Multiset.replicate m (0:CNam)) k fun u i => Multiset.eq_of_mem_replicate i)
      rw [hardy_zero]; omega
    obtain ⟨c,c1,c2,d,e⟩ := limit_tail h (Nat.le_add_right k l)
    have s1 := least_lims_rep d m 0
    have s2 : ∀ m (s : Multiset CNam) k, leastC (Multiset.replicate m (c+2^(k+1) • 1)+s) k ≤ leastC (Multiset.replicate m c+s) (k+m*2^(k+1)) := by
      intro m s k
      generalize 2^(k+1) = N
      induction m generalizing s k with
      | zero => simp
      | succ m ih' =>
        rw [Multiset.replicate_succ,Multiset.replicate_succ,Multiset.cons_add,Multiset.cons_add]
        refine (least_strip c N _ k).trans ?_
        rw [← Multiset.add_cons,← Multiset.add_cons]
        refine (ih' _ _).trans (le_of_eq ?_)
        congr 1; rw [Nat.succ_mul]; omega
    have s2 := s2 m 0 k
    rw [add_zero,add_zero] at s1 s2
    have s3 := ih c c2 c1 (k+m*2^(k+1))
    have s4 := hardy_down e
    rw [hardy_add_nat] at s4
    have s5 : hardy c (k+m*2^(k+1)+l) ≤ hardy c (k+l+2^(k+l+1)) := (hardy_strict c).monotone (by
      have : m*2^(k+1) ≤ 2^l*2^(k+1) := Nat.mul_le_mul_right _ hm
      rw [← pow_add,show l+(k+1) = k+l+1 by omega] at this
      omega)
    omega

/-- **An upper bound for any list**: at most `2^l` tapes, all passed by the descent with index `k` from one limit `a`. -/
theorem least_upper (h : a.kindC = .limit) (hs : s.card ≤ 2^l) (d : ∀ u ∈ s, Down k a u) : leastC s k+l ≤ hardy a (k+l) := by
  have := least_mono (Multiset.rel_replicate_left.mpr ⟨rfl,d⟩ : Multiset.Rel (Down k) (Multiset.replicate s.card a) s) le_rfl
  have := least_copies (.inr h) hs k
  omega
/-- In particular if the ranks are at most `a` and have at most `2^(k+1)+2` rows. -/
theorem least_rows (h : a.kindC = .limit) (hs : s.card ≤ 2^l) (d : ∀ u ∈ s, u ≤ a ∧ rowsC u ≤ 2^(k+1)+2) : leastC s k+l ≤ hardy a (k+l) :=
  least_upper h hs fun u m => down_norm (d u m).1 (d u m).2

/-! ## The value for ranks below `ω·2` -/

/-- The value: each limit comes after the tails up to it. -/
def tailsV : List ℕ → ℕ → ℕ
  | [],k => k
  | m::ms,k => tailsV ms (k+m)+2^(k+m+1)

/-- **Ranks `ω + m`, in increasing order of `m`**: the least final counter is `k + Σ m_i + Σ 2^(k+m_1+…+m_i+1)`. -/
theorem least_omega : ∀ (ms : List ℕ), ms.Pairwise (· ≤ ·) → ∀ k, leastC ((ms.map fun m => (1:CNam).mulW+m • 1 : List CNam) : Multiset CNam) k = tailsV ms k
  | [],_,k => by
    refine leastC_eq (.done k fun u m => by simp at m) fun n p => ?_
    have := play_sum p
    exact (Nat.le_add_right _ _).trans this
  | m::ms,h,k => by
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp h
    have lw : (1:CNam).mulW.kindC = .limit := kind_mulW indec_one.1
    rw [List.map_cons,← Multiset.cons_coe,least_tie lw,least_lim lw,fs_omega,least_fin,least_omega ms h2,tailsV]
    intro w i
    obtain ⟨j,g,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp i)
    exact .inr ⟨j,h1 j g,rfl⟩
/-- `m` tapes of rank `ω`. -/
theorem least_omegas (m k : ℕ) : leastC (Multiset.replicate m (1:CNam).mulW) k = k+m*2^(k+1) := by
  have h := least_omega (List.replicate m 0) (List.pairwise_replicate.mpr (.inr le_rfl)) k
  rw [List.map_replicate,zero_nsmul,add_zero,Multiset.coe_replicate] at h
  rw [h]; clear h
  induction m with
  | zero => simp [tailsV]
  | succ m ih => rw [List.replicate_succ,tailsV,Nat.add_zero,ih,Nat.succ_mul]; omega
/-- Two tapes. -/
theorem least_two (h : m ≤ n) (k : ℕ) : leastC {(1:CNam).mulW+m • 1,(1:CNam).mulW+n • 1} k = k+m+n+2^(k+m+1)+2^(k+m+n+1) := by
  have := least_omega [m,n] (by simpa using h) k
  simp only [tailsV] at this
  rw [show ({(1:CNam).mulW+m • 1,(1:CNam).mulW+n • 1} : Multiset CNam) = (([m,n].map fun m => (1:CNam).mulW+m • 1 : List CNam) : Multiset CNam) from rfl,this]; omega

/-! ## Moving a tape whose last part is greatest -/

/-- The last part, 0 for 0. -/
def finalPart (u : CNam) : CNam := u.parts.getLast?.getD 0
theorem finalPart_zero : finalPart 0 = 0 := by rw [finalPart,parts_zero]; rfl
theorem finalPart_succ (u : CNam) : finalPart (u+1) = 1 := by rw [finalPart,parts_succ,List.getLast?_append]; rfl
theorem finalPart_limit (h : u.kindC = .limit) : 1 < finalPart u := by
  obtain ⟨v,p,hp,cp,-,-,pa,-⟩ := last_part h
  rw [finalPart,pa,List.getLast?_append]
  have := (limit_iff.mp cp).2 0 hp.pos
  rwa [zero_add] at this

/-- **A play that always moves a tape whose last part is greatest.** -/
inductive PlayG : Multiset CNam → ℕ → ℕ → Prop
  | done {s : Multiset CNam} (k : ℕ) : (∀ u ∈ s, u = 0) → PlayG s k k
  | lim {u : CNam} {s : Multiset CNam} {k n : ℕ} : u.kindC = .limit → (∀ w ∈ s, finalPart w ≤ finalPart u) → PlayG (fs u k ::ₘ s) k n → PlayG (u ::ₘ s) k n
  | succ {u : CNam} {s : Multiset CNam} {k n : ℕ} : (∀ w ∈ s, finalPart w ≤ finalPart (u+1)) → PlayG (u ::ₘ s) (k+1) n → PlayG ((u+1) ::ₘ s) k n
theorem PlayG.play (p : PlayG s k n) : PlayN s k n := by
  induction p with
  | done k z => exact .done k z
  | lim h _ _ ih => exact .lim h ih
  | succ _ _ ih => exact .succ ih

/-- **Some play of this kind is a shortest one.** -/
theorem greedy_least (s : Multiset CNam) (k : ℕ) : PlayG s k (leastC s k) := by
  obtain ⟨acc,-⟩ := (isRk_acc ((· < ·) : CNam → CNam → Prop)).cut.rank s fun u _ => wellFounded_lt.apply u
  induction acc generalizing k with
  | intro s _ ih =>
    have small : ∀ w : CNam, w.kindC ≠ .limit → finalPart w ≤ 1 := by
      intro w h
      cases c : w.kindC with
      | limit => exact absurd c h
      | zero => rw [zero_iff.mp c,finalPart_zero]; exact zero_le' _
      | succ => obtain ⟨v,rfl⟩ := succ_iff.mp c; exact (finalPart_succ v).le
    have cut : ∀ {u v : CNam} {t : Multiset CNam}, v < u → CutR (· < ·) (v ::ₘ t) (u ::ₘ t) := fun {u v t} l => by
      have := CutR.mk (r:=((· < ·) : CNam → CNam → Prop)) (p:=u) {v} t fun q m => by rw [Multiset.mem_singleton.mp m]; exact l
      rwa [Multiset.singleton_add] at this
    by_cases L : ∃ u ∈ s, u.kindC = .limit
    · obtain ⟨u0,m0,h0⟩ := L
      obtain ⟨u,mu,best⟩ := s.toFinset.exists_max_image finalPart ⟨u0,Multiset.mem_toFinset.mpr m0⟩
      have hu : u.kindC = .limit := by
        by_contra c
        exact absurd ((finalPart_limit h0).trans_le (best u0 (Multiset.mem_toFinset.mpr m0))) (not_lt.mpr (small u c))
      obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem (Multiset.mem_toFinset.mp mu)
      rw [least_lim hu]
      exact .lim hu (fun w m => best w (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem m))) (ih _ (cut (fs_lt (limit_iff.mp hu).1 k)) k)
    push Not at L
    have p := leastC_play s k
    generalize hn : leastC s k = n at p
    cases p with
    | done k z => exact .done k z
    | lim h _ => exact absurd h (L _ (Multiset.mem_cons_self _ _))
    | @succ u t _ _ p =>
      have e : leastC (u ::ₘ t) (k+1) = n := le_antisymm (leastC_le p) (hn ▸ leastC_le (.succ (leastC_play _ _)))
      rw [← e]
      exact .succ (fun w m => by rw [finalPart_succ]; exact small w (L w (Multiset.mem_cons_of_mem m))) (ih _ (cut (lt_succ.mpr le_rfl)) (k+1))

theorem greedy_fin (i : ℕ) (h : ∀ u ∈ s, u = 0) (k : ℕ) : PlayG (i • 1 ::ₘ s) k (k+i) := by
  induction i generalizing k with
  | zero => exact .done k fun u m => by rcases Multiset.mem_cons.mp m with e|m; exacts [e.trans (zero_nsmul _),h u m]
  | succ i ih =>
    rw [succ_nsmul]
    refine .succ (fun w m => by rw [h w m,finalPart_zero]; exact zero_le' _) ?_
    have := ih (k+1); rwa [show k+1+i = k+(i+1) by omega] at this

/-- **Not every play of this kind is shortest**: ranks `ω+1` and 1 from `k = 0`. At the start both last parts are 1. Moving `ω+1` first ends at 6, the least value; moving the other tape first ends at 10. -/
theorem greedy_ties : leastC {(1:CNam).mulW+1,1} 0 = 6 ∧ PlayG {(1:CNam).mulW+1,1} 0 6 ∧ PlayG {(1:CNam).mulW+1,1} 0 10 := by
  have v : leastC {(1:CNam).mulW+1,1} 0 = 6 := by
    have := least_fin 1 {(1:CNam).mulW+1} 0
    rw [one_nsmul,least_one,hardy_succ,hardy_omega] at this
    rw [show ({(1:CNam).mulW+1,1} : Multiset CNam) = 1 ::ₘ {(1:CNam).mulW+1} from Multiset.pair_comm _ _,this]; norm_num
  refine ⟨v,by have := greedy_least {(1:CNam).mulW+1,1} 0; rwa [v] at this,?_⟩
  have lw : (1:CNam).mulW.kindC = .limit := kind_mulW indec_one.1
  have z : ∀ w ∈ ({0} : Multiset CNam), w = 0 := fun w m => Multiset.mem_singleton.mp m
  have a : PlayG ((1:CNam).mulW ::ₘ {0}) 2 10 := by
    refine .lim lw (fun w m => by rw [z w m,finalPart_zero]; exact zero_le' _) ?_
    rw [fs_omega]; exact greedy_fin 8 z 2
  have b : PlayG (((1:CNam).mulW+1) ::ₘ {0}) 1 10 := .succ (fun w m => by rw [z w m,finalPart_zero]; exact zero_le' _) a
  rw [show ({(1:CNam).mulW+1,1} : Multiset CNam) = 1 ::ₘ {(1:CNam).mulW+1} from Multiset.pair_comm _ _]
  have c := PlayG.succ (u:=0) (s:={(1:CNam).mulW+1}) (k:=0) (n:=10) (fun w m => by rw [Multiset.mem_singleton.mp m,finalPart_succ,finalPart_succ])
    (by rw [show (0 ::ₘ {(1:CNam).mulW+1} : Multiset CNam) = ((1:CNam).mulW+1) ::ₘ {0} from Multiset.pair_comm _ _]; exact b)
  rwa [zero_add] at c
/-- The same two orders on tapes. -/
theorem ties_tapes : (BothEnd (duo 0 0 leftS 0 9 (tapW1,stem,0)) ∧ (duo 0 0 leftS 0 9 (tapW1,stem,0)).2.2 = 6) ∧
    BothEnd (duo 0 0 (fun i _ => i != 0) 0 14 (tapW1,stem,0)) ∧ (duo 0 0 (fun i _ => i != 0) 0 14 (tapW1,stem,0)).2.2 = 10 := by decide +kernel
