import LogicUnity.CrossRepo.UnitForestNF

namespace LogicUnity.CrossRepo.UnitForestCofinalBound

open Ordinal Order LogicUnity.TrackA LogicUnity.CrossRepo.UnitForestNF
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- Unary size with one spare unit at each epsilon atom for taking nextEps. -/
def cost : NF → ℕ
  | .nil => 0
  | .eps i r => cost i + cost r + 2
  | .pow e r => cost e + cost r + 1

theorem cost_add1_one : ∀ a : NF, cost (a.add1 NF.one) ≤ cost a + 1
  | .nil => by simp [NF.add1, NF.one, cost]
  | .eps i r => by
    unfold NF.add1
    split
    · simp [NF.one,cost]
    · simp only [cost]; have := cost_add1_one r; omega
  | .pow e r => by
    unfold NF.add1
    split
    · simp [NF.one,cost]
    · simp only [cost]; have := cost_add1_one r; omega

theorem cost_nxt : ∀ a : NF, cost (a.nxt) ≤ cost a
  | .nil => le_rfl
  | .eps i r => by simp only [NF.nxt,cost]; have := cost_add1_one i; omega
  | .pow e r => by simp only [NF.nxt,cost]; have := cost_nxt e; omega

def terms : NF → List NF
  | .nil => []
  | .eps i r => .eps i .nil :: terms r
  | .pow e r => e :: terms r

noncomputable def sumPow : List NF → O
  | [] => 0
  | e :: r => ω ^ e.val + sumPow r

theorem sumPow_terms : ∀ a : NF, sumPow (terms a) = a.val
  | .nil => rfl
  | .eps i r => by simp [terms, sumPow, NF.val, omega0_opow_epsilon, sumPow_terms r]
  | .pow e r => by simp [terms,sumPow,NF.val,sumPow_terms r]

theorem length_terms : ∀ a : NF, (terms a).length ≤ cost a
  | .nil => le_rfl
  | .eps _ r => by simp only [cost,terms,List.length_cons]; have := length_terms r; omega
  | .pow _ r => by simp only [cost,terms,List.length_cons]; have := length_terms r; omega

theorem cost_term : ∀ a : NF, ∀ e ∈ terms a, cost e ≤ cost a
  | .nil, e, he => by simp [terms] at he
  | .eps i r, e, he => by
    simp only [terms,List.mem_cons] at he
    rcases he with rfl|he
    · simp [cost]
    · have := cost_term r e he; simp only [cost]; omega
  | .pow e r, f, hf => by
    simp only [terms,List.mem_cons] at hf
    rcases hf with rfl|hf
    · simp only [cost]; omega
    · have := cost_term r f hf; simp only [cost]; omega

theorem floor_cannot_straddle {b y e θ : O}
    (he : θ ≤ e) (h : y + ω^e < b + ω^θ) : y + ω^e ≤ b := by
  by_contra! hb
  have habs : b + ω^e ≤ y + ω^e := by
    by_cases hy : b ≤ y
    · exact add_le_add hy le_rfl
    · have eq := Ordinal.add_sub_cancel_of_le (le_of_lt (not_le.1 hy))
      have hd : b-y < ω^e := by
        apply (add_lt_add_iff_left y).1
        rwa [eq]
      calc
        b + ω^e = (y + (b-y)) + ω^e := by rw [eq]
        _ = y + ω^e := by rw [add_assoc,add_omega0_opow hd]
        _ ≤ y + ω^e := le_rfl
  exact h.not_ge ((add_le_add le_rfl (opow_le_opow_right omega0_pos he)).trans habs)

theorem sumPow_append : ∀ (s r : List NF), sumPow (s ++ r) = sumPow s + sumPow r
  | [], r => by simp [sumPow]
  | e::s,r => by simp [sumPow,sumPow_append s r,add_assoc]

/-- Peel the terminal summands of a finite sum, stopping at the last
one at or above the cut. The retained suffix consists of original terms. -/
theorem splitTerms (b θ : O) (s : List NF) (h : sumPow s < b + ω^θ) :
    ∃ p v, p ≤ b ∧ sumPow s = p + sumPow v ∧
      v.length ≤ s.length ∧ (∀ e ∈ v, e ∈ s ∧ e.val < θ) := by
  induction s using List.reverseRecOn with
  | nil =>
    exact ⟨0,[],zero_le,by simp [sumPow],le_rfl,by simp⟩
  | append_singleton s e ih =>
    have heq : sumPow (s ++ [e]) = sumPow s + ω^e.val := by
      rw [sumPow_append]; simp [sumPow]
    rw [heq] at h
    by_cases he : e.val < θ
    · obtain ⟨p,v,hp,hv,hlen,hm⟩ := ih (le_self_add.trans_lt h)
      refine ⟨p,v ++ [e],hp,?_,by simpa using hlen,?_⟩
      · simp [heq,hv,sumPow_append,sumPow,add_assoc]
      · intro q hq
        rw [List.mem_append] at hq ⊢
        rcases hq with hq|hq
        · exact ⟨Or.inl (hm q hq).1,(hm q hq).2⟩
        · have : q = e := by simpa using hq
          exact ⟨Or.inr hq,this ▸ he⟩
    · exact ⟨sumPow (s ++ [e]),[],heq ▸ floor_cannot_straddle (not_lt.1 he) h,
        by simp [sumPow], zero_le,by simp⟩

theorem sum_lt_pow (θ : O) : ∀ v : List NF, (∀ e ∈ v, e.val < θ) → sumPow v < ω^θ
  | [], _ => opow_pos _ omega0_pos
  | e::r, h => isPrincipal_add_omega0_opow θ
      ((opow_lt_opow_iff_right one_lt_omega0).2 (h e List.mem_cons_self))
      (sum_lt_pow θ r (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem sum_le_pow_mul (θ : O) : ∀ v : List NF,
    (∀ e ∈ v, e.val ≤ θ) → sumPow v ≤ ω^θ * (v.length : O)
  | [], _ => by simp [sumPow]
  | e::r, h => by
    calc
      sumPow (e::r) ≤ ω^θ + ω^θ * (r.length : O) :=
        add_le_add (opow_le_opow_right omega0_pos (h e List.mem_cons_self))
          (sum_le_pow_mul θ r (fun q hq => h q (List.mem_cons_of_mem _ hq)))
      _ = ω^θ * ((e::r).length : O) := by
        rw [List.length_cons, Nat.cast_succ, ← Nat.cast_one, ← Nat.cast_add,
          Nat.add_comm, Nat.cast_add, mul_add, Nat.cast_one,mul_one]

/-- Bounded control of a written initial segment when its exponent cut moves. -/
theorem transferCut {b θ τ : O} (a : NF) (ha : a.val < b + ω^θ)
    (move : ∀ e ∈ terms a, e.val < θ → e.val < τ) :
    a.val < b + ω^τ := by
  obtain ⟨p,v,hp,hv,_,hm⟩ := splitTerms b θ (terms a) (by rwa [sumPow_terms])
  rw [sumPow_terms] at hv
  rw [hv]
  exact (add_le_add hp le_rfl).trans_lt
    ((add_lt_add_iff_left _).2 (sum_lt_pow τ v (fun e he => move e (hm e he).1 (hm e he).2)))

theorem boundedCut {b θ : O} (a : NF) (ha : a.val < b + ω^(θ+1)) :
    a.val ≤ b + ω^θ * (cost a : O) := by
  obtain ⟨p,v,hp,hv,hn,hm⟩ := splitTerms b (θ+1) (terms a) (by rwa [sumPow_terms])
  rw [sumPow_terms] at hv
  rw [hv]
  refine add_le_add hp ((sum_le_pow_mul θ v fun e he => Order.lt_add_one_iff.1 (hm e he).2).trans ?_)
  exact mul_le_mul_right (by exact_mod_cast hn.trans (length_terms a)) _

theorem nextEps_eps (ζ : O) : nextEps (ε_ ζ) = ζ + 1 := by
  apply le_antisymm
  · exact (lt_eps_iff_nextEps_le _ _).1
      (veblen_lt_veblen_iff_right.2 (lt_add_one ζ))
  · apply Order.add_one_le_of_lt
    exact veblen_lt_veblen_iff_right.1 ((lt_eps_iff_nextEps_le _ _).2 le_rfl)

theorem grow0 {b : O} {a : NF} (ha : a.Norm)
    (hlead : ∃ e : O, a.hv = ω^e ∧ e < b) :
    a.val < J 0 b := by
  obtain ⟨e,he,heb⟩ := hlead
  rw [J_zero]
  exact (NF.val_lt_of_hv_lt b a ha
    (he ▸ (opow_lt_opow_iff_right one_lt_omega0).2 heb)).trans_le le_add_self

/-- The tower-depth bound, including epsilon-leading forms with an arbitrary
finite coefficient. Two iterates rather than one are needed at that atom. -/
theorem iter_zero_bound (b : O) : ∀ a : NF, a.Norm → a.val < ε_ (nextEps b) →
    a.val < (J 0)^[cost a+2] b
  | .nil, _, _ => by
    show 0 < (J 0)^[2] b
    have h : b < (J 0)^[1] b := by simpa using lt_J 0 b
    exact zero_le.trans_lt (h.trans_le (J_iter_mono 0 b (by decide)))
  | .eps i r, ha, h => by
    have htop : ε_ i.val < ε_ (nextEps b) := (NF.hv_le_val (.eps i r)).trans_lt h
    have hi : i.val < nextEps b := veblen_lt_veblen_iff_right.1 htop
    have hbase : ε_ i.val ≤ b := not_lt.1 (fun lt =>
      hi.not_ge ((lt_eps_iff_nextEps_le _ _).1 lt))
    have hstep : ε_ i.val < J 0 b := hbase.trans_lt (lt_J 0 b)
    have h2 : (.eps i r : NF).val < (J 0)^[2] b := by
      rw [Function.iterate_succ_apply',Function.iterate_one]
      exact grow0 ha ⟨ε_ i.val,(omega0_opow_epsilon _).symm,hstep⟩
    exact h2.trans_le (J_iter_mono 0 b (by simp [cost]))
  | .pow e r, ha, h => by
    have he : e.val < ε_ (nextEps b) :=
      ((right_le_opow e.val one_lt_omega0).trans (NF.hv_le_val (.pow e r))).trans_lt h
    have hstep := iter_zero_bound b e ha.1 he
    have hnext : (.pow e r : NF).val < (J 0)^[cost e + 2 + 1] b := by
      rw [Function.iterate_succ_apply']
      exact grow0 ha ⟨e.val,rfl,hstep⟩
    exact hnext.trans_le (J_iter_mono 0 b (by simp only [cost]; omega))

theorem iter_one_form (b : O) (n : ℕ) :
    (J 1)^[n+1] b = ε_ (nextEps b + (n : O)) := by
  induction n with
  | zero => simp [J_one_eq_eps_nextEps]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,J_one_eq_eps_nextEps,nextEps_eps,
      Nat.cast_succ,add_assoc]

theorem iter_high_form (b β : O) (hb : 1 ≤ β) (n : ℕ) :
    (J (1+β))^[n+1] b = ε_ (nextEps b + ω^β * ((n+1 : ℕ) : O)) := by
  have hpow : (ω : O) ≤ ω^β := by simpa using opow_le_opow_right omega0_pos hb
  induction n with
  | zero =>
    simp [J_one_add_eq_of_least (fun η => lt_eps_iff_nextEps_le b η) hb]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, J_one_add_eq_of_least
      (fun η => lt_eps_iff_nextEps_le _ η) hb, nextEps_eps]
    simp only [Nat.cast_succ,mul_add,mul_one]
    congr 1
    simp only [add_assoc,one_add_of_omega0_le hpow]

theorem dyadic_extra (m : ℕ) : m + 2 ≤ 2 ^ (m+1) :=
  Nat.lt_two_pow_self (n := m+1)

theorem nextEps_lt_of_lt_eps_limit {a θ : O} (hθ : IsSuccLimit θ)
    (ha : a < ε_ θ) : nextEps a < θ := by
  by_contra! h
  have hnormal := isNormal_veblen (1 : O)
  have hm := (hnormal.lt_iff_exists_lt hθ).1 ha
  obtain ⟨r,hr,har⟩ := hm
  exact hr.not_ge (h.trans ((lt_eps_iff_nextEps_le _ _).1 har))

theorem epsCut {a b θ : O} (hθ : θ ≠ 0) (ha : a < ε_ (b + ω^θ)) :
    nextEps a < b + ω^θ :=
  nextEps_lt_of_lt_eps_limit (isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 hθ)) ha

theorem cost_nxt_spare (a : NF) (h : a ≠ .nil) : cost a.nxt + 1 ≤ cost a := by
  cases a with
  | nil => exact (h rfl).elim
  | eps i r =>
    simp only [NF.nxt,cost]
    have := cost_add1_one i
    omega
  | pow e r =>
    simp only [NF.nxt,cost]
    have := cost_nxt e
    omega

/-- A finite index for every successor-index J interpolation, not just J1 or J2. -/
theorem iter_bound (b : O) (l a : NF) (hl : l.Norm) (ha : a.Norm) (m : ℕ)
    (hm : cost a ≤ m) (hlt : a.val < J (l.val+1) b) :
    a.val < (J l.val)^[2^(m+1)] b := by
  by_cases h0 : l = .nil
  · subst l
    simp only [NF.val,zero_add] at hlt ⊢
    rw [J_one_eq_eps_nextEps] at hlt
    exact (iter_zero_bound b a ha hlt).trans_le
      (J_iter_mono 0 b ((Nat.add_le_add_right hm 2).trans (dyadic_extra m)))
  · by_cases h1 : l = NF.one
    · subst l
      simp only [NF.val_one] at hlt ⊢
      have hclosed := J_one_add_eq_of_least (fun η => lt_eps_iff_nextEps_le b η)
        (le_rfl : (1:O) ≤ 1)
      rw [hclosed,opow_one] at hlt
      have hh := epsCut (b := nextEps b) (θ := 1) one_ne_zero (by simpa using hlt)
      have hh' : a.nxt.val < nextEps b + ω^((0:O)+1) := by
        rw [NF.val_nxt a ha]
        simpa using hh
      have hb := boundedCut a.nxt hh'
      simp only [opow_zero,one_mul] at hb
      have hs : cost a.nxt ≤ m + 1 := (cost_nxt a).trans (hm.trans (Nat.le_succ _))
      calc
        a.val < ε_ (nextEps b + ((m+1 : ℕ) : O)) := by
          apply (lt_eps_iff_nextEps_le _ _).2
          rw [←NF.val_nxt a ha]
          exact hb.trans (add_le_add le_rfl (by exact_mod_cast hs))
        _ = (J 1)^[m+2] b := (iter_one_form b (m+1)).symm
        _ ≤ (J 1)^[2^(m+1)] b := J_iter_mono _ _ (dyadic_extra m)
    · obtain ⟨_,hβ,heq⟩ := NF.dropOne_spec l hl h0 h1
      let β := l.dropOne.val
      change 1 ≤ β at hβ
      change l.val = 1+β at heq
      rw [heq,add_assoc,J_one_add_eq_of_least
        (fun η => lt_eps_iff_nextEps_le b η) (hβ.trans le_self_add)] at hlt
      have hne : β+1 ≠ 0 := ne_of_gt (zero_le.trans_lt (lt_add_one β))
      have hlow := epsCut hne hlt
      rw [←NF.val_nxt a ha] at hlow
      have hb := boundedCut a.nxt hlow
      have hs : cost a.nxt ≤ m + 2 :=
        (cost_nxt a).trans (hm.trans (Nat.le_add_right _ _))
      rw [heq]
      calc
        a.val < ε_ (nextEps b + ω^β * ((m+2 : ℕ) : O)) := by
          apply (lt_eps_iff_nextEps_le _ _).2
          rw [←NF.val_nxt a ha]
          exact hb.trans (add_le_add le_rfl (mul_le_mul_right (by exact_mod_cast hs) _))
        _ = (J (1+β))^[m+2] b := (iter_high_form b β hβ (m+1)).symm
        _ ≤ (J (1+β))^[2^(m+1)] b := J_iter_mono _ _ (dyadic_extra m)

theorem one_add_le_add_one (β : O) : 1+β ≤ β+1 := by
  by_cases h : ω ≤ β
  · rw [one_add_of_omega0_le h]; exact le_self_add
  · obtain ⟨n,rfl⟩ := lt_omega0.1 (not_le.1 h)
    rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_add,Nat.add_comm]

theorem t_pos {u : U} (hu : u ≠ .nil) : 0 < u.t := by
  cases u with
  | nil => exact (hu rfl).elim
  | child i k => exact (opow_pos _ omega0_pos).trans_le le_add_self
  | unit i l => exact zero_le.trans_lt (lt_J _ _)

theorem eps_isSuccLimit (θ : O) : IsSuccLimit (ε_ θ) := by
  rw [←omega0_opow_epsilon θ]
  exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos θ).ne'

/-- This limit classification is direct; it does not use the existence
of the ordinal supremum of U.E or extract a witness from it. -/
theorem t_isSuccLimit {u : U} (hu : U.Lim u) : IsSuccLimit u.t := by
  cases u with
  | nil => exact hu.elim
  | child i k =>
    exact isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 (t_pos hu.1).ne')
  | unit i l =>
    have he := evalU_spec l
    change IsSuccLimit (J l.t i.t)
    by_cases heq : evalU l = NF.one
    · rw [←he.2,heq,NF.val_one,J_one_eq_eps_nextEps]
      exact eps_isSuccLimit _
    · have hnil : evalU l ≠ .nil := by
        rintro hn
        have hz := he.2
        rw [hn,NF.val] at hz
        exact (t_pos hu.1).ne' hz.symm
      obtain ⟨_,hβ,hEq⟩ := NF.dropOne_spec (evalU l) he.1 hnil heq
      rw [←he.2,hEq,J_one_add_eq_of_least (fun η => lt_eps_iff_nextEps_le i.t η) hβ]
      exact eps_isSuccLimit _

theorem norm_term : ∀ (a : NF), a.Norm → ∀ e ∈ terms a, e.Norm
  | .nil, _, e, h => by simp [terms] at h
  | .eps i r, ha, e, h => by
    rcases List.mem_cons.1 h with rfl|h
    · exact ⟨ha.1,trivial,by simp [NF.hv]⟩
    · exact norm_term r ha.2.1 e h
  | .pow e r, ha, q, h => by
    rcases List.mem_cons.1 h with rfl|h
    · exact ha.1
    · exact norm_term r ha.2.1 q h

/-- Every actual U.E expansion beyond a single syntax-size threshold
strictly exceeds a given code below the limit value. The induction is on
the source forest; the same m is passed to every nested gate. -/
theorem E_strict_cofinal_bounded (u : U) : u.Lim → ∀ (a : NF) (m : ℕ),
    a.Norm → 1 ≤ m → cost a ≤ m → a.val < u.t → a.val < (U.E (m+1) u).t := by
  induction u with
  | nil => intro h; exact h.elim
  | child i k _ ih =>
    intro h a m ha hm hn hlt
    rcases U.leaf_or_lim h.1 h.2 with ⟨c,rfl⟩ | hk
    · have ht : a.val < i.t + ω^(c.t+1) := by simpa [U.t] using hlt
      have hlow := boundedCut a ht
      have hcast : ((cost a : ℕ) : O) < ((2^(m+1) : ℕ) : O) := by
        exact_mod_cast hn.trans_lt (by have := dyadic_extra m; omega)
      change a.val < (U.rep (2^(m+1)) i c).t
      rw [U.t_rep]
      exact hlow.trans_lt ((add_lt_add_iff_left _).2
        (mul_lt_mul_of_pos_left hcast (opow_pos _ omega0_pos)))
    · rw [U.E_child_of_lim _ i hk]
      change a.val < i.t + ω^(U.E (m+1) k).t
      exact transferCut a hlt fun q hq hlt' =>
        ih hk q m (norm_term _ ha _ hq) hm ((cost_term a q hq).trans hn) hlt'
  | unit i l _ ih =>
    intro h a m ha hm hn hlt
    rcases U.leaf_or_lim h.1 h.2 with ⟨c,rfl⟩ | hl
    · have he := evalU_spec c
      have ht : a.val < J ((evalU c).val+1) i.t := by simpa [he.2,U.t] using hlt
      change a.val < (U.repUnit (2^(m+1)) i c).t
      rw [U.t_repUnit,←he.2]
      exact iter_bound i.t _ a he.1 ha m hn ht
    · rw [U.E_unit_of_lim _ i hl]
      change a.val < J (U.E (m+1) l).t i.t
      by_cases hzero : a = .nil
      · subst a; exact zero_le.trans_lt (lt_J _ _)
      · have hlim := t_isSuccLimit hl
        have hw := omega0_le_of_isSuccLimit hlim
        have h1 : 1 ≤ l.t := one_lt_omega0.le.trans hw
        have hlt' : a.val < ε_ (nextEps i.t + ω^l.t) := by
          change a.val < J l.t i.t at hlt
          rw [←one_add_of_omega0_le hw,
            J_one_add_eq_of_least (fun η => lt_eps_iff_nextEps_le i.t η) h1] at hlt
          exact hlt
        have key : a.nxt.val < nextEps i.t + ω^l.t := by
          rw [NF.val_nxt a ha]
          exact epsCut (ne_of_gt (one_pos.trans_le h1)) hlt'
        let w := evalU (U.E (m+1) l)
        have hwv : w.val = (U.E (m+1) l).t := (evalU_spec _).2
        have hwn : w.Norm := (evalU_spec _).1
        have hw1 : 1 < w.val := by
          rw [hwv,←NF.val_one]
          apply ih hl NF.one m NF.norm_one hm (by simpa [NF.one,cost] using hm)
          rw [NF.val_one]
          exact one_lt_omega0.trans_le hw
        have hw0 : w ≠ .nil := by
          rintro e; rw [e,NF.val] at hw1; exact hw1.not_ge zero_le
        have hwone : w ≠ NF.one := by
          rintro e; rw [e,NF.val_one] at hw1; exact hw1.false
        obtain ⟨_,hβ,he⟩ := NF.dropOne_spec w hwn hw0 hwone
        have he' : (U.E (m+1) l).t = 1 + w.dropOne.val := hwv.symm.trans he
        rw [he',J_one_add_eq_of_least (fun η => lt_eps_iff_nextEps_le i.t η) hβ]
        apply (lt_eps_iff_nextEps_le _ _).2
        rw [←NF.val_nxt a ha]
        apply le_of_lt (transferCut a.nxt key ?_)
        intro e heM hel
        have hen := norm_term a.nxt ((NF.nxt_spec a ha).1) e heM
        have had := NF.add1_spec NF.one NF.norm_one NF.isTerm_one e hen
        have hd : (e.add1 NF.one).val < l.t := by
          rw [had.2.1,NF.val_one,←Order.succ_eq_add_one]
          exact hlim.succ_lt hel
        have hcost : cost (e.add1 NF.one) ≤ m :=
          (cost_add1_one e).trans (((Nat.add_le_add_right (cost_term _ _ heM) 1).trans
            (cost_nxt_spare _ hzero)).trans hn)
        have hh := ih hl _ m had.1 hm hcost hd
        rw [had.2.1,NF.val_one,he'] at hh
        have hle := hh.trans_le (one_add_le_add_one w.dropOne.val)
        exact lt_of_not_ge fun hbad => hle.not_ge (add_le_add hbad le_rfl)

/-- Bound for the actual executable E call chosen directly from a written code. -/
def chooseIndex (a : NF) : ℕ := max 1 (cost a)

theorem executable_cofinal (u : U) (hu : u.Lim) (a : NF) (ha : a.Norm)
    (hlt : NF.cmp a (evalU u) = .lt) :
    NF.cmp a (evalU (U.E (chooseIndex a+1) u)) = .lt := by
  have ho := evalU_spec u
  have hE := evalU_spec (U.E (chooseIndex a+1) u)
  rw [NF.cmp_lt_iff ha ho.1,ho.2] at hlt
  rw [NF.cmp_lt_iff ha hE.1,hE.2]
  exact E_strict_cofinal_bounded u hu a _ ha (le_max_left ..) (le_max_right ..) hlt

/-- Apply either successor deletion (index zero) or the chosen limit
expansion. Transient inputs are deliberately outside this interface. -/
def nextStable (u : U) (a : NF) : ℕ × U :=
  match u with
  | .nil => (0,.nil)
  | .child i .nil => (0,i)
  | .child i (.child j k) =>
    (chooseIndex a,U.E (chooseIndex a+1) (.child i (.child j k)))
  | .child i (.unit j l) =>
    (chooseIndex a,U.E (chooseIndex a+1) (.child i (.unit j l)))
  | .unit i l => (chooseIndex a,U.E (chooseIndex a+1) (.unit i l))

theorem nextStable_spec (u : U) (a : NF) (hu : u.steps = 0) (ha : a.Norm)
    (hlt : NF.cmp a (evalU u) = .lt) :
    (nextStable u a).1 ≤ chooseIndex a ∧
    NF.cmp (evalU (nextStable u a).2) a ≠ .lt := by
  have hval : a.val < u.t :=
    (evalU_spec u).2 ▸ (NF.cmp_lt_iff ha (evalU_spec u).1).1 hlt
  have step (v : U) (h : a.val ≤ v.t) : NF.cmp (evalU v) a ≠ .lt := by
    intro hc
    rw [NF.cmp_lt_iff (evalU_spec v).1 ha,(evalU_spec v).2] at hc
    exact hc.not_ge h
  have lim (hl : u.Lim) : NF.cmp (evalU (U.E (chooseIndex a+1) u)) a ≠ .lt :=
    step _ (E_strict_cofinal_bounded u hl a _ ha (le_max_left ..) (le_max_right ..) hval).le
  cases u with
  | nil => exact (not_lt_zero hval).elim
  | child i k =>
    cases k with
    | nil =>
      have ho : a.val < i.t+1 := by simpa [U.t] using hval
      exact ⟨zero_le,step i (Order.lt_add_one_iff.1 ho)⟩
    | child j k => exact ⟨le_rfl,lim ⟨by simp,hu⟩⟩
    | unit j l => exact ⟨le_rfl,lim ⟨by simp,hu⟩⟩
  | unit i l =>
    by_cases he : l = .nil
    · subst l; simp [U.steps] at hu
    · have hls : l.steps = 0 := (U.steps_unit_of_ne he).symm.trans hu
      exact ⟨le_rfl,lim ⟨he,hls⟩⟩

end LogicUnity.CrossRepo.UnitForestCofinalBound

#print axioms LogicUnity.CrossRepo.UnitForestCofinalBound.t_isSuccLimit
#print axioms LogicUnity.CrossRepo.UnitForestCofinalBound.cost_nxt_spare
#print axioms LogicUnity.CrossRepo.UnitForestCofinalBound.transferCut
#print axioms LogicUnity.CrossRepo.UnitForestCofinalBound.iter_bound
#print axioms LogicUnity.CrossRepo.UnitForestCofinalBound.E_strict_cofinal_bounded
#print axioms LogicUnity.CrossRepo.UnitForestCofinalBound.executable_cofinal

#print axioms LogicUnity.CrossRepo.UnitForestCofinalBound.nextStable_spec

