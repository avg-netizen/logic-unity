import LogicUnity.CrossRepo.WideNextLimit
import LogicUnity.Lanes.AstraA6.BlockGainSteps

/-! An ordinal lower bound, conditional only on rank existence.
Each old word has an actual child of the ordinary root at 4;
over a ranked prefix that child supplies at least omega. -/
namespace LogicUnity.CrossRepo.WideRankLower

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionSecond WideAlternatingRun
open LogicUnity.CrossRepo.WideArchive WideNormalizationTrace

private abbrev O := Ordinal.{0}

private theorem header_base : base<+:header :=
  (List.prefix_append ..).trans (List.prefix_append ..)

private theorem word_seed_bound : BlockRowsBounded (header++word) := by
  intro i hi
  simp [header,root3,base,word] at hi
  interval_cases i <;>
    simp [header,root3,base,word,BlockRowBounded,nodeRow,wideRequest,suitable]

private theorem header_bound : BlockRowsBounded header :=
  blockRowsBounded_prefix word_seed_bound (List.prefix_append ..)

theorem repeat_bound (k : ℕ) : BlockRowsBounded (header++repeatWord k) :=
  blockRowsBounded_blocks (h:=5) (by decide)
    (B:=word) (by decide) word_bound header_bound word_seed_bound k

private theorem before_stable (k : ℕ) : Stable (header++repeatWord k) :=
  stable_even_suffix header_stable (repeatWord_even k)

private theorem before_base (k : ℕ) : base<+:header++repeatWord k :=
  header_base.trans (List.prefix_append ..)

private theorem before_local (k : ℕ) : LocallyStable (header++repeatWord k) := by
  have hs := before_stable k
  have bd := blockRowsBounded_addresses (repeat_bound k)
  obtain ⟨R,e⟩ := before_base k
  rw [←e] at hs bd ⊢
  exact locally_of_stable hs bd

def childCut (k : ℕ) : Pat :=
  (header++repeatWord k)++[nodeRow 4 (5+3*k)]

theorem child_gain {k : ℕ} {β α : O}
    (before : HasRankRaw (header++repeatWord k) β)
    (rank : HasRankRaw (childCut k) α) : β+ω≤α := by
  have h := gain_over_ordinary_root (U:=root3) (D:=repeatWord k) (a:=4) (β:=β) (α:=α)
    (List.prefix_append ..) (by decide)
  have eq : root3++([nodeRow 0 4]++repeatWord k)=header++repeatWord k := by simp [header,List.append_assoc]
  have hd : (header++repeatWord k).length+1=5+3*k := by simp [header,root3,base,repeatWord_length]; omega
  dsimp only at h
  rw [eq,hd] at h
  exact h (before_local k) (repeat_bound k) before rank

theorem childCut_stable (k : ℕ) : Stable (childCut k) :=
  stable_even_suffix (before_stable k) (by simp [nodeRow,suitable])

theorem childCut_below_body (k : ℕ) : childCut k<+:header++body k := by
  refine ⟨[([2,3,4,5+3*k,6+3*k,7+3*k],2)],?_⟩
  simp [childCut,body,List.append_assoc]

theorem childCut_below_next (k : ℕ) : childCut k<+:header++repeatWord (k+1) := by
  rw [repeatWord_succ,←List.append_assoc]
  exact (childCut_below_body k).trans (List.prefix_append ..)

private theorem width_ge {k : ℕ} : 2≤(header++repeatWord k).length := (before_base k).length_le

private theorem child_ge (k : ℕ) : 2≤(childCut k).length :=
  ((before_base k).trans (List.prefix_append ..)).length_le

theorem rank_words_lower : ∀ (k : ℕ) {α : O}, HasRankRaw (header++repeatWord k) α → ω*k≤α
  | 0,_,_ => by simp
  | k+1,α,rank => by
    obtain ⟨γ,hγα,rg⟩ := below_prefix (childCut_stable k) (child_ge k) (childCut_below_next k) rank
    obtain ⟨β,_,rb⟩ := below_prefix (before_stable k) width_ge
      (show (header++repeatWord k)<+:childCut k from List.prefix_append ..) rg
    have lower := rank_words_lower k rb
    rw [Nat.cast_succ,mul_add_one]
    exact (add_le_add lower le_rfl).trans ((child_gain rb rg).trans hγα)

theorem rank_body_lower {k : ℕ} {α : O} (rank : HasRankRaw (header++body k) α) :
    ω*(k+1:ℕ)≤α := by
  obtain ⟨γ,hγα,rg⟩ := below_prefix (childCut_stable k) (child_ge k) (childCut_below_body k) rank
  obtain ⟨β,_,rb⟩ := below_prefix (before_stable k) width_ge
    (show (header++repeatWord k)<+:childCut k from List.prefix_append ..) rg
  have lower := rank_words_lower k rb
  rw [Nat.cast_add,Nat.cast_one,mul_add_one]
  exact (add_le_add lower le_rfl).trans ((child_gain rb rg).trans hγα)

theorem seed_lower_omega_sq {α : O} (rank : HasRankRaw seed α) : ω^2≤α := by
  have wide (m : ℕ) : ω*(2^(m+1):ℕ)≤α := by
    let k := 2^(m+1)-1
    have E := WideCompletionSecond.E_after_index m
    obtain ⟨β,hβα,rb⟩ := below_E m candidate_is_limit E rank
    have tr := candidate_early_run k
    have rp : k+1=2^(m+1) := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))
    have rc := tr.rank_iff.mp rb
    have h0 : (header++body k)<+:(firstSite k).preRows := List.prefix_append ..
    have pf := h0.trans (preRows_prefix_final k (firstSite k))
    have st : Stable (header++body k) := by
      have h : Stable (header++repeatWord k) := before_stable k
      rw [body,←List.append_assoc]
      exact stable_even_suffix h (by
        intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl <;> simp [nodeRow,suitable])
    have sz : 2≤(header++body k).length := (header_base.trans (List.prefix_append ..)).length_le
    obtain ⟨χ,hχ,rχ⟩ := below_prefix st sz pf rc
    have lb := rank_body_lower rχ
    rw [rp] at lb
    exact lb.trans (hχ.trans hβα)
  rw [pow_two,←iSup_mul_natCast]
  apply Ordinal.iSup_le
  intro n
  have h : n≤2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1); omega
  exact (mul_le_mul_right (by exact_mod_cast h) _).trans (wide n)

theorem owner_chart (k : ℕ) :
    OwnerChildren 4 k ([nodeRow 0 4]++repeatWord k) := by
  induction k with
  | zero => exact .root _
  | succ k ih =>
    rw [repeatWord_succ,body]
    have h := OwnerChildren.child ih [([2,3,4,5+3*k,6+3*k,7+3*k],2),wideRequest (7+3*k)]
    have place : 4+([nodeRow 0 4]++repeatWord k).length=5+3*k := by
      simp [repeatWord_length]
      omega
    rw [place] at h
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h

theorem child_power_gain {k : ℕ} {β α : O}
    (before : HasRankRaw (header++repeatWord k) β)
    (rank : HasRankRaw (childCut k) α) : β+ω^(k+1:ℕ)≤α := by
  have h := gain_owner_children k (owner_chart k) (U:=root3) (β:=β) (α:=α)
    (List.prefix_append ..) (by decide)
  have eq : root3++([nodeRow 0 4]++repeatWord k)=header++repeatWord k := by
    simp [header,List.append_assoc]
  have pos : (header++repeatWord k).length+1=5+3*k := by
    simp [header,root3,base,repeatWord_length]
    omega
  rw [eq,pos] at h
  exact h (before_local k) (repeat_bound k) before rank

theorem rank_body_power {k : ℕ} {α : O} (rank : HasRankRaw (header++body k) α) :
    ω^(k+1:ℕ)≤α := by
  obtain ⟨γ,hγα,rg⟩ := below_prefix (childCut_stable k) (child_ge k) (childCut_below_body k) rank
  obtain ⟨β,_,rb⟩ := below_prefix (before_stable k) width_ge
    (show (header++repeatWord k)<+:childCut k from List.prefix_append ..) rg
  exact (le_add_left le_rfl).trans ((child_power_gain rb rg).trans hγα)

theorem seed_lower_omega_omega {α : O} (rank : HasRankRaw seed α) : ω^ω≤α := by
  have wide (m : ℕ) : ω^(2^(m+1):ℕ)≤α := by
    let k := 2^(m+1)-1
    obtain ⟨β,hβα,rb⟩ := below_E m candidate_is_limit (WideCompletionSecond.E_after_index m) rank
    have tr := candidate_early_run k
    have rp : k+1=2^(m+1) := Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))
    have rc := tr.rank_iff.mp rb
    have h0 : (header++body k)<+:(firstSite k).preRows := List.prefix_append ..
    have pf := h0.trans (preRows_prefix_final k (firstSite k))
    have st : Stable (header++body k) := by
      have h : Stable (header++repeatWord k) := before_stable k
      rw [body,←List.append_assoc]
      exact stable_even_suffix h (by
        intro r hr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with rfl|rfl <;> simp [nodeRow,suitable])
    have sz : 2≤(header++body k).length := (header_base.trans (List.prefix_append ..)).length_le
    obtain ⟨χ,hχ,rχ⟩ := below_prefix st sz pf rc
    have lb := rank_body_power rχ
    rw [rp] at lb
    exact lb.trans (hχ.trans hβα)
  have eo : (⨆ n : ℕ,(ω:O)^(n:O))=(ω:O)^ω := by
    rw [←(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,iSup_natCast]
  rw [←eo]
  apply Ordinal.iSup_le
  intro n
  have nn : n≤2^(n+1) := by have := Nat.lt_two_pow_self (n:=n+1); omega
  have nn' : (n:O)≤((2^(n+1):ℕ):O) := by exact_mod_cast nn
  have op := (isNormal_opow one_lt_omega0).monotone nn'
  have w : (ω:O)^((2^(n+1):ℕ):O)≤α := by
    rw [opow_natCast]
    exact wide n
  exact op.trans w

end LogicUnity.CrossRepo.WideRankLower

#print axioms LogicUnity.CrossRepo.WideRankLower.seed_lower_omega_omega

#print axioms LogicUnity.CrossRepo.WideRankLower.seed_lower_omega_sq
