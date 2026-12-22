import LogicUnity.CrossRepo.DotWilkenMixedLeadingTail

/-! A single native width and terminal-room theorem for all finite aligned
wall lengths. The extra cell for a nonzero residue is only finite-tail padding. -/
namespace LogicUnity.CrossRepo.DotWilkenMixedLeadingWidth
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion
open DotWilkenMixedLeadingTail
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapRaw
open DotWilkenCubeOuterTail (tailGrid tailExp)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenCubeOuterCaps (logend_pos_of_limit)
open DotWilkenBridgeNoAlignedTerminalLimit (terminal_limit_no_successor_grid)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 8000000

def widthIndex (p : O) (m : ℕ) (ρ r : O) : O :=
  p+(if r < ω then (m:O)+(if 0 < ρ then 1 else 0) else 0)+r

def widthResid (ρ r : O) : O := if r=0 then ρ else logend r

theorem width_index_succ (p : O) (m : ℕ) (ρ r : O) :
    widthIndex p m ρ (r+1)=widthIndex p m ρ r+1 := by
  unfold widthIndex
  have H : r+1 < ω ↔ r < ω := ⟨fun L=>(lt_add_one r).trans L,
    fun L=>Ordinal.isSuccLimit_omega0.add_one_lt L⟩
  simp only [if_congr H rfl rfl,add_assoc]

theorem tail_at_finite_wall {a p ρ r : O} (E : IsEps a) (G : ackExp a ≤ p)
    (PN : p < nextEps a) (m : ℕ) (RA : ρ < a) (R : r < a) (L : IsSuccLimit r)
    (B : relativeWallIndex a (a*p)=a*(p+↑(m+1))+ρ) :
    relativeWallIndex a (a*(p+r))=a*(p+r)+logend r := by
  obtain ⟨v,V⟩ := exists_add_of_le G
  have VN : v < nextEps a := le_add_self.trans_lt (V.symm.trans_lt PN)
  have Start : relativeWallIndex a (tailGrid a v) ≤ tailGrid a v+a*(↑(m+2):O) := by
    change relativeWallIndex a (a*(ackExp a+v)) ≤ a*(ackExp a+v)+a*(↑(m+2):O)
    have C : (↑(m+2):O)=↑(m+1)+1 := Nat.cast_succ (m+1)
    rw [←V,B,C,←mul_add,←add_assoc,mul_add_one]
    exact (add_le_add_iff_left _).2 RA.le
  obtain ⟨β,Z,_,_,_,W,_⟩ := finite_tail_limit_grid E (n:=m+2) (by omega) VN Start R L
  simpa only [tailGrid,tailExp,←add_assoc,←V,Z] using W

theorem width_base_nonterminal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a p ρ : O} (AA : a < A) (E : IsEps a) (L : IsSuccLimit p) (m : ℕ) (RA : ρ < a)
    (B : relativeWallIndex a (a*p)=a*(p+↑(m+1))+ρ) (Q : (ω:O)^p < muVal R a) :
    powerCap R a p=a*(widthIndex p m ρ 0+1) := by
  obtain ⟨X,Y⟩ := nonterminal_limit_cap_exact hR AA E L Q
  rcases eq_zero_or_pos ρ with rfl|Z
  · have J : ∃ j,relativeWallIndex a (a*p)=a*(j+1) := ⟨p+m,by rw [B,add_zero,Nat.cast_succ,add_assoc]⟩
    rw [X J,B,widthIndex,if_pos omega0_pos,if_neg (lt_irrefl _),add_zero,add_zero,add_zero,
      Nat.cast_succ,add_assoc]
  · have J : ¬∃ j,relativeWallIndex a (a*p)=a*(j+1) := by
      rintro ⟨j,J⟩
      have F : (a*(p+↑(m+1))+ρ)%a=0 := by rw [←B,J,mul_mod]
      rw [mul_add_mod_self,Ordinal.mod_eq_of_lt RA] at F
      exact Z.ne' F
    rw [Y J,B,add_assoc,(principal_of_eps E).add_eq_right RA,widthIndex,if_pos omega0_pos,if_pos Z,add_zero,
      mul_add_one a (p+((m:O)+1)),Nat.cast_succ]

theorem finite_cell_nonterminal {R : Rows} (hR : presents (· ≤ 2) false R)
    {a p ρ : O} (AA : a < A) (E : IsEps a) (G : ackExp a ≤ p) (PN : p < nextEps a)
    (L : IsSuccLimit p) (m : ℕ) (RA : ρ < a)
    (B : relativeWallIndex a (a*p)=a*(p+↑(m+1))+ρ) :
    ∀ r < a,(ω:O)^(p+r) < muVal R a→powerCap R a (p+r)=a*(widthIndex p m ρ r+1) := by
  intro r
  induction r using Ordinal.lt_wf.induction with
  | h r IH =>
    intro RA' Q
    rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨s,rfl⟩|K
    · simp only [add_zero] at Q ⊢
      exact width_base_nonterminal hR AA E L m RA B Q
    · rw [Order.succ_eq_add_one,←add_assoc] at Q
      rw [Order.succ_eq_add_one,←add_assoc,width_index_succ]
      have U := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (p+s))).trans Q
      rw [powerCap_succ hR AA E Q,IH s (Order.lt_succ s) ((Order.lt_succ s).trans RA') U,
        mul_add_one a (widthIndex p m ρ s+1)]
    · obtain ⟨_,Y⟩ := nonterminal_limit_cap_exact hR AA E (isSuccLimit_add _ K) Q
      have RW := tail_at_finite_wall E G PN m RA RA' K B
      have BP := (Wilken2021.logend_le_self r).trans_lt RA'
      have No : ¬∃ j,relativeWallIndex a (a*(p+r))=a*(j+1) := by
        rintro ⟨j,J⟩
        have F : (a*(p+r)+logend r)%a=0 := by rw [←RW,J,mul_mod]
        rw [mul_add_mod_self,Ordinal.mod_eq_of_lt BP] at F
        exact (logend_pos_of_limit K).ne' F
      rw [Y No,RW,add_assoc,(principal_of_eps E).add_eq_right BP,widthIndex,
        if_neg (omega0_le_of_isSuccLimit K).not_gt,add_zero,mul_add_one]

theorem finite_cell_terminal_bounds {R : Rows} (hR : presents (· ≤ 2) false R)
    {a p ρ r : O} (AA : a < A) (E : IsEps a) (G : ackExp a ≤ p) (PN : p < nextEps a)
    (L : IsSuccLimit p) (m : ℕ) (RA : ρ < a)
    (B : relativeWallIndex a (a*p)=a*(p+↑(m+1))+ρ) (RB : r < a)
    (Q : muVal R a=(ω:O)^(p+r)) :
    a*widthIndex p m ρ r+widthResid ρ r ≤ terminalCap R a (p+r) ∧
      terminalCap R a (p+r) < a*(widthIndex p m ρ r+1) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit r with rfl|⟨s,rfl⟩|K
  · simp only [add_zero] at Q ⊢
    obtain ⟨w,W,Lo,Hi⟩ := terminal_limit_root_wall hR AA E L Q.symm
    rcases eq_zero_or_pos ρ with rfl|Z
    · exact ((terminal_limit_no_successor_grid hR AA E L Q.symm)
        ⟨p+m,by rw [B,add_zero,Nat.cast_succ,add_assoc]⟩).elim
    · rw [widthIndex,if_pos omega0_pos,if_pos Z,add_zero,widthResid,if_pos rfl]
      rw [W,B,Nat.cast_succ] at Lo Hi
      rw [add_assoc,(principal_of_eps E).add_eq_right RA,←mul_add_one] at Hi
      exact ⟨Lo,Hi⟩
  · rw [Order.succ_eq_add_one,←add_assoc] at Q
    rw [Order.succ_eq_add_one,←add_assoc,width_index_succ,widthResid,if_neg (show s+1≠(0:O) from (lt_add_one s).bot_lt.ne'),
      finite_logend_add_one,add_zero]
    have U := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_eq Q.symm
    obtain ⟨w,W,H⟩ := terminal_succ_cap hR AA E Q.symm
    rw [H,finite_cell_nonterminal hR AA E G PN L m RA B s ((Order.lt_succ s).trans RB) U,
      mul_add_one a (widthIndex p m ρ s+1)]
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 W⟩
  · obtain ⟨w,W,Lo,Hi⟩ := terminal_limit_root_wall hR AA E (isSuccLimit_add _ K) Q.symm
    rw [W,tail_at_finite_wall E G PN m RA RB K B] at Lo Hi
    rw [widthResid,if_neg K.pos.ne',widthIndex,if_neg (omega0_le_of_isSuccLimit K).not_gt,
      add_zero,mul_add_one]
    rw [add_assoc,(principal_of_eps E).add_eq_right ((Wilken2021.logend_le_self r).trans_lt RB)] at Hi
    exact ⟨Lo,Hi⟩

#print axioms finite_cell_nonterminal
#print axioms finite_cell_terminal_bounds
end
end LogicUnity.CrossRepo.DotWilkenMixedLeadingWidth
