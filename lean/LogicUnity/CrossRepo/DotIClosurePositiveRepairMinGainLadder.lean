import LogicUnity.CrossRepo.DotIClosurePositiveRepairMinGain

namespace LogicUnity.CrossRepo.DotIClosurePositiveRepair
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut ImageCoreSignedRestart
open DotIClosureRelativeReach DotIClosureSignedSplice DotIClosureTerminalGame DotIClosureLinked
open Filter
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg:Reg Ω)
variable {p q r a b x y z d:Ω} {P Q:List (Ω×Ω)}
variable {l n:ℕ} {W:List Ω}

theorem paired_take_left : (pairedProper P []).take P.length=P.map Prod.fst := by
  simp [pairedProper,List.take_append_of_le_length]

theorem run_next_local (v:Ω) (n:ℕ) :
    run reg v (n+1)=stepUp reg (run reg v n) := by
  unfold run
  rw [Function.iterate_succ_apply']

/-- For a genuine noncore terminal gain with a cover strictly
above the first left crest, all literal finite successor
continuations are simultaneous losses at the lower roof.
Every one of their Basic clauses nevertheless holds there.
In particular no bounded or unbounded iteration of the
minimum request finds the real failure. -/
theorem minimum_ladder_all_losing (wide:3≤P.length) (h v:Ω×Ω)
    (head:P.head?=some h) (last:P.getLast?=some v)
    (N:¬PosCoreI h.1) (Br:reachBound reg h.1≤r) (rq:r≤q)
    (source:Fact (pairedProper P []++[q]) P.length)
    (negative:¬Fact (pairedProper P []++[r]) P.length)
    (C:PosCovers (crest reg v.1) r) :
    ∀ n,let Q:=minLadder reg P v n
      Fact (pairedProper Q []++[q]) Q.length∧
      ¬Fact (pairedProper Q []++[r]) Q.length∧
      Basic (BelowR Fact r) r (pairedProper Q []++[r]) Q.length := by
  have basic (n:ℕ) (T:Fact (pairedProper (minLadder reg P v n) []++[q])
      (minLadder reg P v n).length) :
      Basic (BelowR Fact r) r (pairedProper (minLadder reg P v n) []++[r])
      (minLadder reg P v n).length := by
    let Q:=minLadder reg P v n
    have len:Q.length=P.length+n:=by simp [Q,minLadder_len]
    have hQ:Q.head?=some h:=minLadder_head reg h v head
    have hd:(pairedProper Q []).head?=some h.1:=paired_head hQ
    have hd':(pairedProper Q []++[q]).head?=some h.1:=by
      obtain ⟨tl,e⟩:=List.head?_eq_some_iff.mp hd
      rw [e];simp
    have lo:∀ z∈pairedProper Q [],z<r:=by
      intro z hz
      have L:Q.length+2≤(pairedProper Q []++[q]).length:=by simp [paired_empty_length];omega
      exact (((global_reach_iff reg N).mp (fact_head_reach T L hd'
        (by rwa [List.dropLast_concat]))).2).trans_le Br
    have ll:∀ z∈(pairedProper Q []).take Q.length,z<crest reg v.1:=by
      rw [paired_take_left]
      exact minLadder_left_crest reg v last source
    apply basic_lower_targets (fact_unfold (by simp) T).1
      (targets_from_left (paired_empty_length (P:=Q)) (by omega : 0<Q.length) ll) ?_ C rq lo
    intro e L
    rw [paired_empty_length] at L
    omega
  intro n
  induction n with
  | zero=>
    have eq:minLadder reg P v 0=P:=by simp [minLadder]
    exact ⟨eq.symm ▸ source,eq.symm ▸ negative,basic 0 (eq.symm ▸ source)⟩
  | succ n ih=>
    let Q:=minLadder reg P v n
    let u:Ω×Ω:=(run reg v.1 n,run reg v.2 n)
    have len:Q.length=P.length+n:=minLadder_len reg v
    have head':Q.head?=some h:=minLadder_head reg h v head
    have last':Q.getLast?=some u:=minLadder_last reg v last
    have K:=minimum_terminal_gain_step reg (by omega : 3≤Q.length)
      h u head' last' N Br rq ih.1 ih.2.2 ih.2.1
    have e:minLadder reg P v (n+1)=Q++[(stepUp reg u.1,stepUp reg u.2)]:=by
      rw [minLadder_succ,run_next_local,run_next_local]
    have T:Fact (pairedProper (minLadder reg P v (n+1)) []++[q])
        (minLadder reg P v (n+1)).length:=by
      rw [e];simpa using K.1
    have L:¬Fact (pairedProper (minLadder reg P v (n+1)) []++[r])
        (minLadder reg P v (n+1)).length:=by
      rw [e];simpa using K.2
    exact ⟨T,L,basic (n+1) T⟩

/-- Uniform COFINAL version: arbitrarily high single roofs
witness the ENTIRE infinite forced ladder, with every Basic
true and every full child false. If the first left crest's
positive stage is below the gain limit, this is the exact
mechanism a terminal gain must exhibit. -/
theorem cofinal_gain_minimum_ladder (wide:3≤P.length) (h v:Ω×Ω)
    (head:P.head?=some h) (last:P.getLast?=some v)
    (N:¬PosCoreI h.1) (BD:reachBound reg h.1<d) (dq:d≤q)
    (source:Fact (pairedProper P []++[q]) P.length)
    (small:(Set.Iio (crest reg v.1)).Countable)
    (stage:posNext (crest reg v.1)<d)
    (gain:∀ t<d,∃ y,t<y∧y<d∧¬Fact (pairedProper P []++[y]) P.length) :
    ∀ t<d,∃ r,t<r∧r<d∧
      ∀ n,let Q:=minLadder reg P v n
        Fact (pairedProper Q []++[q]) Q.length∧
        ¬Fact (pairedProper Q []++[r]) Q.length∧
        Basic (BelowR Fact r) r (pairedProper Q []++[r]) Q.length := by
  intro t td
  obtain ⟨r,H,rd,L⟩:=gain _ (max_lt td (max_lt BD stage))
  have Br:reachBound reg h.1≤r:=(le_max_left _ _).trans ((le_max_right _ _).trans H.le)
  have Cr:posNext (crest reg v.1)≤r:=(le_max_right _ _).trans ((le_max_right _ _).trans H.le)
  exact ⟨r,(le_max_left _ _).trans_lt H,rd,
    minimum_ladder_all_losing reg wide h v head last N Br (rd.le.trans dq) source L
      (posCovers_mono_right Cr (posNext_spec reg small).2.1)⟩

#print axioms minimum_ladder_all_losing
#print axioms cofinal_gain_minimum_ladder
end LogicUnity.CrossRepo.DotIClosurePositiveRepair