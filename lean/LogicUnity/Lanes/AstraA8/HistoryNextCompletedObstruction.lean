import LogicUnity.Lanes.AstraA8.HistoryCompletedReadPrefix

/-! The part of the completion guard already checked does
not change when one more ordinary writer row arrives. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawStablePrefixAccess RawLiteralReach LogicUnity.Lanes.AstraA8.Wide
variable {H K B V : Pat} {r t : R} {Γ : List ℕ} {L : ℕ→Prop} {f : ℕ→ℕ}

def PacketsOn (Γ : List ℕ) (H B : Pat) : Prop :=
  ∀ t∈B,suitable t.1=true → PacketNameSafe Γ (H.length+1) t (names (H++B) t)

def NextPacketGuard (Γ : List ℕ) (H K B : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) (t : R) : Prop :=
  suitable t.1=true →
    (∀ x∈names (H++(B++[t])) t,L x) ∧
    names (K++(B++[t]).map (mapRow f)) (mapRow f t)=(names (H++(B++[t])) t).map f ∧
    PacketNameSafe Γ (H.length+1) t (names (H++(B++[t])) t)

theorem next_packet_exact (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f))) :
    DemandedRoutes H K L f (B++[t]) ∧ PacketsOn Γ H (B++[t]) ↔
    (DemandedRoutes H K L f B ∧ PacketsOn Γ H B) ∧ NextPacketGuard Γ H K B L f t := by
  have pH : H++B<+:H++(B++[t]) := by rw [←List.append_assoc];exact List.prefix_append ..
  have pK : K++B.map (mapRow f)<+:K++(B++[t]).map (mapRow f) := by
    rw [List.map_append,←List.append_assoc]
    exact List.prefix_append ..
  have preserve (x : R) (m : x∈B) (active : suitable x.1=true) :
      names (H++B) x=names (H++(B++[t])) x ∧
      names (K++B.map (mapRow f)) (mapRow f x)=names (K++(B++[t]).map (mapRow f)) (mapRow f x) :=
    ⟨names_of_valid_prefix v pH (List.mem_append_right H m) active,
      names_of_valid_prefix w pK (List.mem_append_right K (List.mem_map_of_mem m))
        (by simpa only [mapRow,suitable,List.length_map] using active)⟩
  constructor
  · rintro ⟨rts,pack⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro x m active
      rw [(preserve x m active).1,(preserve x m active).2]
      exact rts x (List.mem_append_left _ m) active
    · intro x m active
      rw [(preserve x m active).1]
      exact pack x (List.mem_append_left _ m) active
    intro active
    have m : t∈B++[t] := by simp
    exact ⟨(rts t m active).1,(rts t m active).2,pack t m active⟩
  rintro ⟨⟨rts,pack⟩,next⟩
  constructor
  · intro x m active
    rcases List.mem_append.mp m with seen|new
    · rw [←(preserve x seen active).1,←(preserve x seen active).2]
      exact rts x seen active
    obtain rfl := List.mem_singleton.mp new
    exact ⟨(next active).1,(next active).2.1⟩
  intro x m active
  rcases List.mem_append.mp m with seen|new
  · rw [←(preserve x seen active).1]
    exact pack x seen active
  obtain rfl := List.mem_singleton.mp new
  exact (next active).2.2

def OrdinaryReadPrefix (H V : Pat) (r : R) (k : ℕ) : Pat :=
  V++((spanRows (H++V) r).take k).map (mapRow (act r))

def CompletedPrefixTest (Γ : List ℕ) (H K V : Pat) (r : R) (f : ℕ→ℕ) (k : ℕ) : Prop :=
  RelativePrefixTest Γ H K V r f k ∧
    DemandedRoutes H K (Names Γ (H.length+1) (V++[r])) f (OrdinaryReadPrefix H V r k) ∧
    PacketsOn Γ H (OrdinaryReadPrefix H V r k)

theorem completedPrefixTest_zero
    (left : Stable (H++V)) (right : Stable (K++V.map (mapRow f))) :
    CompletedPrefixTest Γ H K V r f 0 := by
  have e : OrdinaryReadPrefix H V r 0=V := by simp [OrdinaryReadPrefix]
  refine ⟨by simp [RelativePrefixTest],?_,?_⟩
  · rw [e]
    intro t mt su
    have q : names (H++V) t=[] := by
      unfold names
      rw [List.reverse_eq_nil_iff]
      simpa [Triv,inserted,gapLo,gapHi] using left [] t (List.mem_append_right _ mt) su
    have y : names (K++V.map (mapRow f)) (mapRow f t)=[] := by
      unfold names
      rw [List.reverse_eq_nil_iff]
      have active : suitable (mapRow f t).1=true := by simpa only [mapRow,suitable,List.length_map] using su
      simpa [Triv,inserted,gapLo,gapHi] using right [] (mapRow f t) (List.mem_append_right _ (List.mem_map_of_mem mt)) active
    simp [q,y]
  rw [e]
  intro t mt su
  have q : names (H++V) t=[] := by
    unfold names
    rw [List.reverse_eq_nil_iff]
    simpa [Triv,inserted,gapLo,gapHi] using left [] t (List.mem_append_right _ mt) su
  simp [PacketNameSafe,q]

/-- When the two ordinary checks still pass, a first test
failure is a guard of the one newly arrived writer row,
never a new requirement on an earlier packet. -/
theorem next_completed_obstruction_at_writer {k : ℕ}
    (v : Valid (H++OrdinaryReadPrefix H V r k))
    (w : Valid (K++(OrdinaryReadPrefix H V r k).map (mapRow f)))
    (past : CompletedPrefixTest Γ H K V r f k)
    (nextRead : RelativePrefixTest Γ H K V r f (k+1))
    (fail : ¬CompletedPrefixTest Γ H K V r f (k+1)) :
    ∃ j : k<(spanRows (H++V) r).length,
      let t := mapRow (act r) (spanRows (H++V) r)[k]
      OrdinaryReadPrefix H V r (k+1)=OrdinaryReadPrefix H V r k++[t] ∧
        ¬NextPacketGuard Γ H K (OrdinaryReadPrefix H V r k)
          (Names Γ (H.length+1) (V++[r])) f t := by
  have idx : k<(spanRows (H++V) r).length := by
    by_contra! le
    have e : OrdinaryReadPrefix H V r (k+1)=OrdinaryReadPrefix H V r k := by
      unfold OrdinaryReadPrefix
      rw [List.take_of_length_le le,List.take_of_length_le (by omega)]
    exact fail ⟨nextRead,e.symm ▸ past.2⟩
  let t := mapRow (act r) (spanRows (H++V) r)[k]
  have e : OrdinaryReadPrefix H V r (k+1)=OrdinaryReadPrefix H V r k++[t] := by
    unfold OrdinaryReadPrefix t
    rw [List.take_succ_eq_append_getElem idx,List.map_append,List.map_singleton,List.append_assoc]
  refine ⟨idx,e,fun add=>?_⟩
  have guard := (next_packet_exact (t:=t) v w).mpr ⟨past.2,add⟩
  exact fail ⟨nextRead,e.symm ▸ guard⟩

/-- For any unranked actual high receiving M at a native
complete minimum, the last certified packet boundary is
itself a strict native descendant. The boundary failure is
attached to a single new writer or to an ordinary read test. -/
theorem Real.first_completed_read_obstruction
    (old : Real Complete Γ H)
    (move : SparseMove Γ (H.length+1) (V++[r]) f)
    (pin : K.length+1=f (H.length+1)) (recv : Real Complete (Γ.map f) K)
    (minimum : NativeMinimalIn Complete H Γ (H.length+1) (V++[r]))
    (nativeRank : A (H++V++[r]))
    (v : Complete (H++V++[r]))
    (w : Complete (K++V.map (mapRow f)++[mapRow f r]))
    (clear : Clear Γ (H.length+1) (V++[r]))
    (head : hd r∈Γ) (cut : cutLo r∈Γ) (moving : hd r<cutLo r) (big : 3≤hd r)
    (fit : Fits r (spanRows (H++V) r))
    (targetFits : Fits (mapRow f r) (spanRows (K++V.map (mapRow f)) (mapRow f r)))
    {Q : Pat} (call : StepR rawStep Q (K++V.map (mapRow f)++[mapRow f r]))
    (bad : ¬A Q) :
    ∃ k, k<max (spanRows (H++V) r).length
          (spanRows (K++V.map (mapRow f)) (mapRow f r)).length ∧
      (∀ j≤k,CompletedPrefixTest Γ H K V r f j) ∧
      let B := OrdinaryReadPrefix H V r k
      let U := (finish (H++B)).drop H.length
      TransGen (StepR rawStep) (H++U) (H++(V++[r])) ∧
      Real Complete Γ (H++U) ∧ Real Complete (Γ.map f) (K++U.map (mapRow f)) ∧
      K++U.map (mapRow f)<+:Q ∧
      (¬RelativePrefixTest Γ H K V r f (k+1) ∨
        ∃ idx : k<(spanRows (H++V) r).length,
          let t := mapRow (act r) (spanRows (H++V) r)[k]
          OrdinaryReadPrefix H V r (k+1)=B++[t] ∧
            ¬NextPacketGuard Γ H K B (Names Γ (H.length+1) (V++[r])) f t) := by
  classical
  let X := spanRows (H++V) r
  let Y := spanRows (K++V.map (mapRow f)) (mapRow f r)
  let n := max X.length Y.length
  have F : Ren H.length K.length (Names Γ (H.length+1) (V++[r])) f := by
    have h : H.length=(H.length+1)-1 := by omega
    have k : K.length=f (H.length+1)-1 := by omega
    rw [h,k]
    exact move.ren
  have hiK : 3≤hd (mapRow f r) := by
    rw [F.head]
    exact F.big (.inr (.inl head)) big
  have low := old.read_relative_low_names v.1 clear head cut moving fit
  have pay (k : ℕ) (g : CompletedPrefixTest Γ H K V r f k) :=
    old.relative_completed_prefix_paid move pin recv minimum nativeRank v w clear head cut moving big
      fit targetFits k g.1.1 g.1.2 g.2.1 g.2.2 call
  have cpH := copied_of_fits v.1 big fit
  have cpK := copied_of_fits w.1 hiK targetFits
  have validFullH := copied_valid v.1 cpH
  have validFullK := copied_valid w.1 cpK
  have actual := step_M (high_case w.1 hiK targetFits) (finish_copy w.1 cpK).1 call.choose_spec
  have align (j : ℕ) (g : RelativePrefixTest Γ H K V r f j) :
      ((Y.take j).map (mapRow (act (mapRow f r))))=
        (((X.take j).map (mapRow (act r))).map (mapRow f)) := by
    have e := congrArg (List.take j) (map_relative_ordinary_output F v.1 w.1 fit low)
    rw [←List.map_take,←List.map_take,←List.map_take,←List.map_take,←g.1] at e
    exact e
  have fail : ¬CompletedPrefixTest Γ H K V r f n := by
    intro h
    obtain ⟨_,_,kr,eq,_⟩ := pay n h
    have e := align n h.1
    rw [List.take_of_length_le (Nat.le_max_left ..),List.take_of_length_le (Nat.le_max_right ..)] at e
    have how : (OrdinaryReadPrefix H V r n).map (mapRow f)=
        V.map (mapRow f)++Y.map (mapRow (act (mapRow f r))) := by
      unfold OrdinaryReadPrefix
      change (V++(X.take n).map (mapRow (act r))).map (mapRow f)=_
      rw [List.take_of_length_le (Nat.le_max_left ..),List.map_append,←e]
    change finish (K++(OrdinaryReadPrefix H V r n).map (mapRow f))=_ at eq
    rw [how,←List.append_assoc] at eq
    have eQ := actual.trans eq
    exact bad (eQ.symm ▸ kr.base.2)
  have someFail : ∃ k, ¬CompletedPrefixTest Γ H K V r f k := ⟨n,fail⟩
  let d := Nat.find someFail
  have tH := RawStableFrontier.stable_prefix v.1 v.2 (List.prefix_append ..)
  have tK := RawStableFrontier.stable_prefix w.1 w.2 (List.prefix_append ..)
  have pos : 0<d := by
    by_contra! zero
    have spec : ¬CompletedPrefixTest Γ H K V r f d := Nat.find_spec someFail
    rw [Nat.eq_zero_of_le_zero zero] at spec
    exact spec (completedPrefixTest_zero tH tK)
  let k := d-1
  have next : k+1=d := by unfold k;omega
  have le : d≤n := Nat.find_min' someFail fail
  have yes (j : ℕ) (h : j≤k) : CompletedPrefixTest Γ H K V r f j := by
    by_contra! no
    exact Nat.find_min someFail (by change j<d;omega) no
  have no : ¬CompletedPrefixTest Γ H K V r f (k+1) := next.symm ▸ Nat.find_spec someFail
  have g := yes k le_rfl
  obtain ⟨strict,hn,kn,_,prefixQ⟩ := pay k g
  refine ⟨k,by change k<n;omega,yes,strict,hn,kn,prefixQ,?_⟩
  by_cases good : RelativePrefixTest Γ H K V r f (k+1)
  · right
    have preH : H++OrdinaryReadPrefix H V r k<+:(H++V)++X.map (mapRow (act r)) := by
      unfold OrdinaryReadPrefix
      rw [←List.append_assoc,List.prefix_append_right_inj]
      exact (List.take_prefix k _).map _
    have preK : K++(OrdinaryReadPrefix H V r k).map (mapRow f)<+:
        (K++V.map (mapRow f))++Y.map (mapRow (act (mapRow f r))) := by
      unfold OrdinaryReadPrefix
      rw [List.map_append,←List.append_assoc,List.prefix_append_right_inj,←align k g.1]
      exact (List.take_prefix k _).map _
    have hH : (Raw.base : Pat)<+:H++OrdinaryReadPrefix H V r k :=
      (List.prefix_of_prefix_length_le validFullH.starts ((List.prefix_append H _).trans preH)
        old.base.1).trans (List.prefix_append ..)
    have hK : (Raw.base : Pat)<+:K++(OrdinaryReadPrefix H V r k).map (mapRow f) :=
      (List.prefix_of_prefix_length_le validFullK.starts ((List.prefix_append K _).trans preK)
        recv.base.1).trans (List.prefix_append ..)
    exact next_completed_obstruction_at_writer (validFullH.prefix hH preH) (validFullK.prefix hK preK) g good no
  exact .inl good

#print axioms next_completed_obstruction_at_writer
#print axioms Real.first_completed_read_obstruction
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
