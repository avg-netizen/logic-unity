import LogicUnity.CrossRepo.Wilken2021W95SmallMuMaximalEpisode

namespace LogicUnity.CrossRepo.Wilken2021W96SmallMuGridTermination
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand (F)
open LogicUnity.CrossRepo.Wilken2021W92FirstBandMaximalDescent (latestUnit)
open LogicUnity.CrossRepo.Wilken2021W93ActualUnitProjection
open LogicUnity.CrossRepo.Wilken2021W95SmallMuMaximalEpisode
noncomputable section

structure Region where
  limit : O
  inside : limit ≤ infOp 1
  small : ∀ a, IsEps a → a < limit → segmentMu a < a
  squares : ∀ a, IsEps a → a < limit → a*a ≤ limit

private def Good (p : Grid) : Prop :=
  (∀ row∈p, row.length ≤ 2) ∧ ∀ a∈history p, IsAddPrincipal a

private def Core (r : Grid) : Prop := firstVal r < infOp 1

private def Terminates (r : Grid) : Prop := ∃ n t, run n r=some t ∧ nextRows t=none

private theorem last_row (g : Grid) (r : List O) :
    rowAt (g++[r]) (g.length+1)=r := by
  unfold rowAt
  rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

private theorem at_end_head (g : Grid) (u v : O) :
    endpoint (g++[[u,v]]) (g.length+1) 1=tEnd u := by
  unfold endpoint nth entryAt
  rw [Nat.add_sub_cancel,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

private theorem core_append {g : Grid} (g0 : g≠[]) (x : O) :
    firstVal (g++[[x]])=firstVal g := by
  cases g with
  | nil => contradiction
  | cons r rs => rfl

private theorem core_nu (p : Grid) (u x : O) :
    firstVal (p++[[u,x]])=firstVal (p++[[u]]) := by cases p <;> rfl

private theorem latest_principal {z : O} {r : List O} (p : ∀ a∈r, IsAddPrincipal a) :
    IsAddPrincipal (latestUnit z r) := by
  induction r with
  | nil => exact ⟨isPrincipal_add_one,one_ne_zero⟩
  | cons a r ih =>
    rw [latestUnit]
    split
    · exact p a (by simp)
    · exact ih (fun a h => p a (by simp [h]))

private theorem latest_le {z : O} (p : IsAddPrincipal z) (r : List O) : latestUnit z r ≤ z := by
  induction r with
  | nil => exact one_le_iff_pos.2 p.2.bot_lt
  | cons a r ih => unfold latestUnit; split <;> assumption

private theorem not_root {z : O} (p : IsAddPrincipal z) (h : z < infOp 1) : z ∉ range upsilon := by
  rintro ⟨i,rfl⟩
  have iz : i≠0 := fun eq => p.2 (by simp [eq,upsilon_zero])
  have le := upsilon_strictMono.monotone (one_le_iff_pos.2 (pos_iff_ne_zero.2 iz))
  rw [upsilon_one] at le
  exact h.not_ge le

private theorem log_lt_not_eps {z : O} (p : IsAddPrincipal z) (no : ¬IsEps z) :
    log ω z < z := by
  have h : ω^log ω z=z := by
    obtain ⟨e,rfl⟩ := principal_eq_opow p.1 p.2
    rw [log_opow one_lt_omega0]
  exact (log_le_self _ _).lt_of_ne (fun eq => by
    apply no
    change ω^z=z
    rwa [eq] at h)

private theorem quotient_log {a z : O} (ap : IsAddPrincipal a) (zp : IsAddPrincipal z)
    (az : a < z) (ne : ¬IsEps z) : 0 < log ω (z/a) ∧ log ω (z/a) < z := by
  obtain ⟨_,p,l,_⟩ := principal_quotient ap zp az
  obtain ⟨e,eq⟩ := principal_eq_opow p.1 p.2
  have pos : 0 < e := by
    by_contra! n
    have z : e=0 := le_antisymm n zero_le
    rw [z,opow_zero] at eq
    exact l.ne eq
  exact ⟨by rw [← eq,log_opow one_lt_omega0]; exact pos,
    (log_mono_right _ (Ordinal.div_le_of_le_mul
      (le_mul_of_one_le_left zero_le (one_le_iff_pos.2 ap.2.bot_lt)))).trans_lt (log_lt_not_eps zp ne)⟩



private theorem finite_of_step {r s : Grid} (e : nextRows r=some s) (H : Terminates s) :
    Terminates r := by
  obtain ⟨n,t,R,T⟩ := H
  exact ⟨n+1,t,by rwa [run,e,Option.bind_some],T⟩

private theorem row_choice_single {p : Grid} {u : O}
    (w : Good p) (core : Core (p++[[u]])) :
    nextRows (p++[[u]]) =
      (choose 1 (latestUnit (tEnd u) (history p)) (tEnd u)).map (append (p++[[u]])) := by
  have L : (initialSegment (p++[[u]])).1=0 := by
    change (upsilonSeg (firstVal (p++[[u]]))).1=0
    rw [upsilonSeg_eq_zero_iff.2 (core.trans_eq upsilon_one.symm)]
  have E : (p++[[u]]).length=p.length+1 := by simp
  unfold nextRows
  dsimp only
  rw [E,last_row]
  have B : (maxBase (p++[[u]]) (p.length+1)).value=(unit (p++[[u]]) (p.length+1)).value := by
    unfold maxBase
    change (baseAt _ _ (rowAt (p++[[u]]) (p.length+1)).length).value=_
    rw [last_row]
    rfl
  rw [B,unit_projection p [u] L w.1,lastEnd,last_row]
  rfl

private theorem row_choice_pair {p : Grid} {u v : O} :
    nextRows (p++[[u,v]]) =
      (choose 2 (tEnd u) (tEnd v)).map (append (p++[[u,v]])) := by
  have E : (p++[[u,v]]).length=p.length+1 := by simp
  unfold nextRows
  dsimp only
  rw [E,last_row]
  have B : (maxBase (p++[[u,v]]) (p.length+1)).value=tEnd u := by
    unfold maxBase
    change (baseAt _ _ (rowAt (p++[[u,v]]) (p.length+1)).length).value=_
    rw [last_row]
    change endpoint _ _ 1=_
    exact at_end_head p u v
  rw [B,lastEnd,last_row]
  rfl

private theorem good_single {g : Grid} {u : O} (G : Good g) : Good (g++[[u]]) := by
  refine ⟨?_,?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with h|h
    · exact G.1 _ h
    · simp at h; simp [h]
  · simpa [history_append] using G.2

private theorem good_pair {g : Grid} {u v : O} (G : Good g) (a : IsAddPrincipal (tEnd u)) :
    Good (g++[[u,v]]) := by
  refine ⟨?_,?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with h|h
    · exact G.1 _ h
    · simp at h; simp [h]
  · intro b hb
    rw [history_append] at hb
    simp [headVal] at hb
    exact hb.elim (fun h => h.symm ▸ a) (G.2 _)

private theorem pair_to_smaller (G : Region) {p : Grid} {u v : O} (g : Good p)
    (core : Core (p++[[u,v]])) (aE : IsEps (tEnd u)) (al : tEnd u < G.limit)
    (bp : IsAddPrincipal (tEnd v)) (bm : tEnd v ≤ segmentMu (tEnd u))
    (IH : ∀ (q : Grid) (w : O), Good q → Core (q++[[w]]) →
      IsAddPrincipal (tEnd w) → tEnd w < tEnd u → Terminates (q++[[w]])) :
    Terminates (p++[[u,v]]) := by
  let a := tEnd u
  let b := tEnd v
  have sm := G.small a aE al
  by_cases e : b=1
  · have st : nextRows (p++[[u,v]])=none := by
      rw [row_choice_pair]
      change (choose 2 a b).map _ = none
      have no : ¬a < (1:O) := (one_lt_of_eps aE).not_gt
      simp [e,choose,no]
    exact ⟨0,_,rfl,st⟩
  · have b1 : 1 < b := (one_le_iff_pos.2 bp.2.bot_lt).lt_of_ne (Ne.symm e)
    obtain ⟨x,K,xp,xh⟩ := core_mu_lt_square_episode aE (al.trans_le G.inside) sm bp b1 bm
    have next : nextRows (p++[[u,v]])=some ((p++[[u,v]])++[[x]]) := by
      rw [row_choice_pair,K]; rfl
    let q := p++[[u,v]]
    let y := tEnd x
    have yp : IsAddPrincipal y := tEnd_spec xp.ne'
    have yh := (tEnd_le xp.ne').trans_lt xh
    have gq := good_pair (v := v) g (epsP₁₉ aE)
    have cq : Core (q++[[x]]) := by
      unfold Core at *
      rwa [core_append (by simp [q])]
    apply finite_of_step next
    rcases lt_trichotomy y a with h|h|h
    · exact IH q x gq cq yp h
    · have N : latestUnit y (history q)=a := by
        rw [history_append]
        change latestUnit y (a::history p)=a
        simp [latestUnit,h]
      have stop : nextRows (q++[[x]])=none := by
        rw [row_choice_single gq cq]
        change (choose 1 (latestUnit y (history q)) y).map _=none
        rw [N,h]
        simp [choose]
      exact ⟨0,_,rfl,stop⟩
    · have N : latestUnit y (history q)=a := by
        rw [history_append]
        change latestUnit y (a::history p)=a
        simp [latestUnit,h.le]
      have yc := (yh.trans_le (G.squares a aE al)).trans_le G.inside
      obtain ⟨K,zp,zl⟩ := after_episode_log aE yp h yh yc
      let z := log ω (y/a)
      have step : nextRows (q++[[x]])=some ((q++[[x]])++[[z]]) := by
        rw [row_choice_single gq cq]
        change (choose 1 (latestUnit y (history q)) y).map _=some _
        rw [N,K]
        rfl
      have Cz : Core ((q++[[x]])++[[z]]) := by
        unfold Core at *
        rwa [core_append (by simp)]
      exact finite_of_step step (IH (q++[[x]]) z (good_single gq) Cz (tEnd_spec zp.ne')
        ((tEnd_le zp.ne').trans_lt zl))

private theorem core_eps_mu {z : O} (e : IsEps z) (hi : z < infOp 1) :
    IsAddPrincipal (segmentMu z) := by
  rw [segmentMu_one_of (one_lt_of_eps e) hi,muBase]
  exact ⟨muOp_isPrincipal,(opow_pos _ omega0_pos).ne'⟩

theorem finish_singleton (G : Region) {p : Grid} {u : O} (g : Good p) (core : Core (p++[[u]]))
    (zp : IsAddPrincipal (tEnd u)) (small : tEnd u < G.limit) : Terminates (p++[[u]]) := by
  let aux := fun z : O => ∀ (p : Grid) (u : O), tEnd u=z → Good p → Core (p++[[u]]) →
    IsAddPrincipal z → z < G.limit → Terminates (p++[[u]])
  have H : ∀ z, aux z := by
    intro z
    induction z using Ordinal.lt_wf.induction with
    | _ z ih =>
      intro p u uz g core zp small
      let a := latestUnit z (history p)
      have ch : nextRows (p++[[u]])=(choose 1 a z).map (append (p++[[u]])) := by
        rw [row_choice_single g core,uz]
      have nr := not_root zp (small.trans_le G.inside)
      rcases (latest_le zp (history p)).eq_or_lt with eq|lt
      · rw [show a=z from eq] at ch
        exact ⟨0,_,rfl,by rw [ch]; simp [choose]⟩
      · have lt' : a<z := lt
        by_cases e : IsEps z
        · let b := segmentMu z
          have K : choose 1 a z=some (.nu b) := by simp [choose,lt',lt'.ne,nr,e,b]
          have step : nextRows (p++[[u]])=some (p++[[u,b]]) := by rw [ch,K]; simp [append]
          have C : Core (p++[[u,b]]) := by unfold Core at *; rwa [core_nu]
          have bp := core_eps_mu e (small.trans_le G.inside)
          have bend := tEnd_of_principal bp.1 bp.2
          apply finite_of_step step
          apply pair_to_smaller G g C (uz.symm ▸ e) (uz.symm ▸ small)
          · exact bend.symm ▸ bp
          · rw [bend,uz]
          · intro p u g c pz l
            have lz := l.trans_eq uz
            exact ih (tEnd u) lz p u rfl g c pz (lz.trans small)
        · let x := log ω (z/a)
          have K : choose 1 a z=some (.kappa x) := by simp [choose,lt',lt'.ne,nr,e,x]
          have step : nextRows (p++[[u]])=some ((p++[[u]])++[[x]]) := by rw [ch,K]; rfl
          have cx : Core ((p++[[u]])++[[x]]) := by unfold Core at *; rwa [core_append (by simp)]
          obtain ⟨pos,lt⟩ := quotient_log (latest_principal g.2) zp lt' e
          have lz := (tEnd_le pos.ne').trans_lt lt
          exact finite_of_step step
            (ih (tEnd x) lz (p++[[u]]) x rfl (good_single g) cx (tEnd_spec pos.ne') (lz.trans small))
  exact H _ p u rfl g core zp small

private theorem narrow_row (G : Region) {r : List O} (H : r.IsChain NuEdge)
    (P : r.dropLast.Pairwise (fun a b => tEnd a < tEnd b))
    (sm : ∀ x∈r, 0 < x ∧ x < G.limit) : r.length ≤ 2 := by
  cases r with
  | nil => simp
  | cons u r =>
    cases r with
    | nil => simp
    | cons v r =>
      cases r with
      | nil => simp
      | cons t r =>
        have E := (List.isChain_cons_cons.1 H).1
        have u0 := sm u (by simp)
        have v0 := sm v (by simp)
        have ub := (tEnd_le u0.1.ne').trans_lt u0.2
        have S := G.small _ E.1 ub
        have B := (tEnd_le v0.1.ne').trans_lt (E.2.trans_lt S)
        have D : tEnd u<tEnd v := by
          rw [List.dropLast_cons_cons,List.pairwise_cons] at P
          exact P.1 v (by simp)
        exact (D.not_gt B).elim

theorem small_mu_grid_termination (G : Region) (c : IndexChain)
    (nu : NuRegularRows c.rows) (sm : ∀ r∈c.rows, ∀ a∈r, 0 < a ∧ a < G.limit) :
    ∃ n t, run n c.rows=some t ∧ nextRows t=none := by
  have N : ∀ r∈c.rows, r.length ≤ 2 := fun r rm => narrow_row G (nu r rm).2 (nu r rm).1 (sm r rm)
  have core : Core c.rows := by
    rcases c with ⟨g,gne,rne⟩
    cases g with
    | nil => contradiction
    | cons r g =>
      cases r with
      | nil => exact (rne [] (by simp) rfl).elim
      | cons a s => exact (sm (a::s) (by simp) a (by simp)).2.trans_le G.inside
  rcases List.eq_nil_or_concat c.rows with e|⟨p,r,e⟩
  · exact (c.nonempty e).elim
  rw [List.concat_eq_append] at e
  have mr : r∈c.rows := by rw [e]; simp
  have pN : ∀ row∈p, row.length≤2 := by intro row rm; apply N row; rw [e]; exact List.mem_append.2 (.inl rm)
  have H : ∀ a∈history p, IsAddPrincipal a := by
    intro a ha
    obtain ⟨⟨i,y⟩,m,rfl⟩ := List.mem_map.1 ha
    obtain ⟨_,w,eq,width,ew⟩ := history_lookup.1 m
    have wp := List.mem_of_getElem? eq
    have wc : w∈c.rows := by rw [e]; exact List.mem_append.2 (.inl wp)
    rw [ew]
    cases w with
    | nil => simp at width
    | cons u w => exact tEnd_spec ((sm _ wc u (by simp)).1.ne')
  have rn := c.nonemptyRow r mr
  have S := sm r mr
  rw [e] at core ⊢
  cases r with
  | nil => contradiction
  | cons u r =>
    have U := S u (by simp)
    have L := (tEnd_le U.1.ne').trans_lt U.2
    cases r with
    | nil => exact finish_singleton G ⟨pN,H⟩ core (tEnd_spec U.1.ne') L
    | cons v r =>
      have V := S v (by simp)
      have length := N (u::v::r) mr
      have emp : r=[] := List.length_eq_zero_iff.1 (by simp only [List.length_cons] at length; omega)
      subst r
      have edge := (List.isChain_cons_cons.1 (nu _ mr).2).1
      apply pair_to_smaller G ⟨pN,H⟩ core edge.1 L (tEnd_spec V.1.ne') ((tEnd_le V.1.ne').trans edge.2)
      intro q w g c p l
      exact finish_singleton G g c p (l.trans L)

theorem square_band_grid_termination (c : IndexChain) (nu : NuRegularRows c.rows)
    (sm : ∀ r∈c.rows, ∀ a∈r, 0 < a ∧ a < F*F) : ∃ n t, run n c.rows=some t ∧ nextRows t=none := by
  let G : Region := ⟨F*F,square_band_inside.le,fun a ea h => (square_band_small_mu ea h).2,
    fun a ea h => by
      have le : a ≤ F := le_of_not_gt (fun e => h.not_ge ((epsMult₁₉ ea).1 e e).le)
      exact (mul_le_mul_of_nonneg_right le zero_le).trans (mul_le_mul_of_nonneg_left le zero_le)⟩
  exact small_mu_grid_termination G c nu sm

end
end LogicUnity.CrossRepo.Wilken2021W96SmallMuGridTermination
open LogicUnity.CrossRepo.Wilken2021W96SmallMuGridTermination
#print axioms finish_singleton
#print axioms small_mu_grid_termination
#print axioms square_band_grid_termination
