import LogicUnity.CrossRepo.DotBetweenSeedApplicationObstruction
import LogicUnity.CrossRepo.ImageMoverShift

namespace LogicUnity.CrossRepo.DotBetweenSeedApplication
open LogicUnity.CrossRepo.SubtleOmega LogicUnity.CrossRepo.TriplesMeasureSeeds
open LogicUnity.CrossRepo.CompletionLos LogicUnity.CrossRepo.ImageMover
open LogicUnity.CrossRepo.JointPins (up succ_strict)
set_option linter.unusedSectionVars false
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}

local notation "Fct" => SubtleOmega.Fact

def insSecond (u : Ω→Ω) (s : ℕ→Ω) : ℕ→Ω
  | 0 => s 0
  | 1 => u (s 0)
  | n+2 => s (n+1)

theorem insSecond_projects (u : Ω→Ω) (s : ℕ→Ω) :
    insSecond u s ∘ skipSecond=s := by
  funext n
  cases n <;> rfl

theorem ae_insert_second {T : Set (ℕ → Ω)} (h : AE M T) :
    ∃ u : Ω→Ω, AE M {s | insSecond u s∈T} := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  obtain ⟨N,hN⟩ := h
  let A : Set (Fin (N+2)→Ω) :=
    {xs | ∀ s : ℕ→Ω, (∀ i : Fin (N+2),s i=xs i) → s∈T}
  have H : prodMem M (N+2) A := raise (by omega) hN
  let Q (x a : Ω) := prodMem M N {xs | Fin.cons x (Fin.cons a xs)∈A}
  have H' : {x : Ω | {a : Ω | Q x a}∈M.U}∈M.U := H
  let u (x : Ω) := if hx : {a : Ω | Q x a}∈M.U then
    (M.U.nonempty_of_mem hx).choose else d
  have U (x : Ω) (hx : {a : Ω | Q x a}∈M.U) : Q x (u x) := by
    have eu : u x=(M.U.nonempty_of_mem hx).choose := dif_pos hx
    rw [eu]
    exact (M.U.nonempty_of_mem hx).choose_spec
  refine ⟨u,N+1,?_⟩
  change {x : Ω | prodMem M N {xs | ∀ s : ℕ→Ω,
    (∀ i : Fin (N+1),s i=(Fin.cons (α:=fun _=>Ω) x xs) i) → insSecond u s∈T}}∈M.U
  refine Filter.mem_of_superset H' (fun x hx=>prodMem_mono M ?_ (U x hx))
  intro xs good s e
  apply good (insSecond u s)
  intro i
  refine Fin.cases ?_ (fun k=>?_) i
  · exact e 0
  · refine Fin.cases ?_ (fun k=>?_) k
    · change u (s 0)=u x
      exact congrArg u (e 0)
    · change s (k.val+1)=xs k
      simpa only [Fin.cons_succ,Fin.val_succ] using e k.succ

theorem insert_second_supported (u : Ω→Ω) {s t : ℕ→Ω} {N : ℕ}
    (h : ∀ i<N,s i=t i) : ∀ i<N,insSecond u s i=insSecond u t i := by
  intro i hi
  cases i with
  | zero => exact h 0 hi
  | succ i =>
    cases i with
    | zero => exact congrArg u (h 0 (by omega))
    | succ j => exact h (j+1) (by omega)

theorem val_kShift (b : IterUlt M) :
    AE M {t | val (kShift M b) t=val b (t ∘ skipSecond)} :=
  val_shift skipSecond_strict b


theorem ae_countable_common_support {ι : Type*} [Countable ι] {N : ℕ}
    (T : ι→Set (ℕ→Ω)) (sim : ∀ i, Supp N (T i)) (h : ∀ i, AE M (T i)) :
    AE M {s | ∀ i, s∈T i} := by
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  have S : Supp N {s | ∀ i, s∈T i} := fun s s' agree B i =>sim i s s' agree (B i)
  rcases isEmpty_or_nonempty ι with e|ne
  · exact ae_of_forall fun s i=>(e.false i).elim
  · obtain ⟨f,sur⟩ := exists_surjective_nat ι
    have each (n : ℕ) : prodMem M N {xs | pad d xs ∈ T (f n)} :=
      (h (f n)).at (sim (f n)) d
    exact ae_of_at S d (prodMem_mono M (fun xs h i=>by
      obtain ⟨n,rfl⟩ := sur i
      exact Set.mem_iInter.mp h n) (prodMem_iInter_nat M each))

theorem ae_fact_agreement (zs : List (IterUlt M)) (m : ℕ) :
    AE M {s | Fct zs m ↔ Fct (zs.map (val · s)) m} := by
  by_cases h : Fct zs m
  · exact ((los' zs m).1 h).mono (fun s q=>⟨fun _=>q,fun _=>h⟩)
  · have S : Supp (ar zs) {s | Fct (zs.map (val · s)) m} := by
      intro s t agree H
      have E : zs.map (val · s)=zs.map (val · t) :=
        List.map_congr_left fun x hx=>val_supp (A:=zs) le_rfl agree hx
      change Fct (zs.map (val · t)) m
      rwa [←E]
    rcases supp_dich (M:=M) S with a|b
    · exact False.elim (h ((los' zs m).2 a))
    · exact b.mono fun s B=>⟨fun x=>(h x).elim,fun y=>(B y).elim⟩

theorem ae_all_fact_agreements (F : Finset (IterUlt M)) :
    AE M {s | ∀ ys : List (IterUlt M), (∀ y∈ys,y∈F) →
      ∀ m, Fct ys m ↔ Fct (ys.map (val · s)) m} := by
  let X := {x : IterUlt M // x∈F}
  let A (i : List X × ℕ) : List (IterUlt M) := i.1.map Subtype.val
  let T (i : List X × ℕ) : Set (ℕ→Ω) :=
    {s | Fct (A i) i.2 ↔ Fct ((A i).map (val · s)) i.2}
  have S (i : List X × ℕ) : Supp (ar F.toList) (T i) := by
    intro s t agree h
    have E : (A i).map (val · s)=(A i).map (val · t) := by
      apply List.map_congr_left
      intro b hb
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
      exact val_supp (A:=F.toList) le_rfl agree (Finset.mem_toList.2 z.2)
    change (Fct (A i) i.2 ↔ Fct ((A i).map (val · t)) i.2)
    rwa [←E]
  have H := ae_countable_common_support (M:=M) T S (fun i=>ae_fact_agreement (A i) i.2)
  exact H.mono fun s h ys support m=>by
    obtain ⟨ys',E⟩ := lift_sub ys support
    have P := h (ys',m)
    change (Fct (ys'.map Subtype.val) m ↔ Fct ((ys'.map Subtype.val).map (val · s)) m) at P
    simpa only [E] using P

/-- The actual skipping map itself admits finite inversions, now even
preserving both signs of every Fact on the finite set. -/
theorem kShift_signed_back (c : IterUlt M) (F : Finset (IterUlt M))
    (low : ∀ p∈F,p<kShift M c) :
    ∃ h : IterUlt M→IterUlt M,
      (∀ p∈F,∀ q∈F,p<q ↔ h p<h q) ∧
      (∀ a,kShift M a∈F → h (kShift M a)=a) ∧
      (∀ p∈F,h p<c) ∧
      (∀ ys m,(∀ y∈ys,y∈F) → (Fct ys m ↔ Fct (ys.map h) m)) := by
  classical
  obtain ⟨d⟩ := nonempty_of_normalMeasure M
  let pre (b : IterUlt M) := if a : ∃ x,kShift M x=b then a.choose else b
  have pre_spec (b : IterUlt M) (h : ∃ x,kShift M x=b) : kShift M (pre b)=b := by
    rw [show pre b=h.choose by simp [pre,h]]
    exact h.choose_spec
  have pre_eq (a : IterUlt M) : pre (kShift M a)=a :=
    (shift_strictMono M skipSecond skipSecond_strict).injective (pre_spec _ ⟨a,rfl⟩)
  let same (b : IterUlt M) : Set (ℕ→Ω) :=
    {t | (∃ x,kShift M x=b) → val b t=val (pre b) (t ∘ skipSecond)}
  have AeSame (b : IterUlt M) : AE M (same b) := by
    by_cases h : ∃ x,kShift M x=b
    · have J := val_kShift (pre b)
      have eq := pre_spec b h
      rw [eq] at J
      exact J.mono fun t ht _=>ht
    · exact ae_of_forall fun t q=>False.elim (h q)
  have Keeps := mono_ae F.toList
  have lowAE := AE.list F.toList (fun b=>{t | val b t < val (kShift M c) t})
    (fun b hb=>(lt_iff_ae _ _).1 (low b (Finset.mem_toList.mp hb)))
  have AllSame := AE.list F.toList same (fun b _=>AeSame b)
  have hdata := (((Keeps.inter lowAE).inter AllSame).inter (val_kShift c)).inter
    (ae_all_fact_agreements F)
  obtain ⟨u,U⟩ := ae_insert_second hdata
  let h (b : IterUlt M) := ofFn M (ar F.toList) d (fun s=>val b (insSecond u s))
  have E (b : IterUlt M) (hb : b∈F) :
      AE M {s | val (h b) s=val b (insSecond u s)} := by
    apply val_ofFn d
    intro s t agree
    exact val_supp (A:=F.toList) le_rfl (insert_second_supported u agree) (Finset.mem_toList.2 hb)
  have evalOrder (p q : IterUlt M) (hp : p∈F) (hq : q∈F) :
      AE M {s | p<q ↔ val (h p) s<val (h q) s} := by
    apply ((U.inter (E p hp)).inter (E q hq)).mono
    rintro s ⟨⟨dP,pE⟩,qE⟩
    change p<q ↔ val (h p) s<val (h q) s
    rw [show val (h p) s=val p (insSecond u s) from pE,
        show val (h q) s=val q (insSecond u s) from qE]
    exact dP.1.1.1.1 p (Finset.mem_toList.2 hp) q (Finset.mem_toList.2 hq)
  refine ⟨h,?_ ,?_ ,?_ ,?_⟩
  · intro p hp q hq
    constructor
    · intro pq
      exact (lt_iff_ae _ _).2 ((evalOrder p q hp hq).mono (fun s h=>h.1 pq))
    · intro hr
      obtain ⟨s,eq,L⟩ := ((evalOrder p q hp hq).inter ((lt_iff_ae _ _).1 hr)).nonempty
      exact eq.2 L
  · intro a ha
    apply (eq_iff_ae _ _).2
    apply (U.inter (E _ ha)).mono
    rintro s ⟨H,Ev⟩
    have hM := H.1.1.2 _ (Finset.mem_toList.2 ha) ⟨a,rfl⟩
    change val (h (kShift M a)) s=val a s
    rw [show val (h (kShift M a)) s=val (kShift M a) (insSecond u s) from Ev]
    rw [pre_eq a,insSecond_projects u s] at hM
    exact hM
  · intro y hy
    apply (lt_iff_ae _ _).2
    apply (U.inter (E y hy)).mono
    rintro s ⟨H,Ev⟩
    have L := H.1.1.1.2 _ (Finset.mem_toList.2 hy)
    have V := H.1.2
    change val (kShift M c) (insSecond u s)=val c (insSecond u s ∘ skipSecond) at V
    rw [insSecond_projects u s] at V
    change val (h y) s<val c s
    rw [show val (h y) s=val y (insSecond u s) from Ev,←V]
    exact L
  · intro ys m sub
    have EqList := AE.list ys (fun y=>{s | val (h y) s=val y (insSecond u s)})
      (fun y hy=>E _ (sub _ hy))
    have Aeq : AE M {s | Fct ys m ↔ Fct ((ys.map h).map (val · s)) m} := by
      apply (U.inter EqList).mono
      rintro s ⟨H,Eq⟩
      have R : (ys.map h).map (val · s)=ys.map (val · (insSecond u s)) := by
        rw [List.map_map]
        exact List.map_congr_left (fun y hy=>Eq _ hy)
      change Fct ys m ↔ Fct ((ys.map h).map (val · s)) m
      rw [R]
      exact H.2 _ sub m
    constructor
    · intro f
      exact (los' _ _).2 (Aeq.mono (fun _ h=>h.1 f))
    · intro f
      obtain ⟨_,a,b⟩ := (Aeq.inter ((los' _ _).1 f)).nonempty
      exact a.2 b


theorem kShift_mover_at_second (M : NormalMeasure Ω) :
    MoverI (kShift M) (seed (M:=M) 1) := by
  refine ⟨shift_strictMono M skipSecond skipSecond_strict,?_ ,?_ ,?_⟩
  · intro a ha
    apply shift_fix_lt_seed M skipSecond skipSecond_strict 1 (fun i il=>?_ ) ha
    have z : i=0 := by omega
    subst i
    rfl
  · rw [k_seed_succ M 0]
    exact seed_strictMono M (by decide : 1<2)
  · intro c F H
    obtain ⟨h,ord,inv,low,signed⟩ := kShift_signed_back c F H
    exact ⟨h,fun p hp q hq pq=>(ord _ hp _ hq).1 pq,inv,low,
      fun ys m f sub=>(signed ys m sub).1 f⟩

/-- Every prescribed finite set of old points admits a single signed
commuting piece. This does not give a compatible family of pieces. -/
theorem finite_second_application (M : NormalMeasure Ω) (F : Finset (IterUlt M)) :
    ∃ h : IterUlt M→IterUlt M,
      (∀ p∈F,∀ q∈F,p<q ↔ h p<h q) ∧
      (∀ x,kShift M x∈F → h (kShift M x)=kShift M (up M x)) ∧
      (∀ ys m,(∀ y∈ys,y∈F) → (Fct ys m ↔ Fct (ys.map h) m)) := by
  classical
  have cover : ∃ c : IterUlt M, ∀ p∈F,p<kShift M c := by
    rcases F.eq_empty_or_nonempty with fe|NE
    · exact ⟨seed (M:=M) 0,by simp [fe]⟩
    · let t := F.max' NE
      have H : ∃ n : ℕ, t<seed (M:=M) n := by
        refine Quotient.inductionOn t (fun p=>?_ )
        exact ⟨p.arity,arity_le_lt_seed M p.fn⟩
      obtain ⟨n,N⟩ := H
      refine ⟨seed (M:=M) n,fun p hp=>?_⟩
      change p<shift M skipSecond skipSecond_strict (seed (M:=M) n)
      rw [shift_seed]
      have L : n≤skipSecond n := skipSecond_strict.id_le n
      exact ((F.le_max' p hp).trans_lt N).trans_le ((seed_strictMono M).monotone L)
  obtain ⟨c,C⟩ := cover
  obtain ⟨g,ord,inv,_,facts⟩ := kShift_signed_back c F C
  let h (x : IterUlt M) := kShift M (up M (g x))
  have outerOrder (a b : IterUlt M) : kShift M (up M a)<kShift M (up M b) ↔ a<b :=
    (shift_lt_iff M skipSecond skipSecond_strict _ _).trans (shift_lt_iff M _ succ_strict _ _)
  refine ⟨h,fun a ma b mb=>(ord a ma b mb).trans (outerOrder _ _).symm,?_ ,?_⟩
  · intro x hx
    change kShift M (up M (g (kShift M x)))=kShift M (up M x)
    rw [inv x hx]
  · intro ys l src
    have a := fact_shift skipSecond_strict ((ys.map g).map (up M)) l
    have b := fact_shift succ_strict (ys.map g) l
    have T := a.trans (b.trans (facts ys l src).symm)
    change Fct (((ys.map g).map (up M)).map (kShift M)) l ↔ Fct ys l at T
    have E : ((ys.map g).map (up M)).map (kShift M)=ys.map h := by
      rw [List.map_map,List.map_map]
      apply List.map_congr_left
      intro x _
      rfl
    rw [E] at T
    exact T.symm

theorem finite_completion_under_signed_map {F : Finset (IterUlt M)} {h : IterUlt M→IterUlt M}
    (ord : ∀ p∈F,∀ q∈F,p<q ↔ h p<h q)
    (facts : ∀ zs m,(∀ z∈zs,z∈F) → (Fct zs m ↔ Fct (zs.map h) m))
    {c : IterUlt M} (hc : c∈F) {xs us ys : List (IterUlt M)} (l : ℕ)
    (X : ∀ x∈xs,x∈F) (U : ∀ u∈us,u∈F) (Y : ∀ y∈ys,y∈F) :
    (SubtleOmega.Answer (SubtleOmega.BelowR Fct (h c))
        (xs.map h) l (us.map h) (ys.map h) ∧
      Fct (SubtleOmega.fList (xs.map h) (us.map h) (ys.map h) l) (l+us.length)) ↔
    (SubtleOmega.Answer (SubtleOmega.BelowR Fct c) xs l us ys ∧
      Fct (SubtleOmega.fList xs us ys l) (l+us.length)) := by
  open SubtleOmega SubtleReflection in
  have below (zs : List (IterUlt M)) (m : ℕ) (Z : ∀ z∈zs,z∈F) :
      BelowR Fct (h c) (zs.map h) m ↔ BelowR Fct c zs m := by
    unfold BelowR
    rw [List.getLast?_map]
    refine and_congr (facts zs m Z).symm ?_
    cases e : zs.getLast? with
    | none => simp
    | some z =>
      have mz := Z z (List.mem_of_getLast? e)
      simp only [Option.map_some, Option.some.injEq, forall_eq']
      exact (ord z mz c hc).symm
  open SubtleOmega in
  have km (k : ℕ) (z : IterUlt M) (hz : z∈kList xs us ys l k) : z∈F := by
    unfold kList at hz
    simp only [List.mem_append] at hz
    rcases hz with ((hx|hu)|hd)|hy
    · exact X _ (List.mem_of_mem_take hx)
    · exact U _ (List.mem_of_mem_take hu)
    · exact X _ (List.mem_of_mem_drop (List.mem_of_mem_dropLast hd))
    · exact Y _ (List.mem_of_mem_take hy)
  open SubtleOmega in
  have fm (z : IterUlt M) (hz : z∈fList xs us ys l) : z∈F := by
    unfold fList at hz
    simp only [List.mem_append] at hz
    rcases hz with (((hx|hu)|hd)|hy)|ht
    · exact X _ (List.mem_of_mem_take hx)
    · exact U _ hu
    · exact X _ (List.mem_of_mem_drop (List.mem_of_mem_dropLast hd))
    · exact Y _ hy
    · exact X _ (List.mem_of_mem_drop ht)
  open SubtleOmega in
  rw [answer_iff,answer_iff,fList_map,(facts (fList xs us ys l) _ fm).symm]
  refine and_congr (and_congr ?_ ?_) Iff.rfl
  · have K : Keeps F.toList h :=
      fun p hp q hq=>(ord p (Finset.mem_toList.1 hp) q (Finset.mem_toList.1 hq))
    exact K.place (fun x hx=>Finset.mem_toList.2 (X _ hx)) (fun y hy=>Finset.mem_toList.2 (Y _ hy)) l
  · simp only [List.length_map,kList_map]
    exact forall₂_congr (fun k _=>below _ _ (km k))

#print axioms ae_insert_second
#print axioms kShift_signed_back
#print axioms kShift_mover_at_second
#print axioms finite_second_application
#print axioms finite_completion_under_signed_map
end LogicUnity.CrossRepo.DotBetweenSeedApplication
