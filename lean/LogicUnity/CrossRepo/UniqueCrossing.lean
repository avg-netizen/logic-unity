import LogicUnity.CrossRepo.HigherBracketClosure
import Proofs.Dec8.IV6MovedTerminalProfiles

/-! At a blocked level-three stage, a sufficiently high image can
satisfy the current source and every earlier upper test. This forces
one earlier source to have its last selected hit in the current gap. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem gap_covered (hR : presents (·≤1) true R)
    {a x : O} (ax : a<x) (xb : x<nextEpsLevel hR a 2) (l : x∈level R 1) :
    nextEpsLevel hR x 0 ≤ insideCap hR a 2 x := by
  obtain ⟨_,b,B,r⟩ := l
  have N := nextEpsLevel_isLeast hR x 0
  exact (B.unique N) ▸ ((insideCap_spec hR a 2 ax xb).2.2 _ B.1.2.le).mp r

/-- An arbitrarily high image can move the current local cap exactly
for a selected source outside level one. A level-one atom can be
sent to level one. Both choices preserve its tests in its own gap. -/
theorem high_ordinary_gap_trial (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a 2)
    (closed : ∀ x∈F,a<x → (ω:O)^x=x → x∉level R 1 → insideCap hR a 2 x∈F)
    (de : (ω:O)^d=d) (old : ∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d)
    (i : SelectedAbove a F)
    (prev : {j : SelectedAbove a F // j < i}→O)
    (valid : OrderedHistoryValid (nextEpsLevel hR d 2) (LevelThreeBracketStep hR a d F) i prev)
    {p : O} (pb : p<nextEpsLevel hR d 2) :
    ∃ y<nextEpsLevel hR d 2, p<y ∧ d<y ∧ (∀ j,prev j<y) ∧ (ω:O)^y=y ∧
      (i.val.val.val∈level R 1 → y∈level R 1) ∧
      let u := i.val.val.val
      let H := localTrialAtoms a d F i prev y
      ∀ z∈F, u≤z → z<nextEpsLevel hR u 0 →
        y≤(EpsTerm.code z).val H ∧
          (u∈F → (z ≤ insideCap hR a 2 u ↔ (EpsTerm.code z).val H ≤ insideCap hR d 2 y)) := by
  let u := i.val.val.val
  let E := selectedEpsilonSupport a F
  let J := E.filter (fun v=>v.val≤u)
  let I := {v : EpsilonAtom // v∈J}
  let r : I := ⟨i.val.val,Finset.mem_filter.mpr ⟨i.val.property,le_rfl⟩⟩
  let f (j : I) := j.val.val
  let H := localTrialAtoms a d F i prev
  let g (j : I) := H 0 j.val
  let B := nextEpsLevel hR d 2
  have db := (nextEpsLevel_isLeast hR d 2).1.2
  have b1 : B∈level R 1 := (nextEpsLevel_isLeast hR d 2).1.1.1
  have fm : StrictMono f := fun _ _ h=>h
  have fe (j : I) : (ω:O)^f j=f j := j.val.property
  have top (j : I) : j≤r := (Finset.mem_filter.mp j.property).2
  have strict (j : I) (ne : j≠r) : j.val.val<u := lt_of_le_of_ne (top j) (fun e=>ne (Subtype.ext (Subtype.ext e)))
  have mem (j : I) : j.val∈E := (Finset.mem_filter.mp j.property).1
  let prior (j : I) (ne : j≠r) (aj : a<j.val.val) : {k : SelectedAbove a F // k < i} :=
    ⟨⟨⟨j.val,mem j⟩,aj⟩,strict j ne⟩
  have first (j : I) (ne : j≠r) (ja : j.val.val<a) : g j=j.val.val := by
    unfold g H localTrialAtoms
    rw [dif_neg (strict j ne).ne,dif_neg (fun h=>ja.not_gt h.2.1),if_neg ja.ne]
  have anchor (j : I) (ne : j≠r) (ja : j.val.val=a) : g j=d := by
    unfold g H localTrialAtoms
    rw [dif_neg (strict j ne).ne,dif_neg (fun h=>ja.not_gt h.2.1),if_pos ja]
  have above (j : I) (ne : j≠r) (aj : a<j.val.val) : g j=prev (prior j ne aj) := by
    unfold g H localTrialAtoms
    rw [dif_neg (strict j ne).ne,dif_pos ⟨mem j,aj,strict j ne⟩]
  have gm {j k : I} (jn : j≠r) (kn : k≠r) (jk : j<k) : g j<g k := by
    change j.val.val<k.val.val at jk
    rcases lt_trichotomy k.val.val a with ka|ka|ak
    · rw [first k kn ka,first j jn (jk.trans ka)]
      exact jk
    · rw [anchor k kn ka,first j jn (jk.trans_eq ka)]
      exact old _ (mem j) (jk.trans_eq ka)
    · rw [above k kn ak]
      have dk := (valid.2.2 (prior k kn ak)).1
      rcases lt_trichotomy j.val.val a with ja|ja|aj
      · rw [first j jn ja]
        exact (old _ (mem j) ja).trans dk
      · rw [anchor j jn ja]
        exact dk
      · rw [above j jn aj]
        exact valid.1 (show prior j jn aj < prior k kn ak from jk)
  have gb (j : I) (ne : j≠r) : (ω:O)^g j=g j ∧ g j<B := by
    rcases lt_trichotomy j.val.val a with ja|ja|aj
    · rw [first j ne ja]
      exact ⟨j.val.property,(old _ (mem j) ja).trans db⟩
    · rw [anchor j ne ja]
      exact ⟨de,db⟩
    · rw [above j ne aj]
      exact ⟨(valid.2.2 _).2.1,valid.2.1 _⟩
  let G (y : O) := EpsTerm.bindRoot r g y
  have trial (y : O) : (fun j : I=>H y j.val)=G y := by
    funext j
    by_cases h : j=r
    · subst j
      unfold G
      rw [EpsTerm.bindRoot_self]
      exact dif_pos rfl
    · unfold G EpsTerm.bindRoot g H localTrialAtoms
      rw [if_neg h,dif_neg (strict j h).ne,dif_neg (strict j h).ne]
  let N := nextEpsLevel hR u 0
  have S (z : O) (zf : z∈F) (zn : z<N) : (EpsTerm.code z).support⊆J := by
    intro v hv
    exact Finset.mem_filter.mpr ⟨support_le_selectedEpsilonSupport
      (Finset.mem_insert_of_mem zf) hv,(epsilon_support_le_iff_below_next hR).mpr zn v hv⟩
  let t (z : O) (zf : z∈F) (zn : z<N) := (EpsTerm.code z).restrict J (S z zf zn)
  have base (z : O) (zf : z∈F) (zn : z<N) :
      (t z zf zn).Valid f ∧ (t z zf zn).val f=z :=
    ⟨(EpsTerm.valid_restrict Subtype.val _ J _).mpr (EpsTerm.code_valid z),
      (EpsTerm.val_restrict Subtype.val _ J _).trans (EpsTerm.val_code z)⟩
  have moved (y z : O) (zf : z∈F) (zn : z<N) :
      (t z zf zn).val (G y)=(EpsTerm.code z).val (H y) := by
    rw [←trial]
    exact EpsTerm.val_restrict (H y) _ J _
  let c := insideCap hR a 2 u
  have localC (low : u∉level R 1) (uf : u∈F) : c<N ∧ c∈F := by
    obtain ⟨b,bn,cap⟩ := not_level_one_cap_below_next_epsilon hR low
    have eq : c=b := (insideCap_spec hR a 2 i.property (hF u uf)).2.unique cap
    exact ⟨eq.trans_lt bn,closed u uf i.property i.val.val.property low⟩
  let q := max (max p d) (Finset.univ.sup prev)
  have qb : q<B := max_lt (max_lt pb db)
    ((Finset.sup_lt_iff (epsilon_pos (level_epsilon 1 b1))).mpr (fun j _=>valid.2.1 j))
  have existsY : ∃ y<B,q<y ∧ (ω:O)^y=y ∧
      (u∈level R 1 → y∈level R 1) ∧
      (u∉level R 1 → u∈F → RowOneExactCap R y ((EpsTerm.code c).val (H y))) := by
    by_cases low : u∈level R 1
    · obtain ⟨y,yb,qy,yl⟩ := level_succ_cofinal hR (n:=1)
        (nextEpsLevel_isLeast hR d 2).1.1 q qb
      exact ⟨y,yb,qy,level_epsilon 1 yl,fun _=>yl,fun h=>(h low).elim⟩
    by_cases uf : u∈F
    · obtain ⟨cn,cf⟩ := localC low uf
      obtain ⟨tv,tvEq⟩ := base c cf cn
      have cap : RowOneExactCap R u c := (insideCap_spec hR a 2 i.property (hF u uf)).2
      obtain ⟨y,yb,qy,_,ye,exactCap⟩ := realize_moved_terminal_profile hR (t c cf cn) r
        (g:=g) fm fe top tv (tvEq.symm ▸ cap) (tvEq.symm ▸ cn) b1 qb gm
        (fun j ne=>(gb j ne).1) (fun j ne=>(gb j ne).2)
      exact ⟨y,yb,qy,ye,fun h=>(low h).elim,fun _ _=>(moved y c cf cn) ▸ exactCap⟩
    · obtain ⟨y,yb,qy,yl⟩ := level_succ_cofinal hR (n:=0) b1 q qb
      exact ⟨y,yb,qy,yl,fun h=>(low h).elim,fun _ h=>(uf h).elim⟩
  obtain ⟨y,yb,qy,ye,keeps,exactCap⟩ := existsY
  have dy : d<y := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt qy
  have greater (j) : prev j<y := ((Finset.le_sup (f:=prev) (Finset.mem_univ j)).trans
    (le_max_right _ _)).trans_lt qy
  have gy (j : I) (ne : j≠r) : g j<y := by
    rcases lt_trichotomy j.val.val a with ja|ja|aj
    · rw [first j ne ja]
      exact (old _ (mem j) ja).trans dy
    · rw [anchor j ne ja]
      exact dy
    · rw [above j ne aj]
      exact greater _
  have Gm : StrictMono (G y) := EpsTerm.bindRoot_mono r g y top gy gm
  have Ge (j : I) : (ω:O)^G y j=G y j := by
    by_cases ne : j=r
    · subst j
      simpa only [G,EpsTerm.bindRoot_self] using ye
    · simpa only [G,EpsTerm.bindRoot,if_neg ne] using (gb j ne).1
  refine ⟨y,yb,((le_max_left _ _).trans (le_max_left _ _)).trans_lt qy,dy,greater,ye,keeps,?_⟩
  intro _ _ z zf uz zn
  obtain ⟨zv,zval⟩ := base z zf zn
  have zm := EpsTerm.transfer_valid fm Gm fe Ge _ zv
  constructor
  · have le := (EpsTerm.lt_transport fm Gm fe Ge zv
      (show (EpsTerm.eps r).Valid f from trivial) zm (show (EpsTerm.eps r).Valid (G y) from trivial)).not
    have eq : (EpsTerm.eps r).val (G y)=y := EpsTerm.bindRoot_self _ _ _
    rw [not_lt,not_lt,zval,eq,moved y z zf zn] at le
    exact le.mp uz
  · intro uf
    by_cases low : u∈level R 1
    · have upper : (t z zf zn).val (G y)<nextEpsLevel hR y 0 := by
        apply EpsTerm.val_below_epsilon_of_atoms _ (nextEpsLevel_isLeast hR y 0).1.1
        intro j _
        have le := Gm.monotone (top j)
        rw [show G y r=y from EpsTerm.bindRoot_self _ _ _] at le
        exact le.trans_lt (nextEpsLevel_isLeast hR y 0).1.2
      rw [moved y z zf zn] at upper
      exact iff_of_true (zn.le.trans (gap_covered hR i.property (hF u uf) low))
        (upper.le.trans (gap_covered hR dy yb (keeps low)))
    obtain ⟨cn,cf⟩ := localC low uf
    obtain ⟨cv,cval⟩ := base c cf cn
    have cm := EpsTerm.transfer_valid fm Gm fe Ge _ cv
    have le := (EpsTerm.lt_transport fm Gm fe Ge cv zv cm zm).not
    rw [not_lt,not_lt,cval,zval,moved y z zf zn,moved y c cf cn] at le
    rw [(insideCap_spec hR d 2 dy yb).2.unique (exactCap low uf)]
    exact le

def EarlierLastHit (hR : presents (·≤1) true R) (a : O) (F : Finset O)
    (i : SelectedAbove a F) : Prop :=
  let u := i.val.val.val
  ∃ s∈crossingBracketSources hR 2 a F u, ∃ z∈F,
    u≤z ∧ z<nextEpsLevel hR u 0 ∧ z ≤ insideCap hR a 2 s ∧
    ∀ t∈F, t ≤ insideCap hR a 2 s → t≤z

/-- Away from earlier last hits every legal prefix has cofinally
many choices of the next atom. -/
theorem cofinal_trial_of_no_earlier_last_hit (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a 2)
    (closed : ∀ x∈F,a<x → (ω:O)^x=x → x∉level R 1 → insideCap hR a 2 x∈F)
    (de : (ω:O)^d=d) (old : ∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d)
    {i : SelectedAbove a F} (none : ¬EarlierLastHit hR a F i)
    {prev : {j : SelectedAbove a F // j < i}→O}
    (valid : OrderedHistoryValid (nextEpsLevel hR d 2) (LevelThreeBracketStep hR a d F) i prev)
    {q : O} (qb : q<nextEpsLevel hR d 2) :
    ∃ y<nextEpsLevel hR d 2,q<y ∧ (∀ j,prev j<y) ∧ LevelThreeBracketStep hR a d F i prev y := by
  let u := i.val.val.val
  let B := nextEpsLevel hR d 2
  let p := Finset.univ.sup (fun j=>insideCap hR d 2 (prev j))
  have bp := epsilon_pos (level_epsilon 2 (nextEpsLevel_isLeast hR d 2).1.1)
  have pb : p<B := (Finset.sup_lt_iff bp).mpr (fun j _=>
    (insideCap_spec hR d 2 (valid.2.2 j).1 (valid.2.1 j)).1)
  obtain ⟨y,yb,hi,dy,larger,ye,keeps,trial⟩ := high_ordinary_gap_trial hR hF closed de old i prev valid (max_lt qb pb)
  have py : p<y := (le_max_right _ _).trans_lt hi
  let H := localTrialAtoms a d F i prev y
  have anchor : (EpsTerm.code u).val H=y := by
    rw [show u=i.val.val.val from rfl,EpsTerm.code_eps]
    exact dif_pos rfl
  have earlier (x : O) (hx : x∈priorBracketSources hR 2 a F u) :
      insideCap hR d 2 ((EpsTerm.code x).val H)<y := by
    obtain ⟨xf,ax,xu,ex,_⟩ := Finset.mem_filter.mp hx
    let X : EpsilonAtom := ⟨x,ex⟩
    have xe : X∈selectedEpsilonSupport a F := by
      apply support_le_selectedEpsilonSupport (Finset.mem_insert_of_mem xf)
      rw [show x=X.val from rfl,EpsTerm.code_eps]
      exact Finset.mem_singleton_self _
    let j : {j : SelectedAbove a F // j < i} := ⟨⟨⟨X,xe⟩,ax⟩,xu⟩
    have eval : (EpsTerm.code x).val H=prev j := by
      rw [show x=X.val from rfl,EpsTerm.code_eps]
      change H X=prev j
      unfold H localTrialAtoms
      rw [dif_neg (show X.val≠i.val.val.val from xu.ne),dif_pos ⟨xe,ax,xu⟩]
    rw [eval]
    exact (Finset.le_sup (f:=fun k=>insideCap hR d 2 (prev k)) (Finset.mem_univ j)).trans_lt py
  refine ⟨y,yb,(le_max_left _ _).trans_lt hi,larger,dy,ye,
    (higher_trial_iff_compressed hR 2 a d F i prev y).mp ?_,keeps⟩
  intro z zf uz zn
  obtain ⟨yz,localTest⟩ := trial z zf uz zn
  constructor
  · intro x xf claim zc last
    rcases claim with e|cross
    · subst x
      change (EpsTerm.code z).val H ≤ insideCap hR d 2 ((EpsTerm.code u).val H)
      rw [anchor]
      exact (localTest xf).mp zc
    · exact (none ⟨x,cross,z,zf,uz,zn,zc,last⟩).elim
  · intro x xf claim cz _
    rcases claim with e|prior
    · subst x
      change insideCap hR d 2 ((EpsTerm.code u).val H) < (EpsTerm.code z).val H
      rw [anchor]
      exact lt_of_not_ge fun le=>cz.not_ge ((localTest xf).mpr le)
    · exact (earlier x prior).trans_le yz

/-- The obstruction needs a lower bracket from an earlier source,
and that bracket must fall in this very ordinary gap. -/
theorem blocked_stage_requires_last_hit (hR : presents (·≤1) true R)
    {a d : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a 2)
    (closed : ∀ x∈F,a<x → (ω:O)^x=x → x∉level R 1 → insideCap hR a 2 x∈F)
    (de : (ω:O)^d=d) (old : ∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d)
    {i : SelectedAbove a F} (blocked : BlockedLevelThreeStage hR a d F i) :
    let u := i.val.val.val
    ∃ s∈crossingBracketSources hR 2 a F u, ∃ z∈F,
      u≤z ∧ z<nextEpsLevel hR u 0 ∧ z ≤ insideCap hR a 2 s ∧
      ∀ t∈F, t ≤ insideCap hR a 2 s → t≤z := by
  obtain ⟨⟨prev,valid⟩,_,_,_,fail⟩ := blocked
  by_contra none
  obtain ⟨y,yb,_,larger,dy,ye,trial,_⟩ :=
    cofinal_trial_of_no_earlier_last_hit hR hF closed de old none valid
      (nextEpsLevel_isLeast hR d 2).1.2
  exact fail prev valid ⟨y,yb,larger,dy,ye,trial⟩

/-- The same source and the same last selected hit recur at a
fixed blocked stage on a cofinal set of targets. Uniqueness ranges
over all earlier selected interior sources, regardless of level. -/
theorem level_three_failure_unique_crossing (hR : presents (·≤1) true R)
    {a : O} (ha : a∈level R 2)
    (cof : ∀ p<a,∃ d<a,p<d ∧ d∈level R 3) (fail : a∉level R 3) :
    ∃ F : Finset O, a∈F ∧ (∀ x∈F,x<nextEpsLevel hR a 2) ∧
      (∀ x∈F,a<x → (ω:O)^x=x → x∉level R 1 → insideCap hR a 2 x∈F) ∧
      ∃ i : SelectedAbove a F, let u := i.val.val.val
        u∉level R 1 ∧ ∃ s∈F, a<s ∧ s<u ∧ s∈level R 1 ∧ R 1 s u ∧
          (∀ t∈F,a<t → t<u → R 1 t u → t=s) ∧
          (∃ z∈F, u<z ∧ z<nextEpsLevel hR u 0 ∧ z ≤ insideCap hR a 2 s ∧
            (u∈F → insideCap hR a 2 u≤z) ∧
            ∀ t∈F,t ≤ insideCap hR a 2 s → t≤z) ∧
          ∀ p<a, ∃ d<a,p<d ∧ d∈level R 3 ∧
            (∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d) ∧
            BlockedLevelThreeStage hR a d F i := by
  obtain ⟨F,aF,hF,closed,i,blocks⟩ := level_three_failure_fixed_stage_cofinally hR ha cof fail
  obtain ⟨d,_,_,dl,old,block⟩ := blocks 0 (epsilon_pos (level_epsilon 2 ha))
  obtain ⟨s,sm,last⟩ := blocked_stage_requires_last_hit hR hF closed (level_epsilon 3 dl) old block
  obtain ⟨sp,hit⟩ := Finset.mem_filter.mp sm
  obtain ⟨sf,as',su,_,_⟩ := Finset.mem_filter.mp sp
  have reaches := ((insideCap_spec hR a 2 as' (hF s sf)).2.2 _ su.le).mpr hit
  have eu : i.val.val.val∈level R 0 := i.val.val.property
  obtain ⟨z,zf,uz,zn,zc,greatest⟩ := last
  let u := i.val.val.val
  have own (uf : u∈F) : insideCap hR a 2 u≤z := by
    have cap := (insideCap_spec hR a 2 i.property (hF u uf)).2
    have rc := rowOne_transitive hR le_rfl reaches ((cap.2 _ cap.1).mpr le_rfl)
    exact greatest _ (closed u uf i.property i.val.val.property block.2.1)
      (((insideCap_spec hR a 2 as' (hF s sf)).2.2 _ (su.le.trans cap.1)).mp rc)
  have strict : u<z := by
    rcases uz.lt_or_eq with lt|eq
    · exact lt
    have uf : u∈F := (show z=u from eq.symm) ▸ zf
    have pos := epsilon_pos i.val.val.property
    have double := (rowOne_double_iff hR pos).mpr i.val.val.property
    have hit2 := ((insideCap_spec hR a 2 i.property (hF u uf)).2.2 _ le_self_add).mp double
    exact (lt_add_of_pos_right _ pos).trans_le (hit2.trans (own uf))
  refine ⟨F,aF,hF,closed,i,block.2.1,s,sf,as',su,
    reach_level_raises hR 0 su eu reaches,reaches,?_,⟨z,zf,strict,zn,zc,own,greatest⟩,blocks⟩
  intro t tf at' tu tr
  have te := level_epsilon 1 (reach_level_raises hR 0 tu eu tr)
  have tc := ((insideCap_spec hR a 2 at' (hF t tf)).2.2 _ tu.le).mp tr
  have tm : t∈crossingBracketSources hR 2 a F i.val.val.val :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨tf,at',tu,te,fun _ _ h=>h.le.trans tc⟩,tc⟩
  exact Finset.card_le_one.mp block.2.2.2.1 t tm s sm

/-- A selected last hit at or above u prevents any intervening
atom from imposing a joint constraint with an earlier source. -/
theorem intermediate_stage_free (hR : presents (·≤1) true R)
    {a s u z : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a 2)
    (sf : s∈F) (as' : a<s) (sl : s∈level R 1)
    (ue : (ω:O)^u=u) (zf : z∈F) (uz : u≤z) (zc : z ≤ insideCap hR a 2 s)
    {i : SelectedAbove a F} (si : s < i.val.val.val) (iu : i.val.val.val<u) :
    i.val.val.val∉level R 1 ∧ ¬EarlierLastHit hR a F i := by
  have ic := iu.le.trans (uz.trans zc)
  have re := ((insideCap_spec hR a 2 as' (hF s sf)).2.2 _ si.le).mpr ic
  constructor
  · intro L
    have s2 := reach_level_raises hR 1 si L re
    exact (hF s sf).not_ge ((nextEpsLevel_isLeast hR a 2).2 ⟨s2,as'⟩)
  · rintro ⟨t,tm,w,_,_,wn,_,last⟩
    have sm : s∈crossingBracketSources hR 2 a F i.val.val.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨sf,as',si,level_epsilon 1 sl,fun _ _ h=>h.le.trans ic⟩,ic⟩
    have width := (higher_bracket_source_bounds hR hF
      (show i.val.val.val∈level R 0 from i.val.val.property)).2
    have eq := Finset.card_le_one.mp width t tm s sm
    subst t
    have wu := wn.trans_le ((nextEpsLevel_isLeast hR _ 0).2 ⟨ue,iu⟩)
    exact wu.not_ge (uz.trans (last z zf zc))

/-- Even with the entire history below the crossing source fixed,
the source and all intervening atoms can be reassigned above any
prescribed bound. At a blocked stage every such history still fails. -/
theorem cofinal_crossing_reassignment (hR : presents (·≤1) true R)
    {a d s z : O} {F : Finset O} (hF : ∀ x∈F,x<nextEpsLevel hR a 2)
    (closed : ∀ x∈F,a<x → (ω:O)^x=x → x∉level R 1 → insideCap hR a 2 x∈F)
    (de : (ω:O)^d=d) (old : ∀ v∈selectedEpsilonSupport a F,v.val<a → v.val<d)
    {i : SelectedAbove a F} (sf : s∈F) (as' : a<s) (sl : s∈level R 1)
    (zf : z∈F) (uz : i.val.val.val≤z) (zc : z ≤ insideCap hR a 2 s)
    {prev : {j : SelectedAbove a F // j < i}→O}
    (valid : OrderedHistoryValid (nextEpsLevel hR d 2) (LevelThreeBracketStep hR a d F) i prev)
    {q : O} (qb : q<nextEpsLevel hR d 2) :
    ∃ next, OrderedHistoryValid (nextEpsLevel hR d 2) (LevelThreeBracketStep hR a d F) i next ∧
      (∀ j, j.val.val.val.val<s → next j=prev j) ∧
      (∀ j, s≤j.val.val.val.val → q<next j) := by
  let B := nextEpsLevel hR d 2
  let I := SelectedAbove a F
  let P := LevelThreeBracketStep hR a d F
  let Q (j : I) (past : {k : I // k<j}→O) (y : O) :=
    ∀ ji : j < i, P j past y ∧ (j.val.val.val<s → y=prev ⟨j,ji⟩) ∧ (s≤j.val.val.val → q<y)
  have ext (j : I) (past : {k : I // k<j}→O) (v : OrderedHistoryValid B Q j past) :
      ∃ y<B,(∀ k,past k<y) ∧ Q j past y := by
    by_cases ji : j < i
    · have legal : OrderedHistoryValid B P j past :=
        ⟨v.1,v.2.1,fun k=>(v.2.2 k (k.property.trans ji)).1⟩
      rcases lt_or_ge j.val.val.val s with js|sj
      · have eq : past=(fun k=>prev ⟨k.val,k.property.trans ji⟩) := by
          funext k
          have kj : k.val.val.val.val<j.val.val.val := k.property
          exact (v.2.2 k (k.property.trans ji)).2.1 (kj.trans js)
        rw [eq]
        exact ⟨prev ⟨j,ji⟩,valid.2.1 _,fun k=>valid.1
          (show (⟨k.val,k.property.trans ji⟩ : {j : I // j < i}) < ⟨j,ji⟩ from k.property),
          fun _=>⟨valid.2.2 ⟨j,ji⟩,fun _=>rfl,fun bad=>(js.not_ge bad).elim⟩⟩
      · have none : ¬EarlierLastHit hR a F j := by
          rcases sj.eq_or_lt with eq|lt
          · have jl : j.val.val.val∈level R 1 := eq ▸ sl
            have width := (higher_bracket_source_bounds hR hF jl).2
            have empty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero width)
            rintro ⟨t,h,_⟩
            rw [empty] at h
            exact Finset.notMem_empty _ h
          · exact (intermediate_stage_free hR hF sf as' sl i.val.val.property zf uz zc lt ji).2
        obtain ⟨y,yb,qy,larger,step⟩ :=
          cofinal_trial_of_no_earlier_last_hit hR hF closed de old none legal qb
        exact ⟨y,yb,larger,fun _=>⟨step,fun bad=>(bad.not_ge sj).elim,fun _=>qy⟩⟩
    · have b2 := (nextEpsLevel_isLeast hR d 2).1.1
      have supB : Finset.univ.sup past<B :=
        (Finset.sup_lt_iff (epsilon_pos (level_epsilon 2 b2))).mpr (fun k _=>v.2.1 k)
      obtain ⟨y,yb,high,_⟩ := level_succ_cofinal hR (n:=1) b2 _ supB
      exact ⟨y,yb,fun k=>(Finset.le_sup (f:=past) (Finset.mem_univ k)).trans_lt high,
        fun h=>(ji h).elim⟩
  obtain ⟨f,mono,bound,steps⟩ := ordered_assignment_of_valid_extension B Q ext
  exact ⟨fun j=>f j.val,
    ⟨fun _ _ h=>mono h,fun j=>bound _,fun j=>(steps j.val j.property).1⟩,
    fun j=>(steps j.val j.property).2.1,fun j=>(steps j.val j.property).2.2⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cofinal_crossing_reassignment

#print axioms LogicUnity.CrossRepo.intermediate_stage_free
#print axioms LogicUnity.CrossRepo.cofinal_trial_of_no_earlier_last_hit

#print axioms LogicUnity.CrossRepo.high_ordinary_gap_trial
#print axioms LogicUnity.CrossRepo.blocked_stage_requires_last_hit
#print axioms LogicUnity.CrossRepo.level_three_failure_unique_crossing
