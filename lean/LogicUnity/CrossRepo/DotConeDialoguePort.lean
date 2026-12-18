import LogicUnity.CrossRepo.DotConeForestClosure
import LogicUnity.CrossRepo.O15Gain2Block

/-! Conservative operational and literal transport of the gain-2 dialogue grammar. -/
namespace LogicUnity.CrossRepo.DotConeDialogue
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA3 (Zone Regs emptyRegs)
open RawCallOrder RawLiteralReach

def embed : DeepRequests.Term z → DotConeForest.Term z
  | .nil => .nil
  | .node i k => .node (embed i) (embed k)
  | .unit i l => .unit (embed i) (embed l)
  | .mark l b => .mark (embed l) (embed b)
  | .copy b k => .copy (embed b) (embed k)
  | .req c i k => .req c (embed i) (embed k)
  | .om i => .om (embed i)
  | .kf => .kf

@[simp] theorem embed_width (t : DeepRequests.Term z) : (embed t).width=t.width := by
  induction t <;> simp_all [embed,DeepRequests.Term.width,DotConeForest.Term.width]

@[simp] theorem embed_lift (a d : ℕ) (t : DeepRequests.Term z) :
    embed (t.lift a d)=(embed t).lift a d := by
  induction t <;> simp_all [embed,DeepRequests.Term.lift,DotConeForest.Term.lift]

theorem embed_X (f) (t : DeepRequests.Term z) (k) :
    embed (DeepRequests.Term.X f t k)=DotConeForest.Term.X f (embed t) (embed k) := by
  cases z <;> cases f <;> rfl

theorem embed_ok (t : DeepRequests.Term z) (A : ℕ → Prop) (n : ℕ) :
    (embed t).Ok A n ↔ t.Ok A n := by
  induction t generalizing A n <;> simp_all [embed,DeepRequests.Term.Ok,DotConeForest.Term.Ok]

def cap (c : DeepRequests.Cap) : DotConeForest.Cap := ⟨c.form,embed c.list⟩
def caps (cs : List DeepRequests.Cap) := cs.map cap

@[simp] theorem caps_length (cs) : (caps cs).length=cs.length := by simp [caps]

@[simp] theorem caps_push (cs) (c) : caps (cs++[c])=caps cs++[cap c] := by simp [caps]

theorem embed_move {cs f} {t u : DeepRequests.Term z} (h : DeepRequests.Term.Move cs f t u) :
    DotConeForest.Term.Move (caps cs) f (embed t) (embed u) := by
  induction h with
  | node _ ih => exact .node ih
  | req _ ih => exact .req ih
  | unit _ ih => exact .unit (by simpa only [caps_push,cap] using ih)
  | mark _ ih => exact .mark ih
  | deep _ ih => exact .deep (by simpa using ih)
  | @unit0 cs f i => simpa only [embed_X,embed] using (DotConeForest.Term.Move.unit0 (fs:=caps cs) (own:=f) (i:=embed i))
  | @mark0 cs c f l =>
    simpa only [embed_X,embed,embed_lift,caps_push,caps_length,cap] using
      (DotConeForest.Term.Move.mark0 (gs:=caps cs) (F:=cap c) (own:=f) (l:=embed l))
  | @copy cs c f b =>
    simpa only [embed_X,embed,embed_lift,caps_push,caps_length,cap] using
      (DotConeForest.Term.Move.copy (gs:=caps cs) (F:=cap c) (own:=f) (b:=embed b))
  | @reqLeaf z cs f c i hc =>
    have hi : c<(caps cs).length := by simpa using hc
    simpa only [embed_X,embed,embed_lift,caps,List.length_map,List.getElem_map,cap] using
      (DotConeForest.Term.Move.reqLeaf (fs:=caps cs) (own:=f) (c:=c) (i:=embed i) hi)
  | @om cs f i =>
    simpa only [embed,embed_X,embed_lift,caps_length] using
      (DotConeForest.Term.Move.om (fs:=caps cs) (own:=f) (i:=embed i))
  | @kf cs c f =>
    simpa only [embed,embed_X,embed_lift,caps_push,caps_length,cap] using
      (DotConeForest.Term.Move.kf (gs:=caps cs) (F:=cap c) (own:=f))

private theorem embed_rep {f : DeepRequests.Term z → DeepRequests.Term z}
    {g : DotConeForest.Term z → DotConeForest.Term z} (h : ∀ t, embed (f t)=g (embed t))
    (n : ℕ) (t : DeepRequests.Term z) :
    embed (DeepRequests.Term.rep f n t)=DotConeForest.Term.rep g n (embed t) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [DeepRequests.Term.rep_succ,DotConeForest.Term.rep_succ,h,ih]

theorem embed_lim {t : DeepRequests.Term z} {f} (h : DeepRequests.Term.Lim t f) :
    DotConeForest.Term.Lim (embed t) (fun n => embed (f n)) := by
  induction h with
  | node _ ih => exact .node ih
  | req _ ih => exact .req ih
  | unit _ ih => exact .unit ih
  | mark _ ih => exact .mark ih
  | deep _ ih => exact .deep ih
  | nodeLeaf i k =>
    have eq := embed_rep (f := fun j => j.node k) (g := fun j => j.node (embed k)) (fun _ => rfl)
    simp only [embed,eq]
    exact .nodeLeaf (embed i) (embed k)
  | @reqLeaf z c i k =>
    have eq := embed_rep (f := fun j : DeepRequests.Term z => DeepRequests.Term.req c j k) (g := fun j => DotConeForest.Term.req c j (embed k)) (fun _ => by simp [embed])
    simp only [embed,eq]
    exact .reqLeaf c (embed i) (embed k)
  | unitLeaf i l =>
    have eq := embed_rep (f := fun j => j.unit l) (g := fun j => j.unit (embed l)) (fun _ => rfl)
    simp only [embed,eq]
    exact .unitLeaf (embed i) (embed l)
  | markLeaf l b =>
    have eq := embed_rep (f := fun j => j.mark b) (g := fun j => j.mark (embed b)) (fun _ => rfl)
    simp only [embed,eq]
    exact .markLeaf (embed l) (embed b)
  | copyLeaf b k =>
    have eq := embed_rep (f := fun j => j.copy k) (g := fun j => j.copy (embed k)) (fun _ => rfl)
    simp only [embed,eq]
    exact .copyLeaf (embed b) (embed k)


def fr (f : DeepRequests.Fr) : DotConeForest.Fr := ⟨f.a,f.b,f.c⟩
def head : DeepRequests.Head → DotConeForest.Head
  | .node => .node
  | .unit => .unit
  | .mark => .mark
  | .copy => .copy
  | .req c => .req c

@[simp] private theorem look_fr (fs : List DeepRequests.Fr) (c : ℕ) :
    DotConeForest.look (fs.map fr) c=fr (DeepRequests.look fs c) := by
  simp only [DotConeForest.look,DeepRequests.look,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases fs[c]? <;> rfl

private theorem head_row (h : DeepRequests.Head) (e : Regs) (s) (j) :
    (head h).row e (List.map fr s) j=h.row e s j := by
  cases h <;> simp [head,DotConeForest.Head.row,DeepRequests.Head.row,fr,
    DotConeForest.reqRow,DeepRequests.reqRow]

private theorem head_down (h : DeepRequests.Head) (e : Regs) (j) :
    (head h).down e j=h.down e j := by cases h <;> rfl

private theorem head_push (h : DeepRequests.Head) (e : Regs) (s) (j) :
    (head h).push e j (List.map fr s)=List.map fr (h.push e j s) := by
  cases h <;> simp [head,DotConeForest.Head.push,DeepRequests.Head.push,fr]

private def Match (v : DotConeForest.FWord) (w : DeepRequests.FWord) :=
    v.size=w.size ∧ ∀ e s j, v.emit e (List.map fr s) j=w.emit e s j

private theorem Match.empty : Match .empty .empty := ⟨rfl,fun _ _ _ => rfl⟩

private theorem Match.join {v v' : DotConeForest.FWord} {w w' : DeepRequests.FWord}
    (h : Match v w) (k : Match v' w') : Match (v.join v') (w.join w') := by
  exact ⟨by simp [DotConeForest.FWord.join,DeepRequests.FWord.join,h.1,k.1],
    fun e s j => by simp [DotConeForest.FWord.join,DeepRequests.FWord.join,h.1,h.2,k.2]⟩

private theorem Match.head {v : DotConeForest.FWord} {w : DeepRequests.FWord} (h : Match v w)
    (r : DeepRequests.Head) : Match (.headed (head r) v) (.headed r w) := by
  refine ⟨by simp [DotConeForest.FWord.headed,DeepRequests.FWord.headed,h.1],?_⟩
  intro e s j
  simp [DotConeForest.FWord.headed,DeepRequests.FWord.headed,head_row,head_down,head_push,h.2]

private theorem word_match (t : DeepRequests.Term z) : Match (embed t).word t.word := by
  induction t with
  | nil => exact Match.empty
  | node _ _ hi hk => exact hi.join (hk.head .node)
  | unit _ _ hi hl => exact hi.join (hl.head .unit)
  | mark _ _ hl hb => exact hl.join (hb.head .mark)
  | copy _ _ hb hk => exact hb.join (hk.head .copy)
  | req c _ _ hi hk => exact hi.join (hk.head (.req c))
  | om _ hi => exact hi.join (((Match.empty.head .unit).head .mark).head .unit)
  | kf => exact (Match.empty.head .unit).head .mark

theorem embed_rows (t : DeepRequests.Roots) : (embed t).rows=t.rows := by
  exact congrArg (fun p => base++p) ((word_match t).2 emptyRegs [] 3)

#print axioms embed_move
#print axioms embed_lim
#print axioms embed_rows

end LogicUnity.CrossRepo.DotConeDialogue

