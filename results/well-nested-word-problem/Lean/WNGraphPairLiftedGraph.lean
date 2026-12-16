import WNGraphPairSplicedBlocks
namespace WellNestedWordProblem.GraphPair
variable {S E T:Type} {next:Equiv.Perm T} {dir:T→Direction E}

namespace Piece
variable (a:Piece next dir)

/-- The connected components of the split Whitehead graph are the
vertices of the source graph over this one star. -/
def rel (u v:CodeVertex a.val) := ∃t:T,∃h:t∈a.val.1,
  codeOwner a.property ⟨(t,true),h⟩=u ∧ codeOwner a.property ⟨(t,false),h⟩=v

abbrev Sites := Quot (rel a)

instance instFiniteSites [Finite T] : Finite (Sites a) := Finite.of_surjective _ (Quot.mk_surjective (r:=rel a))

def site (v:CodeVertex a.val) : Sites a := Quot.mk _ v

theorem turn_site (t:T) (h:t∈a.val.1) :
    site a (codeOwner a.property ⟨(t,true),h⟩)=site a (codeOwner a.property ⟨(t,false),h⟩) :=
  Quot.sound ⟨t,h,rfl,rfl⟩
end Piece

structure SplitPattern (S E T:Type) where
  next : Equiv.Perm T
  dir : T→Direction E
  core : S→Piece next dir
  neighbor : S→Direction E→Piece next dir
  compatible : ∀s d, Socket (fun a:Piece next dir=>a.val.1) next dir (core s) d →
    BlockMatch (core s) d (neighbor s d)

namespace SplitPattern
variable (B:SplitPattern S E T)

def ordinary : Pattern S (Piece B.next B.dir) E T := ⟨fun a=>a.val.1,B.next,B.dir,B.core,B.neighbor,
  fun s d h=>(B.compatible s d h).compatible⟩

theorem rejoin {x:S→ℕ} (g:Gluing B.ordinary.table x) (e:E) (v:B.ordinary.Sockets x e true) :
    BlockMatch (B.core v.val.1) (e,true) (B.core ((B.ordinary.across g e) v).val.1) := by
  have eq:=congrArg Prod.snd (B.ordinary.across_labels g e v)
  change B.neighbor v.val.1 (e,true)=B.core _ at eq
  exact eq ▸ B.compatible _ _ v.property

abbrev V (x:S→ℕ) := Σv:Vertices x, Piece.Sites (B.core v.1)
abbrev Edge (x:S→ℕ) := Σe:E, Σu:B.ordinary.Sockets x e true, BlockMatch.Blocks (B.core u.val.1) (e,true)

def initial {x:S→ℕ} (h:B.Edge x) : B.V x := ⟨h.2.1.val,Piece.site _ h.2.2.val⟩

noncomputable def terminal {x:S→ℕ} (g:Gluing B.ordinary.table x) (h:B.Edge x) : B.V x :=
  ⟨((B.ordinary.across g h.1) h.2.1).val,Piece.site _ (((B.rejoin g h.1 h.2.1).blocks) h.2.2).val⟩

def turnVertex {x:S→ℕ} {t:T} (u:B.ordinary.Occupied x t) : B.V x :=
  ⟨u.val,Piece.site _ (codeOwner (B.core u.val.1).property ⟨(t,true),u.property⟩)⟩

theorem positive_traversal {x:S→ℕ} (g:Gluing B.ordinary.table x) (t:T) (e:E)
    (d:B.dir t=(e,true)) (u:B.ordinary.Occupied x t) :
    ∃h:B.Edge x,h.1=e ∧ B.initial h=B.turnVertex u ∧ B.terminal g h=B.turnVertex (B.ordinary.positiveStep g t e d u) := by
  let v:B.ordinary.Sockets x e true := ⟨u.val,⟨t,Or.inl ⟨u.property,d⟩⟩⟩
  let a:=B.core v.val.1
  let b:=B.core ((B.ordinary.across g e) v).val.1
  let f:Flag T := (t,true)
  let gd:turnGerm B.next B.dir f=(e,true) := d
  let block := codeOwner a.property ⟨f,u.property⟩
  let z:BlockMatch.Blocks a (e,true) := ⟨block,(a.property f u.property).2.2.trans gd⟩
  refine ⟨⟨e,v,z⟩,rfl,rfl,?_⟩
  let m:=B.rejoin g e v
  have hit:active b (cross B.next f) := (m.hits _ gd).mp u.property
  have eq : (m.blocks z).val=codeOwner b.property ⟨cross B.next f,hit⟩ :=
    Subtype.ext (m.blocks_on_flag f u.property gd)
  exact congrArg (fun a:Piece.Sites b=>(⟨((B.ordinary.across g e) v).val,a⟩:B.V x))
    ((congrArg (Piece.site b) eq).trans (Piece.turn_site b (B.next t) hit).symm)

private theorem reverse_traversal {x:S→ℕ} (g:Gluing B.ordinary.table x) (t:T) (e:E)
    (d:B.dir t=(e,false)) (u:B.ordinary.Occupied x (B.next t)) :
    ∃h:B.Edge x,h.1=e ∧ B.initial h=B.turnVertex u ∧ B.terminal g h=B.turnVertex ((B.ordinary.negativeStep g t e d).symm u) := by
  let v:B.ordinary.Sockets x e true := ⟨u.val,⟨t,Or.inr ⟨u.property,by change opposite (B.dir t)=(e,true); rw [d]; rfl⟩⟩⟩
  let a:=B.core v.val.1
  let b:=B.core ((B.ordinary.across g e) v).val.1
  let f:Flag T := (B.next t,false)
  have gd:turnGerm B.next B.dir f=(e,true) := by simp [f,turnGerm,d,opposite]
  let block := codeOwner a.property ⟨f,u.property⟩
  let z:BlockMatch.Blocks a (e,true) := ⟨block,(a.property f u.property).2.2.trans gd⟩
  refine ⟨⟨e,v,z⟩,rfl,?_,?_⟩
  · exact congrArg (fun q:Piece.Sites a=>(⟨v.val,q⟩:B.V x)) (Piece.turn_site a _ u.property).symm
  · let m:=B.rejoin g e v
    have hit:active b (cross B.next f) := (m.hits _ gd).mp u.property
    have eq : (m.blocks z).val=codeOwner b.property ⟨cross B.next f,hit⟩ :=
      Subtype.ext (m.blocks_on_flag f u.property gd)
    have flag : cross B.next f=(t,true) := by simp [f,cross]
    let u':= (B.ordinary.negativeStep g t e d).symm u
    have owner : codeOwner b.property ⟨cross B.next f,hit⟩=codeOwner b.property ⟨(t,true),u'.property⟩ :=
      congrArg (codeOwner b.property) (Subtype.ext flag)
    exact congrArg (fun q:Piece.Sites b=>(⟨((B.ordinary.across g e) v).val,q⟩:B.V x))
      (congrArg (Piece.site b) (eq.trans owner))

/-- Every consecutive pair of lifted turns traverses an actual
upstairs edge in the specified direction and with the specified target
label. This is a closed path on each orbit of the boundary permutation. -/
theorem traverses {x:S→ℕ} (g:Gluing B.ordinary.table x) (t:T) (u:B.ordinary.Occupied x t) :
    ∃h:B.Edge x,h.1=(B.dir t).1 ∧
      if (B.dir t).2 then B.initial h=B.turnVertex u ∧ B.terminal g h=B.turnVertex (B.ordinary.step g t u)
      else B.terminal g h=B.turnVertex u ∧ B.initial h=B.turnVertex (B.ordinary.step g t u) := by
  rcases hd: B.dir t with ⟨e,bit⟩
  cases bit with
  | true =>
    have st : B.ordinary.step g t = B.ordinary.positiveStep g t e hd := by
      unfold Pattern.step
      split <;> rename_i j hj <;> have k := hj.symm.trans hd <;> cases k
      rfl
    rw [st]
    exact B.positive_traversal g t e hd u
  | false =>
    obtain ⟨h,eh,hi,ht⟩:=B.reverse_traversal g t e hd (B.ordinary.negativeStep g t e hd u)
    rw [Equiv.symm_apply_apply] at ht
    refine ⟨h,eh,?_⟩
    have st : B.ordinary.step g t = B.ordinary.negativeStep g t e hd := by
      unfold Pattern.step
      split <;> rename_i j hj <;> have k := hj.symm.trans hd <;> cases k
      rfl
    rw [st]
    exact ⟨ht,hi⟩

end SplitPattern
end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.SplitPattern.traverses
