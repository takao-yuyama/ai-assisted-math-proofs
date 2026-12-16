import WNGraphPairBoundaryCycles
namespace WellNestedWordProblem.GraphPair
variable {T D:Type}

abbrev Flag (T:Type) := T×Bool
abbrev Active (A:Finset T) := {f:Flag T // f.1∈A}

/-- A turn in the target labels at most one Whitehead edge of the
piece. An occupied half-edge names a vertex upstairs, and every such
vertex has an incident half-edge. Multiple edges are retained. -/
structure LocalPiece (germ:Flag T→D) where
  used : Finset T
  V : Type
  owner : Active used→V
  full : Function.Surjective owner
  imageGerm : V→D
  maps_to : ∀f,imageGerm (owner f)=germ f.val

abbrev PieceCode (T:Type) := Finset T × (Flag T→Flag T)

def ValidCode (germ:Flag T→D) (u:PieceCode T) :=
  ∀f:Flag T,f.1∈u.1 → (u.2 f).1∈u.1 ∧ u.2 (u.2 f)=u.2 f ∧ germ (u.2 f)=germ f

abbrev CodeVertex (u:PieceCode T) := {f:Flag T // f.1∈u.1 ∧ u.2 f=f}

def codeOwner {germ:Flag T→D} {u:PieceCode T} (h:ValidCode germ u) (f:Active u.1) : CodeVertex u :=
  ⟨u.2 f.val,(h f.val f.property).1,(h f.val f.property).2.1⟩

theorem code_full {germ:Flag T→D} {u:PieceCode T} (h:ValidCode germ u) :
    Function.Surjective (codeOwner h) := by
  rintro ⟨f,active,fix⟩
  exact ⟨⟨f,active⟩,Subtype.ext fix⟩

/-- Every finite local incidence type has a code in one finite space.
The induced equivalence preserves *each* labelled endpoint and its
target germ, not just the number of vertices or edges. -/
theorem encode_piece (germ:Flag T→D) (P:LocalPiece germ) :
    ∃(lab:Flag T→Flag T) (valid:ValidCode germ (P.used,lab)) (e:P.V ≃ CodeVertex (P.used,lab)),
      (∀f:Active P.used,e (P.owner f)=codeOwner valid f) ∧
      ∀v,germ (e v).val=P.imageGerm v := by
  classical
  choose pick right using P.full
  let lab (f:Flag T) := if h:f.1∈P.used then (pick (P.owner ⟨f,h⟩)).val else f
  have at_ (f:Active P.used) : lab f.val=(pick (P.owner f)).val := by simp [lab,f.property]
  have valid:ValidCode germ (P.used,lab) := by
    intro f active
    let a:Active P.used := ⟨f,active⟩
    have e:lab f=(pick (P.owner a)).val := at_ a
    change (lab f).1∈P.used ∧ lab (lab f)=lab f ∧ germ (lab f)=germ f
    rw [e]
    refine ⟨(pick _).property,?_,?_⟩
    · rw [at_,right]
    · rw [←P.maps_to, right]; exact P.maps_to a
  let encode (v:P.V) : CodeVertex (P.used,lab) :=
    ⟨(pick v).val,(pick v).property,by change lab (pick v).val=(pick v).val; rw [at_,right]⟩
  let decode (u:CodeVertex (P.used,lab)) := P.owner ⟨u.val,u.property.1⟩
  let e:P.V ≃ CodeVertex (P.used,lab) := {
    toFun := encode
    invFun := decode
    left_inv := right
    right_inv := fun u=>Subtype.ext (by
      have e := at_ (⟨u.val,u.property.1⟩:Active P.used)
      exact e.symm.trans u.property.2) }
  refine ⟨lab,valid,e,fun f=>Subtype.ext (at_ f).symm,?_⟩
  intro v
  change germ (pick v).val=P.imageGerm v
  rw [←P.maps_to,right]

theorem finite_piece_catalog [Fintype T] (germ:Flag T→D) : Finite {u:PieceCode T // ValidCode germ u} := by infer_instance

end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.encode_piece
