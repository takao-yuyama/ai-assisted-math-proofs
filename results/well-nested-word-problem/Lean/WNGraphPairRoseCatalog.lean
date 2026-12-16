import WNGraphPairLiftedRank
namespace WellNestedWordProblem.GraphPair
variable {E T:Type} (next:Equiv.Perm T) (dir:T→Direction E)

structure FullRose (p:Piece next dir) : Prop where
  full : ∀t:T,t∈p.val.1
  exact_germ : ∀f h:Flag T,block p f=block p h ↔ turnGerm next dir f=turnGerm next dir h

theorem full_rose_exists [Fintype T] : ∃a:Piece next dir,FullRose next dir a := by
  classical
  let germ:=turnGerm next dir
  let X := Set.range germ
  let P : LocalPiece germ := {
    used := Finset.univ
    V := X
    owner := fun f=>⟨germ f.val,⟨f.val,rfl⟩⟩
    full := by rintro ⟨_,f,rfl⟩; exact ⟨⟨f,Finset.mem_univ _⟩,rfl⟩
    imageGerm := Subtype.val
    maps_to := fun _=>rfl }
  obtain ⟨lab,valid,m,keys,_⟩:=encode_piece germ P
  let p:Piece next dir := ⟨(P.used,lab),valid⟩
  refine ⟨p,fun t=>Finset.mem_univ t,?_⟩
  intro f h
  let f':Active P.used := ⟨f,Finset.mem_univ _⟩
  let h':Active P.used := ⟨h,Finset.mem_univ _⟩
  constructor
  · intro same
    have eq : codeOwner valid f'=codeOwner valid h' := Subtype.ext same
    rw [←keys,←keys] at eq
    exact congrArg Subtype.val (m.injective eq)
  · intro same
    have eq:P.owner f'=P.owner h' := Subtype.ext same
    exact congrArg Subtype.val ((keys f').symm.trans ((congrArg m eq).trans (keys h')))

theorem FullRose.matches {p:Piece next dir} (h:FullRose next dir p) (d:Direction E) : BlockMatch p d p := by
  refine ⟨fun f _=>⟨fun _=>h.full _,fun _=>h.full _⟩,?_⟩
  intro f z hf hz _ _
  rw [h.exact_germ,h.exact_germ,cross_germ,cross_germ,hf,hz]
  exact iff_of_true rfl rfl

/-- Catalogue of exactly the specified nonempty local types. -/
abbrev Allowed (keep:Piece next dir→Prop) := {a:Piece next dir // keep a ∧ a.val.1.Nonempty}

abbrev RoseStars (keep:Piece next dir→Prop) :=
  StarTypes (fun p:Allowed next dir keep=>p.val.val.1) next dir (fun a d b=>BlockMatch a.val d b.val)

def catalog (keep:Piece next dir→Prop) : SplitPattern (RoseStars next dir keep) E T :=
  ⟨next,dir,fun s=>s.val.1.val,fun s d=>(s.val.2 d).val,fun s d h=>s.property d h⟩

theorem seed_star [Fintype T] (base:T) (keep:Piece next dir→Prop)
    (identity:∀p,FullRose next dir p → keep p) :
    ∃s:RoseStars next dir keep,(∀t:T,t∈((catalog next dir keep).core s).val.1) ∧
      ∀d,(catalog next dir keep).neighbor s d=(catalog next dir keep).core s := by
  obtain ⟨p,h⟩:=full_rose_exists next dir
  let a:Allowed next dir keep:=⟨p,identity p h,base,h.full base⟩
  let s:RoseStars next dir keep:=⟨(a,fun _=>a),fun d _=>h.matches next dir d⟩
  exact ⟨s,h.full,fun _=>rfl⟩

end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.seed_star
