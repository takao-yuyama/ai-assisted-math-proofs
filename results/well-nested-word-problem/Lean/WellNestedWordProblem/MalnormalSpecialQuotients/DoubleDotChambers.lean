import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCubes

/-! Face incidence for the augmented mapping cylinder. Black cells
belong to the base, and the red cells belong to the specified
peripheral maps. The incidence between the two layers is the
simplicial mapping cylinder of the map between their face orders. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V I:Type} {E:L→L→Prop} {X:Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotChambers : DecidableEq (Hyperplane X):=Classical.decEq _

structure Peripheral (X:Local E V) where
  W:Type
  Y:Local E W
  vertex:W→V
  map_edge:∀a,∀{x y},Y.edge a x y→X.edge a (vertex x) (vertex y)

structure RedCube (P:Peripheral X) where
  base:Cube X
  point:Finset (Hyperplane X)→P.W
  support:∀s,point (s∩base.axes)=point s
  projects:∀s,P.vertex (point s)=base.point s
  edges:∀s,s⊆base.axes → ∀h∈base.axes,h∉s → P.Y.edge (color X h) (point s) (point (insert h s))

namespace RedCube
variable {P:Peripheral X}

def corner (A:RedCube P) (s:Finset (Hyperplane X)) : P.W×Mask X:=(A.point s,(A.base.corner s).2)

def vertex (p:P.W×Mask X) : RedCube P where
  base:=Cube.vertex (P.vertex p.1,p.2)
  point:=fun _=>p.1
  support _:=rfl
  projects _:=rfl
  edges _ _ _ a _:=False.elim (Finset.notMem_empty _ a)

def Face (A B:RedCube P) : Prop := ∃b⊆B.base.axes,Disjoint b A.base.axes ∧ A.base.axes⊆B.base.axes ∧
    ∀s,s⊆A.base.axes → A.corner s=B.corner (b∪s)

theorem Face.refl (A:RedCube P) : Face A A:=⟨∅,Finset.empty_subset _,Finset.disjoint_empty_left _,Finset.Subset.rfl,by simp⟩

theorem Face.trans {A B C:RedCube P} (ab:Face A B) (bc:Face B C) : Face A C := by
  obtain ⟨r,hr,dr,sub,h⟩:=ab
  obtain ⟨s,hs,ds,sub',k⟩:=bc
  refine ⟨s∪r,Finset.union_subset hs (hr.trans sub'),Finset.disjoint_union_left.mpr ⟨ds.mono_right sub,dr⟩,sub.trans sub',?_⟩
  intro t ht
  rw [h t ht,k (r∪t) (Finset.union_subset hr (ht.trans sub)),Finset.union_assoc]

theorem Face.base {A B:RedCube P} (ab:Face A B) : Cube.Face A.base B.base := by
  obtain ⟨b,h,d,sub,eq⟩:=ab
  refine ⟨b,h,d,sub,fun s hs=>Prod.ext ?_ (congrArg (fun p:P.W×Mask X=>p.2) (eq s hs))⟩
  exact (A.projects s).symm.trans ((congrArg P.vertex (congrArg Prod.fst (eq s hs))).trans (B.projects _))

@[simp] theorem vertex_corner (p:P.W×Mask X) : (vertex p).corner ∅=p := by
  cases p
  simp [corner,vertex]

theorem vertex_face (A:RedCube P) {s} (hs:s⊆A.base.axes) : Face (vertex (A.corner s)) A:=by
  refine ⟨s,hs,Finset.disjoint_empty_right _,Finset.empty_subset _,?_⟩
  intro t ht
  have eq:t=∅:=Finset.subset_empty.mp ht
  simp [eq]

end RedCube

abbrev Cell (Z:I→Peripheral X):=Cube X ⊕ (Σi,RedCube (Z i))

namespace Cell
variable (Z:I→Peripheral X)

inductive Face : Cell Z→Cell Z→Prop
  | black {C D:Cube X}:Cube.Face C D → Face (.inl C) (.inl D)
  | red (i:I) {A B:RedCube (Z i)} : RedCube.Face A B → Face (.inr ⟨i,A⟩) (.inr ⟨i,B⟩)
  | attach {C:Cube X} (i:I) {B:RedCube (Z i)} : Cube.Face C B.base → Face (.inl C) (.inr ⟨i,B⟩)

theorem Face.refl (v:Cell Z) : Face Z v v := by
  obtain c|⟨i,c⟩:=v
  · exact .black (.refl _)
  · exact .red i (.refl _)

theorem Face.trans {u v w:Cell Z} (uv:Face Z u v) (vw:Face Z v w) : Face Z u w := by
  cases uv with
  | black h => cases vw with
               | black k=>exact .black (h.trans k)
               | attach i k=>exact .attach i (h.trans k)
  | attach i h=>cases vw with | red _ k=>exact .attach i (h.trans k.base)
  | red i h=>cases vw with | red _ k=>exact .red i (h.trans k)

def allowed (D:Finset (Hyperplane X)) (t:Mask X) : Cell Z→Prop
  | .inl C=>∃s⊆C.axes,∀h∈D,(C.corner s).2 h=t h
  | .inr _=>True

theorem ascends {D t} {u v:Cell Z} (face:Face Z u v) (hu:allowed Z D t u) : allowed Z D t v := by
  cases face with
  | black face =>
    obtain ⟨s,hs,hit⟩:=hu
    obtain ⟨r,hr,e⟩:=face.corners hs
    exact ⟨r,hr,fun a ha=>(congrFun (congrArg Prod.snd e.symm) a).trans (hit a ha)⟩
  | red | attach => trivial

theorem peripheral_all (D:Finset (Hyperplane X)) (t:Mask X) (i:I) (A:RedCube (Z i)) :
    allowed Z D t (.inr ⟨i,A⟩) := trivial

theorem erase_label {D F:Finset (Hyperplane X)} {t u:Mask X} (sub:D⊆F)
    (extend:∀h∈D,t h=u h) {a:Cell Z} (ha:allowed Z F u a) : allowed Z D t a := by
  cases a with
  | inl C=>obtain ⟨s,hs,m⟩:=ha; exact ⟨s,hs,fun h hh=>(m h (sub hh)).trans (extend h hh).symm⟩
  | inr=>trivial

theorem split (D:Finset (Hyperplane X)) (t:Mask X) (a:Hyperplane X) (c:Cell Z) (hc:allowed Z D t c) :
    ∃v:ZMod 2,allowed Z (insert a D) (Function.update t a v) c := by
  classical
  cases c with
  | inr=>exact ⟨0,trivial⟩
  | inl C=>
    obtain ⟨s,hs,hit⟩:=hc
    refine ⟨(C.corner s).2 a,s,hs,?_⟩
    intro b hb
    by_cases eq:b=a
    · subst b; simp
    · rw [Function.update_of_ne eq]
      exact hit b ((Finset.mem_insert.mp hb).resolve_left eq)

end Cell
#print axioms Cell.split
#print axioms Cell.Face.trans
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

