import WellNestedWordProblem.MalnormalSpecialQuotients.RefinedEquivalence
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCover

/-! Cubes in the double-dot cover, with the directions named by the
actual hyperplanes of the base. A corner is a subset of directions.
Its sheet differs from the initial sheet in exactly those coordinates. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V:Type} {E:L→L→Prop} (X:Local E V)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotCubes : DecidableEq (Hyperplane X):=Classical.decEq _

noncomputable def bits (S:Finset (Hyperplane X)) : Mask X:=fun h=>if h∈S then 1 else 0

@[simp] theorem bits_empty : bits X ∅=0:=by ext h; simp [bits]

theorem bits_injective : Function.Injective (bits X) := by
  intro s t e
  ext h
  by_contra! neq
  have at_h:=congrFun e h
  by_cases a:h∈s <;> by_cases b:h∈t <;> simp_all [bits]

theorem bits_union {s t:Finset (Hyperplane X)} (sep:Disjoint s t) :
    bits X (s∪t)=bits X s+bits X t := by
  ext h
  by_cases a:h∈s <;> by_cases b:h∈t
  · exact (Finset.disjoint_left.mp sep a b).elim
  all_goals simp [bits,a,b]

@[simp] theorem bits_singleton (h:Hyperplane X) : bits X {h}=unit X h := by classical ext k; simp [bits,unit]

structure Cube where
  axes : Finset (Hyperplane X)
  sheet : Mask X
  point : Finset (Hyperplane X)→V
  support : ∀s,point (s∩axes)=point s
  edges : ∀s,s⊆axes → ∀h∈axes,h∉s → (refined X).edge h (point s) (point (insert h s))
  comm : ∀a∈axes,∀b∈axes,a≠b → adj X a b

namespace Cube
variable {X}

def corner (C:Cube X) (s:Finset (Hyperplane X)) : Sheets X:=(C.point s,C.sheet+bits X s)

theorem sheet_injective (C:Cube X) : Function.Injective (fun s=>(C.corner s).2) := by
  intro s t e
  exact bits_injective X (add_left_cancel e)

theorem edge (C:Cube X) {s:Finset (Hyperplane X)} (hs:s⊆C.axes) {a:Hyperplane X}
    (ha:a∈C.axes) (off:a∉s) :
    (cover X).edge (color X a) (C.corner s) (C.corner (insert a s)) := by
  obtain ⟨e,h⟩:=C.edges s hs a ha off
  refine ⟨e,?_⟩
  change C.sheet+bits X (insert a s)=C.sheet+bits X s+unit X (crossed X true (color X a) (C.point s) (C.point (insert a s)) e)
  rw [h,show insert a s=s∪{a} by ext b; simp [or_comm],bits_union X (Finset.disjoint_singleton_right.mpr off),
    bits_singleton,add_assoc]

def Contains (C:Cube X) (t:Mask X) : Prop := ∃s⊆C.axes,(C.corner s).2=t

noncomputable def atSheet (C:Cube X) (t:Mask X) (hit:C.Contains t) : Sheets X :=
  C.corner hit.choose

theorem atSheet_eq (C:Cube X) {t:Mask X} (hit:C.Contains t) (s:Finset (Hyperplane X))
    (eq:(C.corner s).2=t) : C.atSheet t hit=C.corner s :=
  congrArg C.corner (C.sheet_injective (hit.choose_spec.2.trans eq.symm))

def vertex (p:Sheets X) : Cube X where
  sheet:=p.2
  axes:=∅
  point:=fun _=>p.1
  support _:=rfl
  edges _ _ _ a _:=False.elim (Finset.notMem_empty _ a)
  comm _ a _ _ _:=False.elim (Finset.notMem_empty _ a)

@[simp] theorem vertex_corner (p:Sheets X) : (vertex p : Cube X).corner ∅=p:=by cases p; simp [vertex,corner]

/-- A face is the subcube obtained by setting a disjoint set b of
coordinates to one and the remaining absent coordinates to zero. -/
def Face (C D:Cube X) : Prop := ∃b⊆D.axes, Disjoint b C.axes ∧ C.axes⊆D.axes ∧
     ∀s,s⊆C.axes → C.corner s=D.corner (b∪s)

theorem Face.refl (C:Cube X) : Face C C := ⟨∅,Finset.empty_subset _,Finset.disjoint_empty_left _,Finset.Subset.rfl,by simp⟩

theorem Face.trans {A B C:Cube X} (ab:Face A B) (bc:Face B C) : Face A C := by
  obtain ⟨r,hr,dr,sub,h⟩:=ab
  obtain ⟨s,hs,ds,sub',k⟩:=bc
  refine ⟨s∪r,Finset.union_subset hs (hr.trans sub'),Finset.disjoint_union_left.mpr ⟨ds.mono_right sub,dr⟩,sub.trans sub',?_⟩
  intro t ht
  rw [h t ht,k (r∪t) (Finset.union_subset hr (ht.trans sub)),Finset.union_assoc]

theorem Face.corners {A B:Cube X} (le:Face A B) {s} (hit:s⊆A.axes) :
    ∃t⊆B.axes,A.corner s=B.corner t := by
  obtain ⟨b,hb,_,sub,eq⟩:=le
  exact ⟨b∪s,Finset.union_subset hb (hit.trans sub),eq s hit⟩

theorem Face.atSheet {A B:Cube X} (le:Face A B) {t} (ha:A.Contains t) :
    ∃hb:B.Contains t,A.atSheet t ha=B.atSheet t hb := by
  obtain ⟨s,hs,eq⟩:=le.corners ha.choose_spec.1
  have ref:(B.corner s).2=t := (congrArg Prod.snd eq.symm).trans ha.choose_spec.2
  let hb:B.Contains t:=⟨s,hs,ref⟩
  exact ⟨hb,eq.trans (B.atSheet_eq hb s ref).symm⟩

theorem vertex_face (C:Cube X) {s} (hs:s⊆C.axes) : Face (vertex (C.corner s)) C := by
  refine ⟨s,hs,Finset.disjoint_empty_right _,Finset.empty_subset _,?_⟩
  intro t ht
  have e:t=∅:=Finset.subset_empty.mp ht
  simp [e]

end Cube
#print axioms Cube.Face.atSheet
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

