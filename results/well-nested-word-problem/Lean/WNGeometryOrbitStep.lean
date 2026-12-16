import WNGeometryComponentGenerators
import WNGeometryPairStabilizer

/-! A path in the graph of translated pole pairs is equivalent to a
word in the base stabilizer and the elements giving genuine crossings. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {G Y:Type} [Group G] [TopologicalSpace Y]
variable (α:G→*Y≃ₜY) (p q:Y)

def orbitPoints (g:G):Set Y:=α g '' ({p,q}:Set Y)

def pairStep (u v:G):Prop:=
  orbitPoints α p q u=orbitPoints α p q v ∨
  (Disjoint (orbitPoints α p q v) (orbitPoints α p q u) ∧
    α u q∉connectedComponentIn (orbitPoints α p q v)ᶜ (α u p))

def crossingElements:Set G:={g | Disjoint (orbitPoints α p q g) {p,q} ∧ q∉connectedComponentIn (orbitPoints α p q g)ᶜ p}

theorem image_orbitPoints (u v:G):α u '' orbitPoints α p q v=orbitPoints α p q (u*v):=by
  dsimp only [orbitPoints]; rw [Set.image_image,map_mul]; rfl

theorem pair_step_iff (u v:G):
    pairStep α p q u v ↔ u⁻¹*v∈({g:G | orbitPoints α p q g={p,q}} ∪ crossingElements α p q) := by
  let P:=({p,q}:Set Y); let f:=α u; let r:=u⁻¹*v; let Q:=orbitPoints α p q r
  have image:f '' Q=orbitPoints α p q v:=by
    change α u '' orbitPoints α p q (u⁻¹*v)=_; rw [image_orbitPoints,mul_inv_cancel_left]
  change f '' P=orbitPoints α p q v ∨ (Disjoint (orbitPoints α p q v) (f '' P) ∧
    f q∉connectedComponentIn (orbitPoints α p q v)ᶜ (f p)) ↔ Q=P ∨ (Disjoint Q P ∧ q∉connectedComponentIn Qᶜ p)
  rw [←image,Set.disjoint_image_iff f.injective]
  constructor
  · rintro (eq|⟨dis,sep⟩)
    · left; exact (Set.image_injective.mpr f.injective eq).symm
    · right; refine ⟨dis,?_⟩; intro h
      have pQ:p∈Qᶜ:=Set.disjoint_left.mp dis.symm (by simp [P])
      have inImg:=Set.mem_image_of_mem f h
      rw [f.image_connectedComponentIn pQ,f.image_compl] at inImg
      exact sep inImg
  · rintro (eq|⟨dis,sep⟩)
    · left; exact congrArg (f '' ·) eq.symm
    · right; refine ⟨dis,?_⟩
      have pQ:p∈Qᶜ:=Set.disjoint_left.mp dis.symm (by simp [P])
      rw [←f.image_compl,←f.image_connectedComponentIn pQ]
      rintro ⟨z,hz,eq⟩; exact sep ((f.injective eq) ▸ hz)

def componentGroup:=Subgroup.closure ({g:G | orbitPoints α p q g={p,q}}∪crossingElements α p q)

theorem path_component_group (u v:G):
    Relation.EqvGen (pairStep α p q) u v ↔ u⁻¹*v∈componentGroup α p q := by
  have same:pairStep α p q=(fun i j=>i⁻¹*j∈({g:G | orbitPoints α p q g={p,q}}∪crossingElements α p q)):=by
    funext i j; exact propext (pair_step_iff α p q i j)
  rw [same]; exact TreeSplitting.translation_paths _ _ _

def crossingComponent:Set (Set Y):=
  {Z | ∃g:G,Relation.EqvGen (pairStep α p q) 1 g ∧ Z=orbitPoints α p q g}

theorem stabilizes_component (g:G):
    (fun Z:Set Y=>α g '' Z) '' crossingComponent α p q=crossingComponent α p q ↔ g∈componentGroup α p q:=by
  let H:=componentGroup α p q
  have path (u:G):Relation.EqvGen (pairStep α p q) 1 u ↔ u∈H:=by simpa only [inv_one,one_mul] using path_component_group α p q 1 u
  constructor
  · intro same
    have top:orbitPoints α p q 1∈crossingComponent α p q:=⟨1,.refl _,rfl⟩
    have member:=mem_image_of_mem (fun Z:Set Y=>α g '' Z) top
    rw [same] at member
    obtain ⟨k,reach,eq⟩:=member
    change α g '' orbitPoints α p q 1=orbitPoints α p q k at eq
    rw [image_orbitPoints,mul_one] at eq
    exact (path g).mp (.trans _ _ _ reach (.rel _ _ (Or.inl eq.symm)))
  · intro hg; apply Subset.antisymm
    · rintro _ ⟨_,⟨k,reach,rfl⟩,rfl⟩
      exact ⟨g*k,(path _).mpr (H.mul_mem hg ((path k).mp reach)),image_orbitPoints α p q g k⟩
    · rintro _ ⟨k,reach,rfl⟩
      refine ⟨_,⟨g⁻¹*k,(path _).mpr (H.mul_mem (H.inv_mem hg) ((path k).mp reach)),rfl⟩,?_⟩
      change α g '' orbitPoints α p q (g⁻¹*k)=_
      rw [image_orbitPoints,mul_inv_cancel_left]

#print axioms path_component_group
#print axioms stabilizes_component
end WellNestedWordProblem.Geometry.RayBoundary
