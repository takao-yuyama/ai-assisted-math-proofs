import WellNestedWordProblem.CubicalGeometry.PolygonSelectedSides
import WellNestedWordProblem.CubicalGeometry.PolygonPotentials

/-! The two polygons cut along a common chord inherit every active
potential. All chord charges cancel, even when boundary and chord
meet the same peripheral coset several times. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

namespace Potentials
def coversSide (v : Potentials m P) (a : TaggedArc m P) : Prop := ∀u∈v.active, Whole u a

@[simp] theorem covers_append (v : Potentials m P) (s t : List (TaggedArc m P)) :
    v.covers (s++t) ↔ v.covers s ∧ v.covers t := by
  simp only [covers,List.mem_append]
  constructor
  · exact fun h => ⟨fun u hu a ha => h u hu a (Or.inl ha),fun u hu a ha => h u hu a (Or.inr ha)⟩
  · exact fun ⟨l,r⟩ u hu a mem => mem.elim (l u hu a) (r u hu a)

@[simp] theorem covers_cons (v : Potentials m P) (a : TaggedArc m P) (s : List (TaggedArc m P)) :
    v.covers (a::s) ↔ v.coversSide a ∧ v.covers s := by
  constructor
  · exact fun h => ⟨fun u hu => h u hu a (by simp),fun u hu b hb => h u hu b (by simp [hb])⟩
  · rintro ⟨l,r⟩ u hu b mem
    rcases List.mem_cons.mp mem with rfl|h
    · exact l u hu
    · exact r u hu b h

theorem cut_wings (v : Potentials m P) (x : G) (l h r : List (TaggedArc m P)) (a b : TaggedArc m P)
    (loop_ : Chain x x (l++a::(h++b::r))) (whole : v.covers (l++a::(h++b::r)))
    (K : Nat) (near : WellNestedWordProblem.CubicalGeometry.Polygon.SidesNear a.path b.path K) :
    ∃ (c : Nat) (left right : List (TaggedArc m P)) (z w : G), c≤K ∧
      Chain z z left ∧ Chain w w right ∧ v.covers left ∧ v.covers right ∧
      left.length=h.length+2+c ∧ right.length=r.length+l.length+2+c ∧
      v.score (l++a::(h++b::r))=v.score left+v.score right := by
  classical
  obtain ⟨i,hi,j,hj,dist⟩ := near
  let z := a.path.v i
  let w := b.path.v j
  obtain ⟨raw,src,dst,nchord⟩ := electric_geodesic m P z w
  obtain ⟨ch,rfl⟩ := supply raw
  let edges := ch.units 0 ch.path.n (by omega)
  obtain ⟨edgesPath,len,single⟩ := ch.units_data 0 ch.path.n (by omega)
  have walk : Chain z w edges := by
    simp only [Nat.zero_add] at edgesPath
    change Chain ch.path.first ch.path.last edges at edgesPath
    rwa [src,dst] at edgesPath
  let eback := reverseSides edges
  have revWalk : Chain w z eback := backwards _ walk
  have revLen : eback.length=ch.path.n := by simpa only [eback,reverseSides,List.length_map,List.length_reverse,edges] using len
  have coverE : v.covers edges := fun _ _ e he _ => single e he
  have coverR : v.covers eback := by
    intro u _ e he _
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact single t (List.mem_reverse.mp ht)
  let af := a.front i hi
  let ab := a.back i hi
  let bf := b.front j hj
  let bb := b.back j hj
  let left := ab::(h++bf::eback)
  let right := bb::(r++l++af::edges)
  obtain ⟨y,leftPath,sa,rest⟩ := (chain_append _ _).mp loop_
  obtain ⟨t,midPath,sb,rightPath⟩ := (chain_append _ _).mp rest
  have Ka : Chain z z left := by
    refine ⟨by simp [ab,z],(chain_append _ _).mpr ⟨t,?_,by simp [bf,sb],?_⟩⟩
    · simpa [ab] using midPath
    · simpa [bf,w] using revWalk
  have Kb : Chain w w right := by
    refine ⟨by simp [bb,w],(chain_append _ _).mpr ⟨y,(chain_append _ _).mpr ⟨x,?_,leftPath⟩,by simp [af,sa],?_⟩⟩
    · simpa [bb] using rightPath
    · simpa [af,z] using walk
  simp only [covers_append,covers_cons] at whole
  obtain ⟨ctl,ca,cth,cb,ctr⟩ := whole
  have afc : v.coversSide af := fun u hu => a.whole_front u i hi (ca u hu)
  have abc : v.coversSide ab := fun u hu => a.whole_back u i hi (ca u hu)
  have bfc : v.coversSide bf := fun u hu => b.whole_front u j hj (cb u hu)
  have bbc : v.coversSide bb := fun u hu => b.whole_back u j hj (cb u hu)
  refine ⟨ch.path.n,left,right,z,w,nchord.le.trans dist,Ka,Kb,?_,?_,?_,?_,?_⟩
  · simp [left,abc,cth,bfc,coverR]
  · simp [right,bbc,ctr,ctl,afc,coverE]
  · simp [left,revLen]; omega
  · simp [right,show edges.length=ch.path.n from len]; omega
  · unfold score
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    have cA := a.split_charge u (v.value u) i hi (ca u hu)
    have cB := b.split_charge u (v.value u) j hj (cb u hu)
    simp only [left,right,charges_cons,charges_append,eback,reverse_charges]
    dsimp only [af,ab,bf,bb]
    linarith

end Potentials
#print axioms Potentials.cut_wings
end WellNestedWordProblem.CubicalGeometry.Depth
