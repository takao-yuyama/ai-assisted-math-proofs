import WellNestedWordProblem.MalnormalSpecialQuotients.WallParityChambers

/-! Cutting along any list of wall colours gives convex black
chambers. Distinct chambers with the same vector of parities
are separated at the scale of the lifted walls. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G I:Type} [GroupLaw G] {seeds:List (Set G)} (o:Hull.V seeds)

theorem between_code (W:Set (Set G)) {x y z:Region o} (bt:Between x.val y.val z.val)
    (same:code o W x=code o W z):code o W y=code o W x:=by
  ext U
  have e:U∈code o W x ↔ U∈code o W z:=by rw [same]
  simp only [in_code] at e ⊢
  by_cases inW:U∈W
  · have sides:U∈x.val.chosen ↔ U∈z.val.chosen:=by tauto
    have middle_:U∈x.val.chosen ↔ U∈y.val.chosen:=by
      constructor
      · intro h;exact common_of_between bt ⟨h,sides.mp h⟩
      · intro yU
        by_contra xU
        have Uwall:=y.val.contained yU
        have opposed:=common_of_between bt ⟨(x.val.opposite U Uwall).mpr xU,(z.val.opposite U Uwall).mpr (fun h=>xU (sides.mpr h))⟩
        exact (y.val.opposite U Uwall).mp opposed yU
    tauto
  · tauto

variable (W:I→Set (Set G))
def chamberSet (s:I→Finset (Set G)):Set (Region o):={v|∀i,code o (W i) v=s i}

theorem chamber_between (s:I→Finset (Set G)) {x y z:Region o} (h:Between x.val y.val z.val)
    (hx:x∈chamberSet o W s) (hz:z∈chamberSet o W s):y∈chamberSet o W s:=
  fun i=>(between_code o (W i) h ((hx i).trans (hz i).symm)).trans (hx i)

theorem chamber_points (s:I→Finset (Set G)) (a:Arc (regionDistance o))
    (hx:a.first∈chamberSet o W s) (hz:a.last∈chamberSet o W s) (i) (hi:i≤a.n):a.v i∈chamberSet o W s:=by
  apply chamber_between o W s _ hx hz
  refine ⟨a.first.property.symm.trans (a.v i).property,(a.v i).property.symm.trans a.last.property,?_⟩
  change (regionDistance o).d a.first (a.v i)+(regionDistance o).d (a.v i) a.last=(regionDistance o).d a.first a.last
  rw [a.from_first _ hi,a.to_last _ hi,a.endpoints];omega

theorem chamber_convex (s:I→Finset (Set G)):SetConvex (regionDistance o) (chamberSet o W s) 0:=
  fun a hx hz i hi=>⟨a.v i,chamber_points o W s a hx hz i hi,((regionDistance o).refl _).le⟩

def uSpread (T:Set (Set G)) (S:Nat):Prop:=∀u∈T,∀v∈T,u≠v→∀p∈border o u,∀q∈border o v,S<(regionDistance o).d p q

theorem chambers_apart (S:Nat) (spread:∀i,uSpread o (W i) S)
    {s t:I→Finset (Set G)} (ne:s≠t) (same:∀i,phase (s i)=phase (t i)):
    ∀x∈chamberSet o W s,∀y∈chamberSet o W t,S<(regionDistance o).d x y:=by
  obtain ⟨i,diff⟩:∃i,s i≠t i:=by by_contra! eq;exact ne (funext eq)
  exact fun x hx y hy=>black_separation o (W i) S (spread i) diff (same i) x (hx i) y (hy i)

#print axioms chamber_convex
#print axioms chambers_apart
end
end WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
