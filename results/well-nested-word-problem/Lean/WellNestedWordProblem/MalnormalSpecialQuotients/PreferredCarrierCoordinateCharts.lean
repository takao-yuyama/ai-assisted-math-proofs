import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBasedCarrierModel
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalWallChartEquiv

/-! An equivariant chart of the developed boundary carriers descends
to a chart of the preferred local models. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
noncomputable section

variable {L M U V : Type} [Finite U] [Finite V] {E : L→L→Prop} {F : M→M→Prop}
variable (X : Local E U) (Y : Local F V) (o : U) (p : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreferredCarrierCoordinateCharts : MulAction (loops X o) (sites X o) := Development.deck X o
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreferredCarrierCoordinateCharts_1 : MulAction (loops Y p) (sites Y p) := Development.deck Y p

variable {J : Subgroup (Artin E)} {K : Subgroup (Artin F)}
variable {A : Set (sites X o)} {B : Set (sites Y p)}
variable (P : PreferredBasedCarrierModel X o J A) (Q : PreferredBasedCarrierModel Y p K B)
variable {rootX : baseSite X o∈A} {rootY : baseSite Y p∈B}
variable (C : PreferredCarrierCoordinates X o P rootX) (D : PreferredCarrierCoordinates Y p Q rootY)

theorem preferred_models_chart_of_developed_carrier_chart
    (a : L≃M) (f : A≃B)
    (base : f ⟨baseSite X o,rootX⟩=⟨baseSite Y p,rootY⟩)
    (orbits : ∀ x y : A, (∃ k∈preferredBoundary X o J A, k • y.val=x.val) ↔
      (∃ l∈preferredBoundary Y p K B, l • (f y).val=(f x).val))
    (edges : ∀ l (x y : A), y.val.val=x.val.val*gen E l ↔ (f y).val.val=(f x).val.val*gen F (a l)) :
    ∃ v : P.model.W≃Q.model.W, v P.base=Q.base ∧ (∀ x : A, v (C.site x)=D.site (f x)) ∧
      ∀ l u w, P.model.Y.edge l u w ↔ Q.model.Y.edge (a l) (v u) (v w) := by
  classical
  let q := C.site
  let r := D.site
  have fits (x y : A) : q x=q y ↔ r (f x)=r (f y) :=
    (C.fibers x y).trans ((orbits x y).trans (D.fibers _ _).symm)
  let representative (u : P.model.W) := (C.onto u).choose
  let read (u : P.model.W) := (C.onto u).choose_spec
  let map_ (u : P.model.W) := r (f (representative u))
  have phase (x : A) : map_ (q x)=r (f x) :=
    (fits (representative (q x)) x).mp (read (q x))
  have inj : Function.Injective map_ := by
    intro u v same
    exact (read u).symm.trans (((fits (representative u) (representative v)).mpr same).trans (read v))
  have onto : Function.Surjective map_ := by
    intro v
    obtain ⟨y,rfl⟩ := D.onto v
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨q x,phase x⟩
  let v := Equiv.ofBijective map_ ⟨inj,onto⟩
  have atBase : v P.base=Q.base := by
    rw [←C.based,show v (C.site ⟨baseSite X o,rootX⟩)=D.site (f ⟨baseSite X o,rootX⟩) from phase _,base,D.based]
  refine ⟨v,atBase,phase,?_⟩
  intro l u w
  constructor
  · intro edge
    obtain ⟨x,y,readsX,readsY,road⟩ := (C.edges l u w).mp edge
    exact (D.edges (a l) (v u) (v w)).mpr ⟨f x,f y,
      (phase x).symm.trans (congrArg v readsX),(phase y).symm.trans (congrArg v readsY),
      (edges l x y).mp road⟩
  · intro edge
    obtain ⟨x,y,readsX,readsY,road⟩ := (D.edges (a l) (v u) (v w)).mp edge
    obtain ⟨x',rfl⟩ := f.surjective x
    obtain ⟨y',rfl⟩ := f.surjective y
    exact (C.edges l u w).mpr ⟨x',y',v.injective ((phase x').trans readsX),
      v.injective ((phase y').trans readsY),(edges l x' y').mpr road⟩

end

section

variable {L M U V : Type} [Finite U] [Finite V] {E : L→L→Prop} {F : M→M→Prop}
variable (X : Local E U) (Y : Local F V) (o : U) (p : V)
variable {A : Set (sites X o)} {B : Set (sites Y p)}

omit [Finite U] [Finite V] in
theorem developed_chart_maps_carrier_displacement
    (ir : ∀ a, ¬E a a) (cv : Convex (metric X o) A)
    (a : L→M) (comm : ∀ k l, E k l → F (a k) (a l)) (f : A→B)
    (edges : ∀ l (x y : A), y.val.val=x.val.val*gen E l →
      (f y).val.val=(f x).val.val*gen F (a l)) (x y : A) :
    Artin.reindex a comm (x.val.val⁻¹*y.val.val)=(f x).val.val⁻¹*(f y).val.val := by
  let S : Set (Artin E) := Subtype.val '' A
  have convex : ArtinHull.Convex S := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ t between
    let z : sites X o := ⟨t,metric_convex X o u.property v.property between⟩
    exact ⟨z,cv u hu v hv z between,rfl⟩
  let Z := ArtinHull.local_ S convex ir
  have lift (x : S) : ∃ z : A, z.val.val=x.val := by
    obtain ⟨z,hz,read⟩ := x.property
    exact ⟨⟨z,hz⟩,read⟩
  choose v coords using lift
  let ψ := Artin.reindex a comm
  let read (u : S) := (f (v u)).val.val
  have values {u v' : S} {g : Artin E} (path : Path Z u g v') : read v'=read u*ψ g := by
    induction path with
    | nil => rw [map_one,mul_one]
    | @plus m n g l _ edge ih =>
      have eq := edges l (v m) (v n) (by rw [coords,coords]; exact edge)
      change read n=read m*gen F (a l) at eq
      rw [map_mul,←mul_assoc,show ψ (gen E l)=gen F (a l) from Artin.reindex_gen ..,←ih]
      exact eq
    | @minus m n g l _ edge ih =>
      have eq := edges l (v n) (v m) (by rw [coords,coords]; exact edge)
      change read m=read n*gen F (a l) at eq
      rw [map_mul,map_inv,←mul_assoc,show ψ (gen E l)=gen F (a l) from Artin.reindex_gen ..,
        ←ih,eq,mul_inv_cancel_right]
  let u : S := ⟨x.val.val,x.val,x.property,rfl⟩
  let w : S := ⟨y.val.val,y.val,y.property,rfl⟩
  obtain ⟨g,route⟩ := ArtinHull.connected S convex ir u w
  have plain := path_develop Z Subtype.val (fun _ {_ _} e => e) route
  have eq : x.val.val⁻¹*y.val.val=g := by
    change u.val⁻¹*w.val=g
    rw [plain,inv_mul_cancel_left]
  have left : v u=x := Subtype.ext (Subtype.ext (coords u))
  have right : v w=y := Subtype.ext (Subtype.ext (coords w))
  have loop := values route
  change (f (v w)).val.val=(f (v u)).val.val*ψ g at loop
  rw [left,right] at loop
  rw [eq,loop,inv_mul_cancel_left]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preferred_models_chart_of_developed_carrier_chart
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_chart_maps_carrier_displacement
