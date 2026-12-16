import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConvexLocal
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalDevelopmentMetric
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChambers
import WellNestedWordProblem.MalnormalSpecialQuotients.CoreLabels

/-! A convex invariant family of developed sites whose quotient
is compact produces an actual finite peripheral local map within
the original local Salvetti model. Its based image and all its
vertex fibres are specified. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
variable {L V:Type} {E:L→L→Prop} (X:Local E V) [Finite V]
theorem proj_of_path {o:V} (g:sites X o) {v:V} (h:Path X o g.val v):proj X o g=v:=
  (actionHom X g.val).injective ((path_action X (reaches X o g)).trans (path_action X h).symm)

theorem projects_edge (o:V) (a:L) (x y:sites X o) (e:y.val=x.val*gen E a):X.edge a (proj X o x) (proj X o y):=by
  obtain ⟨w,ew,walk⟩:=spell X ((reaches X o x).reverse.append (reaches X o y))
  have singleton:Minimal E [(a,true)]:=by
    apply minimal_of_reduced E 1
    intro b
    by_cases ab:b=a
    · subst b;simp only [trace];exact FreeGroup.IsReduced.singleton
    · simp only [trace,ite_eq_right ab];exact FreeGroup.IsReduced.nil
  have eq:eval E [(a,true)]=eval E w:=by rw [ew,e,inv_mul_cancel_left];simp [eval,letter,SquarePaths.signed]
  cases any_shortest X walk singleton eq with
  | cons _ edge tail=>cases tail;exact edge

@[instance_reducible] def leftAction (H:Subgroup (Artin E)) (Y:Set (Artin E)) (stable:∀h:H,∀x∈Y,h.val*x∈Y):MulAction H Y where
  smul g x:=⟨g.val*x.val,stable g x.val x.property⟩
  one_smul _:=Subtype.ext (one_mul _)
  mul_smul _ _ _:=Subtype.ext (mul_assoc ..)

theorem finite_model_with_development_and_edges (o:V) (ir:∀a,¬E a a) (H:Subgroup (Artin E)) (sub:H≤loops X o)
    (Y:Set (Artin E)) (conv:Convex Y) (at_:1∈Y) (within:Y⊆sites X o)
    (stable:∀h:H,∀x∈Y,h.val*x∈Y) (F:Finset (Artin E)) (compact:∀y:Y,∃h:H,h.val*y.val∈F):
    ∃P:Peripheral X,Finite P.W ∧ ∃p:P.W,P.vertex p=o ∧ loops P.Y p=H ∧ sites P.Y p=Y ∧
      ∃q:Y→P.W,Function.Surjective q ∧ (∀u,P.vertex (q u)=proj X o ⟨u.val,within u.property⟩) ∧
      (∀ u v, q u=q v ↔ ∃ h:H, h.val*v.val=u.val) ∧
      q ⟨1,at_⟩=p ∧
      (∀ (a : L) (x y : P.W), P.Y.edge a x y ↔
        ∃ u v : Y, q u=x ∧ q v=y ∧ v.val=u.val*gen E a) ∧
      (∀ (x : Y) (y : P.W) (g : Artin E), Path P.Y (q x) g y →
        ∃ v : Y, q v=y ∧ v.val=x.val*g) ∧
      (∀ u v : Y, Path P.Y (q u) (u.val⁻¹*v.val) (q v)) := by
  classical
  let _ := leftAction H Y stable
  let base:Y:=⟨1,at_⟩
  let B:=local_ Y conv ir
  have eqv (a:L):Equivariant H (B.edge a):=by
    intro h x y e
    change h.val*y.val=(h.val*x.val)*gen E a
    rw [show y.val=x.val*gen E a from e,mul_assoc]
  let π (v:Y):=proj X o ⟨v.val,within v.property⟩
  have stableπ (g:H) (v:Y):π (g•v)=π v:=by
    apply proj_of_path X
    exact (sub g.property).append (reaches X o ⟨v.val,within v.property⟩)
  let down:Orbit H Y→V:=Quotient.lift π (by rintro a b ⟨g,eq⟩;exact (congrArg π eq).symm.trans (stableπ g b))
  let P:Peripheral X:={
    W:=Orbit H Y
    Y:=quotientLocal B eqv
    vertex:=down
    map_edge:=by
      rintro a _ _ ⟨u,v,rfl,rfl,e⟩
      exact projects_edge X o a ⟨u.val,within u.property⟩ ⟨v.val,within v.property⟩ e }
  let reps:=F.filter (fun u=>u∈Y)
  let toSite (u:reps):Y:=⟨u.val,(Finset.mem_filter.mp u.property).2⟩
  have surj:Function.Surjective (fun k:reps=>point H (toSite k)):=by
    intro p
    obtain ⟨v,rfl⟩:=Quotient.mk_surjective p
    obtain ⟨h,mem⟩:=compact v
    let k:reps:=⟨h.val*v.val,Finset.mem_filter.mpr ⟨mem,stable h _ v.property⟩⟩
    exact ⟨k,orbit_move h v⟩
  refine ⟨P,Finite.of_surjective _ surj,point H base,proj_of_path X _ (.nil o),?_,?_,point H,Quotient.mk_surjective,fun _=>rfl,?_,rfl,fun _ _ _ => Iff.rfl,?_,?_⟩
  · have id:=loops_eq_image B eqv base H.subtype (fun y=>y.val) rfl (fun _ {_ _} h=>h)
        (fun h=>mul_one h.val) (fun h=>connected Y conv ir base (h•base))
    simpa using id
  · ext g
    constructor
    · rintro ⟨p,read⟩
      obtain ⟨v,_,up⟩ := path_lift eqv read base rfl
      have coordinate : v.val = g := by
        simpa only [show base.val = 1 from rfl,one_mul] using
          path_develop B Subtype.val (fun _ {_ _} h => h) up
      exact coordinate ▸ v.property
    · intro h
      let v : Y := ⟨g,h⟩
      obtain ⟨r,path⟩ := connected Y conv ir base v
      have coordinate : r = g := by
        simpa only [show base.val = 1 from rfl,one_mul,show v.val = g from rfl] using
          (path_develop B Subtype.val (fun _ {_ _} h => h) path).symm
      exact ⟨point H v,coordinate ▸ path_project eqv path⟩
  · intro u v
    constructor
    · intro eq
      obtain ⟨h,eh⟩:=Quotient.exact eq
      exact ⟨h,congrArg Subtype.val eh⟩
    · rintro ⟨h,eq⟩
      exact Quotient.sound ⟨h,Subtype.ext eq⟩
  · intro x y g p
    obtain ⟨v,hv,h⟩ := path_lift eqv p x rfl
    exact ⟨v,hv,path_develop B Subtype.val (fun _ {_ _} h => h) h⟩
  · intro u v
    obtain ⟨g,read⟩ := connected Y conv ir u v
    have eq : u.val⁻¹*v.val=g := by
      rw [path_develop B Subtype.val (fun _ {_ _} h => h) read,inv_mul_cancel_left]
    exact eq.symm ▸ path_project eqv read

theorem finite_model_with_development (o:V) (ir:∀a,¬E a a) (H:Subgroup (Artin E)) (sub:H≤loops X o)
    (Y:Set (Artin E)) (conv:Convex Y) (at_:1∈Y) (within:Y⊆sites X o)
    (stable:∀h:H,∀x∈Y,h.val*x∈Y) (F:Finset (Artin E)) (compact:∀y:Y,∃h:H,h.val*y.val∈F):
    ∃P:Peripheral X,Finite P.W ∧ ∃p:P.W,P.vertex p=o ∧ loops P.Y p=H ∧ sites P.Y p=Y ∧
      ∃q:Y→P.W,Function.Surjective q ∧ (∀u,P.vertex (q u)=proj X o ⟨u.val,within u.property⟩) ∧
      ∀u v,q u=q v ↔ ∃h:H,h.val*v.val=u.val:= by
  obtain ⟨P,finite,p,base,loopGroup,dev,q,surj,project,eq,_,_,_,_⟩ :=
    finite_model_with_development_and_edges X o ir H sub Y conv at_ within stable F compact
  exact ⟨P,finite,p,base,loopGroup,dev,q,surj,project,eq⟩

theorem finite_model (o:V) (ir:∀a,¬E a a) (H:Subgroup (Artin E)) (sub:H≤loops X o)
    (Y:Set (Artin E)) (conv:Convex Y) (at_:1∈Y) (within:Y⊆sites X o)
    (stable:∀h:H,∀x∈Y,h.val*x∈Y) (F:Finset (Artin E)) (compact:∀y:Y,∃h:H,h.val*y.val∈F):
    ∃P:Peripheral X,Finite P.W ∧ ∃p:P.W,P.vertex p=o ∧ loops P.Y p=H ∧
      ∃q:Y→P.W,Function.Surjective q ∧ (∀u,P.vertex (q u)=proj X o ⟨u.val,within u.property⟩) ∧
      ∀u v,q u=q v ↔ ∃h:H,h.val*v.val=u.val := by
  obtain ⟨P,finite,p,base,loops_,_,q,surj,over_,fibres⟩ :=
    finite_model_with_development X o ir H sub Y conv at_ within stable F compact
  exact ⟨P,finite,p,base,loops_,q,surj,over_,fibres⟩

#print axioms finite_model_with_development
#print axioms finite_model
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development
