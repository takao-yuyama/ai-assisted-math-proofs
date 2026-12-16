import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBasedCarrierModel

/-! A convex carrier path admits a reading in the refined labels
supported only on walls projected from the carrier. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section

variable {L V S : Type} [Finite V] [Finite S] {E : L→L→Prop} [MulAction (Artin E) S]
variable (X : Local E V) (o : V) (s : S)

omit [Finite S] in
theorem supported_refined_path_in_convex_carrier (ir : ∀ a, ¬E a a)
    (A : Set (sites X o)) (cv : Convex (metric X o) A)
    (x y : sites X o) (hx : x∈A) (hy : y∈A) :
    let Y := actionCover X S
    ∃ h : Artin (adj Y), Path (refined Y) (actionPoint X o s x) h (actionPoint X o s y) ∧
      labelHom Y h=x.val⁻¹*y.val ∧ h∈Artin.inducedSubgroup (adj Y) (·∈actionCarrierWalls X o s A) := by
  let Y := actionCover X S
  let U : Set (Artin E) := Subtype.val '' A
  have convex : ArtinHull.Convex U := by
    rintro _ ⟨x',hx',rfl⟩ _ ⟨y',hy',rfl⟩ t between
    let z : sites X o := ⟨t,metric_convex X o x'.property y'.property between⟩
    exact ⟨z,cv x' hx' y' hy' z between,rfl⟩
  let B := ArtinHull.local_ U convex ir
  have lifts (u : U) : ∃ v∈A, v.val=u.val := u.property
  choose lift atA coord using lifts
  let f (u : U) := actionPoint X o s (lift u)
  let H := Artin.inducedSubgroup (adj Y) (·∈actionCarrierWalls X o s A)
  have lift_edge (a : L) {u v : U} (edge : B.edge a u v) :
      ∃ w : Hyperplane Y, DoubleDot.color Y w=a ∧ (refined Y).edge w (f u) (f v) ∧ gen (adj Y) w∈H := by
    have eq : (lift v).val=(lift u).val*gen E a := by
      rw [coord u,coord v]
      exact edge
    let d : DevelopedEdge X o a := ⟨lift u,lift v,eq,projects_edge X o a _ _ eq⟩
    let w := d.actionWall s
    refine ⟨w,rfl,refines Y a (d.actionEdge s),Subgroup.subset_closure ?_⟩
    exact ⟨w,⟨a,d,atA u,atA v,rfl⟩,rfl⟩
  have supported {u v : U} {g : Artin E} (path : Path B u g v) :
      ∃ h : Artin (adj Y), Path (refined Y) (f u) h (f v) ∧ labelHom Y h=g ∧ h∈H := by
    induction path with
    | nil => exact ⟨1,.nil _,map_one _,H.one_mem⟩
    | plus a _ edge ih =>
      obtain ⟨h,old,read,inside⟩ := ih
      obtain ⟨w,colour_,step,mem⟩ := lift_edge a edge
      exact ⟨h*gen _ w,old.plus w step,by rw [map_mul,read,labelHom_gen,colour_],H.mul_mem inside mem⟩
    | minus a _ edge ih =>
      obtain ⟨h,old,read,inside⟩ := ih
      obtain ⟨w,colour_,step,mem⟩ := lift_edge a edge
      exact ⟨h*(gen _ w)⁻¹,old.minus w step,by rw [map_mul,map_inv,read,labelHom_gen,colour_],
        H.mul_mem inside (H.inv_mem mem)⟩
  let u : U := ⟨x.val,x,hx,rfl⟩
  let v : U := ⟨y.val,y,hy,rfl⟩
  obtain ⟨g,path⟩ := ArtinHull.connected U convex ir u v
  have read : u.val*g=v.val := (path_develop B Subtype.val (fun _ {_ _} e => e) path).symm
  have value : g=x.val⁻¹*y.val := by
    change g=u.val⁻¹*v.val
    rw [←read,inv_mul_cancel_left]
  obtain ⟨h,p,reads,inH⟩ := supported path
  have left : lift u=x := Subtype.ext (coord u)
  have right : lift v=y := Subtype.ext (coord v)
  change Path (refined Y) (actionPoint X o s (lift u)) h (actionPoint X o s (lift v)) at p
  rw [left,right] at p
  exact ⟨h,p,reads.trans value,inH⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.supported_refined_path_in_convex_carrier
