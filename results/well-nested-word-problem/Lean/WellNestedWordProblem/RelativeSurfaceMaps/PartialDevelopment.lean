import WellNestedWordProblem.RelativeSurfaceMaps.PartialPorts
import WellNestedWordProblem.RelativeSurfaceMaps.OpenSewingWords
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Partial
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.BassSerre MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
attribute [local instance] WNPlane.projectInstance
variable {I E K C H U:Type} {X J:I→Type} [Group H] {t:Rooted U} {a:Action H U t}
variable (B:BoundarySystem a X J C) (p:(E×Bool)⊕K≃(i:I)×J i)
variable (T:Choice (source (wired p)) (target (wired p)))
abbrev halfPort (e:E) (b:Bool):=p (.inl (e,b))
abbrev openPort (k:K):=p (.inr k)
structure Welding:Prop where
  same:∀e,B.land (halfPort p e false)=B.land (halfPort p e true)
  flags:∀e b,B.flag (halfPort p e b)=b
  distinct:∀e,B.approach (halfPort p e true)≠B.approach (halfPort p e false)
local notation "D" => shape p B.w T
abbrev localMap (i:I):X i→H:=B.f i∘FreeGroup.of
theorem local_lift (i:I):FreeGroup.lift (localMap B i)=B.f i:=FreeGroup.ext_hom _ _ (fun _=>FreeGroup.lift_apply_of)
abbrev rim (e:E):=B.elem (B.land (halfPort p e true))
abbrev cylinder (e:E):=B.mid (B.land (halfPort p e true))
abbrev base (s:Bool) (e:E):=B.frame (halfPort p e s)

variable (S:Welding B p)
include S in
theorem read_left (e:E):value (localMap B ((D).src e)) ((D).front e)=base B p true e*rim B p e*(base B p true e)⁻¹:=by
  change value (B.f _∘FreeGroup.of) (B.w _ _)=_
  rw [val_map]; exact (B.reads _).trans (by rw [S.flags];rfl)
include S in
theorem read_right (e:E):value (localMap B ((D).dst e)) ((D).back e)=base B p false e*(rim B p e)⁻¹*(base B p false e)⁻¹:=by
  change value (B.f _∘FreeGroup.of) (B.w _ _)=_
  rw [val_map];exact (B.reads _).trans (by rw [S.flags,S.same];rfl)

noncomputable abbrev values:=joined D (localMap B) (rim B p) (base B p true) (base B p false)
  (read_left B p T S) (read_right B p T S)
abbrev whereAt:=chartSite (base B p true) a B.site (cylinder B p)
abbrev neighbor (z:(i:I)×J i):=a.act (B.frame z) (B.mid (B.land z))

include S in
theorem assigned (i:I) (q:Socket D (.inl i)):
    rawNeighbor D (values B p T S) a (whereAt B p) q=neighbor B ⟨i,name p B.w T i q⟩:=by
  rw [neighbor_eq]
  obtain ⟨z,k⟩:=q;cases k with
  | enter e=>rfl
  | return_ e=>
    change a.act (base B p false e) (B.mid (B.land (halfPort p e true)))=
      a.act (base B p false e) (B.mid (B.land (halfPort p e false)))
    rw [S.same]

theorem developed:OpenDevelopment D (values B p T S) a (whereAt B p):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i x;change a.act (FreeGroup.lift (localMap B i) x) (B.site i)=B.site i
    rw [local_lift];exact B.fixed i x
  · intro e;exact fixed_rim D _ _ _ (read_left B p T S) a B.site _ e (B.stays _)
  · intro u v h
    have left (e:E):t.Adj (B.site ((D).src e)) (a.act (base B p true e) (cylinder B p e)):=
      left_neighbor D (base B p true) a B.site (cylinder B p) e (B.adj (halfPort p e true))
    have right (e:E):t.Adj (a.act (base B p true e) (cylinder B p e))
        (a.act (base B p true e*(base B p false e)⁻¹) (B.site ((D).dst e))):=by
      apply right_neighbor D (base B p true) (base B p false) a B.site (cylinder B p)
      change t.Adj (B.mid (B.land (halfPort p e true))) (B.approach (halfPort p e false))
      rw [←S.same];exact (B.adj _).symm
    cases h with
    | enter e=>simpa [rawJump,whereAt,chartSite,act_one] using left e
    | escape e=>simpa [rawJump,whereAt,chartSite,act_one] using (left e).symm
    | leave e=>exact right e
    | return_ e=>
      have h:=a.edge (base B p true e*(base B p false e)⁻¹)⁻¹ (right e).symm
      change t.Adj (B.site ((D).dst e)) (a.act (base B p true e*(base B p false e)⁻¹)⁻¹ (a.act (base B p true e) (cylinder B p e)))
      simpa only [←act_mul,inv_mul_cancel,act_one] using h
  · intro e;exact distinct_neighbors D _ _ a B.site e (S.distinct e)
  · intro i x y b eq
    change a.act (FreeGroup.lift (localMap B i) b) (rawNeighbor D _ a _ x)=rawNeighbor D _ a _ y at eq
    rw [local_lift,assigned,assigned] at eq
    obtain ⟨same,belongs⟩:=B.stars i _ _ b eq
    exact ⟨unique_name p B.w T i x y same,(name_rim p B.w T i y).symm ▸ belongs⟩

#print axioms developed
end WellNestedWordProblem.SurfaceGraph.Sewing.Partial
