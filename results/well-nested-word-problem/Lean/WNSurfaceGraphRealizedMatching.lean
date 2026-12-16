import WNSurfaceGraphBoundarySystem
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
open WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
attribute [local instance] WNPlane.projectInstance
variable {I E C H U:Type} {X J:I→Type} [Group H] {t:Rooted U} {a:Action H U t}
variable (B:BoundarySystem a X J C)
variable (p:E×Bool≃(i:I)×J i)
theorem BoundarySystem.sew_tree [Finite I] [Fintype E] [∀i,Finite (X i)] (T:Choice (Sewing.source p) (Sewing.target p)) (edge:E)
    (same:∀e,B.land (p (e,false))=B.land (p (e,true))) (sg:∀e b,B.flag (p (e,b))=b)
    (distinct:∀e,B.approach (p (e,true))≠B.approach (p (e,false))):
    ∃g,0<g ∧ ∃j:SurfaceMCFG.Cayley.Vertex g→*H,Function.Injective j:=by
  classical
  let D:=glued B.w p T
  let ls:List E:=Finset.univ.toList
  have all:∀e,e∈ls:=by simp [ls]
  have no:ls.Nodup:=Finset.nodup_toList _
  let f (i:I):X i→H := B.f i∘FreeGroup.of
  have lifts (i:I):FreeGroup.lift (f i)=B.f i:=FreeGroup.ext_hom _ _ (fun _=>FreeGroup.lift_apply_of)
  let r (e:E):=B.elem (B.land (p (e,true)))
  let m (e:E):=B.mid (B.land (p (e,true)))
  let L (e:E):=B.frame (p (e,true))
  let R (e:E):=B.frame (p (e,false))
  have left (e:E):value (f (D.src e)) (D.front e)=L e*r e*(L e)⁻¹:=by
    change value (B.f _∘FreeGroup.of) (B.w _ _)=_
    rw [val_map]; exact (B.reads (p (e,true))).trans (by rw [sg]; rfl)
  have right (e:E):value (f (D.dst e)) (D.back e)=R e*(r e)⁻¹*(R e)⁻¹:=by
    change value (B.f _∘FreeGroup.of) (B.w _ _)=_
    rw [val_map]; exact (B.reads (p (e,false))).trans (by rw [sg,same]; rfl)
  have quad:Quadratic (vertexWords D ls):=matched D B.w B.once p (by rintro ⟨e,b⟩; cases b <;> rfl) ls no all
  refine Midpoints.surface_at D ls no all f r L R left right a B.site m edge quad (fun _=>B.live _) ?_ ?_ (fun _=>B.stays _) ?_ ?_ distinct ?_
  · rw [lifts]; exact B.faithful _
  · intro i x; rw [lifts]; exact B.fixed _ _
  · exact fun e=>B.adj (p (e,true))
  · intro e
    have h:=(B.adj (p (e,false))).symm
    rw [same] at h
    exact h
  · intro i q s x h
    have at_ (k:Midpoints.Socket D (.inl i)):Midpoints.neighborAt D L R a m k.2 =
        let b:(i:I)×J i:=⟨i,Midpoints.boundary B.w p T k.2⟩
        a.act (B.frame b) (B.mid (B.land b)):=by
      obtain ⟨v,k⟩:=k
      cases k with
      | enter e=>rfl
      | return_ e=>
        change a.act (B.frame (p (e,false))) (B.mid (B.land (p (e,true))))=a.act (B.frame (p (e,false))) (B.mid (B.land (p (e,false))))
        rw [same]
    rw [lifts,at_,at_] at h
    obtain ⟨equal,mem⟩:=B.stars i _ _ x h
    exact ⟨Midpoints.boundary_unique B.w p T i q s equal,(Midpoints.glued_rim B.w p T i s).symm ▸ mem⟩
#print axioms BoundarySystem.sew_tree
end WellNestedWordProblem.SurfaceGraph.Sewing
