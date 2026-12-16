import WNBassAdmissibleSurfaceFamily
import WNBassAtlasDirections
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] {A:BassSerre.CyclicVertex.CylinderAtlas G} (F:Family A)
abbrev Family.Face (l:A.Old):=(p:F.component l)×(F.chart l p).J
def Family.port (l:A.Old) (f:F.Face l):=(F.chart l f.1).port f.2
def Family.degree (l:A.Old) (f:F.Face l):=(F.chart l f.1).degree f.2
abbrev Family.Copied:=(l:A.Old)×Fin (copies F.sheets l)×F.component l
abbrev Family.Uncovered:=Copies (Face:=F.Face) F.sheets
def Family.owner (q:F.Uncovered):F.Copied:=⟨q.1,q.2.1,q.2.2.1⟩
def Family.forget (v:F.Copied):F.P:=⟨v.1,v.2.2⟩
variable {F} (D:Covers F)
abbrev Covers.Q (i:F.Copied):=(D.packet (F.forget i)).Q
noncomputable def Covers.rim (q:F.Uncovered):D.Q (F.owner q):=(D.packet (F.forget (F.owner q))).quotient (F.R _ q.2.2.2)
noncomputable abbrev Covers.port:=portOf (liftedPort F.port F.sheets) F.owner (liftCount D.Q) (quotientLifts F.sheets F.owner D.Q D.rim)
abbrev Covers.Raw:=Lifted F.owner (liftCount D.Q) (quotientLifts F.sheets F.owner D.Q D.rim) × Fin (repeatSize A.indexAt)
abbrev Covers.Piece:=(p:F.Copied)×Fin (copies (liftCount D.Q) p)×Fin (repeatSize A.indexAt)
abbrev Covers.apiece (p:D.Piece):=F.forget p.1
noncomputable abbrev Covers.π (p:D.Piece):=(D.packet (D.apiece p)).quotient
abbrev Covers.B (p:D.Piece):=Boundary (D.π p) (F.W (D.apiece p))
abbrev Covers.End:=(p:D.Piece)×D.B p
noncomputable def Covers.bundle : D.Raw≃D.End where
  toFun | (⟨⟨l,z,⟨c,j⟩⟩,d,q⟩,n)=>⟨⟨⟨l,z,c⟩,d,n⟩,j,q⟩
  invFun | ⟨⟨⟨l,z,c⟩,d,n⟩,⟨j,q⟩⟩=>(⟨⟨l,z,⟨c,j⟩⟩,d,q⟩,n)
  left_inv _:=rfl
  right_inv _:=rfl
noncomputable def Covers.dir (b:D.End):Seam.Directions A.indexAt:=direction D.port A.indexAt (D.bundle.symm b)
theorem Covers.lands (b:D.End): A.circle (D.dir b).1=F.circle (D.apiece b.1) b.2.1:=rfl
theorem Covers.rotates : ∃r:Equiv.Perm D.End,∀b,F.circle (D.apiece (r b).1) (r b).2.1=F.circle (D.apiece b.1) b.2.1 ∧
    (A.positions (D.dir (r b))).2.val≠(A.positions (D.dir b)).2.val:=by
  obtain ⟨r,h⟩:=glue_admissible F.port F.degree F.sheets A.indexAt A.circle F.owner D.Q D.rim D.K D.positive
    (fun j=>by
      have eq:orderOf (D.rim j)=D.K (F.circle (F.forget (F.owner j)) j.2.2.2)/F.d (F.forget (F.owner j)) j.2.2.2:=(D.packet _).clock _
      rw [eq]; exact Nat.div_mul_cancel (D.divides _ _))
    F.admissible (fun p=>A.positive _ _) A.two_at
  let rot:=D.bundle.symm.trans (r.trans D.bundle)
  have back (b:D.End):D.bundle.symm (rot b)=r (D.bundle.symm b):=D.bundle.symm_apply_apply _
  refine ⟨rot,fun b=>?_⟩
  have eq:D.dir (rot b)=direction D.port A.indexAt (r (D.bundle.symm b)):=congrArg _ (back b)
  obtain ⟨same,ne⟩:=h (D.bundle.symm b)
  rw [←D.lands,←D.lands,eq]; exact ⟨same,A.different_positions same ne⟩
private theorem repeats_positive {Y:Type} [Fintype Y] (f:Y→ℕ) (pos:∀y,0<f y) (i:Y):0<copies f i:=by
  classical
  have good:0<∏y,f y:=Finset.prod_pos (fun y _=>pos y)
  have eq:copies f i*f i=∏y,f y:=Nat.div_mul_cancel (Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  by_contra! bad; rw [Nat.eq_zero_of_le_zero bad,zero_mul] at eq; omega
theorem Covers.occupied : Nonempty D.End:=by
  classical
  obtain ⟨q,old⟩:=A.hasLeaf
  let l:A.Old:=⟨q,old⟩
  obtain ⟨y,hy⟩:=BassSerre.Pruning.neighbor A.a A.unfixed (A.d.point l.val)
  obtain ⟨i,_,_⟩:=BassSerre.CyclicVertex.germ_cover A.d l.val y hy
  have live:Nonempty (Ends (F.port l) i):=by
    by_contra! gone
    let _ : IsEmpty (Ends (F.port l) i):=gone
    have count:total (F.port l) (F.degree l) i=0:=by rw [sum_over]; simp
    exact (F.positive l).ne' ((F.admissible l i).symm.trans count)
  obtain ⟨⟨⟨c,j⟩,_⟩⟩:=live
  let v:F.Copied:=⟨l,⟨0,repeats_positive F.sheets F.positive l⟩,c⟩
  let p:D.Piece:=⟨v,⟨0,repeats_positive (liftCount D.Q) (fun _=>Nat.card_pos) v⟩,⟨0,Finset.prod_pos (fun i _=>A.positive _ _)⟩⟩
  exact ⟨⟨p,j,Quotient.mk'' (1:D.Q v)⟩⟩
#print axioms Covers.rotates
#print axioms Covers.occupied
end WellNestedWordProblem.RelativeSurfaceMaps
