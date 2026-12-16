import WNBassAdmissibleSurfaceEnds
import WNBassCoveredSurfaceFrames
import WNSurfaceGraphBoundarySystem
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.SurfaceGraph.Sewing
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] {A:BassSerre.CyclicVertex.CylinderAtlas G} {F:Family A} (D:Covers F)
noncomputable def Covers.tree (p:D.Piece):Tree (D.π p):=(exists_tree _ (D.packet (D.apiece p)).onto).choose
theorem Covers.root (p:D.Piece):(D.tree p).tree.root=1:=(exists_tree _ (D.packet (D.apiece p)).onto).choose_spec
noncomputable abbrev Covers.chart (p:D.Piece):=F.chart (D.apiece p).1 (D.apiece p).2
abbrev Covers.alphabet (p:D.Piece):=Name (D.π p) (D.tree p)
noncomputable abbrev Covers.words (p:D.Piece):=coveredWord (D.π p) (D.tree p) (F.W (D.apiece p))
noncomputable abbrev Covers.map (p:D.Piece):=(D.chart p).up (D.π p) (D.tree p) (D.root p)
noncomputable abbrev Covers.l (b:D.End):=F.circle (D.apiece b.1) b.2.1
noncomputable abbrev Covers.s (p:D.Piece):=A.d.point (D.apiece p).1.val
noncomputable abbrev Covers.socket (b:D.End):=(D.chart b.1).coverFrame (D.π b.1) (D.tree b.1) b.2 ((D.dir b).2.val:ℤ)
noncomputable abbrev Covers.element (c:BassSerre.CyclicVertex.Residues.Circles A.side):=(A.base c:G)^D.K c
theorem Covers.socket_reads (b:D.End):∃s:Bool,D.map b.1 (value FreeGroup.of (D.words b.1 b.2))=
    D.socket b*signed s (D.element (D.l b))*(D.socket b)⁻¹:=by
  let p:=D.apiece b.1
  let j:=b.2.1
  have period:orderOf (D.π b.1 (F.R p j))=D.K (F.circle p j)/F.d p j:=(D.packet p).clock j
  have eq:F.d p j*orderOf (D.π b.1 (F.R p j))=D.K (F.circle p j):=by
    rw [period,Nat.mul_comm]; exact Nat.div_mul_cancel (D.divides p j)
  obtain ⟨s,h⟩:=(D.chart b.1).cover_reads (D.π b.1) (D.tree b.1) (D.root b.1) b.2 ((D.dir b).2.val:ℤ)
  refine ⟨s,?_⟩
  change D.map b.1 (value FreeGroup.of (D.words b.1 b.2))=D.socket b*signed s ((A.base (D.l b):G)^(F.d p j*orderOf (D.π b.1 (F.R p j))))*(D.socket b)⁻¹ at h
  rw [eq] at h; exact h
theorem Covers.actual (b:D.End):A.a.act (D.socket b)⁻¹ (D.s b.1)=(A.positions (D.dir b)).2.val:=
  ((D.chart b.1).cover_direction (D.π b.1) (D.tree b.1) b.2 ((D.dir b).2.val:ℤ)).trans (A.realized _).symm
noncomputable def Covers.system : BoundarySystem A.a D.alphabet D.B (BassSerre.CyclicVertex.Residues.Circles A.side) where
  w:=D.words
  once p:=covered_once (D.π p) (D.tree p) (F.W (D.apiece p)) (D.chart p).once
  f:=D.map
  faithful p:=Subtype.val_injective.comp ((D.chart p).faithful.comp (Subtype.val_injective.comp (basis (D.π p) (D.tree p) (D.root p)).injective))
  site:=D.s
  fixed p x:=( (D.chart p).hom ((basis (D.π p) (D.tree p) (D.root p)) x).val).property
  elem:=D.element
  mid c:=A.d.point c.val
  live c:=by simpa [Covers.element,isOfFinOrder_pow,(D.positive c).ne'] using (WNPlane.MapDirections.infinite_iff _).mp (A.infinite c)
  stays c:=(Fix A.a _).pow_mem (A.base c).property _
  land:=D.l
  frame:=D.socket
  flag b:=(D.socket_reads b).choose
  reads b:=(D.socket_reads b).choose_spec
  adj b:=by
    rw [D.actual]; exact (A.positions (D.dir b)).2.property.symm
  stars p j k x h:=by
    let P:=D.chart p
    have eq (u:D.B p):A.a.act (D.socket ⟨p,u⟩) (A.d.point (D.l ⟨p,u⟩).val)=
      coveredNeighbor (D.π p) (D.tree p) P.toGroup A.a P.w P.neighbor u:=
      P.cover_neighbor (D.π p) (D.tree p) u ((D.dir ⟨p,u⟩).2.val:ℤ)
    rw [eq,eq] at h
    exact no_fold_cover (D.π p) (D.tree p) (D.root p) P.toGroup A.a P.w P.neighbor P.stars j k x h
#print axioms Covers.system
end WellNestedWordProblem.RelativeSurfaceMaps
