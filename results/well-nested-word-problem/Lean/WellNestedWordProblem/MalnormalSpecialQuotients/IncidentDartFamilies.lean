import WellNestedWordProblem.MalnormalSpecialQuotients.VisibleIncidentDarts
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedIncidentPeripherals

/-! Incident darts have a finite bank in each finite-index
vertex subgroup, with the almost malnormality dictated by the
underlying tree action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}
variable (moves : WNPlane.TreeAction.Preserves G X)
variable {u v : V} (edge : X.Adj u v)
variable (i : Orbit G V)
local notation "A" => (MulAction.stabilizer G i.out)

def markedIncidentDart (b : IncidentEnd u v i) : IncidentDart (X:=X) i.out :=
  ⟨⟨(i.out,TreeWalls.incidenceNeighbor u v i b),TreeWalls.incidence_neighbor_is_adjacent u v moves edge i b⟩,rfl⟩

include edge in
theorem marked_incident_dart_bank
    (one : ∀ x y,X.Adj x y→Cross G u v x y) :
    letI := incidentDartAction moves i.out
    HasOrbitBank (⊤ : Subgroup A) (Set.univ : Set (IncidentDart (X:=X) i.out)) := by
  let _ := incidentDartAction moves i.out
  refine ⟨IncidentEnd u v i,inferInstance,markedIncidentDart moves edge i,Set.eq_univ_of_forall ?_⟩
  intro d
  obtain ⟨g,⟨left,right⟩|⟨left,right⟩⟩ := one d.val.fst d.val.snd d.val.adj
  · have pos : vertexClass G u=i :=
      (vertex_class_smul G g u).symm.trans ((congrArg (vertexClass G) (left.trans d.property)).trans (Quotient.out_eq i))
    let b : IncidentEnd u v i := ⟨false,pos⟩
    let t := vertexTransport G u
    let h : A := ⟨g*t,by
      change (g*t) • i.out=i.out
      rw [mul_smul,show t • i.out=u from incidence_transporter_reads u v i b,left,d.property]⟩
    refine ⟨b,⟨h,Subgroup.mem_top _⟩,Subtype.ext (Dart.ext _ _ (Prod.ext (h.property.trans d.property.symm) ?_))⟩
    change (g*t) • (t⁻¹ • v)=d.val.snd
    rwa [mul_smul,smul_inv_smul]
  · have pos : vertexClass G v=i :=
      (vertex_class_smul G g v).symm.trans ((congrArg (vertexClass G) (right.trans d.property)).trans (Quotient.out_eq i))
    let b : IncidentEnd u v i := ⟨true,pos⟩
    let t := vertexTransport G v
    let h : A := ⟨g*t,by
      change (g*t) • i.out=i.out
      rw [mul_smul,show t • i.out=v from incidence_transporter_reads u v i b,right,d.property]⟩
    refine ⟨b,⟨h,Subgroup.mem_top _⟩,Subtype.ext (Dart.ext _ _ (Prod.ext (h.property.trans d.property.symm) ?_))⟩
    change (g*t) • (t⁻¹ • u)=d.val.snd
    rwa [mul_smul,smul_inv_smul]

theorem local_incident_dart_stabilizer (d : IncidentDart (X:=X) i.out)
    (F : Subgroup A) :
    letI := incidentDartAction moves i.out
    letI := MulAction.compHom (IncidentDart (X:=X) i.out) F.subtype
    MulAction.stabilizer F d = ((edgeGroup G d.val.fst d.val.snd).subgroupOf A).subgroupOf F := by
  let _ := incidentDartAction moves i.out
  let _ := MulAction.compHom (IncidentDart (X:=X) i.out) F.subtype
  ext g
  constructor
  · intro eq
    exact ⟨congrArg (fun x : IncidentDart (X:=X) i.out=>x.val.fst) eq,
      congrArg (fun x : IncidentDart (X:=X) i.out=>x.val.snd) eq⟩
  · rintro ⟨first,last⟩
    exact Subtype.ext (Dart.ext _ _ (Prod.ext first last))

theorem incident_darts_agree_from_infinite_intersection
    (cross : ∀ (a b : X.Dart), Cross G a.fst a.snd b.fst b.snd)
    (apart : ∀ (d : X.Dart) (g : G), Infinite (edgeGroup G d.fst d.snd ⊓
      (edgeGroup G d.fst d.snd).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G d.fst d.snd)
    (F : Subgroup A) (d e : IncidentDart (X:=X) i.out) (g : F) :
    letI := incidentDartAction moves i.out
    letI := MulAction.compHom (IncidentDart (X:=X) i.out) F.subtype
    Infinite (MulAction.stabilizer F d ⊓ (MulAction.stabilizer F e).map (MulAut.conj g).toMonoidHom : Subgroup F) →
      g • e=d := by
  let _ := incidentDartAction moves i.out
  let _ := MulAction.compHom (IncidentDart (X:=X) i.out) F.subtype
  let d' : IncidentDart (X:=X) i.out := g • e
  rw [←MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  intro large
  let f (q : (MulAction.stabilizer F d ⊓ MulAction.stabilizer F d' : Subgroup F)) :
      (edgeGroup G d.val.fst d.val.snd ⊓ edgeGroup G d'.val.fst d'.val.snd : Subgroup G) :=
    ⟨q.val.val.val,by
      have l := local_incident_dart_stabilizer moves i d F
      have r := local_incident_dart_stabilizer moves i d' F
      exact ⟨Eq.mp (congrArg (fun S : Subgroup F => q.val∈S) l) q.property.1,
        Eq.mp (congrArg (fun S : Subgroup F => q.val∈S) r) q.property.2⟩⟩
  have infinite : Infinite (edgeGroup G d.val.fst d.val.snd ⊓ edgeGroup G d'.val.fst d'.val.snd : Subgroup G) :=
    Infinite.of_injective f (by
      intro a b eq
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : (edgeGroup G d.val.fst d.val.snd ⊓ edgeGroup G d'.val.fst d'.val.snd : Subgroup G) =>
        z.val) eq)
  have first : d'.val.fst=d.val.fst := d'.property.trans d.property.symm
  obtain ⟨_,b⟩|⟨a,_⟩ := infinite_intersection_same_unoriented_edge (apart d.val) (cross d.val d'.val) infinite
  · exact Subtype.ext (Dart.ext _ _ (Prod.ext first b))
  · exact (d.val.adj.ne (first.symm.trans a)).elim

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.marked_incident_dart_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.incident_darts_agree_from_infinite_intersection
