import Mathlib.Algebra.Group.Action.Sigma
import WellNestedWordProblem.MalnormalSpecialQuotients.WallCarrierAction
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallChamberConvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedQuasiconvexReturn

/-! The stabilizer of a physical wall acts cocompactly on its
convex origin coset in the development of a finite local model. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {G L V T : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} (X : Local E V) (o : V) {ev : T → G}

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPhysicalWallStabilizerGeometry : MulAction (loops X o) (sites X o) := Development.deck X o

/-- A wall with an origin in the development has quasiconvex
stabilizer in the marked group of the finite local model. -/
theorem physical_wall_stabilizer_quasiconvex (e : G≃*loops X o) (m : Marking ev)
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (a : L) (q : Index E a) (root : sites X o) (root_in : (QuotientGroup.mk root.val : Index E a)=q) :
    ∃ R, IsQuasiconvex m ((MulAction.stabilizer (loops X o) (⟨a,q⟩ : PhysicalWall E)).comap e.toMonoidHom) R := by
  classical
  let D := metric X o
  let W : PhysicalWall E := ⟨a,q⟩
  let P := MulAction.stabilizer (loops X o) W
  let H := P.comap e.toMonoidHom
  let A : Set (sites X o) := {x | (QuotientGroup.mk x.val : Index E a)=q}
  let B := orbitSites X o (H.map (inclusion X o e))
  let b := orbitPoint X o e (1:G)
  have inA (g : P) (x : sites X o) (hx : x∈A) : g.val•x∈A := by
    have front : (⟨a,QuotientGroup.mk x.val⟩ : PhysicalWall E)=W := congrArg (Sigma.mk a) hx
    have eq := deck_wall_at_origin X o g.val a x
    rw [front,MulAction.mem_stabilizer_iff.mp g.property] at eq
    exact eq_of_heq (Sigma.mk.inj_iff.mp eq.symm).2
  have sameB : B=Set.range (fun g : P => g.val•b) := by
    ext x
    constructor
    · rintro ⟨g,hg,coords⟩
      refine ⟨⟨e g,hg⟩,Subtype.ext ?_⟩
      change (e g).val*(e 1).val=x.val
      rw [map_one,show ((1 : loops X o).val)=1 from rfl,mul_one]
      exact coords
    · rintro ⟨g,rfl⟩
      have h : e.symm g.val∈H := by
        change e (e.symm g.val)∈P
        rw [e.apply_symm_apply]
        exact g.property
      refine ⟨e.symm g.val,h,?_⟩
      change (e (e.symm g.val)).val=g.val.val*(e 1).val
      rw [e.apply_symm_apply,map_one,show ((1 : loops X o).val)=1 from rfl,mul_one]
  let Foot := {v : V // ∃ x∈A, proj X o x=v}
  have exhibit (v : Foot) : ∃ x∈A, proj X o x=v.val := v.property
  choose s hs projects using exhibit
  let _ := Fintype.ofFinite Foot
  let R := (Finset.univ : Finset Foot).sup (fun v => D.d (s v) root)
  have near (x : sites X o) (hx : x∈A) : ∃ g : P, D.d x (g.val•root)≤R := by
    let v : Foot := ⟨proj X o x,x,hx,rfl⟩
    have eq : proj X o x=proj X o (s v) := (projects v).symm
    obtain ⟨g,move⟩ := (Development.deck_fibers X o x (s v)).mp eq
    have fixed : g•W=W := by
      have orig (y : sites X o) (hy : y∈A) : (⟨a,QuotientGroup.mk y.val⟩ : PhysicalWall E)=W :=
        congrArg (Sigma.mk a) hy
      calc
        g•W = g•(⟨a,QuotientGroup.mk (s v).val⟩ : PhysicalWall E) :=
          congrArg (g•·) (orig (s v) (hs v)).symm
        _ = ⟨a,QuotientGroup.mk ((g•s v : sites X o).val)⟩ :=
          deck_wall_at_origin X o g a (s v)
        _ = W := by rw [move]; exact orig x hx
    refine ⟨⟨g,MulAction.mem_stabilizer_iff.mpr fixed⟩,?_⟩
    have iso := ArtinHull.translate_dist g.val (s v).val root.val
    change D.d (g•s v) (g•root)=D.d (s v) root at iso
    rw [move] at iso
    exact iso.trans_le (Finset.le_sup (f := fun v => D.d (s v) root) (Finset.mem_univ v))
  obtain ⟨J,hyper,_⟩ := marked_orbits X o e m C hyp
  let bound := R+D.d root b
  have ac : SetConvex D A 0 := by
    intro p top bottom i hi
    have between : dist E p.first.val (p.v i).val + dist E (p.v i).val p.last.val = dist E p.first.val p.last.val := by
      change D.d p.first (p.v i)+D.d (p.v i) p.last=D.d p.first p.last
      rw [p.from_first i hi,p.to_last i hi,p.endpoints]
      omega
    exact ⟨p.v i,CutLocal.link_coset_convex a q _ top _ bottom _ between,by rw [D.refl]⟩
  have bc := hausdorff (geodesic X o) J hyper A B 0 bound ac
    (fun y hy => by
      rw [sameB] at hy
      obtain ⟨g,rfl⟩ := hy
      refine ⟨g.val•root,inA g root root_in,?_⟩
      have iso := ArtinHull.translate_dist g.val.val b.val root.val
      change D.d (g.val•b) (g.val•root)=D.d b root at iso
      rw [iso,D.symm b root]
      dsimp [bound]; omega)
    (fun x hx => by
      obtain ⟨g,short⟩ := near x hx
      refine ⟨g.val•b,?_,?_⟩
      · rw [sameB]
        exact ⟨g,rfl⟩
      · have iso := ArtinHull.translate_dist g.val.val root.val b.val
        change D.d (g.val•root) (g.val•b)=D.d root b at iso
        exact ((D.triangle x (g.val•root) (g.val•b))).trans (Nat.add_le_add short iso.le))
  exact word_quasiconvex_of_developed X o e m C hyp H _ bc

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.physical_wall_stabilizer_quasiconvex
