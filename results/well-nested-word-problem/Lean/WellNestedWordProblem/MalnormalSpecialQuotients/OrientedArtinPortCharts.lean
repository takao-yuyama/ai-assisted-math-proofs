import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantArtinOuterWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.RetainedPhysicalBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.HorizontalBankMatching
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedBoundaryMatching

/-! A retained wall bank gives the exact oriented port chart
of the outer Artin collar. Its wall embedding is equivariant
and every remaining wall is constant along that port. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
noncomputable section

variable {G H L V I K T : Type} [Group G] [Group H] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)] [MulAction G I] [MulAction H K] [MulAction H T]
variable {δ M : ℕ}
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)
local notation "BMove" => (moveOccupiedArtinBank ir iso)
local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Turn" => (selectedTurnSetForWall C active ir convex overlap wide)

variable (collars : ∀ (g : G) i (x : sites X o),g • x∈C (g • i) ↔ x∈C i)
variable (labels : ∀ (g : G) (b c : OccupiedArtinBank X o),
  occupiedBankLabel (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g b)=occupiedBankLabel (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g c) ↔ occupiedBankLabel b=occupiedBankLabel c)
variable (chosen : ∀ (g : G) i (b : OccupiedArtinBank X o),
  occupiedBankActive active (g • i) (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g b) ↔ occupiedBankActive active i b)
variable (base : sites X o)
local notation "JAct" => (occupiedJoinedWallAction C active ir convex overlap wide iso collars labels chosen)
local notation "WAct" => (artinOuterWallAction C active ir convex overlap wide iso collars labels chosen base)
local notation "PAct" => (artinOuterSiteAction C collars)
local notation "Parity" => (fun c u=>classParity Classify developedBankSign c base u)
local notation "Outer" => (orientedOuterWallSign (C:=C) Parity Turn)

variable (f : H→*G) (i : I) (stable : ∀ h : H,f h • i=i)
variable (p : K↪PhysicalWall E) (sign : K→sites X o→Bool)
variable (read : ∀ k (x y : sites X o),sign k x≠sign k y ↔
  developedArtinSign (p k) x≠developedArtinSign (p k) y)
variable (visible : ∀ k,∃ x∈C i,∃ y∈C i,sign k x≠sign k y)
variable (retained : ∀ a (d : DevelopedEdge X o a),¬active a i (QuotientGroup.mk d.initial.val) ↔
  d.physicalWall∈Set.range p)
variable (natural : ∀ (h : H) k x,sign (h • k) (f h • x)=sign k x)
variable (port : T→C i)
variable (portRead : ∀ (h : H) x,(port (h • x)).val=f h • (port x).val)

include convex read visible in
private theorem occupiedAtPort : ∀ k : K,∃ (a : L) (d : DevelopedEdge X o a),
    d.initial∈C i ∧ d.terminal∈C i ∧ d.physicalWall=p k := by
  intro k
  obtain ⟨x,hx,y,hy,diff⟩ := visible k
  exact physical_wall_crosses_convex_collar (convex i) (p k) hx hy ((read k x y).mp diff)

private def rawArtinPortEmbedding (back : ∀ a j,(S a).NoBacktrackingAt j) : K×Bool↪Joined :=
  horizontalBankEmbedding C active ir convex overlap wide i p
    (retainedBankOrder p sign read (C i) (convex i) visible)
    (occupiedAtPort C convex i p sign read visible) retained back

include natural in
private theorem raw_artin_port_embedding_moves (back : ∀ a j,(S a).NoBacktrackingAt j)
    (g : H) (k : K) (s : Bool) :
    letI := JAct
    rawArtinPortEmbedding C active ir convex overlap wide i p sign read visible retained back (g • k,s)=
      f g • rawArtinPortEmbedding C active ir convex overlap wide i p sign read visible retained back (k,s) := by
  let _ := JAct
  have readClass (z : K×Bool) :
      rawArtinPortEmbedding C active ir convex overlap wide i p sign read visible retained back z=
        occupiedJoinedClass C active ir convex overlap wide
          (retainedOccupiedBank p sign read (C i) (convex i) visible z) := by
    rw [occupied_joined_class_reads_coordinates,retained_occupied_bank_coordinates]
    rfl
  have localMoves (h : H) (x y : sites X o) : (metric X o).d (f h • x) (f h • y)=(metric X o).d x y :=
    iso (f h) x y
  let _ : MulAction H (sites X o) := MulAction.compHom _ f
  have move := retained_occupied_bank_moves ir p sign read (C i) (convex i) visible localMoves natural g k s
  have congruent : (occupiedArtinBankAction ir localMoves).smul g (retainedOccupiedBank p sign read (C i) (convex i) visible (k,s))=
      moveOccupiedArtinBank ir iso (f g) (retainedOccupiedBank p sign read (C i) (convex i) visible (k,s)) := by
    rfl
  rw [readClass,readClass,move,congruent]
  exact occupied_joined_class_natural C active ir convex overlap wide iso collars labels chosen (f g) _

include stable p read visible retained natural portRead in
theorem oriented_artin_port_chart (back : ∀ a j,(S a).NoBacktrackingAt j)
    (hyp : Rips.FourPoint (metric X o) δ) (t₀ : T) :
    letI := WAct
    ∃ e : (K×Bool)×Bool↪Joined×ZMod 2,
      (∀ k x,Outer (e k) (.inr ⟨i,port x⟩)=
        boundarySideWithOrientation (fun z x=>sign z.1 (port x).val) k x) ∧
      (∀ (g : H) (k : K) b c,e ((g • k,b),c)=f g • e ((k,b),c)) ∧
      ∀ w,w∉Set.range e→∀ x y,Outer w (.inr ⟨i,port x⟩)=Outer w (.inr ⟨i,port y⟩) := by
  let _ := JAct
  let _ := WAct
  let _ := PAct
  let raw := rawArtinPortEmbedding C active ir convex overlap wide i p sign read visible retained back
  let atPort (x : T) : CollaredSites C := .inr ⟨i,port x⟩
  let common (k : K×Bool) (x : T) := sign k.1 (port x).val
  let readOuter := correctedWallParity (C:=C) Parity Turn
  have diffBool : ∀ u v : ZMod 2,decide (u=1)≠decide (v=1)↔u≠v := by decide
  have compare (k : K×Bool) (x y : T) :
      readOuter (raw k) (atPort x)≠readOuter (raw k) (atPort y) ↔ common k x≠common k y := by
    have cut := horizontal_bank_reads_physical_cut C active ir convex overlap wide i p
      (retainedBankOrder p sign read (C i) (convex i) visible) (occupiedAtPort C convex i p sign read visible)
      retained back base k (port x) (port y)
    change (decide (readOuter (raw k) (atPort x)=1)≠decide (readOuter (raw k) (atPort y)=1)) ↔ _ at cut
    rw [diffBool] at cut
    exact cut.trans (read k.1 _ _).symm
  let e := orientedBoundaryEmbedding raw atPort common readOuter compare t₀
  have exhaust (w : Joined) (x y : T) :
      readOuter w (atPort x)≠readOuter w (atPort y)→w∈Set.range raw := by
    intro different
    have diff := (diffBool _ _).mpr different
    exact changing_outer_wall_in_horizontal_range C active ir convex overlap wide i p
      (retainedBankOrder p sign read (C i) (convex i) visible) (occupiedAtPort C convex i p sign read visible)
      retained back hyp base w (port x) (port y) diff
  refine ⟨e,oriented_boundary_embedding_reads raw atPort common readOuter compare t₀,?_ ,
    unmatched_oriented_boundary_wall_constant raw atPort common readOuter compare t₀ exhaust⟩
  let _ : MulAction H (CollaredSites C) := MulAction.compHom _ f
  let _ : MulAction H (Joined×ZMod 2) := MulAction.compHom _ f
  let _ : MulAction H Joined := MulAction.compHom _ f
  let _ : MulAction H (K×Bool) := {
    smul := fun g q=>(g • q.1,q.2)
    one_smul := fun q=>Prod.ext (one_smul _ _) rfl
    mul_smul := fun g h q=>Prod.ext (mul_smul _ _ _) rfl }
  let _ : MulAction H ((K×Bool)×Bool) := {
    smul := fun g q=>((g • q.1.1,q.1.2),q.2)
    one_smul := fun q=>Prod.ext (Prod.ext (one_smul _ _) rfl) rfl
    mul_smul := fun g h q=>Prod.ext (Prod.ext (mul_smul _ _ _) rfl) rfl }
  intro g k s t
  refine oriented_boundary_matching_equivariant (G:=H) raw atPort common readOuter compare t₀ ?_ ?_ ?_ ?_ g ((k,s),t)
  · intro h z
    apply congrArg Sum.inr
    apply Sigma.ext (stable h).symm
    have same (x : sites X o) : x∈C i ↔ x∈C (f h • i) :=
      iff_of_eq (congrArg (fun u=>x∈C u) (stable h).symm)
    exact (Subtype.heq_iff_coe_eq same).mpr (portRead h z)
  · rintro h ⟨j,d⟩ n
    exact (raw_artin_port_embedding_moves C active ir convex overlap wide iso collars labels chosen
      f i p sign read visible retained natural back h j.1 j.2).symm
  · rintro h ⟨⟨j,d⟩,s⟩ x
    change (if s then sign (h • j) (port (h • x)).val else !sign (h • j) (port (h • x)).val)=
      (if s then sign j (port x).val else !sign j (port x).val)
    rw [portRead,natural]
  · exact fun h=>artin_outer_oriented_sign_is_natural C active ir convex overlap wide iso collars labels chosen base back (f h)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.oriented_artin_port_chart
