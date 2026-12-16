import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalWallStabilizerGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.WallContactFiberSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.CommonWallCoordinates

/-! A finite normal cover controls simultaneous contacts with
two sufficiently separated physical walls, in every specified
coarse quotient fibre. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {G L V T : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T → G}

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTSeparatedWallContacts : MulAction (loops X o) (sites X o) := Development.deck X o

def markedContact (w : PhysicalWall E) (B : Set (sites X o)) : Set G :=
  e ⁻¹' (wallTranslations (wallCuts (X := X) (o := o)) w B)

private theorem double_coset_preimage_equiv {G' : Type} [Group G'] (f : G≃*G')
    (A P : Subgroup G') (g : G') :
    f ⁻¹' doubleCosetSet A P g = doubleCosetSet (A.comap f.toMonoidHom) (P.comap f.toMonoidHom) (f.symm g) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,eq⟩ := mem_doubleCosetSet.mp hx
    have aMem : f.symm a∈A.comap f.toMonoidHom := by change f (f.symm a)∈A; simpa using ha
    have bMem : f.symm b∈P.comap f.toMonoidHom := by change f (f.symm b)∈P; simpa using hb
    exact mem_doubleCosetSet.mpr ⟨f.symm a,aMem,f.symm b,bMem,
      by simpa only [map_mul,f.symm_apply_apply] using congrArg f.symm eq⟩
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_doubleCosetSet.mp hx
    exact mem_doubleCosetSet.mpr ⟨f a,ha,f b,hb,by simp⟩

theorem marked_contact_double_cosets (B : Set (sites X o)) (convex : Convex (metric X o) B)
    (ir : ∀ a, ¬E a a) (root : sites X o) (R : ℕ)
    (near : ∀ x∈B, ∃ h ∈ MulAction.stabilizer (loops X o) B, (metric X o).d x (h•root)≤R)
    (w : PhysicalWall E) :
    ∃ (J : Type) (_ : Finite J) (t : J → G), markedContact X o e w B =
      ⋃ j, doubleCosetSet ((MulAction.stabilizer (loops X o) w).comap e.toMonoidHom)
        ((MulAction.stabilizer (loops X o) B).comap e.toMonoidHom) (t j) := by
  obtain ⟨J,fin,t,eq⟩ := finite_wall_contact_double_cosets X o B convex ir root R near w
  refine ⟨J,fin,fun j => e.symm (t j),?_⟩
  rw [markedContact,eq,Set.preimage_iUnion]
  apply congrArg Set.iUnion
  funext j
  exact double_coset_preimage_equiv e _ _ (t j)

omit [Finite V] in
theorem convex_translate_carrier (B : Set (sites X o)) (convex : Convex (metric X o) B) (g : loops X o) :
    Convex (metric X o) (g•B) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z between
  let p : sites X o := g⁻¹•z
  have read : g•p=z := smul_inv_smul _ _
  have translate (u v : sites X o) : (metric X o).d (g•u) (g•v)=(metric X o).d u v :=
    ArtinHull.translate_dist g.val u.val v.val
  rw [←read,translate,translate,translate] at between
  exact ⟨p,convex x hx y hy p between,read⟩

/-- If any pair of sufficiently separated same-colour wall
origins would violate the common-wall bound in the selected
fibres, a finite quotient keeps those two contacts distinct. -/
theorem finite_cover_separates_far_wall_contacts (m : Marking ev) (K C M : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) K) (hyper : Rips.FourPoint (metric X o) C)
    (model : FiniteSpecialModel G) (N₀ : FiniteIndexNormalSubgroup G)
    (A B : Set (sites X o)) (convexA : Convex (metric X o) A) (convexB : Convex (metric X o) B)
    (nonA : A.Nonempty) (nonB : B.Nonempty) (ir : ∀ a, ¬E a a)
    (root : sites X o) (S W : ℕ)
    (near : ∀ x∈B, ∃ h ∈ MulAction.stabilizer (loops X o) B, (metric X o).d x (h•root)≤S)
    (qcB : IsQuasiconvex m ((MulAction.stabilizer (loops X o) B).comap e.toMonoidHom) W)
    (bad : Set (G⧸N₀.toSubgroup))
    (overlap : ∀ g : G, (QuotientGroup.mk' N₀.toSubgroup) g∈bad →
      OverlapBound (metric X o) A ((e g)•B) C M)
    (a : L) (u v : Artin E)
    (uA : wallCuts (⟨a,QuotientGroup.mk u⟩ : PhysicalWall E) A)
    (vA : wallCuts (⟨a,QuotientGroup.mk v⟩ : PhysicalWall E) A)
    (wide : Fintype.card L*((finite_ball E (2*max C M+1)).toFinset.card) < coordDist E a u v) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤N₀.toSubgroup ∧
      ∀ c∈bad, ImagesDisjoint N
        (markedContact X o e ⟨a,QuotientGroup.mk u⟩ B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
        (markedContact X o e ⟨a,QuotientGroup.mk v⟩ B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c}) := by
  let p : PhysicalWall E := ⟨a,QuotientGroup.mk u⟩
  let q : PhysicalWall E := ⟨a,QuotientGroup.mk v⟩
  obtain ⟨x,_,atX⟩ := wall_cuts_has_origin X o convexA p (ir a) uA
  obtain ⟨y,_,atY⟩ := wall_cuts_has_origin X o convexA q (ir a) vA
  have readX : (QuotientGroup.mk x.val : Index E a)=QuotientGroup.mk u := eq_of_heq (Sigma.mk.inj_iff.mp atX).2
  have readY : (QuotientGroup.mk y.val : Index E a)=QuotientGroup.mk v := eq_of_heq (Sigma.mk.inj_iff.mp atY).2
  obtain ⟨Q,qp⟩ := physical_wall_stabilizer_quasiconvex X o e m K hyp a (QuotientGroup.mk u) x readX
  obtain ⟨R,qr⟩ := physical_wall_stabilizer_quasiconvex X o e m K hyp a (QuotientGroup.mk v) y readY
  obtain ⟨I,finI,first,atP⟩ := marked_contact_double_cosets X o e B convexB ir root S near p
  obtain ⟨J,finJ,second,atQ⟩ := marked_contact_double_cosets X o e B convexB ir root S near q
  have disjointFibre (c) (hc : c∈bad) : Disjoint
      (markedContact X o e p B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
      (markedContact X o e q B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c}) := by
    apply Set.disjoint_left.mpr
    intro g hg hg'
    have atC : (QuotientGroup.mk' N₀.toSubgroup) g=c := hg.2
    have bad_g : (QuotientGroup.mk' N₀.toSubgroup) g∈bad := atC.symm ▸ hc
    have cutU : wallCuts p ((e g)•B) := hg.1
    have cutV : wallCuts q ((e g)•B) := hg'.1
    obtain ⟨z,hz⟩ := nonB
    have nonTranslate : ((e g)•B).Nonempty := ⟨(e g)•z,⟨z,hz,rfl⟩⟩
    exact (Nat.not_le_of_lt wide) (common_wall_origin_coordinate_bound X o ir A ((e g)•B)
      nonA nonTranslate convexA (convex_translate_carrier X o B convexB (e g))
      C M hyper (overlap g bad_g) a u v uA cutU vA cutV)
  change ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤N₀.toSubgroup ∧
    ∀ c∈bad, ImagesDisjoint N
      (markedContact X o e p B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
      (markedContact X o e q B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
  rw [atP,atQ] at disjointFibre ⊢
  let _ : Finite I := finI
  let _ : Finite J := finJ
  exact special_cover_preserves_disjoint_double_coset_fibers m K hyp model N₀ _ _ _ qp qr qcB first second bad disjointFibre

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_cover_separates_far_wall_contacts
