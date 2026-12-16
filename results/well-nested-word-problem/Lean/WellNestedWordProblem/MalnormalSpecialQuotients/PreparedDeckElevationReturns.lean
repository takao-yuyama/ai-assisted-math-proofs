import WellNestedWordProblem.MalnormalSpecialQuotients.AmbientPreferredReturns
import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBoundaryOrbitRepresentatives

/-! Every elevation of an original boundary is either in
the preferred deck orbit or represented among the finitely
many nonpreferred carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A H L V T B : Type} [Group A] [Group H] [Fintype L] [Finite V] [MulAction A B]
variable {E : L → L → Prop}
variable (X : Local E V) (o : V) (M : Subgroup A)
local instance instGroupLawSubtypeMemSubgroup_wNMSQTPreparedDeckElevationReturns : GroupLaw M := @WNPlane.projectLaw M M.toGroup
variable {ev : T→M}
variable (e : M ≃* loops X o)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreparedDeckElevationReturns : MulAction (loops X o) (sites X o) := Development.deck X o
variable (S : B → Set (sites X o)) (p : B)

structure PreparedDeckElevationReturn (f : H →* loops X o)
    (J : Subgroup (Artin E)) [J.FiniteIndex] (T₀ : Subgroup H) where
  I : Type
  finite : Finite I
  other : I → B
  model : PreparedCommonBasedCarrier X o f (S p) (S ∘ other) J T₀
  vanishes : ∀ b : B, (∀ k∈basedAmbientDeck X o M e J, k • b≠p) →
    ∃ (r : B) (g : M), g.val • r=b ∧
      TrivialBasedWallProjection X o J model.boundary.carrier (e g • S r)

set_option maxHeartbeats 1350000 in
theorem sufficiently_deep_deck_elevation_is_preparable
    (f : H →* loops X o) (inj : Function.Injective f)
    (range : f.range=MulAction.stabilizer (loops X o) (S p))
    (m : Marking ev) (C D : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (metricHyp : Rips.FourPoint (metric X o) D)
    (symm : ∀ a b,E a b→E b a) (ir : ∀ a, ¬E a a)
    (root : baseSite X o∈S p)
    (natural : ∀ (g : M) b, S (g.val • b)=e g • S b)
    (injective : Function.Injective S)
    (convex : ∀ b,Convex (metric X o) (S b)) (nonempty : ∀ b,(S b).Nonempty)
    (compact : ∀ b,HasOrbitBank (MulAction.stabilizer (loops X o) (S b)) (S b))
    (finite : HasOrbitBank M (Set.univ : Set B))
    (compare : ∀ b (g : M), Infinite (MulAction.stabilizer (loops X o) (S p) ⊓
      (MulAction.stabilizer (loops X o) (S b)).map (MulAut.conj (e g)).toMonoidHom : Subgroup (loops X o)) →
      g.val • b=p) :
    ∃ depth : FiniteIndexNormalSubgroup H, ∀ T₀ : Subgroup H, T₀.FiniteIndex → T₀≤depth.toSubgroup →
      ∃ J : Subgroup (Artin E), ∃ _ : J.FiniteIndex,
        Nonempty (PreparedDeckElevationReturn X o M e S p f J T₀) := by
  obtain ⟨I,fI,r,other,cover⟩ := finite_boundary_orbits_away_from_preferred finite p
  let _ : Finite I := fI
  have almost (g : loops X o) : Infinite (MulAction.stabilizer (loops X o) (S p) ⊓
      (MulAction.stabilizer (loops X o) (S p)).map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)) →
      g∈MulAction.stabilizer (loops X o) (S p) := by
    obtain ⟨h,rfl⟩ := e.surjective g
    intro large
    have eq := natural h p
    rw [compare p h large] at eq
    exact eq.symm
  have mixed (i : I) (g : loops X o) :
      ¬ Infinite (MulAction.stabilizer (loops X o) (S p) ⊓
        (MulAction.stabilizer (loops X o) (S (r i))).map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)) := by
    obtain ⟨h,rfl⟩ := e.surjective g
    intro large
    apply (other i).2
    exact ⟨h⁻¹, (inv_smul_eq_iff.mpr (compare (r i) h large).symm)⟩
  let b (i : I) := (nonempty (r i)).choose
  let deckChart : letI : Group M := Electric.Combing.toGroup M; M ≃* loops X o := {
    toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := e.map_mul }
  obtain ⟨depth,build⟩ := sufficiently_deep_preferred_boundary_is_preparable X o f (S p) (S ∘ r)
    deckChart m C D hyp metricHyp
    symm ir inj range (convex p) root (compact p) (fun i=>convex (r i)) b
    (fun i=>(nonempty (r i)).choose_spec) (fun i=>compact (r i)) almost mixed
  refine ⟨depth,fun T₀ idx le=>?_⟩
  obtain ⟨J,idxJ,⟨P⟩⟩ := build T₀ idx le
  let _ := idxJ
  refine ⟨J,idxJ,⟨{ I := I, finite := fI, other := r, model := P, vanishes := ?_ }⟩⟩
  intro a avoid
  obtain ⟨g,atA⟩|⟨j,g,atA⟩ := cover a (Set.mem_univ _)
  · refine ⟨p,g,atA,?_⟩
    have here : TrivialBasedWallProjection X o J P.boundary.carrier (e g • P.boundary.carrier) := by
      apply P.boundary.distinct
      intro k hk eq
      let g' := e.symm k
      have gk : deckMapIntoVertex X o M e k = g'.val := rfl
      have eq' : (k*e g) • S p=S p := by simpa only [P.carrier] using eq
      have read : S ((g'*g).val • p)=S p := by
        rw [natural,map_mul,e.apply_symm_apply]
        exact eq'
      have future := injective read
      apply avoid (deckMapIntoVertex X o M e k) ⟨k,hk,rfl⟩
      change g.val • p=a at atA
      rw [gk,←atA,←mul_smul]
      exact future
    simpa only [P.carrier] using here
  · exact ⟨r j,g,atA,P.other j (e g)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.sufficiently_deep_deck_elevation_is_preparable
