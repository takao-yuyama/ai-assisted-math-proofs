import WellNestedWordProblem.MalnormalSpecialQuotients.DeckActionsByHom
import WellNestedWordProblem.MalnormalSpecialQuotients.AmalgamCoreCover
import WellNestedWordProblem.MalnormalSpecialQuotients.PromoteCoreConnectivity
import WellNestedWordProblem.MalnormalSpecialQuotients.RelativeExactOrbitIntersections
import WellNestedWordProblem.MalnormalSpecialQuotients.HeadTailOrbitIntersections

/-! One promotion step of the connected-intersection induction:
a cover retaining the amalgam of the old core and the first
carrier admits exact intersections along both of them. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {G L V : Type} [Group G] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (o : V) (f : G→*loops X o)

theorem promote_exact_based_core {n : ℕ}
    (injective : Function.Injective f)
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (P : Set (sites X o)) (B : Fin (n+1)→Set (sites X o))
    (cvP : Convex (metric X o) P) (cvB : ∀ i, Convex (metric X o) (B i))
    (b : sites X o) (bP : b∈P) (bB : ∀ i, b∈B i) (N : Subgroup G) [N.FiniteIndex] :
    letI := deckActionByHom X o f
    let R := paddedAmalgamPieceRadius L C 1
    let M := 2*paddedAmalgamEmbeddingRadius L C 1
    ConvexCarrierProductSeparable (G := G) (metric X o) →
    HasOrbitBank (MulAction.stabilizer G P) P →
    (∀ i, HasOrbitBank (MulAction.stabilizer G (B i)) (B i)) →
    EmbeddedCarrierInCover (metric X o) N P M →
    PreparedSubfamilies (metric X o) B N M R →
    (∀ (x : sites X o) (g : G), g∈N → (metric X o).d x (g • x)≤2 → g • x=x) →
    (∀ i g, g∈N → (Superconvex.neighborhood (metric X o) P R∩g • B i).Nonempty → (P∩g • B i).Nonempty) →
    ExactOrbitIntersectionsAlong N P B →
    ExactOrbitIntersections N (fun i : Fin n => B 0∩B i.succ) →
    ∃ K : Subgroup G, K.FiniteIndex ∧ K≤N ∧
      ∃ T : Set (sites X o), b∈T ∧ Convex (metric X o) T ∧
        HasOrbitBank (MulAction.stabilizer G T) T ∧
        (carrierJoin P (B 0) N≤MulAction.stabilizer G T⊓K) ∧ EmbeddedCarrierInCover (metric X o) K T 1 ∧
        ExactOrbitIntersectionsAlong K T (B ∘ Fin.succ) ∧
        ExactOrbitIntersectionsAlong K (B 0) (B ∘ Fin.succ) := by
  let _ := deckActionByHom X o f
  dsimp only
  intro sep bankP bankB safeP prepared noShort contacts oldCore oldA
  let D := metric X o
  let R := paddedAmalgamPieceRadius L C 1
  let M := 2*paddedAmalgamEmbeddingRadius L C 1
  let A := B 0
  let S := B ∘ Fin.succ
  have safe (i : Fin (n+1)) : EmbeddedCarrierInCover (metric X o) N (B i) M := by
    have read := prepared.short {i,i} ⟨i,Set.mem_insert _ _⟩
    rw [carrier_intersection_of_pair,Set.inter_self] at read
    exact read
  have safeOne (i : Fin (n+1)) : EmbeddedCarrierInCover (metric X o) N (B i) 1 := by
    intro g hg x hx y hy near
    have big : 1≤M := by
      have d : 2*R+1≤paddedAmalgamEmbeddingRadius L C 1 := le_max_right ..
      omega
    exact safe i g hg x hx y hy (near.trans big)
  have contactA (i : Fin n) (g : G) (hg : g∈N) (hit : (Superconvex.neighborhood D A R∩g • S i).Nonempty) :
      (A∩g • S i).Nonempty := by
    have contact := prepared.contact {0,0} {i.succ,i.succ}
      ⟨0,Set.mem_insert _ _⟩ ⟨i.succ,Set.mem_insert _ _⟩ g hg
    simp only [carrier_intersection_of_pair,Set.inter_self] at contact
    exact contact hit
  obtain ⟨K,index,below,T,U,V',inU,inV,UT,_,cvT,cvU,cvV,bankT,keep,shortT,nearU,nearV,_,shortV,
      cover,seam,edge,whole⟩ :=
    refine_cover_preserving_amalgam_core X o f injective C hyp P A S cvP (cvB 0)
      (fun i => cvB i.succ) b bP (bB 0) (fun i => bB i.succ) N
      sep bankP (bankB 0) (fun i => bankB i.succ) safeP (safe 0)
  let _ := MulAction.compHom (sites X o) K.subtype
  let z := vertex (V := sites X o) K
  let Y := (developedGraph X o).map z
  have keepP : MulAction.stabilizer G P⊓N≤K := fun _ hg =>
    (keep ((show MulAction.stabilizer G P⊓N≤carrierJoin P A N from le_sup_left) hg)).2
  have keepA : MulAction.stabilizer G A⊓N≤K := fun _ hg =>
    (keep ((show MulAction.stabilizer G A⊓N≤carrierJoin P A N from le_sup_right) hg)).2
  have safeAlongP (g : G) (hg : g∈N) (x : sites X o) (hx : x∈P) (h : g • x∈P) :
      g∈MulAction.stabilizer G P := by
    have big : D.d (g • x) (g • x)≤M := (D.refl _).le.trans (Nat.zero_le _)
    exact safeP g hg _ h x hx big
  have safeAlongA (g : G) (hg : g∈N) (x : sites X o) (hx : x∈A) (h : g • x∈A) :
      g∈MulAction.stabilizer G A := by
    have big : D.d (g • x) (g • x)≤M := (D.refl _).le.trans (Nat.zero_le _)
    exact safe 0 g hg _ h x hx big
  have coreExact := oldCore.refine below keepP safeAlongP
  have piecesExact := exact_orbit_intersections_refine_inside_fixed_carrier
    oldA below keepA safeAlongA (fun _ => Set.inter_subset_left)
  have iso (g : K) (x y : sites X o) : D.d (g • x) (g • y)=D.d x y :=
    deck_action_by_hom_isometric X o f g.val x y
  have shortCycles (x : sites X o) (g : K) (d : D.d x (g • x)≤2) : g • x=x :=
    noShort x g.val (below g.property) d
  have hitP (i : Fin n) (g : K) (h : (U∩g • S i).Nonempty) : (P∩g • S i).Nonempty :=
    contacts i.succ g.val (below g.property) (h.mono (fun x hx => ⟨nearU x hx.1,hx.2⟩))
  have hitA (i : Fin n) (g : K) (h : (V'∩g • S i).Nonempty) : (A∩g • S i).Nonempty :=
    contactA i g.val (below g.property) (h.mono (fun x hx => ⟨nearV x hx.1,hx.2⟩))
  have atSeam (i : Fin n) : (Y.induce (z '' (P∩A)∩z '' S i)).Preconnected := by
    have first := coreExact.through_one 0
    have triple := coreExact.through_pair 0 i.succ
    change z '' P∩z '' A=z '' (P∩A) at first
    change z '' P∩(z '' A∩z '' S i)=z '' (P∩(A∩S i)) at triple
    rw [←first,Set.inter_assoc,triple,←Set.inter_assoc]
    exact projected_induced_preconnected z (convex_developed_graph_connected X o _
      (fun x hx y hy z on => ⟨⟨cvP x hx.1.1 y hy.1.1 z on,cvB 0 x hx.1.2 y hy.1.2 z on⟩,
        cvB i.succ x hx.2 y hy.2 z on⟩))
  have pairExact (i : Fin n) : z '' A∩z '' S i=z '' (A∩S i) := by
    apply connected_based_carrier_pair_intersection_is_physical X o iso shortCycles A (S i)
      ⟨b,bB 0,bB i.succ⟩
      (fun g x hx y hy dist => safeOne 0 g.val (below g.property) x hx y hy dist)
      (fun g x hx y hy dist => safeOne i.succ g.val (below g.property) x hx y hy dist)
    have all : (Y.induce (z '' T∩z '' S i)).Preconnected := by
      rw [whole i]
      exact projected_induced_preconnected z (convex_developed_graph_connected X o _
        (fun x hx y hy w on => ⟨cvT x hx.1 y hy.1 w on,cvB i.succ x hx.2 y hy.2 w on⟩))
    exact recover_first_carrier_intersection X o iso P A U V' T (S i)
      ⟨b,⟨bP,bB 0⟩,bB i.succ⟩ inU inV cvP (cvB 0) cvU cvV (cvB i.succ)
      (fun g x hx y hy dist => shortV g.val g.property x hx y hy dist) (hitP i) (hitA i)
      cover seam edge all (atSeam i)
  have piecesConnected (J : Set (Fin n)) : (Y.induce (⋂ j : J, z '' (A∩S j.val))).Preconnected := by
    change (Y.induce (carrierIntersection (fun i => z '' (A∩S i)) J)).Preconnected
    have same := piecesExact J
    change carrierIntersection (fun i => z '' (A∩S i)) J=z '' carrierIntersection (fun i => A∩S i) J at same
    rw [same]
    exact projected_induced_preconnected z (convex_developed_graph_connected X o _
      (fun x hx y hy w bt => Set.mem_iInter.mpr (fun j =>
        ⟨cvB 0 x (Set.mem_iInter.mp hx j).1 y (Set.mem_iInter.mp hy j).1 w bt,
        cvB j.val.succ x (Set.mem_iInter.mp hx j).2 y (Set.mem_iInter.mp hy j).2 w bt⟩)))
  have relative := coreExact.reindex Fin.succ
  have coreConnected (J : Set (Fin n)) : (Y.induce (z '' P∩⋂ j : J, z '' S j.val)).Preconnected :=
    connected_relative_subfamily_of_exact X o P S cvP (fun j => cvB j.succ) J (relative J)
  have promoted := promote_core_through_connected_amalgam X o iso P A U V' T S b bP (bB 0)
    (fun i => bB i.succ) inU inV cvP (cvB 0) cvU cvV (fun i => cvB i.succ)
    hitP hitA cover pairExact piecesConnected coreConnected
  have tBase : b∈T := UT (inU bP)
  have nextCore : ExactOrbitIntersectionsAlong K T S := by
    intro J
    exact relative_orbit_intersection_is_physical X o iso shortCycles T (fun j : J => S j.val)
      b tBase (fun j => bB j.val.succ)
      (fun g x hx y hy dist => shortT g.val g.property x hx y hy dist)
      (fun j g x hx y hy dist => safeOne j.val.succ g.val (below g.property) x hx y hy dist)
      (promoted J)
  exact ⟨K,index,below,T,tBase,cvT,bankT,keep,shortT,nextCore,exact_along_from_exact_head_pairs A S piecesExact pairExact⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.promote_exact_based_core
