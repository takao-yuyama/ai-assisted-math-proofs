import WellNestedWordProblem.MalnormalSpecialQuotients.SeparatedWallContacts

/-! Pairs of origins a bounded distance apart have finitely
many orbits under the carrier stabilizer. One normal cover
can therefore handle all of their contact tests. -/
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

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTUniformWallPairSeparation : MulAction (loops X o) (sites X o) := Development.deck X o

omit [Fintype L] [Finite V] in
private theorem move_contact (B : Set (sites X o)) (w : PhysicalWall E) (h g : G)
    (hit : g∈markedContact X o e w B) : h*g∈markedContact X o e ((e h)•w) B := by
  change wallCuts ((e h)•w) ((e (h*g))•B)
  rw [map_mul,mul_smul]
  exact (wall_cuts_deck_translate X o (e h) w ((e g)•B)).mpr hit

/-- Uniformly separate all nearby pairs of origins whose distance
in one coordinate exceeds the common-wall bound. The selected coarse
fibres are invariant under multiplication by the first carrier's
stabilizer. -/
theorem uniform_fiber_separation_for_wall_pairs (m : Marking ev) (K C M D : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) K) (hyper : Rips.FourPoint (metric X o) C)
    (model : FiniteSpecialModel G) (N₀ : FiniteIndexNormalSubgroup G)
    (A B : Set (sites X o)) (convexA : Convex (metric X o) A) (convexB : Convex (metric X o) B)
    (nonA : A.Nonempty) (nonB : B.Nonempty) (ir : ∀ a, ¬E a a)
    (rA rB : sites X o) (RA RB WB : ℕ)
    (nearA : ∀ x∈A, ∃ h ∈ MulAction.stabilizer (loops X o) A, (metric X o).d x (h•rA)≤RA)
    (nearB : ∀ x∈B, ∃ h ∈ MulAction.stabilizer (loops X o) B, (metric X o).d x (h•rB)≤RB)
    (qcB : IsQuasiconvex m ((MulAction.stabilizer (loops X o) B).comap e.toMonoidHom) WB)
    (bad : Set (G⧸N₀.toSubgroup))
    (stable : ∀ h : G, (e h)•A=A → ∀ c∈bad, (QuotientGroup.mk' N₀.toSubgroup) h*c∈bad)
    (overlap : ∀ g : G, (QuotientGroup.mk' N₀.toSubgroup) g∈bad →
      OverlapBound (metric X o) A ((e g)•B) C M) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤N₀.toSubgroup ∧
      ∀ (a : L) (u v : sites X o), u∈A → (metric X o).d u v≤D →
      wallCuts (⟨a,QuotientGroup.mk u.val⟩ : PhysicalWall E) A →
      wallCuts (⟨a,QuotientGroup.mk v.val⟩ : PhysicalWall E) A →
      Fintype.card L*((finite_ball E (2*max C M+1)).toFinset.card) < coordDist E a u.val v.val →
      ∀ c∈bad, ImagesDisjoint N
        (markedContact X o e ⟨a,QuotientGroup.mk u.val⟩ B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
        (markedContact X o e ⟨a,QuotientGroup.mk v.val⟩ B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c}) := by
  classical
  let J := metric X o
  let q := QuotientGroup.mk' N₀.toSubgroup
  let bound := Fintype.card L*((finite_ball E (2*max C M+1)).toFinset.card)
  let mark (a : L) (x : sites X o) : PhysicalWall E := ⟨a,QuotientGroup.mk x.val⟩
  let first := {x : sites X o | J.d rA x≤RA}
  let second := {x : sites X o | J.d rA x≤RA+D}
  let _ : Finite first := (ball_finite X o rA RA).to_subtype
  let _ : Finite second := (ball_finite X o rA (RA+D)).to_subtype
  let Test := {t : L × first × second //
    wallCuts (mark t.1 t.2.1.val) A ∧ wallCuts (mark t.1 t.2.2.val) A ∧
      bound < coordDist E t.1 t.2.1.val.val t.2.2.val.val}
  let _ : Finite Test := inferInstanceAs (Finite {t : L × first × second // _})
  have local_ (t : Test) : ∃ N : FiniteIndexNormalSubgroup G,
      ∀ c∈bad, ImagesDisjoint N
        (markedContact X o e (mark t.val.1 t.val.2.1.val) B ∩ {x | q x=c})
        (markedContact X o e (mark t.val.1 t.val.2.2.val) B ∩ {x | q x=c}) := by
    obtain ⟨N,_,check⟩ := finite_cover_separates_far_wall_contacts X o e m K C M hyp hyper model N₀
      A B convexA convexB nonA nonB ir rB RB WB nearB qcB bad overlap
      t.val.1 t.val.2.1.val.val t.val.2.2.val.val t.property.1 t.property.2.1 t.property.2.2
    exact ⟨N,check⟩
  choose Ntest checked using local_
  obtain ⟨N,inc,finer⟩ := common_normal_refinement N₀ Ntest
  refine ⟨N,inc,?_⟩
  intro a u v hu close cutU cutV wide c hc x hx y hy same
  obtain ⟨g,hg,atG⟩ := nearA u hu
  let u' : sites X o := g⁻¹•u
  let v' : sites X o := g⁻¹•v
  let h := e.symm g⁻¹
  have move : e h=g⁻¹ := e.apply_symm_apply _
  have fixed : (e h)•A=A := by
    rw [move]
    exact MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer (loops X o) A).inv_mem hg)
  have originU : (e h)•mark a u=mark a u' := by
    rw [move]
    exact deck_wall_at_origin X o g⁻¹ a u
  have originV : (e h)•mark a v=mark a v' := by
    rw [move]
    exact deck_wall_at_origin X o g⁻¹ a v
  have shiftedU : wallCuts (mark a u') A := by
    rw [←originU,←fixed]
    exact (wall_cuts_deck_translate X o (e h) _ A).mpr cutU
  have shiftedV : wallCuts (mark a v') A := by
    rw [←originV,←fixed]
    exact (wall_cuts_deck_translate X o (e h) _ A).mpr cutV
  have mu : J.d rA u'≤RA := by
    have isom := ArtinHull.translate_dist g.val rA.val u'.val
    change J.d (g•rA) (g•u')=J.d rA u' at isom
    rw [show g•u'=u from smul_inv_smul _ _,J.symm (g•rA) u] at isom
    exact isom ▸ atG
  have mv : J.d rA v'≤RA+D := by
    have keep : J.d u' v'=J.d u v := ArtinHull.translate_dist (g⁻¹).val u.val v.val
    exact ((J.triangle rA u' v')).trans (Nat.add_le_add mu (keep ▸ close))
  have wide' : bound < coordDist E a u'.val v'.val := by
    change bound < coordDist E a (g⁻¹.val*u.val) (g⁻¹.val*v.val)
    rw [ArtinHull.coordinate_translation]
    exact wide
  let test : Test := ⟨(a,⟨u',mu⟩,⟨v',mv⟩),shiftedU,shiftedV,wide'⟩
  have x' : h*x∈markedContact X o e (mark a u') B := originU ▸ move_contact X o e B (mark a u) h x hx.1
  have y' : h*y∈markedContact X o e (mark a v') B := originV ▸ move_contact X o e B (mark a v) h y hy.1
  have qx : q x=c := hx.2
  have qy : q y=c := hy.2
  have sx : q (h*x)=q h*c := by rw [map_mul,qx]
  have sy : q (h*y)=q h*c := by rw [map_mul,qy]
  have bothSame : (QuotientGroup.mk' N.toSubgroup) (h*x)=(QuotientGroup.mk' N.toSubgroup) (h*y) := by
    rw [map_mul,map_mul,same]
  exact ((checked test (q h*c) (stable h fixed c hc)).refine (finer test))
    (h*x) ⟨x',sx⟩ (h*y) ⟨y',sy⟩ bothSame

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.uniform_fiber_separation_for_wall_pairs
