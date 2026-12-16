import WellNestedWordProblem.CubicalGeometry.DistinctWallContacts
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualSpecialSeparability

/-! Finite normal covers keep crossing and noncrossing contact
pairs apart when the products of oriented wall stabilizers are
separable. This turns the actual dual action into a finite special
model on a suitable torsion-free subgroup. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.CubicalGeometry.WallColoring MullerSchupp.CenterGeometry
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNCubeCrossingContactCovers : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

def flavouredCornerWalls (c : DualCorner seeds) (bits : Bool×Bool) :
    OrientedWalls seeds×OrientedWalls seeds :=
  (flavouredWall (cornerWalls c).1 bits.1,flavouredWall (cornerWalls c).2 bits.2)

theorem flavoured_corner_wall_reads_translate (disc : Discrete seeds) (g : A) (c : DualCorner seeds) (b : Bool×Bool) :
    flavouredCornerWalls (moveCorner disc g c) b=(g • (flavouredCornerWalls c b).1,g • (flavouredCornerWalls c b).2) := by
  unfold flavouredCornerWalls
  rw [corner_wall_reads_translate]
  exact Prod.ext (flavoured_wall_natural ..) (flavoured_wall_natural ..)

theorem finite_cover_preserves_crossing_contacts
    (disc : Discrete seeds) {I : Type} [Finite I] (ports : I→DualCorner seeds)
    (cover : ∀ c : DualCorner seeds,∃ g i,ports i=moveCorner disc g c)
    (given : FiniteIndexNormalSubgroup A)
    (sep : ∀ u v : OrientedWalls seeds,SubsetSeparable
      ((MulAction.stabilizer A u : Set A)*(MulAction.stabilizer A v : Set A))) :
    ∃ N : FiniteIndexNormalSubgroup A,N.toSubgroup≤given.toSubgroup ∧
      ∀ c d : DualCorner seeds,∀ b : Bool×Bool,
        WallCrosses (cornerWalls c).1 (cornerWalls c).2 →
        SamePairOver N.toSubgroup (flavouredCornerWalls c b) (cornerWalls d) →
        WallCrosses (cornerWalls d).1 (cornerWalls d).2 := by
  classical
  let crossing := {i : I // WallCrosses (cornerWalls (ports i)).1 (cornerWalls (ports i)).2}
  let noncrossing := {i : I // ¬WallCrosses (cornerWalls (ports i)).1 (cornerWalls (ports i)).2}
  let yes (i : crossing×(Bool×Bool)) := flavouredCornerWalls (ports i.1.val) i.2
  let no (i : noncrossing) := cornerWalls (ports i.val)
  have disjoint (i : crossing×(Bool×Bool)) (j : noncrossing) :
      ¬∃ g : A,g • (yes i).1=(no j).1 ∧ g • (yes i).2=(no j).2 := by
    rintro ⟨g,l,r⟩
    have crosses : WallCrosses (yes i).1 (yes i).2 := (flavoured_walls_cross _ _ i.2).mpr i.1.property
    have move := (wall_crosses_shift g (yes i).1 (yes i).2).mpr crosses
    rw [l,r] at move
    exact j.property move
  obtain ⟨N,below,protect⟩ := finite_cover_separates_pair_orbit_banks yes no given disjoint
    (fun i => sep (yes i).1 (yes i).2)
  refine ⟨N,below,?_⟩
  intro c d bits good overlap
  by_contra bad
  obtain ⟨g,i,atI⟩ := cover c
  obtain ⟨h,j,atJ⟩ := cover d
  have condition₁ : WallCrosses (cornerWalls (ports i)).1 (cornerWalls (ports i)).2 := by
    rw [atI,corner_wall_reads_translate]
    exact (wall_crosses_shift g _ _).mpr good
  have condition₂ : ¬WallCrosses (cornerWalls (ports j)).1 (cornerWalls (ports j)).2 := by
    rw [atJ,corner_wall_reads_translate]
    exact fun false_ => bad ((wall_crosses_shift h _ _).mp false_)
  let p : crossing×(Bool×Bool) := (⟨i,condition₁⟩,bits)
  let q : noncrossing := ⟨j,condition₂⟩
  have readP : yes p=(g • (flavouredCornerWalls c bits).1,g • (flavouredCornerWalls c bits).2) := by
    change flavouredCornerWalls (ports i) bits=_
    rw [atI,flavoured_corner_wall_reads_translate]
  have readQ : no q=(h • (cornerWalls d).1,h • (cornerWalls d).2) := by
    change cornerWalls (ports j)=_
    rw [atJ,corner_wall_reads_translate]
  apply protect p q g⁻¹ h⁻¹
  simpa only [readP,readQ,Prod.fst,Prod.snd,inv_smul_smul,Prod.mk.eta] using overlap

/-- The wall labels of this action descend without reversed
coorientations, folded corners or spurious square relations. -/
structure WallContactCover (disc : Discrete seeds) (K : Subgroup A) : Prop where
  free : letI := vertexAction disc
    ∀ (k : K),let o : Vertices seeds := ⟨principal seeds 1,.refl _⟩
      k • o=o → k=1
  cooriented : ∀ (w : OrientedWalls seeds) (k : K),k • w≠oppositeWall w
  distinct : ∀ c : DualCorner seeds,c.left≠c.right → ∀ k : K,
    k • (cornerWalls c).1≠(cornerWalls c).2 ∧
    k • (cornerWalls c).1≠oppositeWall (cornerWalls c).2
  crossing : ∀ c d : DualCorner seeds,∀ bits : Bool×Bool,
    WallCrosses (cornerWalls c).1 (cornerWalls c).2 →
    SamePairOver K (flavouredCornerWalls c bits) (cornerWalls d) →
    WallCrosses (cornerWalls d).1 (cornerWalls d).2

theorem WallContactCover.finite_special_model
    {disc : Discrete seeds} {K : Subgroup A} [K.FiniteIndex]
    (cover : WallContactCover disc K) (family : LocalFamily seeds) :
    FiniteSpecialModel K := by
  apply finite_special_model_of_wall_contact_cover K disc (finite_cubical_vertex_orbits disc family)
  · exact cover.free
  · exact cover.cooriented
  · intro x y z xy xz diff
    exact cover.distinct ⟨x,y,z,xy,xz⟩ diff
  · intro x y z xy xz _ a b c ab ac bits cross identified
    exact cover.crossing ⟨a,b,c,ab,ac⟩ ⟨x,y,z,xy,xz⟩ bits cross identified

theorem finite_cover_of_separable_wall_contacts
    (disc : Discrete seeds) (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc
      ∀ x : Vertices seeds,Finite (MulAction.stabilizer A x))
    (freeCover : ∃ K : FiniteIndexNormalSubgroup A,∀ a∈K,IsOfFinOrder a→a=1)
    (sep : ∀ u v : OrientedWalls seeds,SubsetSeparable
      ((MulAction.stabilizer A u : Set A)*(MulAction.stabilizer A v : Set A))) :
    ∃ N : FiniteIndexNormalSubgroup A,WallContactCover disc N.toSubgroup := by
  let _ := vertexAction disc
  obtain ⟨I,finI,ports,cover⟩ := finite_corner_orbit_pool disc family stabs
  let _ : Finite I := finI
  obtain ⟨K,torsionFree⟩ := freeCover
  obtain ⟨M,intoK,directions,distinct⟩ := finite_cover_preserves_wall_directions disc ports cover K sep
  obtain ⟨N,intoM,crossings⟩ := finite_cover_preserves_crossing_contacts disc ports cover M sep
  refine ⟨N,⟨?_,?_,?_,?_⟩⟩
  · intro k o eq
    let _ := stabs o
    have small : k.val∈MulAction.stabilizer A o := MulAction.mem_stabilizer_iff.mpr eq
    let z : MulAction.stabilizer A o := ⟨k.val,small⟩
    have tor : IsOfFinOrder k.val := (MulAction.stabilizer A o).subtype.isOfFinOrder (isOfFinOrder_of_finite z)
    apply Subtype.ext
    exact torsionFree _ (intoK (intoM k.property)) tor
  · intro w k
    exact directions w ⟨k.val,intoM k.property⟩
  · intro c diff k
    let h : M.toSubgroup := ⟨k.val,intoM k.property⟩
    exact ⟨distinct c diff false h,distinct c diff true h⟩
  · exact crossings

theorem virtual_special_of_separable_wall_contacts
    (disc : Discrete seeds) (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc
      ∀ x : Vertices seeds,Finite (MulAction.stabilizer A x))
    (freeCover : ∃ K : FiniteIndexNormalSubgroup A,∀ a∈K,IsOfFinOrder a→a=1)
    (sep : ∀ u v : OrientedWalls seeds,SubsetSeparable
      ((MulAction.stabilizer A u : Set A)*(MulAction.stabilizer A v : Set A))) :
    VirtualFiniteSpecialModel A := by
  obtain ⟨N,cover⟩ := finite_cover_of_separable_wall_contacts disc family stabs freeCover sep
  exact ⟨N.toSubgroup,N.isFiniteIndex',cover.finite_special_model family⟩

open WellNestedWordProblem.Geometry.Quasiconvex WNPlane in
theorem special_cover_on_dual_action {T : Type} {eval : T→A}
    (m : Marking eval) (δ : ℕ) (hyper : Rips.FourPoint (wordDistance m) δ)
    (model : VirtualFiniteSpecialModel A)
    (disc : Discrete seeds) (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc
      ∀ x : Vertices seeds,Finite (MulAction.stabilizer A x))
    (walls : ∀ w : OrientedWalls seeds,∃ R,IsQuasiconvex m (MulAction.stabilizer A w) R) :
    ∃ N : FiniteIndexNormalSubgroup A,WallContactCover disc N.toSubgroup := by
  have qsep := quasiconvex_subgroups_separable_in_virtual_special_model m δ hyper model
  apply finite_cover_of_separable_wall_contacts disc family stabs
  · obtain ⟨K,_,free⟩ := model_covers model ∅ (by simp)
    exact ⟨K,free⟩
  · intro u v
    obtain ⟨R,r⟩ := walls u
    obtain ⟨S,s⟩ := walls v
    exact double_product_separable m δ hyper qsep _ _ r s

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.virtual_special_of_separable_wall_contacts
