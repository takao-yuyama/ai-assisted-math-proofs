import WellNestedWordProblem.CubicalGeometry.AmbientSignedWallLabels

/-! The signed action on the special model factors through the
finite deck group. Taking all translates of a voltage quotient
under this action produces an invariant refinement. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
attribute [local instance] Electric.Combing.toGroup
open scoped Classical
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNCubeAmbientArtinAction : MulAction A (OrientedWalls seeds) := orientedWallAction seeds

variable (N : Subgroup A) [N.Normal] [N.FiniteIndex]
local instance instMulActionOrbitSubtypeMemSubgroupOrientedWalls_wNCubeAmbientArtinAction : MulAction A (Orbit N (OrientedWalls seeds)) := normalOrbitAction N
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNCubeAmbientArtinAction : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N

local notation "Q" => (Orbit N (OrientedWalls seeds))
local notation "Op" => (oppositeWallOrbit N (seeds:=seeds))
local notation "Read" => (point N (V:=OrientedWalls seeds))
local notation "Label" => (WallOrbitAlphabet (seeds:=seeds) N)
local notation "Cross" => (finiteCrossingLabels Read Op)
local notation "Perm" => (ambientWallAlphabetPerm (seeds:=seeds) N)
local notation "Flip" => (ambientWallLabelPositive (seeds:=seeds) N)
local notation "S" => (quotientWallSign Op)

def wallOrbitPair (q : Q) : Label := some s(q,Op q)

omit [N.FiniteIndex] in
theorem ambient_wall_label_moves_pair (g : A) (q : Q) :
    Perm g (wallOrbitPair N q)=wallOrbitPair N (g • q) :=
  congrArg (fun v=>some s(g • q,v)) (ambient_opposite_wall_orbit_natural N g q).symm

omit [N.FiniteIndex] in
theorem ambient_wall_label_wellformed_iff (g : A) (l : Label) :
    (∃ q : Q,Perm g l=wallOrbitPair N q) ↔ ∃ q : Q,l=wallOrbitPair N q := by
  constructor
  · rintro ⟨q,h⟩
    refine ⟨g⁻¹ • q,(Perm g).injective ?_⟩
    rw [h,ambient_wall_label_moves_pair N,smul_inv_smul]
  · rintro ⟨q,rfl⟩
    exact ⟨g • q,ambient_wall_label_moves_pair N g q⟩

omit [N.FiniteIndex] in
private theorem ambient_wall_label_mul (g h : A) (l : Label) :
    Perm (g*h) l=Perm g (Perm h l) := by
  cases l with
  | none => rfl
  | some q =>
    change some (Sym2.map (fun t : Q=>(g*h) • t) q)=some (Sym2.map (g • ·) (Sym2.map (h • ·) q))
    rw [Sym2.map_map]
    exact congrArg (fun f=>some (Sym2.map f q)) (funext (mul_smul g h))

omit [N.FiniteIndex] in
private theorem ambient_wall_label_subgroup (k : N) (l : Label) : Perm k.val l=l := by
  cases l with
  | none => rfl
  | some q =>
    change some (Sym2.map (fun t : Q=>(k.val : A) • t) q)=some q
    rw [show (fun t : Q=>(k.val : A) • t)=id from funext (normal_subgroup_trivial_on_its_orbits N k),
      Sym2.map_id]
    rfl

variable (different : ∀ q : Orbit N (OrientedWalls seeds),oppositeWallOrbit N q≠q)

include different in
theorem ambient_signed_letter_moves_pair (g : A) (q : Q) (b : Bool) :
    signedLetterMap (Perm g) (Flip g) (wallOrbitPair N q,decide (b=S q))=
      (wallOrbitPair N (g • q),decide (b=S (g • q))) := by
  apply Prod.ext (ambient_wall_label_moves_pair N g q)
  change (if decide (b=S q) then Flip g (wallOrbitPair N q) else !(Flip g (wallOrbitPair N q)))=_
  have flip : Flip g (wallOrbitPair N q)=decide (S (g • q)=S q) :=
    ambient_wall_label_positive_reads_pair N different g q
  rw [flip]
  cases b <;> cases S q <;> cases S (g • q) <;> rfl

private theorem ambient_unpaired_generator_sign (g : A) (l : Label)
    (bad : ¬∃ q : Q,l=wallOrbitPair N q) : Flip g l=true := by
  change (if h : ∃ q : Q,l=wallOrbitPair N q then _ else true)=true
  rw [dite_eq_right bad]

variable (disc : Discrete seeds)

local notation "φ" => (ambientWallArtinEquiv (seeds:=seeds) N disc)

include different in
theorem ambient_artin_action_mul (g h : A) : φ (g*h)=φ g*φ h := by
  apply MulEquiv.toMonoidHom_injective
  apply Artin.hom_ext
  intro l
  change φ (g*h) (gen Cross l)=φ g (φ h (gen Cross l))
  by_cases good : ∃ q : Q,l=wallOrbitPair N q
  · obtain ⟨q,rfl⟩ := good
    let b := S q
    have base : gen Cross (wallOrbitPair N q)=letter Cross (wallOrbitPair N q,decide (b=S q)) := by
      have truth : decide (b=S q)=true := by simp [b]
      rw [truth]
      rfl
    rw [base,ambient_wall_artin_equiv_maps_letter N disc h,ambient_signed_letter_moves_pair N different,
      ambient_wall_artin_equiv_maps_letter N disc g,ambient_signed_letter_moves_pair N different,
      ambient_wall_artin_equiv_maps_letter N disc (g*h),ambient_signed_letter_moves_pair N different,mul_smul]
  · have alsoBad : ¬∃ q : Q,Perm h l=wallOrbitPair N q :=
      fun hbad=>good ((ambient_wall_label_wellformed_iff N h l).mp hbad)
    have map (k : A) (v : Label) (bad : ¬∃ q : Q,v=wallOrbitPair N q) :
        φ k (gen Cross v)=gen Cross (Perm k v) := by
      change φ k (letter Cross (v,true))=_
      rw [ambient_wall_artin_equiv_maps_letter N disc]
      simp only [signedLetterMap,ambient_unpaired_generator_sign N k v bad,ite_true]
      rfl
    rw [map (g*h) l good,map h l good,map g (Perm h l) alsoBad,ambient_wall_label_mul N]

include different in
theorem ambient_artin_action_subgroup (k : N) : φ k.val=1 := by
  apply MulEquiv.toMonoidHom_injective
  apply Artin.hom_ext
  intro l
  change φ k.val (gen Cross l)=gen Cross l
  by_cases good : ∃ q : Q,l=wallOrbitPair N q
  · obtain ⟨q,rfl⟩ := good
    let b := S q
    have base : gen Cross (wallOrbitPair N q)=letter Cross (wallOrbitPair N q,decide (b=S q)) := by
      have truth : decide (b=S q)=true := by simp [b]
      rw [truth]
      rfl
    rw [base,ambient_wall_artin_equiv_maps_letter N disc,
      ambient_signed_letter_moves_pair N different]
    have smul : (k.val : A) • q=q := normal_subgroup_trivial_on_its_orbits N k q
    rw [smul]
  · change φ k.val (letter Cross (l,true))=_
    rw [ambient_wall_artin_equiv_maps_letter N disc]
    simp only [signedLetterMap,ambient_unpaired_generator_sign N k.val l good,ambient_wall_label_subgroup N k l,
      ite_true]
    rfl

def ambientArtinAction : A→*MulAut (Artin Cross) where
  toFun := φ
  map_one' := show φ ((1 : N).val)=1 from ambient_artin_action_subgroup N different disc 1
  map_mul' := ambient_artin_action_mul N different disc

def finiteAmbientArtinAction : A⧸N→*MulAut (Artin Cross) :=
  QuotientGroup.lift N (ambientArtinAction N different disc)
    (fun g hg=>ambient_artin_action_subgroup N different disc ⟨g,hg⟩)

theorem finite_ambient_artin_action_at_point (g : A) :
    finiteAmbientArtinAction N different disc (QuotientGroup.mk g)=φ g := rfl

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.finiteAmbientArtinAction
