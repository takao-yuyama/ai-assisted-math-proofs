import WellNestedWordProblem.CubicalGeometry.FilledBallExtensionSquares

/-! The developed graph is the union of the successive balls.
A site is stored in the first ball in which it occurs, so maps
from the finite stages to the union are injective by construction. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable (root : FilledOrbitVertex disc K)

def developedBall : (n : ℕ)→FilledBall disc K n
  | 0 => initial root
  | n+1 => (developedBall n).extend geometry embed

local notation "B" => (developedBall disc K geometry embed root)

abbrev DevelopedSite := (n : ℕ)×{x : (B n).Site // (B n).depth x=n}

def birth : (n : ℕ)→(B n).Site→DevelopedSite disc K geometry embed root
  | 0,x => ⟨0,⟨x,rfl⟩⟩
  | n+1,.inl x => birth n x
  | n+1,.inr q => ⟨n+1,⟨.inr q,rfl⟩⟩

def developedImage (x : DevelopedSite disc K geometry embed root) : FilledOrbitVertex disc K :=
  (B x.1).image x.2.val

theorem birth_level (n : ℕ) (x : (B n).Site) : (birth disc K geometry embed root n x).1=(B n).depth x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl a => exact ih a
    | inr b => rfl

theorem birth_image (n : ℕ) (x : (B n).Site) :
    developedImage disc K geometry embed root (birth disc K geometry embed root n x)=(B n).image x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases x with
    | inl a => exact ih a
    | inr b => rfl

theorem birth_injective (n : ℕ) : Function.Injective (birth disc K geometry embed root n) := by
  induction n with
  | zero => exact fun x y _=>Subsingleton.elim (α:=PUnit) x y
  | succ n ih =>
    intro x y eq
    have levels : (B (n+1)).depth x=(B (n+1)).depth y :=
      (birth_level disc K geometry embed root _ x).symm.trans
        ((congrArg Sigma.fst eq).trans (birth_level disc K geometry embed root _ y))
    cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (ih eq)
      | inr b =>
        change (B n).depth a=n+1 at levels
        exact (by have bound := (B n).bounded a; omega : False).elim
    | inr a =>
      cases y with
      | inl b =>
        change n+1=(B n).depth b at levels
        exact (by have bound := (B n).bounded b; omega : False).elim
      | inr b =>
        have same := (Sigma.mk.inj_iff.mp eq).2
        exact (congrArg (fun q : {v : (B (n+1)).Site // (B (n+1)).depth v=n+1}=>q.val)
          (eq_of_heq same))

theorem birth_of_outer (n : ℕ) (x : (B n).Site) (level : (B n).depth x=n) :
    birth disc K geometry embed root n x=⟨n,⟨x,level⟩⟩ := by
  cases n with
  | zero => rfl
  | succ n =>
    cases x with
    | inl a =>
      change (B n).depth a=n+1 at level
      exact (by have bound := (B n).bounded a; omega : False).elim
    | inr b => rfl

theorem site_in_stage (n : ℕ) (x : DevelopedSite disc K geometry embed root) (level : x.1≤n) :
    ∃ v : (B n).Site,birth disc K geometry embed root n v=x := by
  induction n with
  | zero =>
    obtain ⟨m,v,d⟩ := x
    obtain rfl : m=0 := Nat.le_zero.mp level
    exact ⟨v,rfl⟩
  | succ n ih =>
    by_cases old : x.1≤n
    · obtain ⟨v,h⟩ := ih old
      exact ⟨.inl v,h⟩
    · obtain ⟨m,v,d⟩ := x
      have same : m=n+1 := by change m≤n+1 at level; change ¬m≤n at old; omega
      subst m
      exact ⟨v,birth_of_outer disc K geometry embed root _ v d⟩

def developedEdge (x : DevelopedSite disc K geometry embed root) (e : FilledOrbitGerm disc K)
    (y : DevelopedSite disc K geometry embed root) : Prop :=
  ∃ (n : ℕ) (u v : (B n).Site),birth disc K geometry embed root n u=x ∧
    birth disc K geometry embed root n v=y ∧ (B n).edge u e v

theorem develop_stage_edge (n : ℕ) {u v : (B n).Site} {e : FilledOrbitGerm disc K}
    (step : (B n).edge u e v) :
    developedEdge disc K geometry embed root (birth disc K geometry embed root n u) e (birth disc K geometry embed root n v) :=
  ⟨n,u,v,rfl,rfl,step⟩

theorem developed_edge_has_stage {x y : DevelopedSite disc K geometry embed root} {e : FilledOrbitGerm disc K}
    (step : developedEdge disc K geometry embed root x e y) :
    ∃ (n : ℕ), ∀ (m : ℕ) (_ : n ≤ m), ∃ (u v : (B m).Site),birth disc K geometry embed root m u=x ∧
      birth disc K geometry embed root m v=y ∧ (B m).edge u e v := by
  obtain ⟨n,u,v,hx,hy,edge⟩ := step
  refine ⟨n,fun m diff=>?_⟩
  induction m,diff using Nat.le_induction with
  | base => exact ⟨u,v,hx,hy,edge⟩
  | succ m _ ih =>
    obtain ⟨a,b,ha,hb,ab⟩ := ih
    exact ⟨.inl a,.inl b,ha,hb,ab⟩

theorem developed_root_image :
    developedImage disc K geometry embed root ⟨0,⟨PUnit.unit,rfl⟩⟩=root := rfl

theorem developed_has_parent (x : DevelopedSite disc K geometry embed root) (notRoot : x.1≠0) :
    ∃ (y : DevelopedSite disc K geometry embed root) (e : FilledOrbitGerm disc K),
      developedEdge disc K geometry embed root y e x ∧ y.1+1=x.1 := by
  obtain ⟨m,x,hx⟩ := x
  cases m with
  | zero => exact (notRoot rfl).elim
  | succ n =>
    cases x with
    | inl a =>
      change (B n).depth a=n+1 at hx
      exact (by have bound := (B n).bounded a; omega : False).elim
    | inr t =>
      obtain ⟨p,rfl⟩ := Quotient.mk_surjective t
      let y := birth disc K geometry embed root n p.parent
      refine ⟨y,p.outgoing,?_,?_⟩
      · exact develop_stage_edge disc K geometry embed root (n+1) (u:=.inl p.parent)
          (v:=.inr ((B n).newVertex geometry embed p)) ((B n).extended_edge_to_new_of_candidate geometry embed p)
      · change (birth disc K geometry embed root n p.parent).1+1=n+1
        rw [birth_level,p.outer]

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall.developed_has_parent
