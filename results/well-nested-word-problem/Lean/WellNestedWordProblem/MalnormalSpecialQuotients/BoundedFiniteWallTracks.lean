import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedMinimalSteps
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformWallPairSeparation

/-! A minimal track whose finite wall labels all come from a
single carrier in an excluded coarse fibre has bounded length. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {G L V Q : Type} [GroupLaw G] [Fintype L] [Finite V] [Group Q]
variable {E : L → L → Prop} (X : Local E V) (o : V) (e : G≃*loops X o)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTBoundedFiniteWallTracks : MulAction (loops X o) (sites X o) := Development.deck X o

/-- Each signed step has some developed edge in the other
carrier with the same positive wall in the voltage cover. -/
def WordWallMatches (ρ : Artin E→*Q) (B : Set (sites X o)) (x : sites X o) (w : Word L) : Prop :=
  ∀ a s p r, w=p++(a,s)::r →
  ∃ u v : DevelopedEdge X o a, u.initial.val=origin E a (x.val*eval E p) s ∧
    v.initial∈B ∧ v.terminal∈B ∧ u.finiteWall ρ=v.finiteWall ρ

omit [Fintype L] [Finite V] in
private theorem edge_initial_injective {a : L} {d d' : DevelopedEdge X o a}
    (same : d.initial.val=d'.initial.val) : d=d' := by
  have start : d.initial=d'.initial := Subtype.ext same
  have finish : d.terminal=d'.terminal := Subtype.ext (by rw [d.advance,d'.advance,same])
  cases d
  cases d'
  cases start
  cases finish
  rfl

/-- The contact tests for pairs of nearby walls bound every
minimal projected track in the selected fibre. -/
theorem length_le_of_separated_wall_matches [DecidableEq L]
    (ρ : Artin E→*Q) (N₀ N : FiniteIndexNormalSubgroup G)
    (refines : N.toSubgroup≤N₀.toSubgroup)
    (within : ∀ k : loops X o, ρ k.val=1 → e.symm k∈N.toSubgroup)
    (A B : Set (sites X o)) (convex : Convex (metric X o) A) (R : ℕ) (g : G)
    (tests : ∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈A → u.terminal∈A →
      v.initial∈A → v.terminal∈A →
      (metric X o).d u.initial v.initial≤2*(Fintype.card L*(R+2)+1) →
      R < coordDist E a u.initial.val v.initial.val →
      ImagesDisjoint N
        (markedContact X o e u.physicalWall B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=(QuotientGroup.mk' N₀.toSubgroup) g})
        (markedContact X o e v.physicalWall B ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=(QuotientGroup.mk' N₀.toSubgroup) g}))
    (x y : sites X o) (hx : x∈A) (hy : y∈A) (w : Word L)
    (read : x.val*eval E w=y.val) (short : Minimal E w)
    (matching : WordWallMatches X o ρ ((e g)•B) x w) :
    w.length≤Fintype.card L*(R+2) := by
  let bound := Fintype.card L*(R+2)
  let n := bound+1
  by_contra! tooLong
  let p := w.take n
  let r := w.drop n
  have cut : p++r=w := List.take_append_drop ..
  have enough : p.length=n := by
    dsimp [p]
    rw [List.length_take,Nat.min_eq_left]
    dsimp [n,bound]
    omega
  have minPrefix : Minimal E p := minimal_subword E [] p r (by rw [List.nil_append,cut]; exact short)
  have atLeast : Fintype.card L*(R+2) < p.length := by rw [enough]; dsimp [n,bound]; omega
  obtain ⟨z,hz,end_,_⟩ := minimal_prefix_in_convex_carrier X o A convex x y hx hy p r
    (cut.symm ▸ read) (cut.symm ▸ short)
  obtain ⟨a,u,m,v,s,t,span,far⟩ := long_word_has_far_wall_origins E R x.val p minPrefix atLeast
  have pFirst : p=u++(a,s)::(m++[(a,t)]++v) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using span
  have pSecond : p=(u++[(a,s)]++m)++(a,t)::v := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using span
  obtain ⟨uEdge,u₀,u₁,uRead,uDist⟩ := developed_edge_of_minimal_step X o A convex x z hx hz p
    end_.symm minPrefix a s u (m++[(a,t)]++v) pFirst
  obtain ⟨vEdge,v₀,v₁,vRead,vDist⟩ := developed_edge_of_minimal_step X o A convex x z hx hz p
    end_.symm minPrefix a t (u++[(a,s)]++m) v pSecond
  have first : w=u++(a,s)::((m++[(a,t)]++v)++r) := by
    rw [←cut,pFirst,List.append_assoc,List.cons_append]
  have second : w=(u++[(a,s)]++m)++(a,t)::(v++r) := by
    rw [←cut,pSecond,List.append_assoc,List.cons_append]
  obtain ⟨uEdge',us,readU,s₀,s₁,uLabel⟩ := matching a s u _ first
  obtain ⟨vEdge',vs,readV,t₀,t₁,vLabel⟩ := matching a t (u++[(a,s)]++m) _ second
  have sameU : uEdge'=uEdge := edge_initial_injective X o (readU.trans uRead.symm)
  have sameV : vEdge'=vEdge := edge_initial_injective X o (readV.trans vRead.symm)
  rw [sameU] at uLabel
  rw [sameV] at vLabel
  have close : (metric X o).d uEdge.initial vEdge.initial≤2*n := by
    have tri := (metric X o).triangle uEdge.initial x vEdge.initial
    rw [(metric X o).symm uEdge.initial x] at tri
    rw [enough] at uDist vDist
    omega
  have wide : R < coordDist E a uEdge.initial.val vEdge.initial.val := by rwa [uRead,vRead]
  have paired := tests a uEdge vEdge u₀ u₁ v₀ v₁ close wide
  exact no_two_wall_matches_in_separated_fiber e ρ N₀ N refines within B g uEdge us vEdge vs
    s₀ s₁ t₀ t₁ _ rfl paired ⟨uLabel,vLabel⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.length_le_of_separated_wall_matches
