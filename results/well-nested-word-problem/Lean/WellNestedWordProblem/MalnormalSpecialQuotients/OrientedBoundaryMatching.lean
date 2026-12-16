import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedOuterCollarActions

/-! A matching of unoriented banks lifts uniquely to the oriented
walls by reading both signs on the same boundary sites. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.Geometry.Walls
noncomputable section

variable {K W S P : Type} (embed : K↪W) (port : S→P)
variable (edgeSide : K→S→Bool) (read : W→P→ZMod 2)

def boundaryWallSign (w : W×ZMod 2) (x : P) : Bool := decide (read w.1 x=w.2)

def boundarySideWithOrientation (w : K×Bool) (x : S) : Bool :=
  if w.2 then edgeSide w.1 x else !(edgeSide w.1 x)

variable (agrees : ∀ k x y,read (embed k) (port x)≠read (embed k) (port y) ↔ edgeSide k x≠edgeSide k y)

private theorem signs_from_one_site (a b c : ZMod 2) (p q : Bool)
    (first : decide (a=c)=p) (same : (a≠b) ↔ (p≠q)) : decide (b=c)=q := by
  have general : ∀ (a b c : ZMod 2) (p q : Bool),
      decide (a=c)=p → ((a≠b) ↔ (p≠q)) → decide (b=c)=q := by decide
  exact general a b c p q first same

private theorem choose_side_at_site (a : ZMod 2) (q : Bool) : ∃! b : ZMod 2,decide (a=b)=q := by
  have correct : ∀ (a : ZMod 2) (q : Bool),decide (a=(if q then a else a+1))=q := by decide
  have unique : ∀ (a b : ZMod 2) (q : Bool),decide (a=b)=q → b=(if q then a else a+1) := by decide
  exact ⟨if q then a else a+1,correct a q,fun b h=>unique a b q h⟩

include agrees in
theorem unique_oriented_boundary_wall (o : S) (k : K×Bool) :
    ∃! b : ZMod 2,∀ x,boundaryWallSign read (embed k.1,b) (port x)=boundarySideWithOrientation edgeSide k x := by
  obtain ⟨b,readAt,unique⟩ := choose_side_at_site (read (embed k.1) (port o)) (boundarySideWithOrientation edgeSide k o)
  refine ⟨b,?_,fun z hz=>unique z (hz o)⟩
  intro x
  exact signs_from_one_site _ _ _ _ _ readAt ((agrees k.1 o x).trans (by
    cases flag : k.2 <;> simp [boundarySideWithOrientation,flag]))

include agrees in
def orientedBoundaryEmbedding (o : S) : K×Bool↪W×ZMod 2 where
  toFun k := (embed k.1,(unique_oriented_boundary_wall embed port edgeSide read agrees o k).exists.choose)
  inj' := by
    rintro ⟨k,b⟩ ⟨j,c⟩ eq
    have kj : k=j := embed.injective (congrArg Prod.fst eq)
    subst j
    have atB := (unique_oriented_boundary_wall embed port edgeSide read agrees o (k,b)).exists.choose_spec o
    have atC := (unique_oriented_boundary_wall embed port edgeSide read agrees o (k,c)).exists.choose_spec o
    have eq' := (atB.symm.trans (congrArg (fun w=>boundaryWallSign read w (port o)) eq)).trans atC
    have same : b=c := by
      unfold boundarySideWithOrientation at eq'
      cases b <;> cases c <;> cases (edgeSide k o) <;> simp_all
    exact Prod.ext rfl same

theorem oriented_boundary_embedding_reads (o : S) (k : K×Bool) (x : S) :
    boundaryWallSign read (orientedBoundaryEmbedding embed port edgeSide read agrees o k) (port x)=
      boundarySideWithOrientation edgeSide k x :=
  (unique_oriented_boundary_wall embed port edgeSide read agrees o k).exists.choose_spec x

theorem oriented_boundary_embedding_full_fiber (o : S) (k : K) (w : W×ZMod 2) (raw : w.1=embed k) :
    ∃ b : Bool,w=orientedBoundaryEmbedding embed port edgeSide read agrees o (k,b) := by
  classical
  let b := decide (boundaryWallSign read w (port o)=edgeSide k o)
  have same : boundaryWallSign read w (port o)=boundarySideWithOrientation edgeSide (k,b) o := by
    rcases w with ⟨a,u⟩
    dsimp [b,boundarySideWithOrientation]
    cases boundaryWallSign read (a,u) (port o) <;> cases edgeSide k o <;> rfl
  have same' : decide (read (embed k) (port o)=w.2)=boundarySideWithOrientation edgeSide (k,b) o := by
    simpa only [boundaryWallSign,raw] using same
  let u := orientedBoundaryEmbedding embed port edgeSide read agrees o (k,b)
  have sameU : decide (read (embed k) (port o)=u.2)=boundarySideWithOrientation edgeSide (k,b) o :=
    oriented_boundary_embedding_reads embed port edgeSide read agrees o (k,b) o
  obtain ⟨z,_,unique⟩ := choose_side_at_site (read (embed k) (port o)) (boundarySideWithOrientation edgeSide (k,b) o)
  exact ⟨b,Prod.ext raw ((unique w.2 same').trans (unique u.2 sameU).symm)⟩

theorem unmatched_oriented_boundary_wall_constant (o : S)
    (exhaustive : ∀ w x y,read w (port x)≠read w (port y) → w∈Set.range embed)
    (w : W×ZMod 2) (unmatched : w∉Set.range (orientedBoundaryEmbedding embed port edgeSide read agrees o))
    (x y : S) : boundaryWallSign read w (port x)=boundaryWallSign read w (port y) := by
  by_contra changeSign
  have separated : read w.1 (port x)≠read w.1 (port y) := fun h=>changeSign (by unfold boundaryWallSign; rw [h])
  obtain ⟨k,eq⟩ := exhaustive w.1 x y separated
  obtain ⟨b,readW⟩ := oriented_boundary_embedding_full_fiber embed port edgeSide read agrees o k w eq.symm
  exact unmatched ⟨(k,b),readW.symm⟩

variable {G : Type} [Group G] [MulAction G S] [MulAction G P] [MulAction G (K×Bool)] [MulAction G (W×ZMod 2)]

theorem oriented_boundary_matching_equivariant (o : S)
    (portMove : ∀ (g : G) x,port (g • x)=g • port x)
    (firstMove : ∀ (g : G) (k : K×Bool) (z : ZMod 2),(g • (embed k.1,z)).1=embed ((g • k).1))
    (edgeMove : ∀ (g : G) (k : K×Bool) (x : S),boundarySideWithOrientation edgeSide (g • k) (g • x)=boundarySideWithOrientation edgeSide k x)
    (wallMove : ∀ (g : G) (w : W×ZMod 2) (x : P),boundaryWallSign read (g • w) (g • x)=boundaryWallSign read w x)
    (g : G) (k : K×Bool) :
    orientedBoundaryEmbedding embed port edgeSide read agrees o (g • k)=
      g • orientedBoundaryEmbedding embed port edgeSide read agrees o k := by
  let map := orientedBoundaryEmbedding embed port edgeSide read agrees o
  have first : (g • map k).1=embed (g • k).1 := firstMove g k (map k).2
  have all (x : S) : boundaryWallSign read (g • map k) (port x)=boundarySideWithOrientation edgeSide (g • k) x := by
    obtain ⟨y,rfl⟩ := (MulAction.toPerm g).surjective x
    change boundaryWallSign read (g • map k) (port (g • y))=
      boundarySideWithOrientation edgeSide (g • k) (g • y)
    rw [portMove,wallMove,edgeMove]
    exact oriented_boundary_embedding_reads embed port edgeSide read agrees o k y
  obtain ⟨z,_,unique⟩ := (unique_oriented_boundary_wall embed port edgeSide read agrees o (g • k))
  have second : (g • map k).2=z := unique _ (fun x=>by
    simpa only [boundaryWallSign,first] using all x)
  have chosen : (map (g • k)).2=z := unique _
    (oriented_boundary_embedding_reads embed port edgeSide read agrees o (g • k))
  exact Prod.ext first.symm (chosen.trans second.symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.oriented_boundary_matching_equivariant
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.unmatched_oriented_boundary_wall_constant
