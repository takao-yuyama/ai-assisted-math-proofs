import WellNestedWordProblem.CubicalGeometry.FilledDevelopedCover

/-! The actual filled orbit graph inherits the layers of its
developed cover. They are ordinary distances from the chosen
root, and downward pairs span genuine descending squares. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths SimpleGraph
open WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable (loops : CubicalOrbitLoops seeds disc K) (root : FilledOrbitVertex disc K)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "C" => (developedEquiv disc K geometry embed root loops)

def filledDepth (u : FilledOrbitVertex disc K) : ℕ := ((C).symm u).1

local notation "D" => (filledDepth disc K geometry embed loops root)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)

private theorem edge_lifts_to_inverse {x y : FilledOrbitVertex disc K} {e : FilledOrbitGerm disc K}
    (src : Src e=x) (dst : Dst e=y) : developedEdge disc K geometry embed root ((C).symm x) e ((C).symm y) := by
  have source : Src e=developedImage disc K geometry embed root ((C).symm x) :=
    src.trans ((C).apply_symm_apply x).symm
  obtain ⟨v,atV⟩ := developed_outgoing_exists disc K geometry embed root ((C).symm x) e source
  have eq : v=(C).symm y :=
    (C).injective ((developed_edge_target disc K geometry embed root atV).trans (dst.trans ((C).apply_symm_apply y).symm))
  exact eq ▸ atV

theorem filled_germ_level_change (e : FilledOrbitGerm disc K) :
    D (Src e)+1=D (Dst e) ∨ D (Dst e)+1=D (Src e) :=
  developed_edge_levels disc K geometry embed root (edge_lifts_to_inverse disc K geometry embed loops root (e:=e) rfl rfl)

theorem filled_depth_adjacent {x y : FilledOrbitVertex disc K} (edge : (H).Adj x y) :
    D x+1=D y ∨ D y+1=D x := by
  obtain ⟨e,rfl,rfl⟩ := filled_adjacency_has_germ disc K edge
  exact filled_germ_level_change disc K geometry embed loops root e

theorem filled_depth_descends (x : FilledOrbitVertex disc K) (positive : D x≠0) :
    ∃ y,(H).Adj y x ∧ D y+1=D x := by
  obtain ⟨y,e,step,lower⟩ := developed_has_parent disc K geometry embed root ((C).symm x) positive
  have a : C y=Src e := developed_edge_source disc K geometry embed root step
  have b : x=Dst e := ((C).apply_symm_apply x).symm.trans (developed_edge_target disc K geometry embed root step)
  have level : D (C y)=y.1 := congrArg Sigma.fst ((C).symm_apply_apply y)
  exact ⟨C y,a.symm ▸ b.symm ▸ filled_germ_is_adjacent disc K e,by rw [level];exact lower⟩

theorem filled_germs_have_descending_square {e f : FilledOrbitGerm disc K}
    (same : Src e=Src f) (apart : Dst e≠Dst f)
    (downE : D (Dst e)+1=D (Src e)) (downF : D (Dst f)+1=D (Src e)) :
    ∃ p q,FilledSquare disc K e p f q ∧ D (Dst p)+1=D (Dst e) := by
  have first := edge_lifts_to_inverse disc K geometry embed loops root (e:=e) rfl rfl
  have last := edge_lifts_to_inverse disc K geometry embed loops root (e:=f) same.symm rfl
  have apart' : (C).symm (Dst e)≠(C).symm (Dst f) := fun eq=>apart ((C).symm.injective eq)
  obtain ⟨w,p,q,yw,_,low,square⟩ := developed_descending_square disc K geometry embed root first last apart' downE downF
  have eq : (C).symm (Dst p)=w := by
    apply (C).injective
    exact ((C).apply_symm_apply _).trans (developed_edge_target disc K geometry embed root yw).symm
  exact ⟨p,q,square,by change ((C).symm (Dst p)).1+1=_; rw [eq];exact low⟩

theorem filled_depth_diamond {x y z : FilledOrbitVertex disc K} (first : (H).Adj x y) (last : (H).Adj z y)
    (downX : D x+1=D y) (downZ : D z+1=D y) (apart : x≠z) :
    ∃ u,(H).Adj u x ∧ (H).Adj u z ∧ D u+1=D x := by
  obtain ⟨e,eS,eT⟩ := filled_adjacency_has_germ disc K first.symm
  obtain ⟨f,fS,fT⟩ := filled_adjacency_has_germ disc K last.symm
  obtain ⟨p,q,square,lo⟩ := filled_germs_have_descending_square disc K geometry embed loops root
    (eS.trans fS.symm) (fun eq=>apart (eT.symm.trans (eq.trans fT)))
    (by rwa [eT,eS]) (by rwa [fT,eS])
  have read := filled_square_source_tip_agreement disc K square
  have px : (H).Adj (Dst p) x := by
    rw [←eT,read.2.2.1]
    exact (show (H).Adj (Src p) (Dst p) from filled_germ_is_adjacent disc K p).symm
  have qz : (H).Adj (Dst p) z := by
    rw [read.2.1,←fT,read.2.2.2]
    exact (show (H).Adj (Src q) (Dst q) from filled_germ_is_adjacent disc K q).symm
  exact ⟨Dst p,px,qz,by simpa only [eT] using lo⟩

def filledGrading : Graded (FilledOrbitVertex disc K) where
  edge := (H).Adj
  symm h := h.symm
  level := D
  layers := filled_depth_adjacent disc K geometry embed loops root
  down := filled_depth_descends disc K geometry embed loops root
  diamond := filled_depth_diamond disc K geometry embed loops root

local notation "Origin" => (birth disc K geometry embed root 0 PUnit.unit)

theorem filled_depth_at_root : D root=0 := by
  have image : C Origin=root := rfl
  have eq := (C).symm_apply_apply Origin
  rw [image] at eq
  exact congrArg Sigma.fst eq

theorem filled_depth_zero {x : FilledOrbitVertex disc K} (zero : D x=0) : x=root := by
  have eq : (C).symm x=Origin := by
    change ((C).symm x).1=0 at zero
    generalize (C).symm x=y at *
    obtain ⟨n,v,hv⟩ := y
    change n=0 at zero
    subst n
    have e : v=PUnit.unit := Subsingleton.elim (α:=PUnit) v _
    subst v
    rfl
  have image := congrArg C eq
  rw [(C).apply_symm_apply] at image
  exact image

theorem filled_depth_eq_distance (x : FilledOrbitVertex disc K) : D x=(H).dist root x := by
  have lower {a b : FilledOrbitVertex disc K} (walk : (H).Walk a b) : D b≤D a+walk.length := by
    induction walk with
    | nil => simp
    | cons e tail ih =>
      have adjust := filled_depth_adjacent disc K geometry embed loops root e
      rw [SimpleGraph.Walk.length_cons]
      omega
  have connected := filled_orbit_graph_connected disc K loops
  obtain ⟨p,n⟩ := (connected root x).exists_walk_length_eq_dist
  have first := lower p
  rw [filled_depth_at_root,n,Nat.zero_add] at first
  apply Nat.le_antisymm first
  have short (n : ℕ) (z : FilledOrbitVertex disc K) (reading : D z=n) : ∃ w : (H).Walk root z,w.length=n := by
    induction n using Nat.strong_induction_on generalizing z with
    | h n ih =>
      by_cases start : n=0
      · obtain rfl : z=root := filled_depth_zero disc K geometry embed loops root (reading.trans start)
        exact ⟨.nil,start.symm⟩
      · obtain ⟨v,adj,low⟩ := filled_depth_descends disc K geometry embed loops root z (by rwa [reading])
        obtain ⟨path,equals⟩ := ih (D v) (by omega) v rfl
        refine ⟨path.append adj.toWalk,?_⟩
        simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil,Nat.zero_add,equals]
        omega
  obtain ⟨walk,len⟩ := short (D x) x rfl
  exact (SimpleGraph.dist_le walk).trans_eq len

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filledGrading
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_depth_eq_distance
