import WNBassCylinderCoreDegree
import WNBassPortPairing
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
variable (live:LiveEdges a) (cyclic:CyclicEdges a) (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
variable (v:V) (branch:¬Pruning.Terminal (Cylinders.tree t (direction live)) (.inl v))
local notation "C" => coreAction live cyclic m wp v branch
abbrev SideNode:=CoreNode live v branch
def sideAt (x:SideNode live v branch):Bool:=match x.val.val with
  | .inl _=>true
  | .inr _=>false
theorem side_move (g:G) (x:SideNode live v branch):sideAt live v branch ((C).act g x)=sideAt live v branch x:=by
  unfold sideAt
  rw [core_moved]
  cases x.val.val <;> rfl
variable (d:Domain (coreAction live cyclic m wp v branch))
def side (o:Orbit C):Bool:=sideAt live v branch (d.point o)
theorem located_side (x:SideNode live v branch):side live cyclic m wp v branch d (orbitOf C x)=sideAt live v branch x:=by
  have moved:=side_move live cyclic m wp v branch (coord d x) (home d x)
  rw [locates] at moved
  exact moved.symm

theorem alternates (o:Orbit C) (i:Ports d o):side live cyclic m wp v branch d (far d o i) = !(side live cyclic m wp v branch d o):=by
  let e:=oriented d o i
  have adj:=(core_adj live v branch e.src e.dst).mp e.edge
  change side live cyclic m wp v branch d (orbitOf C e.dst)=_
  have src:side live cyclic m wp v branch d o=sideAt live v branch e.src:=
    (congrArg (side live cyclic m wp v branch d) (origin d o i).symm).trans (located_side live cyclic m wp v branch d e.src)
  rw [src,located_side]
  obtain ⟨x,c,l,r⟩|⟨x,c,l,r⟩:=bipartite _ _ adj <;> simp [sideAt,l,r]

theorem left_site {x:SideNode live v branch} (l:sideAt live v branch x=true):∃w:V,x.val.val=.inl w:=by
  cases h:x.val.val with
  | inl w=>exact ⟨w,rfl⟩
  | inr c=>simp [sideAt,h] at l
theorem center_site {x:SideNode live v branch} (r:sideAt live v branch x=false):∃c:Center t (direction live),x.val.val=.inr c:=by
  cases h:x.val.val with
  | inr c=>exact ⟨c,rfl⟩
  | inl w=>simp [sideAt,h] at r
#print axioms alternates
end WellNestedWordProblem.BassSerre.Cylinders
