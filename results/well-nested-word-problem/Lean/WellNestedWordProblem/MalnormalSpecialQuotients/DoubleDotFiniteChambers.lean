import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotTerminalGraph

/-! The chamber and attachment diagrams are finite for the finite
base and peripheral cubical maps. Every actual original edge and
each of its elevations occurs as a one-dimensional cell. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V I:Type} {E:L→L→Prop} {X:Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotFiniteChambers : DecidableEq (Hyperplane X):=Classical.decEq _

instance instFiniteCube_wNMSQTDoubleDotFiniteChambers [Finite L] [Finite V] : Finite (Cube X) := by
  let code (c:Cube X):= (c.axes,c.sheet,c.point)
  apply Finite.of_injective code
  rintro ⟨a,s,p,h,e,k⟩ ⟨b,t,q,h',e',k'⟩ eq
  change (a,s,p)=(b,t,q) at eq
  cases eq
  rfl

instance instFiniteRedCubeOfW_wNMSQTDoubleDotFiniteChambers {P:Peripheral X} [Finite L] [Finite V] [Finite P.W] : Finite (RedCube P) := by
  let code (c:RedCube P):=(c.base,c.point)
  apply Finite.of_injective code
  rintro ⟨a,p,h,e,k⟩ ⟨b,q,h',e',k'⟩ eq
  change (a,p)=(b,q) at eq
  cases eq
  rfl

instance instFiniteRedOfW_wNMSQTDoubleDotFiniteChambers (Z:I→Peripheral X) [Finite I] [Finite L] [Finite V] [∀i,Finite (Z i).W] : Finite (Red Z) :=
  inferInstanceAs (Finite (Σi,RedCube (Z i)))

instance instFiniteEndsOfW_wNMSQTDoubleDotFiniteChambers (Z:I→Peripheral X) [Finite I] [∀i,Finite (Z i).W] : Finite (Ends Z):=inferInstanceAs (Finite (Σi,(Z i).W))

def Cube.single (a:L) {x y:V} (e:X.edge a x y) (s:Mask X) : Cube X where
  axes:={wall X a e}
  sheet:=s
  point t:=if wall X a e∈t then y else x
  support t:=by simp
  edges t _ h member off:=by
    obtain rfl:=Finset.mem_singleton.mp member
    simp only [off,if_false,Finset.mem_insert_self,if_true]
    exact refines X a e
  comm a ha b hb ne:=False.elim (ne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))

theorem Cube.endpoints (a:L) {x y:V} (e:X.edge a x y) (s:Mask X) :
    (Cube.single a e s).corner ∅=(x,s) ∧ (Cube.single a e s).corner {wall X a e}=(y,s+unit X (wall X a e)) := by
  classical
  constructor <;> simp [Cube.single,Cube.corner]

def RedCube.single (P:Peripheral X) (a:L) {x y:P.W} (e:P.Y.edge a x y) (s:Mask X) : RedCube P where
  base:=Cube.single a (P.map_edge a e) s
  point t:=if wall X a (P.map_edge a e)∈t then y else x
  support t:=by simp [Cube.single]
  projects t:=by by_cases h:wall X a (P.map_edge a e)∈t <;> simp [Cube.single,h]
  edges t _ h member off:=by
    obtain rfl:=(Finset.mem_singleton.mp (show h∈{wall X a (P.map_edge a e)} from member))
    simp only [off,if_false,Finset.mem_insert_self,if_true]
    exact e

#print axioms RedCube.single
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

