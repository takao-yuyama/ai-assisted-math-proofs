import InvariantGraphColoring.LocalRecoloring
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.Compactness.Compact

namespace InvariantGraphColoring
open Classical
variable {V:Type} (N:V→Finset V) (k:ℕ) (deg:∀x,(N x).card≤k)

noncomputable def recolor (n:ℕ) (c:V→Fin (k+1+n)) (x:V) : Fin (k+1) :=
  ⟨reduce N k deg n (fun v=>(c v).val) x,Nat.lt_succ_of_le (reduced N k deg n _ (fun v=>(c v).isLt) x)⟩

theorem recolor_continuous (n:ℕ) : Continuous (recolor N k deg n) := by
  classical
  apply continuous_pi
  intro x
  let S:=window N n {x}
  let restrict_ (c:V→Fin (k+1+n)) (i:S):=c i.val
  let extend (f:S→Fin (k+1+n)) (z:V):Fin (k+1+n):=if h:z∈S then f ⟨z,h⟩ else ⟨0,by omega⟩
  have agree (c:V→Fin (k+1+n)) :
      recolor N k deg n (extend (restrict_ c)) x=recolor N k deg n c x := by
    apply Fin.ext
    apply local_rule N k deg n {x} _ _ _ x (Finset.mem_singleton_self x)
    intro z hz; simp [extend,restrict_,show z∈S from hz]
  have onS:Continuous (fun f:S→Fin (k+1+n)=>recolor N k deg n (extend f) x):=continuous_of_discreteTopology
  have pr:Continuous restrict_:=continuous_pi (fun i=>continuous_apply i.val)
  exact (onS.comp pr).congr agree

theorem recolor_natural (n:ℕ) (f:V≃V) (natural:∀x,(N x).image f=N (f x))
    (c:V→Fin (k+1+n)) : recolor N k deg n (c∘f)=recolor N k deg n c∘f := by
  funext x
  exact Fin.ext (equivariant N k deg N deg f natural n (fun i=>(c i).val) x)

theorem recolor_conflict (symm:∀u v,v∈N u → u∈N v) (n:ℕ) (c:V→Fin (k+1+n))
    (x y:V) (adj:y∈N x) (same:recolor N k deg n c x=recolor N k deg n c y) : c x=c y :=
  Fin.ext (conflict N k deg symm n (fun v=>(c v).val) x y adj (congrArg Fin.val same))

end InvariantGraphColoring
#print axioms InvariantGraphColoring.recolor_continuous
