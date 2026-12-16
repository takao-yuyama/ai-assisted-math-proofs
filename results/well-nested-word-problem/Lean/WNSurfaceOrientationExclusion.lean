import WNSurfaceOrientationCosets
import WNSurfaceSubgroup

namespace WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley
open WellNestedMCFG (IsWellNestedMCFL)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

private def coordPair (_:Fin 1) : Multiplicative (ℤ×ℤ)×Multiplicative (ℤ×ℤ) :=
  (Multiplicative.ofAdd (1,0),Multiplicative.ofAdd (0,1))

private theorem torus_data : clashes (List.ofFn coordPair)=1 := by
  simp [clashes,cross,coordPair,List.ofFn_succ,mul_comm,mul_left_comm,mul_assoc]

def torus (p:ℤ×ℤ) : SurfaceMCFG.Cayley.Vertex 1 := (SurfaceMCFG.Cayley.standard (.inl (0:Fin 1)))^p.1*(SurfaceMCFG.Cayley.standard (.inr (0:Fin 1)))^p.2

theorem detects (p:ℤ×ℤ) : orientHom coordPair torus_data (torus p)=Multiplicative.ofAdd p := by
  rw [torus,map_mul,map_zpow,map_zpow,orient_value,orient_value]
  apply Multiplicative.toAdd.injective
  obtain ⟨x,y⟩ := p
  change x • ((1,0):ℤ×ℤ)+y • ((0,1):ℤ×ℤ)=(x,y)
  ext <;> simp

noncomputable def torusEmbedding : WNPlane.PlaneEmbedding (SurfaceMCFG.Cayley.Vertex 1) := by
  let a : SurfaceMCFG.Cayley.Vertex 1 := SurfaceMCFG.Cayley.standard (.inl (0:Fin 1))
  let b : SurfaceMCFG.Cayley.Vertex 1 := SurfaceMCFG.Cayley.standard (.inr (0:Fin 1))
  have e : (a*b*a⁻¹*b⁻¹)=1 := by
    simpa [a,b,standardPairs,clashes,cross,List.ofFn_succ] using standard_rel 1
  have c : Commute a b := by
    have h := eq_of_mul_inv_eq_one e
    exact (eq_mul_of_mul_inv_eq h)
  refine ⟨torus,fun x y eq=>Multiplicative.ofAdd.injective ((detects x).symm.trans ((congrArg (orientHom coordPair torus_data) eq).trans (detects y))),?_,?_⟩
  · change a^(0:ℤ)*b^(0:ℤ)=1; simp
  · intro u v
    change a^(u.1+v.1)*b^(u.2+v.2)=(a^u.1*b^u.2)*(a^v.1*b^v.2)
    rw [zpow_add,zpow_add]
    have swap : a^v.1*b^u.2=b^u.2*a^v.1 := ((c.zpow_left v.1).zpow_right u.2).eq
    calc (a^u.1*a^v.1)*(b^u.2*b^v.2) = a^u.1*((a^v.1*b^u.2)*b^v.2) := by simp [mul_assoc]
         _ = _ := by rw [swap]; simp [mul_assoc]

theorem no_square (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (k:ℕ) (hk:1≤k) (p:Square k→*G) : ¬Function.Injective p := by
  intro inject
  let o := p.comp (cover k)
  have oi : Function.Injective o := inject.comp (injective k)
  by_cases genus:k=1
  · subst k
    have E := torusEmbedding
    exact WNPlane.no_plane m wp ⟨⟨o∘E.toFun,oi.comp E.injective,
      (congrArg o E.zero).trans o.map_one,fun x y=>(congrArg o (E.add x y)).trans (o.map_mul _ _)⟩⟩
  · exact WellNestedWordProblem.SurfaceSubgroup.no_embedding m wp k (by omega) ⟨o,o.map_one,o.map_mul⟩ oi

#print axioms no_square
end WellNestedWordProblem.SurfaceOrientation
