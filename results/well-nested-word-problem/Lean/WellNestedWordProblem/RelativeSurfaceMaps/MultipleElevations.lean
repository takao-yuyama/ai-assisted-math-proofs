import WellNestedWordProblem.RelativeSurfaceMaps.SimultaneousClean
import Mathlib.Data.ZMod.Basic

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
open WellNestedWordProblem.GraphPair.Whitehead.Sheets
abbrev Bit:=Multiplicative (ZMod 2)
abbrev Four:=Bit×Bit
def lit:Bit:=Multiplicative.ofAdd (1:ZMod 2)
def first:Four:=(lit,1)
def second:Four:=(1,lit)

private theorem annihilate (v:Four):∃h:Four→*Bit,h v=1 ∧ (h first≠1 ∨ h second≠1):=by
  have on_:lit≠1:=by decide
  by_cases l:v.1=1
  · exact ⟨MonoidHom.fst _ _,l,Or.inl on_⟩
  by_cases r:v.2=1
  · exact ⟨MonoidHom.snd _ _,r,Or.inr on_⟩
  refine ⟨(MonoidHom.fst _ _)*(MonoidHom.snd _ _),?_,Or.inl ?_⟩
  · change v.1*v.2=1
    have finite:∀x y:Bit,x≠1→y≠1→x*y=1:=by decide
    exact finite _ _ l r
  · simpa [first] using on_

/-- A fixed finite cover gives two distinct elevations of every cyclic
word concurrently, in every deeper subgroup. The two elevations are
different double cosets, including for nonnormal refinements. -/
theorem two_elevations (X:Type) [Nontrivial X]:
    ∃K:Subgroup (FreeGroup X),K.Normal ∧ K.FiniteIndex ∧
      ∀(H:Subgroup (FreeGroup X)),H≤K → ∀a:FreeGroup X,∃x:FreeGroup X,
        ∀(h:H)(n:ℤ),h.val*a^n≠x:=by
  classical
  obtain ⟨p,q,pq⟩:=exists_pair_ne X
  let φ:FreeGroup X→*Four:=FreeGroup.lift (fun d=>if d=p then first else if d=q then second else 1)
  have p1:φ (FreeGroup.of p)=first:=by simp [φ]
  have q2:φ (FreeGroup.of q)=second:=by simp [φ,pq.symm]
  refine ⟨φ.ker,inferInstance,inferInstance,?_⟩
  intro H sub a
  obtain ⟨χ,zero,far⟩:=annihilate (φ a)
  have test (h:H) (n:ℤ):χ (φ (h.val*a^n))=1:=by
    have kill:φ h.val=1:=sub h.property
    simp [kill,zero]
  rcases far with left|right
  · exact ⟨FreeGroup.of p,fun h n eq=>left (by simpa only [eq,p1] using test h n)⟩
  · exact ⟨FreeGroup.of q,fun h n eq=>right (by simpa only [eq,q2] using test h n)⟩

#print axioms two_elevations
end WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
