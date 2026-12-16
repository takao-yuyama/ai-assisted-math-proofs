import WNPlaneVirtualCentralizer

/-! For two fixed projections one finite-index domain works for every
conjugator for which the maps agree virtually. The only input beyond
the torsion step is finiteness of the normalizer action from section 4. -/
namespace WNPlane.VirtualCentralizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G T : Type} [Group F] [Group G]

def twist (c:G) (g : F→*G) : F→*G := (MulAut.conj c).toMonoidHom.comp g

@[simp] theorem twist_value (c:G) (g:F→*G) (x:F) : twist c g x=c*g x*c⁻¹ := rfl

theorem uniform_pair [Group.FG F] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (finite : FiniteAction G) (f g:F→*G)
    (large : ¬Group.IsVirtuallyCyclic f.range) :
    ∃N:Subgroup F,N.FiniteIndex ∧ ∀c:G,(f.eqLocus (twist c g)).FiniteIndex→∀x∈N,f x=twist c g x := by
  classical
  by_cases exists_ : ∃k:G,(f.eqLocus (twist k g)).FiniteIndex
  · obtain ⟨k,ki⟩ := exists_
    obtain ⟨H,hi,fixes⟩ := uniform_fix tf m wp finite f large
    let A := f.eqLocus (twist k g)
    let _ : A.FiniteIndex := ki
    let _ := hi
    refine ⟨H⊓A,inferInstance,?_⟩
    intro c ci x hx
    let B := f.eqLocus (twist c g)
    let _ : B.FiniteIndex := ci
    let d := c*k⁻¹
    have delta : d∈V f := by
      refine ⟨A⊓B,inferInstance,?_⟩
      intro y hy
      have e : f y=k*g y*k⁻¹ := hy.1
      have e' : f y=c*g y*c⁻¹ := hy.2
      change (c*k⁻¹)*f y=f y*(c*k⁻¹)
      calc (c*k⁻¹)*f y = c*g y*k⁻¹ := by rw [e]; group
           _ = f y*(c*k⁻¹) := by rw [e']; group
    have central := (fixes x hx.1 d delta).eq
    have ek : f x=k*g x*k⁻¹ := hx.2
    calc f x = d*f x*d⁻¹ := by rw [central,mul_inv_cancel_right]
         _ = twist c g x := by rw [ek]; simp [d,mul_assoc]
  · exact ⟨⊤,inferInstance,fun c h => False.elim (exists_ ⟨c,h⟩)⟩

theorem lift_index (N : Subgroup F) (ni : N.FiniteIndex) (A : Subgroup N) (ai : A.FiniteIndex) :
    (A.map N.subtype).FiniteIndex := ⟨by rw [Subgroup.index_map_subtype]; exact Nat.mul_ne_zero ai.index_ne_zero ni.index_ne_zero⟩

theorem restrict_equalizer {f g:F→*G} (N : Subgroup F) (ni : N.FiniteIndex)
    (e : ((f.comp N.subtype).eqLocus (g.comp N.subtype)).FiniteIndex) : (f.eqLocus g).FiniteIndex := by
  let A := (f.comp N.subtype).eqLocus (g.comp N.subtype)
  let _ := lift_index N ni A e
  apply Subgroup.finiteIndex_of_le (H:=A.map N.subtype)
  rintro _ ⟨x,h,rfl⟩; exact h

theorem two_twists {f g:F→*G} (a b:G) : (twist a f).eqLocus (twist b g)=f.eqLocus (twist (a⁻¹*b) g) := by
  ext x
  change a*f x*a⁻¹=b*g x*b⁻¹ ↔ f x=(a⁻¹*b)*g x*(a⁻¹*b)⁻¹
  constructor
  · intro e
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one,mul_inv_rev,inv_inv] using
      congrArg (fun t => a⁻¹*t*a) e
  · intro e; rw [e]; group

#print axioms uniform_pair
end WNPlane.VirtualCentralizer
