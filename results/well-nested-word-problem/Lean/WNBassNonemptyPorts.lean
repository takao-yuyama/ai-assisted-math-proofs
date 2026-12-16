import WNBassVertexMultiwords
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.Geometry.CyclicStabilizers
attribute [local instance] WNPlane.projectInstance
variable {G V X:Type} [Group G] {t:Rooted V} {a:Action G V t}
def LiveRims (a:Action G V t) := ∀e:Edge t,∃v:Rim (a:=a) e,v≠1
theorem geometric_live (cyclic:∀x y,t.Adj x y → (letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G)))) :
    LiveRims a := by
  intro e
  have raw:∃v:G,(a.act v e.src=e.src ∧ a.act v e.dst=e.dst) ∧ v≠1:=by
    let _ :=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G
    obtain ⟨f⟩:=cyclic e.src e.dst e.edge
    let z:=f (Multiplicative.ofAdd (1:ℤ))
    have non:z≠1:=fun h=>(by decide : Multiplicative.ofAdd (1:ℤ)≠1) (f.injective (h.trans f.map_one.symm))
    exact ⟨z,z.property,fun h=>non (Subtype.ext h)⟩
  obtain ⟨g,fix,ne⟩:=raw
  exact ⟨⟨g,fix⟩,fun h=>ne (congrArg Subtype.val h)⟩

variable (d:Domain a) (o:Orbit a) (z:∀q,Rim (a:=a) (representative d q))
theorem port_ne (live:LiveRims a) (span:∀q (v:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=v)
    (i:Ports d o):valueAtPort d o z i≠1 := by
  have non (q) : z q≠1:=by
    intro eq; obtain ⟨v,hv⟩:=live (representative d q)
    obtain ⟨n,hn⟩:=span q v; rw [eq,one_zpow] at hn; exact hv hn.symm
  have back (q) (c:G) (eq:c⁻¹*(z q:G)*c=1) : False:=by
    apply non q; apply Subtype.ext
    change (z q:G)=1
    have h:=congrArg (fun g:G=>c*g*c⁻¹) eq
    simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,mul_inv_cancel,one_mul,mul_one] using h
  rcases i with ⟨q,h⟩|⟨q,h⟩ <;> subst o <;> intro eq <;> exact back q _ (congrArg Subtype.val eq)

theorem rows_positive [DecidableEq X] (u:Fix a (d.point o)≃*FreeGroup X) {v:Multiword (Ports d o) X}
    (rep:Represents (multiword d o z u) v)
    (live:LiveRims a) (span:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=w) (i:Ports d o) : 0<(v i).length := by
  obtain ⟨φ,rows⟩:=rep
  obtain ⟨g,eq⟩:=rows i
  by_contra! bad
  have nil:v i=[]:=List.length_eq_zero_iff.mp (Nat.le_zero.mp bad)
  have elem:=congrArg (MulAut.conj g) eq
  rw [nil,show eval ([]:List (WellNestedWordProblem.GraphPair.Direction X))=1 from rfl,reads] at elem
  simp only [map_one,MulAut.conj_apply,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] at elem
  exact port_ne d o z live span i (u.injective (φ.injective (elem.symm.trans φ.map_one.symm) |>.trans u.map_one.symm))

#print axioms rows_positive
end WellNestedWordProblem.BassSerre.CyclicVertex
