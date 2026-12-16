import WellNestedWordProblem.CubicalGeometry.OrbitPolygonLifts

namespace WellNestedWordProblem.CubicalGeometry.LinkProducts
variable {G V:Type} [Group G] [MulAction G V] {E:SimpleGraph V} {N:Subgroup G}

def Related (N:Subgroup G) (a b:V):Prop:=∃g∈N,g•a=b

theorem Related.refl (x:V):Related N x x:=⟨1,N.one_mem,one_smul _ _⟩
theorem Related.symm {a b:V} : Related N a b → Related N b a := by
  rintro ⟨g,h,rfl⟩
  exact ⟨g⁻¹,N.inv_mem h,inv_smul_smul _ _⟩

private def two (x y:V) (i:ℕ):V:=if i=1 then y else x
private def three (x y z:V) (i:ℕ):V:=if i=1 then y else if i=2 then z else x

/-- Two edges in the source with coinciding ordered endpoint orbits
determine the same edge orbit if every length-two polygon lifts. -/
theorem digon {M:ℕ} (size:2≤M) (lift_:PolygonsLift E N M) {a b x y:V}
    (ab:E.Adj a b) (xy:E.Adj x y) (ax:Related N a x) (by_:Related N b y) :
    ∃k∈N,k•a=x ∧ k•b=y := by
  let A:=two a y
  let B:=two b x
  obtain ⟨v,zero,close,h⟩:=lift_ 2 size A B rfl (by
    intro i hi; interval_cases i <;> first | exact ab | exact xy.symm) (by
    intro i hi; interval_cases i <;> first | exact by_.symm | exact ax)
  obtain ⟨u,hu,u0,u1⟩:=h 0 (by decide)
  obtain ⟨t,ht,t1,t0⟩:=h 1 (by decide)
  change u•a=v 0 at u0; change u•b=v 1 at u1
  change t•y=v 1 at t1; change t•x=v 2 at t0
  refine ⟨t⁻¹*u,N.mul_mem (N.inv_mem ht) hu,?_,?_⟩
  · rw [mul_smul,u0,←close,←t0,inv_smul_smul]
  · rw [mul_smul,u1,←t1,inv_smul_smul]

/-- A quotient cannot have a loop edge under a filling for which
length-one polygons lift to the original simple graph. -/
theorem no_orbit_loop {M:ℕ} (size:1≤M) (lift_:PolygonsLift E N M)
    (move:∀(g:G) {x y:V},E.Adj x y→E.Adj (g•x) (g•y))
    {a b:V} (ab:E.Adj a b) : ¬Related N a b := by
  intro related
  obtain ⟨v,_,last,all⟩:=lift_ 1 size (fun _=>a) (fun _=>b) rfl (fun _ _=>ab) (fun _ _=>related)
  obtain ⟨k,_,l,r⟩:=all 0 (by decide)
  exact (move k ab).ne (l.trans (last.symm.trans r.symm))

/-- Representatives of all three prescribed edge orbits fit together
in a single actual triangle. This statement also controls which square
is represented by each edge when applied to the graph of cube germs. -/
theorem triangle {M:ℕ} (size:3≤M) (lift_:PolygonsLift E N M)
    (move:∀(g:G) {x y:V},E.Adj x y→E.Adj (g•x) (g•y))
    {a b c d e f:V} (ab:E.Adj a b) (cd:E.Adj c d) (ef:E.Adj e f)
    (cb:Related N c b) (ed:Related N e d) (af:Related N a f) :
    ∃x y:V,E.Adj a x ∧ E.Adj x y ∧ E.Adj y a ∧
      (∃k∈N,k•a=a ∧ k•b=x) ∧ (∃k∈N,k•c=x ∧ k•d=y) ∧ (∃k∈N,k•e=y ∧ k•f=a) := by
  let A:=three a c e
  let B:=three b d f
  obtain ⟨v,zero,last,all⟩:=lift_ 3 size A B rfl (by
    intro i hi; interval_cases i <;> first | exact ab | exact cd | exact ef) (by
    intro i hi; interval_cases i <;> first | exact cb | exact ed | exact af)
  change v 0=a at zero
  obtain ⟨s,hs,s0,s1⟩:=all 0 (by decide)
  obtain ⟨t,ht,t1,t2⟩:=all 1 (by decide)
  obtain ⟨u,hu,u2,u3⟩:=all 2 (by decide)
  change s•a=v 0 at s0; change s•b=v 1 at s1
  change t•c=v 1 at t1; change t•d=v 2 at t2
  change u•e=v 2 at u2; change u•f=v 3 at u3
  have s' := s0.trans zero
  have u' := u3.trans (last.trans zero)
  exact ⟨v 1,v 2,s' ▸ s1 ▸ move s ab,t1 ▸ t2 ▸ move t cd,u2 ▸ u' ▸ move u ef,
    ⟨s,hs,s',s1⟩,⟨t,ht,t1,t2⟩,⟨u,hu,u2,u'⟩⟩

end WellNestedWordProblem.CubicalGeometry.LinkProducts
#print axioms WellNestedWordProblem.CubicalGeometry.LinkProducts.triangle
