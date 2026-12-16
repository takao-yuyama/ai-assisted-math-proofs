import WNGraphPairCrossingForest

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function
variable {G X Y:Type} [Group G] [MulAction G X] [MulAction G Y]
variable (s:X→Y) (move:∀(g:G)(x:X),s (g•x)=g•s x) (v:Y)
abbrev Fiber (v:Y):={x:X // s x=v}

@[instance_reducible] def fiberAction:MulAction (MulAction.stabilizer G v) (Fiber s v) where
  smul g x:=⟨(g:G)•x.val,by rw [move,x.property];exact g.property⟩
  one_smul x:=Subtype.ext (one_smul G x.val)
  mul_smul g h x:=Subtype.ext (mul_smul (g:G) (h:G) x.val)

include move in
/-- Two flags at v which are translates under the whole group are
already translates under its vertex stabilizer. Consequently the
number of relative flag orbits is bounded by the number of oriented
flag orbits in the whole graph. -/
theorem fiber_orbits_inject:
    let _:=fiberAction s move v
    Nonempty (MulAction.orbitRel.Quotient (MulAction.stabilizer G v) (Fiber s v) ↪
              MulAction.orbitRel.Quotient G X):=by
  let _:=fiberAction s move v
  let q:=Quotient.map (fun x:Fiber s v=>x.val) (sa:=MulAction.orbitRel (MulAction.stabilizer G v) (Fiber s v))
    (sb:=MulAction.orbitRel G X) (by
      intro x y h
      obtain ⟨k,eq⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨(k:G),show (k:G)•y.val=x.val from congrArg Subtype.val eq⟩))
  refine ⟨⟨q,?_⟩⟩
  intro i j
  induction i using Quotient.inductionOn with | _ x=>
    induction j using Quotient.inductionOn with | _ y=>
      intro eq
      obtain ⟨k,hk⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact (show (⟦x.val⟧:MulAction.orbitRel.Quotient G X)=⟦y.val⟧ from eq)))
      have fixed:k•v=v:=by rw [←y.property,←move,hk,x.property,y.property]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨k,fixed⟩,Subtype.ext hk⟩))

theorem orbit_places {K Z:Type} [Group K] [MulAction K Z]:
    ∃o:MulAction.orbitRel.Quotient K Z→Z,
      (∀i j (g h:K),g•o i=h•o j → i=j) ∧ (∀z:Z,∃(i:MulAction.orbitRel.Quotient K Z)(h:K),h•o i=z):=by
  let f:Z→MulAction.orbitRel.Quotient K Z:=Quotient.mk _
  have same (g:K) (z:Z):f (g•z)=f z:=Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩))
  refine ⟨Quotient.out,?_,?_⟩
  · intro i j g h eq
    have id:∀k:MulAction.orbitRel.Quotient K Z,f k.out=k:=fun k=>k.out_eq
    exact (id _).symm.trans ((same g _).symm.trans ((congrArg f eq).trans ((same h _).trans (id _))))
  · intro z
    refine ⟨f z,?_⟩
    exact MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact (f z).out_eq.symm))

#print axioms fiber_orbits_inject
#print axioms orbit_places
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
