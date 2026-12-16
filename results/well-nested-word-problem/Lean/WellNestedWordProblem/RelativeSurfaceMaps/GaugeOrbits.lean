import WellNestedWordProblem.RelativeSurfaceMaps.TreeSheetCover

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open Function
variable {G V Ω:Type} [Group G] [MulAction G V] [MulAction G Ω] (frame:V→Equiv.Perm Ω)
variable (moves:∀(g:G)(v:V)(s:Ω),g•(frame v s)=frame (g•v) s)

include moves in
theorem raw_move (g:G) (p:Ω×V):(frame (g•p.2)).symm (g•p.1)=(frame p.2).symm p.1:=by
  apply (frame (g•p.2)).injective
  rw [Equiv.apply_symm_apply,←moves,Equiv.apply_symm_apply]

noncomputable def liftedOrbitCoordinates:MulAction.orbitRel.Quotient G (Ω×V)≃Ω×MulAction.orbitRel.Quotient G V:=by
  let raw (p:Ω×V):Ω×MulAction.orbitRel.Quotient G V:=((frame p.2).symm p.1,⟦p.2⟧)
  have sound {p q:Ω×V} (rel:MulAction.orbitRel G (Ω×V) p q):raw p=raw q:=by
    obtain ⟨g,rfl⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp rel)
    exact Prod.ext (raw_move frame moves g q) (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩)))
  let f:MulAction.orbitRel.Quotient G (Ω×V)→Ω×MulAction.orbitRel.Quotient G V:=Quotient.lift raw (fun _ _=>sound)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with | _ p=>
      induction y using Quotient.inductionOn with | _ q=>
        intro eq
        change raw p=raw q at eq
        have base:(⟦p.2⟧:MulAction.orbitRel.Quotient G V)=⟦q.2⟧:=congrArg Prod.snd eq
        obtain ⟨g,gv⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact base))
        have same:(frame p.2).symm p.1=(frame q.2).symm q.1:=congrArg Prod.fst eq
        apply Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,Prod.ext ?_ gv⟩))
        change g•q.1=p.1
        calc g•q.1=frame (g•q.2) ((frame q.2).symm q.1):=by rw [←moves,Equiv.apply_symm_apply]
             _=p.1:=by rw [gv,←same,Equiv.apply_symm_apply]
  · rintro ⟨s,q⟩
    induction q using Quotient.inductionOn with | _ v=>
      exact ⟨⟦(frame v s,v)⟧,Prod.ext ((frame v).symm_apply_apply s) rfl⟩

theorem lifted_coordinates_mk (s:Ω) (v:V):
    liftedOrbitCoordinates frame moves ⟦(s,v)⟧=((frame v).symm s,⟦v⟧):=rfl

/-- The subset consisting of one marked sheet for each physical
vertex copy has exactly the prescribed vertex orbits. No unused
sheet in the completed permutation representation is counted. -/
noncomputable def activeOrbits (C:MulAction.orbitRel.Quotient G V→Type)
    (mark:∀q,C q→Ω) (inj:∀q,Injective (mark q)):
    (Σq,C q)≃{o:MulAction.orbitRel.Quotient G (Ω×V) //
      let c:=liftedOrbitCoordinates frame moves o
      c.1∈Set.range (mark c.2)}:=by
  let coords:=liftedOrbitCoordinates frame moves
  let data: (Σq,C q)→Ω×MulAction.orbitRel.Quotient G V:=fun x=>(mark x.1 x.2,x.1)
  have unique:Injective data:=by
    rintro ⟨u,x⟩ ⟨v,y⟩ eq
    obtain rfl:u=v:=congrArg Prod.snd eq
    exact congrArg (Sigma.mk u) (inj u (congrArg Prod.fst eq))
  let f (x:Σq,C q):{o:MulAction.orbitRel.Quotient G (Ω×V) // (coords o).1∈Set.range (mark (coords o).2)}:=
    ⟨coords.symm (data x),by rw [coords.apply_symm_apply];exact ⟨x.2,rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq;exact unique (coords.symm.injective (congrArg Subtype.val eq))
  · rintro ⟨o,mem⟩
    obtain ⟨v,hv⟩:=mem
    refine ⟨⟨(coords o).2,v⟩,Subtype.ext ?_⟩
    apply coords.injective
    change coords (coords.symm (data _))=coords o
    rw [coords.apply_symm_apply]
    exact Prod.ext hv rfl

#print axioms activeOrbits
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
