import WNGraphPairFullDirections
namespace WellNestedWordProblem.GraphPair
variable {T E I:Type} {next:Equiv.Perm T} {dir:T→Direction E}

namespace Piece
variable (p:Piece next dir)
abbrev atTurn (t:T) (h:t∈p.val.1) (b:Bool) := codeOwner p.property ⟨(t,b),h⟩

/-- Each component of the split Whitehead graph is immersed, has no
leaf, and stays connected after the removal of any one of its vertices.
Flags count incidences with multiplicity. -/
structure Irreducible : Prop where
  distinct : ∀t (h:t∈p.val.1),p.atTurn t h false≠p.atTurn t h true
  no_leaf : ∀v:CodeVertex p.val,∃f g:Active p.val.1,f≠g ∧ codeOwner p.property f=v ∧ codeOwner p.property g=v
  no_cut : ∀(q:CodeVertex p.val) (color:CodeVertex p.val→Bool) (u v:CodeVertex p.val),
    site p u=site p q → site p v=site p q → u≠q → v≠q → color u≠color v →
    ∃t:T,∃h:t∈p.val.1,site p (p.atTurn t h true)=site p q ∧
      p.atTurn t h false≠q ∧ p.atTurn t h true≠q ∧ color (p.atTurn t h false)≠color (p.atTurn t h true)
end Piece

namespace Whitehead
variable {w:Multiword I E} {p:RosePiece w}

theorem full_irreducible [Nontrivial E] (h:FullRose (cyclicNext w) (cyclicDir w) p)
    (full:FullSupport w) (conn:ConnectedTurns w) (uncut:∀a,ConnectedAfter w a)
    (imm:∀i,∀z∈ring (w i),z.1≠z.2) : Piece.Irreducible p := by
  classical
  let e:=h.vertices full
  refine ⟨?_,?_,?_⟩
  · intro t ht eq
    have found:∃i,(_,_)∈ring (w i) := (tag_flags w _).mpr ⟨t,rfl⟩
    obtain ⟨i,inside⟩:=found
    apply imm i _ inside
    exact (h.vertex_lift full t false).symm.trans ((congrArg e eq).trans (h.vertex_lift full t true))
  · intro v
    obtain ⟨b,c,neq,hb,hc⟩:=two_neighbors uncut (e v)
    obtain ⟨t,bit,hv,bt⟩:=h.find_edge full hb
    obtain ⟨t',bit',hv',ct⟩:=h.find_edge full hc
    refine ⟨⟨(t,bit),h.full t⟩,⟨(t',bit'),h.full t'⟩,?_,e.injective hv,e.injective hv'⟩
    intro same
    have flags:=congrArg Subtype.val same
    obtain rfl:t=t' := congrArg Prod.fst flags
    obtain rfl:bit=bit' := congrArg Prod.snd flags
    exact neq (bt.symm.trans ct)
  · intro q color u v _ _ uq vq uv
    let C (j:Direction E):=color (e.symm j)
    have varies:∃k,k≠e q ∧ C k≠C (opposite (e q)) := by
      by_cases x:C (e u)=C (opposite (e q))
      · refine ⟨e v,fun h=>vq (e.injective h),fun hv=>uv ?_⟩
        simpa [C] using x.trans hv.symm
      · exact ⟨e u,fun h=>uq (e.injective h),x⟩
    obtain ⟨i,z,zIn,l,r,cols⟩:=uncut (e q) C varies
    obtain ⟨t,eq⟩:=(tag_flags w z).mp ⟨i,zIn⟩
    have falseSide:e (h.lifted t false)=z.1 := (h.vertex_lift full ..).trans (congrArg Prod.fst eq)
    have trueSide:e (h.lifted t true)=z.2 := (h.vertex_lift full ..).trans (congrArg Prod.snd eq)
    refine ⟨t,h.full t,h.one_site full conn _ _,fun he=>l (falseSide.symm.trans (congrArg e he)),
      fun he=>r (trueSide.symm.trans (congrArg e he)),?_⟩
    rw [←falseSide,←trueSide] at cols
    simpa [C] using cols

end Whitehead
end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.Whitehead.full_irreducible
