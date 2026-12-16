import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates

/-! Pairing at one reference in each orbit is sufficient.
Transport to every reference conjugates the fibre involution;
the transporter ambiguity is absorbed by its stabilizer. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {Q X Y : Type} [Group Q] [MulAction Q X] [MulAction Q Y]

theorem equivariant_reference_pairings
    (ref : X→Y) (moves : ∀ (g : Q) x,ref (g • x)=g • ref x)
    (side : X→Bool) (sideMoves : ∀ (g : Q) x y,ref x=ref y →
      (side (g • x)=side (g • y) ↔ side x=side y))
    (pair : Orbit Q Y→X×Bool→X×Bool)
    (fibres : ∀ i p,ref p.1=i.out → ref (pair i p).1=i.out)
    (invol : ∀ i p,ref p.1=i.out → pair i (pair i p)=p)
    (natural : ∀ i (g : MulAction.stabilizer Q i.out) x b,ref x=i.out →
      pair i (g.val • x,b)=(g.val • (pair i (x,b)).1,(pair i (x,b)).2))
    (opposite : ∀ i p,ref p.1=i.out → side (pair i p).1≠side p.1)
    (bits : ∀ i p,ref p.1=i.out → (pair i p).2= !p.2) :
    ∃ join : X×Bool→X×Bool,Function.Involutive join ∧
      (∀ p,ref (join p).1=ref p.1) ∧
      (∀ (g : Q) x b,join (g • x,b)=(g • (join (x,b)).1,(join (x,b)).2)) ∧
      (∀ p,side (join p).1≠side p.1) ∧ ∀ p,(join p).2= !p.2 := by
  let i (x : X) := vertexClass Q (ref x)
  let a (x : X) := vertexTransport Q (ref x)
  let base (p : X×Bool) := ((a p.1)⁻¹ • p.1,p.2)
  let picked (p : X×Bool) := pair (i p.1) (base p)
  let join (p : X×Bool) := (a p.1 • (picked p).1,(picked p).2)
  have original (x : X) : a x • (i x).out=ref x := vertex_transport_smul Q (ref x)
  have atBase (p : X×Bool) : ref (base p).1=(i p.1).out := by
    change ref ((a p.1)⁻¹ • p.1)=(i p.1).out
    rw [moves,←original p.1,inv_smul_smul]
  have atPicked (p : X×Bool) : ref (picked p).1=(i p.1).out := fibres _ _ (atBase p)
  have same (p : X×Bool) : ref (join p).1=ref p.1 := by
    change ref (a p.1 • (picked p).1)=ref p.1
    rw [moves,atPicked,original]
  have sameClass (p : X×Bool) : i (join p).1=i p.1 := congrArg (vertexClass Q) (same p)
  have sameTransport (p : X×Bool) : a (join p).1=a p.1 := congrArg (vertexTransport Q) (same p)
  refine ⟨join,?_,same,?_,?_,fun p=>bits _ _ (atBase p)⟩
  · intro p
    have baseAgain : base (join p)=picked p := by
      change ((a (join p).1)⁻¹ • (a p.1 • (picked p).1),(picked p).2)=picked p
      rw [sameTransport,inv_smul_smul]
    have again : picked (join p)=base p := by
      change pair (i (join p).1) (base (join p))=base p
      rw [sameClass,baseAgain]
      exact invol _ _ (atBase p)
    change (a (join p).1 • (picked (join p)).1,(picked (join p)).2)=p
    rw [sameTransport,again]
    change (a p.1 • ((a p.1)⁻¹ • p.1),p.2)=p
    rw [smul_inv_smul]
  · intro g x b
    let c := vertexCocycle Q g (ref x)
    have classes : i (g • x)=i x := by
      change vertexClass Q (ref (g • x))=vertexClass Q (ref x)
      rw [moves,vertex_class_smul]
    have read : c.val=(a (g • x))⁻¹*g*a x := by
      change (vertexTransport Q (g • ref x))⁻¹*g*a x=_
      rw [←moves]
    have atMove : base (g • x,b)=(c.val • (base (x,b)).1,b) := by
      change ((a (g • x))⁻¹ • (g • x),b)=(c.val • ((a x)⁻¹ • x),b)
      have prod : c.val*(a x)⁻¹=(a (g • x))⁻¹*g := by rw [read]; group
      rw [←mul_smul c.val (a x)⁻¹ x,prod,mul_smul]
    have moved : picked (g • x,b)=(c.val • (picked (x,b)).1,(picked (x,b)).2) := by
      change pair (i (g • x)) (base (g • x,b))=_
      rw [classes,atMove]
      exact natural _ c _ _ (atBase (x,b))
    change (a (g • x) • (picked (g • x,b)).1,(picked (g • x,b)).2)=
      (g • (a x • (picked (x,b)).1),(picked (x,b)).2)
    have prod : a (g • x)*c.val=g*a x := by rw [read]; group
    simp only [moved,←mul_smul,prod]
  · intro p
    have diff := opposite _ _ (atBase p)
    intro eq
    apply diff
    apply (sideMoves (a p.1) _ _ ((atPicked p).trans (atBase p).symm)).mp
    change side (a p.1 • (picked p).1)=side (a p.1 • ((a p.1)⁻¹ • p.1))
    rw [smul_inv_smul]
    exact eq

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.equivariant_reference_pairings
