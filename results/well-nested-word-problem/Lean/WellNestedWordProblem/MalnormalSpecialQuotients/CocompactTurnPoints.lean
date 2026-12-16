import WellNestedWordProblem.MalnormalSpecialQuotients.JoinedWallBankSupport
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalOrbits

/-! Finite fibres over a cocompact site space give a cocompact
turn-point space. In an equivariant family of turns, such
cocompactness bounds the distance to an attached bank uniformly. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {G U V : Type} [Group G] [MulAction G U] [MulAction G V]

theorem finite_orbits_of_equivariant_finite_fibers [Finite (Orbit G V)] (f : U→V)
    (equivariant : ∀ (g : G) x,f (g • x)=g • f x)
    (finite : ∀ y : V,Finite {x : U // f x=y}) : Finite (Orbit G U) := by
  classical
  let W := (q : Orbit G V)×{x : U // f x=q.out}
  let _ (q : Orbit G V) : Finite {x : U // f x=q.out} := finite _
  let projection (w : W) := point G w.2.val
  apply Finite.of_surjective projection
  intro q
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  let c := point G (f x)
  have eq : point G c.out=point G (f x) := Quotient.out_eq c
  obtain ⟨g,read⟩ := Quotient.exact eq
  refine ⟨⟨c,g • x,(equivariant g x).trans read⟩,?_⟩
  exact orbit_move g x

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {G V W T I : Type} {D : Distance V} {δ M : ℕ}
variable [Group G] [MulAction G V] [MulAction G W] [MulAction G T]

variable (S : BankTurnGeometry D W T I δ M)

abbrev BankTurnGeometry.TurnPoint := {p : T×V // p.2∈S.turn p.1}

@[instance_reducible] def BankTurnGeometry.turnPointAction
    (moveTurn : ∀ (g : G) (t : T) (x : V),x ∈ S.turn t → g • x∈S.turn (g • t)) :
    MulAction G S.TurnPoint where
  smul g p := ⟨(g • p.val.1,g • p.val.2),moveTurn g _ _ p.property⟩
  one_smul p := Subtype.ext (Prod.ext (one_smul G p.val.1) (one_smul G p.val.2))
  mul_smul g h p := Subtype.ext (Prod.ext (mul_smul g h p.val.1) (mul_smul g h p.val.2))

theorem BankTurnGeometry.turn_points_near_attached_banks_of_finite_orbits
    (moveTurn : ∀ (g : G) (t : T) (x : V),x ∈ S.turn t → g • x∈S.turn (g • t))
    (moveBank : ∀ (g : G) (w : W) (x : V),x ∈ S.bank w → g • x∈S.bank (g • w))
    (moves : ∀ (g : G) (w : W) (t : T),S.attach w t → S.attach (g • w) (g • t))
    (isometry : ∀ (g : G) (x y : V),D.d (g • x) (g • y)=D.d x y)
    (compact : letI := S.turnPointAction moveTurn; Finite (Orbit G S.TurnPoint)) :
    ∃ B : ℕ,∀ {t w},S.attach w t → ∀ x∈S.turn t,
      ∃ u y,S.attach u t ∧ y∈S.bank u ∧ D.d x y≤B := by
  classical
  let _ := S.turnPointAction moveTurn
  let _ : Finite (Orbit G S.TurnPoint) := compact
  let _ := Fintype.ofFinite (Orbit G S.TurnPoint)
  have atRepresentative (q : Orbit G S.TurnPoint) :
      ∃ r : ℕ,(∃ w,S.attach w q.out.val.1) →
        ∃ u y,S.attach u q.out.val.1 ∧ y∈S.bank u ∧ D.d q.out.val.2 y≤r := by
    by_cases yes : ∃ w,S.attach w q.out.val.1
    · obtain ⟨w,hw⟩ := yes
      obtain ⟨y, onBank, _⟩ := S.interface hw
      exact ⟨D.d q.out.val.2 y,fun _=>⟨w,y,hw,onBank,le_rfl⟩⟩
    · exact ⟨0,fun h=>(yes h).elim⟩
  choose r near using atRepresentative
  refine ⟨(Finset.univ : Finset (Orbit G S.TurnPoint)).sup r,?_⟩
  intro t w attachment x onTurn
  let p : S.TurnPoint := ⟨(t,x),onTurn⟩
  let q := point G p
  have qeq : point G q.out=point G p := Quotient.out_eq q
  obtain ⟨g,read⟩ := Quotient.exact qeq
  have eqT : g • t=q.out.val.1 := congrArg (fun z : S.TurnPoint=>z.val.1) read
  have eqX : g • x=q.out.val.2 := congrArg (fun z : S.TurnPoint=>z.val.2) read
  obtain ⟨u,y,atU,bank,close⟩ := near q ⟨g • w,eqT ▸ moves g w t attachment⟩
  have returnT : g⁻¹ • q.out.val.1=t := by rw [←eqT,inv_smul_smul]
  have returnX : g⁻¹ • q.out.val.2=x := by rw [←eqX,inv_smul_smul]
  refine ⟨g⁻¹ • u,g⁻¹ • y,returnT ▸ moves g⁻¹ u _ atU,moveBank g⁻¹ u y bank,?_⟩
  rw [←returnX,isometry]
  exact close.trans (Finset.le_sup (f:=r) (Finset.mem_univ q))

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.turn_points_near_attached_banks_of_finite_orbits
