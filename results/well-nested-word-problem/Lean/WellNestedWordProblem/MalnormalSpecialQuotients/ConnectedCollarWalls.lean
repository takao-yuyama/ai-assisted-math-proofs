import WellNestedWordProblem.MalnormalSpecialQuotients.CollarWallGeometry

/-! Wall classes are the connected components of the network of
banks and turns. In a fixed collar a wall meets just one turn, or
has a single bank with no turn there. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open Relation
noncomputable section

variable {V W T I : Type} {D : Distance V} {δ M : ℕ}
variable (S : BankTurnGeometry D W T I δ M)

def BankTurnGeometry.wallSetoid : Setoid W where
  r := S.SameWall
  iseqv := {
    refl := fun _ => .refl
    symm := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ adjacent ih =>
        obtain ⟨t,first,second⟩ := adjacent
        exact (ReflTransGen.single ⟨t,second,first⟩).trans ih
    trans := fun h h' => h.trans h' }

abbrev BankTurnGeometry.Wall := Quotient S.wallSetoid

def BankTurnGeometry.wallClass (w : W) : S.Wall := Quotient.mk S.wallSetoid w

theorem BankTurnGeometry.wall_class_eq_iff {a b : W} :
    S.wallClass a=S.wallClass b ↔ S.SameWall a b :=
  ⟨fun h => @Quotient.exact W S.wallSetoid a b h,
    fun h => @Quotient.sound W S.wallSetoid a b h⟩

theorem BankTurnGeometry.distinct_banks_uniformly_apart
    (hyp : Rips.FourPoint D δ) (geo : Geodesic D) {a b : W}
    (h : S.SameWall a b) (ne : a≠b)
    {x y : V} (hx : x∈S.bank a) (hy : y∈S.bank b) :
    4*(2*(2*δ+1)+δ)+5*δ+2*M+5≤D.d x y := by
  obtain ⟨n,p,R,ex,ey,_,_⟩ := S.route hyp geo h hx hy
  have positive : 0<n := by
    by_contra! zero
    obtain rfl : n=0 := by omega
    exact ne (p.start.symm.trans p.finish)
  have upper := R.whole_route_length_bound hyp geo
  rw [ex,ey] at upper
  have lower := R.long 0 positive
  have first := R.ordered (show 2*0+2≤2*n+1 by omega)
  unfold collarTurnThreshold at lower
  omega

def BankTurnGeometry.NoBacktrackingAt (i : I) : Prop :=
  ∀ {a b},S.SameWall a b → a≠b →
    (S.bank a∩S.baseCollar i).Nonempty → (S.bank b∩S.baseCollar i).Nonempty →
    ∃ t,S.attach a t ∧ S.attach b t ∧ S.collar t=i

theorem BankTurnGeometry.attaches_of_same_wall_at_collar {t : T}
    (noBack : S.NoBacktrackingAt (S.collar t)) {a b : W}
    (attached : S.attach a t) (same : S.wallClass a=S.wallClass b)
    (near : (S.bank b∩S.baseCollar (S.collar t)).Nonempty) : S.attach b t := by
  classical
  by_cases equal : a=b
  · exact equal ▸ attached
  · obtain ⟨x,hx⟩ := S.interface attached
    have touches : (S.bank a∩S.baseCollar (S.collar t)).Nonempty := ⟨x,hx.1,S.inside t hx.2⟩
    obtain ⟨s,as_,bs,si⟩ := noBack (S.wall_class_eq_iff.mp same) equal touches near
    exact S.unique as_ attached si ▸ bs

theorem BankTurnGeometry.wall_class_of_common_turn {u v : W} {t : T}
    (first : S.attach u t) (last : S.attach v t) : S.wallClass u=S.wallClass v :=
  S.wall_class_eq_iff.mpr (ReflTransGen.single ⟨t,first,last⟩)

theorem BankTurnGeometry.wall_collar_dichotomy {i : I} (c : S.Wall)
    (noBack : S.NoBacktrackingAt i) :
    (∃ t,S.collar t=i ∧ (∀ w,S.attach w t → S.wallClass w=c) ∧
      ∀ w,S.wallClass w=c → (S.bank w∩S.baseCollar i).Nonempty → S.attach w t) ∨
    ∀ a b,S.wallClass a=c → S.wallClass b=c →
      (S.bank a∩S.baseCollar i).Nonempty → (S.bank b∩S.baseCollar i).Nonempty → a=b := by
  classical
  by_cases turns : ∃ a t,S.wallClass a=c ∧ S.attach a t ∧ S.collar t=i
  · obtain ⟨a,t,ha,attached,atI⟩ := turns
    have localBack : S.NoBacktrackingAt (S.collar t) := atI.symm ▸ noBack
    left
    refine ⟨t,atI,?_,?_⟩
    · intro w hw
      exact (S.wall_class_of_common_turn hw attached).trans ha
    · intro w hw near
      exact S.attaches_of_same_wall_at_collar localBack attached (ha.trans hw.symm) (atI.symm ▸ near)
  · right
    intro a b ha hb nearA nearB
    by_contra ne
    obtain ⟨t,atA,_,atI⟩ := noBack (S.wall_class_eq_iff.mp (ha.trans hb.symm)) ne nearA nearB
    exact turns ⟨a,t,ha,atA,atI⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.distinct_banks_uniformly_apart
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.BankTurnGeometry.wall_collar_dichotomy
