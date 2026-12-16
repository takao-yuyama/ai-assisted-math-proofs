import WellNestedWordProblem.CubicalGeometry.RadialDetours
import WellNestedWordProblem.CubicalGeometry.PolygonRecurrence

/-! A single isolated peripheral side in an electric geodesic polygon
has an ordinary length bounded solely in terms of the number of sides.
Consequently the maximal total length of isolated sides exists in each
fixed size, without bounding any of the other geodesic side lengths. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

def Chain (x y : G) : List (TaggedArc m P) → Prop
  | [] => x = y
  | a::s => a.path.first = x ∧ Chain a.path.last y s

theorem chain_append {x y : G} (a b : List (TaggedArc m P)) :
    Chain x y (a++b) ↔ ∃z, Chain x z a ∧ Chain z y b := by
  induction a generalizing x with
  | nil => simp [Chain]
  | cons p a ih =>
    change (_ ∧ Chain p.path.last y (a++b)) ↔ ∃ z, (_ ∧ Chain p.path.last z a) ∧ Chain z y b
    rw [ih]
    constructor
    · rintro ⟨first,z,part,last⟩; exact ⟨z,⟨first,part⟩,last⟩
    · rintro ⟨z,⟨first,part⟩,last⟩; exact ⟨first,z,part,last⟩

def TaggedArc.avoids (a : TaggedArc m P) (u : Coset P) := ∀ i<a.path.n, a.tag i ≠ some u

theorem bypass_chain (C : Nat) (hyp : Rips.FourPoint (electricDistance m P) C)
    (u : Coset P) (x y : G) (hx : x∈carrier P u) (hy : y∈carrier P u)
    (s : List (TaggedArc m P)) (chain : Chain x y s) (allowed : ∀a∈s, a.avoids u) :
    Within m P u x y (1+(16*C+8)*s.length+1) := by
  classical
  let D := electricDistance m P
  have radial (v : G) : ∃ a : TaggedArc m P, a.path.first=x ∧ a.path.last=v ∧ a.path.n = D.d x v := by
    obtain ⟨p,p0,p1,len⟩ := electric_geodesic m P x v
    obtain ⟨a,rfl⟩ := supply p
    exact ⟨a,p0,p1,len⟩
  choose a first last size using radial
  let gate (v : G) := (a v).path.v ((a v).gate u)
  have around (w : List (TaggedArc m P)) (v z : G) (links : Chain v z w) (safe : ∀e∈w, e.avoids u) :
      Within m P u (gate v) (gate z) ((16*C+8)*w.length) := by
    induction w generalizing v z with
    | nil => exact ⟨0,by simp,links ▸ .nil _⟩
    | cons e w ih =>
      obtain ⟨st,rest⟩ := links
      obtain ⟨j,cap,p⟩ := gates_across_side C hyp u (a v) (a e.path.last) e x hx (first _) (first _)
        ((last _).trans st.symm) (last _) (safe e (by simp))
      obtain ⟨k,small,q⟩ := ih _ _ rest (fun f hf => safe f (by simp [hf]))
      refine ⟨j+k,?_,detour_join p q⟩
      rw [List.length_cons,Nat.mul_succ]; omega
  have end_ (v : G) (mem : v∈carrier P u) : Within m P u (gate v) v 1 := by
    obtain ⟨k,hk,walk⟩ := (a v).from_gate u ((first v) ▸ hx) _ ((a v).gate_data u ((first v) ▸ hx)).1 le_rfl
    have short := raw_short m P (x:=x) (y:=v) (Or.inr ⟨u,hx,mem⟩)
    refine ⟨k,(hk.trans (size v).le).trans short,?_⟩
    change ElectricDetour m P u _ (a v).path.last k at walk
    rwa [last] at walk
  obtain ⟨l,hL,left⟩ := end_ x hx
  obtain ⟨h,hW,walk⟩ := around s x y chain allowed
  obtain ⟨r,hR,right⟩ := end_ y hy
  exact ⟨l+h+r,by omega,detour_join (detour_join (detour_reverse left) walk) right⟩

theorem isolated_side [Fintype I] (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ i, IsQuasiconvex m (P i) Q)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i)
    (n : Nat) : ∃ B : Nat, ∀ (u : Coset P) (x y : G), x∈carrier P u → y∈carrier P u →
    ∀ s : List (TaggedArc m P), Chain x y s → (∀e∈s,e.avoids u) → s.length≤n → (wordDistance m).d x y ≤ B := by
  classical
  obtain ⟨δ,hyper⟩ := coned_hyperbolic m C Q hyp P qc
  choose B bound using detour_bound m C Q hyp P qc am
  let K := 1+(16*δ+8)*n+1
  refine ⟨(Finset.range (K+1)).sup B,?_⟩
  intro u x y hx hy s chain safe len
  obtain ⟨k,sk,walk⟩ := bypass_chain δ hyper u x y hx hy s chain safe
  have le := Nat.mul_le_mul_left (16*δ+8) len
  exact (bound k u x y hx hy walk).trans (Finset.le_sup (f:=B) (Finset.mem_range.mpr (by dsimp [K]; omega)))

#print axioms isolated_side
end WellNestedWordProblem.CubicalGeometry.Depth
