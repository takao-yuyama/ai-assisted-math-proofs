import WellNestedWordProblem.CubicalGeometry.TaggedArcs

/-! Bypassing a forbidden peripheral across a geodesic triangle. An
admissible opposite side forces the two gates of the radial geodesics
to be uniformly close in the forbidden-coset metric. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

def Within (m : Marking ev) (P : I → Subgroup G) (u : Coset P) (x y : G) (n : Nat) :=
  ∃ k ≤ n, ElectricDetour m P u x y k

private theorem join {u : Coset P} {x y z : G} {i j : Nat}
    (p : Within m P u x y i) (q : Within m P u y z j) : Within m P u x z (i+j) := by
  obtain ⟨a,ac,ap⟩ := p
  obtain ⟨b,bc,bp⟩ := q
  exact ⟨a+b,by omega,detour_join ap bp⟩

private theorem flip_ {u : Coset P} {x y : G} {i : Nat} (p : Within m P u x y i) : Within m P u y x i := by
  obtain ⟨k,hk,walk⟩ := p
  exact ⟨k,hk,detour_reverse walk⟩

private theorem more {u : Coset P} {x y : G} {i j : Nat}
    (p : Within m P u x y i) (le : i≤j) : Within m P u x y j := by
  obtain ⟨k,hk,walk⟩ := p
  exact ⟨k,hk.trans le,walk⟩

theorem TaggedArc.from_gate (a : TaggedArc m P) (u : Coset P) (start : a.path.first ∈ carrier P u)
    (i : Nat) (lo : a.gate u ≤ i) (hi : i≤a.path.n) :
    Within m P u (a.path.v (a.gate u)) (a.path.v i) i := by
  obtain ⟨_,_,_,skip⟩ := a.gate_data u start
  obtain ⟨k,eq,walk⟩ := a.between u (a.gate u) i (lo.trans hi) hi
    (fun k lower upper => skip k (by omega) (by omega))
  exact ⟨k,by rw [eq,a.path.iso _ _ lo hi]; omega,walk⟩

theorem far_link (u : Coset P) {o x y : G} (base : o ∈ carrier P u) (A : Nat)
    (far : A+1 < (electricDistance m P).d o x) (close : (electricDistance m P).d x y ≤ A) :
    Within m P u x y A := by
  let D := electricDistance m P
  obtain ⟨b,b0,b1,bn⟩ := electric_geodesic m P x y
  obtain ⟨a,eq⟩ := supply b
  subst b
  have avoid (k) (hk:k<a.path.n) : a.tag k ≠ some u := by
    intro h
    have e := a.step k hk
    rw [h] at e
    have near := raw_short m P (Or.inr ⟨u,base,e.1⟩)
    have tr := D.triangle o (a.path.v k) x
    rw [←b0,D.symm (a.path.v k) a.path.first,a.path.from_first k (by omega)] at tr
    rw [b0] at tr
    change D.d o (a.path.v k)≤1 at near
    change A+1<D.d o x at far
    change a.path.n=D.d x y at bn
    change D.d x y≤A at close
    omega
  have walk := a.fragment u 0 a.path.n (by omega) (fun k _ end_ => avoid k (by omega))
  change Within m P u x y A
  exact ⟨a.path.n,bn ▸ close,by simpa [←b0,←b1,Arc.first,Arc.last] using walk⟩

/-- Either the two radial gates can already be joined, or the first
one can be joined to a point of the opposite side near the base. -/
private theorem one_radial {D : Distance G} (dD : D=electricDistance m P) (C : Nat)
    (hyp : Rips.FourPoint D C) (u : Coset P) (a b : TaggedArc m P) (q : Arc (electricDistance m P))
    (o : G) (o0 : o ∈ carrier P u) (a0 : a.path.first=o) (b0 : b.path.first=o)
    (a1 : a.path.last=q.first) (b1 : b.path.last=q.last) :
    Within m P u (a.path.v (a.gate u)) (b.path.v (b.gate u)) (12*C+8) ∨
    ∃ j ≤ q.n, (electricDistance m P).d o (q.v j) ≤ 4*C+2 ∧
      Within m P u (a.path.v (a.gate u)) (q.v j) (4*C+2) := by
  subst D
  let E := electricDistance m P
  let t := 2*C+2
  have ha := a.gate_data u (a0 ▸ o0)
  have hb := b.gate_data u (b0 ▸ o0)
  by_cases long : t≤a.path.n
  · have reach := a.from_gate u (a0 ▸ o0) t (by dsimp [t]; omega) long
    have level : E.d o (a.path.v t)=t := by rw [←a0]; exact a.path.from_first _ long
    rcases triangle_near C hyp a.path b.path q (a0.trans b0.symm) a1 b1 t long with ⟨j,hj,near⟩|⟨j,hj,near⟩
    · have seg := far_link u o0 (2*C) (by change 2*C+1<E.d o _; rw [level]; dsimp [t]; omega) near
      have height : E.d o (b.path.v j)=j := by rw [←b0]; exact b.path.from_first _ hj
      have tri := E.triangle o (a.path.v t) (b.path.v j)
      have rev := E.triangle o (b.path.v j) (a.path.v t)
      rw [E.symm (b.path.v j) (a.path.v t)] at rev
      change E.d (a.path.v t) (b.path.v j) ≤ 2*C at near
      have back := b.from_gate u (b0 ▸ o0) j (by dsimp [t] at *; omega) hj
      exact Or.inl (more (join (join reach seg) (flip_ back)) (by dsimp [t] at *; omega))
    · have seg := far_link u o0 (2*C) (by change 2*C+1<E.d o _; rw [level]; dsimp [t]; omega) near
      have tri := E.triangle o (a.path.v t) (q.v j)
      change E.d (a.path.v t) (q.v j)≤2*C at near
      exact Or.inr ⟨j,hj,by change E.d o _ ≤ _; dsimp [t] at *; omega,
        more (join reach seg) (by dsimp [t]; omega)⟩
  · have all := a.from_gate u (a0 ▸ o0) a.path.n ha.1 le_rfl
    refine Or.inr ⟨0,Nat.zero_le _,?_,?_⟩
    · change E.d o q.first ≤ _
      rw [←a1,←a0,a.path.endpoints]
      dsimp [t] at long; omega
    · change Within m P u _ q.first _
      rw [←a1]
      exact more all (by dsimp [t] at long; omega)

theorem gates_across_side (C : Nat) (hyp : Rips.FourPoint (electricDistance m P) C)
    (u : Coset P) (a b q : TaggedArc m P) (o : G) (o0 : o ∈ carrier P u)
    (a0 : a.path.first=o) (b0 : b.path.first=o) (a1 : a.path.last=q.path.first) (b1 : b.path.last=q.path.last)
    (allowed : ∀ i < q.path.n, q.tag i ≠ some u) :
    Within m P u (a.path.v (a.gate u)) (b.path.v (b.gate u)) (16*C+8) := by
  let D := electricDistance m P
  rcases one_radial rfl C hyp u a b q.path o o0 a0 b0 a1 b1 with done|⟨i,hi,close,path⟩
  · exact more done (by omega)
  rcases one_radial rfl C hyp u b a q.path.rev o o0 b0 a0
    (by simpa using b1) (by simpa using a1) with done|⟨j,_,close',path'⟩
  · exact more (flip_ done) (by omega)
  let k := q.path.n-j
  change D.d o (q.path.v k) ≤ 4*C+2 at close'
  change D.d o (q.path.v i) ≤ 4*C+2 at close
  have tri := D.triangle (q.path.v i) o (q.path.v k)
  rw [D.symm (q.path.v i) o] at tri
  obtain ⟨n,len,walk⟩ := q.between u i k hi (Nat.sub_le ..) (fun t _ h => allowed t (by dsimp [k] at *; omega))
  change n = D.d (q.path.v i) (q.path.v k) at len
  have middle : Within m P u (q.path.v i) (q.path.v k) (8*C+4) := ⟨n,by omega,walk⟩
  exact more (join (join path middle) (flip_ path')) (by omega)

#print axioms gates_across_side
end WellNestedWordProblem.CubicalGeometry.Depth
