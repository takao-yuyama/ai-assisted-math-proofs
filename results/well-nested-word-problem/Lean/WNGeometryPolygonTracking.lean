import WNGeometryQuasiconvexTransport
import WNGeometryBrokenTracking

/-! From a broken geodesic with bounded corner excess to uniform
nearness of an arbitrary joining geodesic to its geodesic links.
No bound on the lengths of those links is needed. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V}

def ArcNear (D : Distance V) (S : Set V) (x y : V) (R : Nat) :=
  ∀a : Arc D,a.first=x → a.last=y → ∀i≤a.n,∃z∈S,D.d (a.v i) z≤R

/-- Points on one side of an ordinary geodesic triangle lie close
to one of the two opposite sides, including in degenerate triangles. -/
theorem triangle_near (C : Nat) (hyp : Rips.FourPoint D C) (a b c : Arc D)
    (root : a.first=b.first) (end1 : a.last=c.first) (end2 : b.last=c.last)
    (i) (hi:i≤a.n) :
    (∃j≤b.n,D.d (a.v i) (b.v j)≤2*C) ∨ (∃k≤c.n,D.d (a.v i) (c.v k)≤2*C) := by
  have per : D.d a.last b.last=c.n := by rw [end1,end2,c.endpoints]
  have l := D.triangle b.first b.last a.last
  rw [←root,D.symm b.last a.last,per] at l
  have a0 : D.d a.first a.last=a.n := a.endpoints
  have b0 : D.d a.first b.last=b.n := by rw [root,b.endpoints]
  by_cases here : 2*i+c.n≤a.n+b.n
  · have t : i≤b.n := by omega
    exact .inl ⟨i,t,fellow hyp a b root i hi t (by rwa [per])⟩
  · have ac := D.triangle a.first a.last b.last
    rw [a.endpoints,per] at ac
    have t : a.n-i≤c.n := by omega
    have revRoot : a.rev.first=c.first := by simpa using end1
    have d : D.d a.rev.last c.last=b.n := by rw [Arc.rev_last,←end2,b0]
    have h := fellow hyp a.rev c revRoot (a.n-i) (Nat.sub_le ..) t (by rw [d]; change 2*(a.n-i)+b.n≤a.n+c.n; omega)
    exact .inr ⟨_,t,by simpa [Arc.rev,Nat.sub_sub_self hi] using h⟩

theorem join_near (geo : Geodesic D) (C : Nat) (hyp : Rips.FourPoint D C) (S : Set V)
    (x y z:V) (R:Nat) (p : ArcNear D S x y R) (q : ArcNear D S y z R) :
    ArcNear D S x z (R+2*C) := by
  intro a a0 a1 i hi
  obtain ⟨b,b0,b1,bn⟩ := geo x y
  obtain ⟨c,c0,c1,cn⟩ := geo y z
  have h := triangle_near C hyp a b c.rev (a0.trans b0.symm) (by simp [a1,c1]) (by simp [b1,c0]) i hi
  rcases h with ⟨j,hj,near⟩|⟨j,hj,near⟩
  · obtain ⟨v,hv,dist⟩ := p b b0 b1 j hj
    exact ⟨v,hv,by have := D.triangle (a.v i) (b.v j) v; omega⟩
  · obtain ⟨v,hv,dist⟩ := q c c0 c1 (c.n-j) (Nat.sub_le ..)
    change D.d (a.v i) (c.v (c.n-j))≤2*C at near
    exact ⟨v,hv,by have := D.triangle (a.v i) (c.v (c.n-j)) v; omega⟩

private theorem crossing (l : Nat→Nat) (n t:Nat) (nz : 0<n) (low : l 0≤t) (hi : t≤l n) :
    ∃i<n,l i≤t ∧ t≤l (i+1) := by
  classical
  have ex : ∃i,t≤l (i+1) := ⟨n-1,by rwa [show n-1+1=n by omega]⟩
  let i := Nat.find ex
  have cap : i≤n-1 := Nat.find_min' ex (by rwa [show n-1+1=n by omega])
  refine ⟨i,by omega,?_,Nat.find_spec ex⟩
  cases id : i with
  | zero => exact low
  | succ j =>
    have pre : ¬t≤l (j+1) := Nat.find_min ex (show j < i by omega)
    omega

/-- Any joining geodesic lies close to the union of the links, even
when their lengths have no common upper bound. -/
theorem chain_near (geo : Geodesic D) (C : Nat) (hyp : Rips.FourPoint D C) (S : Set V)
    (p : Nat→V) (n E R : Nat) (nz:0<n)
    (loss : ∀i≤n,D.d (p 0) (p i)+D.d (p i) (p n)≤D.d (p 0) (p n)+E)
    (links : ∀i<n,ArcNear D S (p i) (p (i+1)) R) :
    ArcNear D S (p 0) (p n) (R+3*(E+C)+C) := by
  intro a a0 a1 t ht
  let level (i:Nat) := min (D.d a.first (p i)) a.n
  have close (i) (hi:i≤n) : D.d (a.v (level i)) (p i)≤E+C := by
    have e := loss i hi
    rw [←a0,←a1,a.endpoints] at e
    have cap : level i≤a.n := Nat.min_le_right ..
    have four := hyp (a.v (level i)) (p i) a.first a.last
    rw [a.endpoints,D.symm (a.v (level i)) a.first,a.from_first _ cap,a.to_last _ cap] at four
    dsimp [level] at four ⊢; omega
  have start : level 0=0 := by simp [level,a0,D.refl]
  have finish : level n=a.n := by simp [level,←a1,a.endpoints]
  obtain ⟨i,hi,li,lt⟩ := crossing level n t nz (by omega) (by omega)
  let u := level i
  let v := level (i+1)
  have vn : v≤a.n := Nat.min_le_right ..
  have uv : u≤v := li.trans lt
  let segment := (a.pre v vn).post u uv
  have s0 : segment.first=a.v u := by simp [segment,Arc.pre]
  have s1 : segment.last=a.v v := (Arc.post_last (a.pre v vn) u uv).trans rfl
  obtain ⟨b,b0,b1,bn⟩ := geo (p i) (p (i+1))
  have c0 : D.d segment.first b.first≤E+C := by rw [s0,b0]; exact close i hi.le
  have c1 : D.d segment.last b.last≤E+C := by rw [s1,b1]; exact close (i+1) (by omega)
  have st : t-u≤segment.n := by change t-u≤v-u; omega
  obtain ⟨j,hj,dist⟩ := close_arcs C hyp segment b (E+C) c0 c1 (t-u) st
  have loc : segment.v (t-u)=a.v t := by change a.v (u+(t-u))=a.v t; rw [Nat.add_sub_of_le li]
  rw [loc] at dist
  obtain ⟨v,hv,near⟩ := links i hi b b0 b1 j hj
  exact ⟨v,hv,by have := D.triangle (a.v t) (b.v j) v; omega⟩

#print axioms chain_near
end WellNestedWordProblem.Geometry.Quasiconvex
