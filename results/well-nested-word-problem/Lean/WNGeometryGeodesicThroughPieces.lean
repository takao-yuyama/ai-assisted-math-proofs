import WNGeometryBoundedEdgeProjections
import WellNestedWordProblem.MalnormalSpecialQuotients.CollarTrackedWindows

/-! Short changes of endpoints and ordered visits to successive
pieces give a uniform distance bound along the whole geodesic. -/
namespace WellNestedWordProblem.Geometry.Transverse

open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
variable {V : Type} {D : Distance V}

def NearSet (D : Distance V) (A : Set V) (x : V) (R : ℕ) : Prop :=
  ∃ u∈A,D.d x u≤R

theorem near_set_of_near_point {A : Set V} {x y : V} {R S : ℕ}
    (dist : D.d x y≤R) (near : NearSet D A y S) : NearSet D A x (R+S) := by
  obtain ⟨z,hz,len⟩ := near
  exact ⟨z,hz,(D.triangle _ _ _).trans (Nat.add_le_add dist len)⟩

theorem arc_points_near_piece_of_near_ends (geo : Geodesic D) (C K R : ℕ)
    (hyp : Rips.FourPoint D C) {A : Set V} (convex : SetConvex D A K) (a : Arc D)
    (first : NearSet D A a.first R) (last : NearSet D A a.last R) :
    ∀ i≤a.n,NearSet D A (a.v i) (3*R+C+K) := by
  obtain ⟨x,hx,dX⟩ := first
  obtain ⟨y,hy,dY⟩ := last
  obtain ⟨b,src,dst,_⟩ := geo x y
  intro i hn
  obtain ⟨j,jLen,near⟩ := close_arcs C hyp a b R (src ▸ dX) (dst ▸ dY) i hn
  exact near_set_of_near_point near (convex b (src ▸ hx) (dst ▸ hy) j jLen)

private theorem near_from_window (geo : Geodesic D) (C K R : ℕ)
    (hyp : Rips.FourPoint D C) {A : Set V} (convex : SetConvex D A K) (p : Arc D)
    {u j v : ℕ} (lower : u≤j) (upper : j≤v) (finish : v≤p.n)
    (atU : NearSet D A (p.v u) R) (atV : NearSet D A (p.v v) R) :
    NearSet D A (p.v j) (3*R+C+K) := by
  let a := Arc.window p u v (lower.trans upper) finish
  have near := arc_points_near_piece_of_near_ends geo C K R hyp convex a
    ((Arc.window_first p u v _ _).symm ▸ atU) ((Arc.window_last p u v _ _).symm ▸ atV)
  have bound : j-u≤a.n := by change j-u≤v-u; omega
  have hit := near (j-u) bound
  change NearSet D A (p.v (u+(j-u))) (3*R+C+K) at hit
  rwa [Nat.add_sub_of_le lower] at hit

theorem geodesic_near_union_of_ordered_pieces (geo : Geodesic D) (C K R : ℕ)
    (hyp : Rips.FourPoint D C) (P : ℕ → Set V) (n : ℕ)
    (convex : ∀ i≤n,SetConvex D (P i) K) (p : Arc D)
    (start : NearSet D (P 0) p.first R) (finish : NearSet D (P n) p.last R)
    (atSeam : ℕ → ℕ) (limit : ∀ i<n,atSeam i≤p.n)
    (nearLeft : ∀ i<n,NearSet D (P i) (p.v (atSeam i)) R)
    (nearRight : ∀ i<n,NearSet D (P (i+1)) (p.v (atSeam i)) R)
    (j : ℕ) (jLen : j≤p.n) :
    ∃ i≤n,NearSet D (P i) (p.v j) (3*R+C+K) := by
  classical
  by_cases present : ∃ i,i<n ∧ j≤atSeam i
  · have head := Nat.find_spec present
    cases read : Nat.find present with
    | zero =>
      rw [read] at head
      exact ⟨0,Nat.zero_le _,near_from_window geo C K R hyp (convex 0 (Nat.zero_le _)) p
        (Nat.zero_le _) head.2 (limit 0 head.1) start (nearLeft 0 head.1)⟩
    | succ t =>
      rw [read] at head
      have prior : t<Nat.find present := by rw [read];omega
      have missing := Nat.find_min present prior
      have earlier : atSeam t≤j := by
        by_contra! large
        exact missing ⟨by omega,large.le⟩
      exact ⟨t+1,head.1.le,near_from_window geo C K R hyp (convex (t+1) head.1.le) p earlier head.2
        (limit _ head.1) (nearRight t (by omega)) (nearLeft _ head.1)⟩
  · refine ⟨n,le_rfl,?_⟩
    cases n with
    | zero =>
      exact near_from_window geo C K R hyp (convex 0 le_rfl) p
        (Nat.zero_le _) jLen le_rfl start finish
    | succ t =>
      have earlier : atSeam t≤j := by
        by_contra! large
        exact present ⟨t,by omega,large.le⟩
      exact near_from_window geo C K R hyp (convex (t+1) le_rfl) p earlier jLen le_rfl
        (nearRight t (by omega)) finish

end WellNestedWordProblem.Geometry.Transverse

#print axioms WellNestedWordProblem.Geometry.Transverse.geodesic_near_union_of_ordered_pieces
