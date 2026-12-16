import WNEndsFromSeparation

/-! The ordinary ray boundary of an infinite marked hyperbolic group
detects one-endedness in both directions. A finite Cayley cut extends
to a clopen partition using a common radial coordinate. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.OptimalCutGeometry MullerSchupp.OptimalCutScore WellNestedWordProblem.Geometry.TriangleCore Filter Set Topology
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)

local notation "D" => wordDistance m
local notation "Y" => Boundary (wordDistance m) (1 : G)

private theorem cut_constant_on_arc {f : G → Bool} {R : ℕ}
    (step : ∀ ⦃x y : G⦄, MullerSchupp.Layers.Edge ev x y → R ≤ (wordDistance m).d 1 x → f x = f y)
    {a : Arc (wordDistance m)} {i j : ℕ} (ij : i ≤ j) (valid : j ≤ a.n)
    (outside : ∀ t, i ≤ t → t ≤ j → R ≤ (wordDistance m).d 1 (a.v t)) :
    f (a.v i) = f (a.v j) := by
  induction j, ij using Nat.le_induction with
  | base => rfl
  | succ j ij ih =>
    have previous := ih (by omega) (fun t it tj => outside t it (Nat.le_succ_of_le tj))
    have next : MullerSchupp.Layers.Edge ev (a.v j) (a.v (j+1)) := by
      apply WellNestedWordProblem.EndsEssentialTree.unit_edge m
      rw [a.iso j (j+1) (by omega) valid]
      omega
    exact previous.trans (step next (outside j ij (Nat.le_succ j)))

private theorem cut_constant_on_close_vertices {f : G → Bool} {R L : ℕ}
    (step : ∀ ⦃x y : G⦄, MullerSchupp.Layers.Edge ev x y → R ≤ (wordDistance m).d 1 x → f x = f y)
    {x y : G} (deep : R+L ≤ (wordDistance m).d 1 x) (near : (wordDistance m).d x y ≤ L) :
    f x = f y := by
  obtain ⟨a, ax, ay, size⟩ := OrdinaryHyperbolicity.geodesic m x y
  have outside (i : ℕ) (hi : i ≤ a.n) : R ≤ (wordDistance m).d 1 (a.v i) := by
    have d := (wordDistance m).triangle 1 (a.v i) x
    rw [← ax, (wordDistance m).symm (a.v i) a.first, a.from_first i hi, ax] at d
    omega
  have eq := cut_constant_on_arc m step (a := a) (i := 0) (Nat.zero_le a.n) le_rfl
    (fun i _ h => outside i h)
  change f a.first = f a.last at eq
  rwa [ax,ay] at eq

include hyp in
private theorem boundary_colour_reached {f : G → Bool} (b : Bool) {R : ℕ}
    (step : ∀ ⦃x y : G⦄, MullerSchupp.Layers.Edge ev x y → R ≤ (wordDistance m).d 1 x → f x = f y)
    (far : ∀ n : ℕ, ∃ g : G, n ≤ (wordDistance m).d 1 g ∧ f g = b) :
    ∃ p : Y, f ((repr p).pt (R+2*C)) = b := by
  classical
  choose g size colour using far
  choose a first last length using fun n => OrdinaryHyperbolicity.geodesic m 1 (g n)
  have long (n : ℕ) : n ≤ (a n).n := (length n) ▸ size n
  obtain ⟨r, depth, limit⟩ := WellNestedWordProblem.EndsEssentialTree.common_limit m a first long
  have atRoot : r.pt 0 = 1 := by
    obtain ⟨n,eq⟩ := (limit 0).exists
    exact eq.symm.trans (first n)
  have iso (i j : ℕ) (ij : i ≤ j) : (wordDistance m).d (r.pt i) (r.pt j) = j-i := by
    have many : ∀ᶠ n in (Ultrafilter.of (Filter.atTop : Filter ℕ)), j ≤ n :=
      (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
    obtain ⟨n, hn, ei, ej⟩ := (many.and ((limit i).and (limit j))).exists
    rw [← ei, ← ej, (a n).iso i j ij (hn.trans (long n))]
  let ray : Ray (wordDistance m) (1 : G) := ⟨r.pt,atRoot,iso⟩
  let p := point ray
  let t := R+2*C
  have same : Same (repr p) ray := Quotient.exact (s := equivalence (wordDistance m) 1) (point_repr p)
  have near : (wordDistance m).d ((repr p).pt t) (r.pt t) ≤ 2*C :=
    uniform_same C hyp (repr p) ray same t
  have begin : t ≤ (wordDistance m).d 1 ((repr p).pt t) := ((repr p).rad t).ge
  have linked := cut_constant_on_close_vertices m step (L := 2*C) begin near
  have many : ∀ᶠ n in (Ultrafilter.of (Filter.atTop : Filter ℕ)), t ≤ n :=
    (eventually_ge_atTop t).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n, hn, eq⟩ := (many.and (limit t)).exists
  have tail (i : ℕ) (low : t ≤ i) (hi : i ≤ (a n).n) :
      R ≤ (wordDistance m).d 1 ((a n).v i) := by
    rw [← first n, (a n).from_first i hi]
    dsimp [t] at low
    omega
  have found := cut_constant_on_arc m step (a := a n) (hn.trans (long n)) le_rfl tail
  rw [eq, show (a n).v (a n).n = g n from last n] at found
  exact ⟨p,linked.trans (found.trans (colour n))⟩

include hyp in
theorem one_ended_of_connected_boundary
    (connected : ConnectedSpace (Boundary (wordDistance m) (1 : G))) : OneEnded ev := by
  classical
  let _ : ConnectedSpace Y := connected
  by_contra fail
  obtain ⟨r,s,f,⟨edges,edge_cover⟩,b,r_tail,s_tail⟩ := WellNestedWordProblem.EndsEssentialTree.separating_rays m fail
  let R := edges.toFinset.sup (fun e : G × G => (wordDistance m).d 1 e.1)+1
  have agree ⦃x y : G⦄ (edge : MullerSchupp.Layers.Edge ev x y) (deep : R ≤ (wordDistance m).d 1 x) :
      f x = f y := by
    by_contra! different
    have bad := edge_cover (x,y) ⟨edge,different⟩
    have bound := Finset.le_sup (f := fun e : G × G => (wordDistance m).d 1 e.1)
      (List.mem_toFinset.mpr bad)
    change (wordDistance m).d 1 x ≤ _ at bound
    dsimp [R] at deep
    omega
  have radial (u : MullerSchupp.OptimalCutGeometry.Ray (MullerSchupp.Layers.Edge ev)) (shade : Bool)
      (tail : MullerSchupp.OptimalCutGeometry.Eventually u f shade) :
      ∀ n : ℕ, ∃ g : G, n ≤ (wordDistance m).d 1 g ∧ f g = shade := by
    intro n
    obtain ⟨t, colour⟩ := tail
    obtain ⟨N, out⟩ := u.escapes (MullerSchupp.Treewidth.finiteBall m 1 n)
    let i := max t N
    refine ⟨u.pt i, ?_, colour i (le_max_left ..)⟩
    by_contra! small
    exact out i (le_max_right ..) (MullerSchupp.Treewidth.contains_ball m 1 _ _ small.le)
  let depth := R+2*C
  let U : Set Y := {p | f ((repr p).pt depth) = b}
  have nearby (p q : Y) (near : Close p q depth) : p ∈ U ↔ q ∈ U := by
    have sync := synchronized C hyp (repr p) (repr q) depth near
    have eq := cut_constant_on_close_vertices m agree (L := 2*C) ((repr p).rad depth).ge sync
    change (f ((repr p).pt depth) = b ↔ f ((repr q).pt depth) = b)
    rw [eq]
  have openU : IsOpen U := fun p pu => ⟨depth,fun q h => (nearby p q h).mp pu⟩
  have openOther : IsOpen Uᶜ := fun p notIn => ⟨depth,fun q h inU => notIn ((nearby p q h).mpr inU)⟩
  obtain ⟨p,hp⟩ := boundary_colour_reached m C hyp b agree (radial r b r_tail)
  obtain ⟨q,hq⟩ := boundary_colour_reached m C hyp (!b) agree (radial s (!b) s_tail)
  have outside : q ∉ U := by
    change f ((repr q).pt depth) ≠ b
    rw [hq]
    cases b <;> decide
  rcases (connectedSpace_iff_clopen.mp connected).2 U ⟨isOpen_compl_iff.mp openOther,openU⟩ with empty | all
  · exact (empty ▸ (show p ∈ U from hp) : p ∈ (∅ : Set Y))
  · exact outside (all ▸ mem_univ q)

#print axioms one_ended_of_connected_boundary

end WellNestedWordProblem.Geometry.RayBoundary
