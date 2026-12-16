import WNGeometryWallFamily
import WNGeometryDualGraph

/-! A single ordinary geodesic ray escaping the translates of the separator
subgroup gives an unbounded wall orbit for any subgroup tracking the ray.
Previous walls have stabilized on their positive sides before the centre
of each new barrier. This makes distinctness automatic. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem rips_step (m:Marking ev) (R:Nat) (x y:G) (close:(wordDistance m).d x y ≤ R) :
    MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m R→G) x y := by
  exact ⟨⟨x⁻¹*y,close⟩,by change y=x*(x⁻¹*y); group⟩

private theorem walk_interval (m:Marking ev) (R:Nat) (pos:1 ≤ R) (S:G→Prop) (ray:Nat→G)
    (j k:Nat) (le:j ≤ k) (safe:∀i,j ≤ i → i ≤ k → S (ray i))
    (step:∀i,j ≤ i → i < k → (wordDistance m).d (ray i) (ray (i+1)) ≤ 1) :
    WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m R→G)) S (ray j) (ray k) := by
  induction k,le using Nat.le_induction with
  | base => exact .nil (safe _ le_rfl le_rfl)
  | succ k jk ih =>
    exact .snoc (ih (fun i a b=>safe i a (by omega)) (fun i a b=>step i a (by omega)))
      (rips_step m R _ _ ((step _ jk (by omega)).trans pos)) (safe _ (by omega) le_rfl)

private theorem ball_walk (m:Marking ev) (R:Nat) (pos:1 ≤ R) (S:G→Prop)
    (x y:G) (A:Nat) (close:(wordDistance m).d x y ≤ A)
    (safe:∀u,(wordDistance m).d x u ≤ A → S u) :
    WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m R→G)) S x y := by
  obtain ⟨a,first,last,len⟩ := OrdinaryHyperbolicity.geodesic m x y
  rw [←first,←last]
  apply walk_interval m R pos S a.v 0 a.n (Nat.zero_le _)
  · intro i _ bound; apply safe; rw [←first]
    change (wordDistance m).d (a.v 0) (a.v i) ≤ A
    rw [a.iso 0 i (Nat.zero_le _) bound,Nat.sub_zero]; omega
  · intro i _ before; rw [a.iso i (i+1) (by omega) (by omega)]; omega

/-- The positive ray stays near the points kᵢ of interest. Every coset
of H is ultimately avoided. All finite lists of walls we obtain simultaneously
separate the base of the ray from the eventual ray and its nearby points. -/
theorem escaping_ray_walls (m:Marking ev) (H:Subgroup G) (w R:Nat) (pos:1 ≤ R) (seeds:List (Set G))
    (whole:∀o,¬Neighborhood m (·∈H) w o →
      (Outer (Subtype.val:RipsLetter m R→G) (Neighborhood m (·∈H) w) o:Set G)∈orbits seeds)
    (block:∀a:Arc (wordDistance m),∀i ≤ a.n,a.v i=1 →
      ¬WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m R→G))
        (fun x=>¬Neighborhood m (·∈H) w x) a.last a.first)
    (r k:Nat→G) (iso:∀i j,i ≤ j → (wordDistance m).d (r i) (r j)=j-i)
    (D:Nat) (close:∀i,(wordDistance m).d (r i) (k i) ≤ D)
    (escape:∀z:G,∃n,∀i,n ≤ i → ¬Neighborhood m (·∈H) (w+D) (z⁻¹*r i)) (q:Nat) :
    ∃walls:Finset (Set G), q ≤ walls.card ∧ ∃n,∀U∈walls,
      U∈orbits seeds ∧ r 0∉U ∧ ∀i,n ≤ i → r i∈U ∧ k i∈U := by
  classical
  let O := wordDistance m
  have translate (g x y:G) : O.d (g*x) (g*y)=O.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  induction q with
  | zero => exact ⟨∅,by simp,0,by simp⟩
  | succ q ih =>
    obtain ⟨F,card,t,old⟩ := ih
    let z := r t
    let s := fun i=>z⁻¹*r i
    obtain ⟨u,escaped⟩ := escape z
    let n := max t u
    have safe (i:Nat) (ni:n ≤ i) (v:G) (near:O.d (s i) v ≤ D) : ¬Neighborhood m (·∈H) w v := by
      rintro ⟨h,hh,within⟩
      apply escaped i (le_trans (Nat.le_max_right ..) ni)
      refine ⟨h,hh,?_⟩
      have tri := O.triangle h v (s i)
      rw [O.symm v (s i)] at tri
      change O.d h v ≤ w at within
      change O.d h (s i) ≤ w+D
      omega
    have high (i:Nat) (ni:n ≤ i) : ¬Neighborhood m (·∈H) w (s i) :=
      safe i ni _ (by rw [O.refl]; omega)
    let U₀ : Set G := Outer (Subtype.val:RipsLetter m R→G) (Neighborhood m (·∈H) w) (s n)
    let U := shifted z U₀
    have member : U∈orbits seeds := shift_orbit seeds z (whole _ (high n le_rfl))
    have steps (i j:Nat) (le:i ≤ j) : O.d (s i) (s j)=j-i := (translate ..).trans (iso i j le)
    have st : s t=1 := by change (r t)⁻¹*r t=1; group
    let a : Arc O := ⟨n,s,fun i j h _=>steps i j h⟩
    have base : r 0∉U := block a t (Nat.le_max_left ..) st
    have center : r t∉U := by
      intro hit
      have far : ¬Neighborhood m (·∈H) w (s t) := (show s t∈U₀ from hit).last
      rw [st] at far
      exact far ⟨1,H.one_mem,by change O.d 1 1 ≤ w; rw [O.refl]; omega⟩
    have fresh : U∉F := fun prev=>center ((old U prev).2.2 t le_rfl).1
    refine ⟨insert U F,by rw [Finset.card_insert_of_notMem fresh]; omega,n,?_⟩
    intro V hv
    rcases Finset.mem_insert.mp hv with rfl|prev
    · refine ⟨member,base,?_⟩
      intro i after
      have rayPath : s i∈U₀ := walk_interval m R pos _ s n i after (fun j h _=>high j h)
        (fun j _ _=>by rw [steps j (j+1) (by omega)]; omega)
      refine ⟨rayPath,rayPath.trans ?_⟩
      apply ball_walk m R pos _ (s i) (z⁻¹*k i) D _ (safe i after)
      change O.d (z⁻¹*r i) (z⁻¹*k i) ≤ D
      rw [translate]
      exact close i
    · obtain ⟨orb,base,tail⟩ := old V prev
      exact ⟨orb,base,fun i after=>tail i ((Nat.le_max_left ..).trans after)⟩

/-- No orientation stabilizer in the principal component can track a
coset-escaping ordinary ray based inside that stabilizer. -/
theorem no_fixed_escaping_ray (m:Marking ev) (H:Subgroup G) (w R:Nat) (pos:1 ≤ R) (seeds:List (Set G))
    (whole:∀o,¬Neighborhood m (·∈H) w o →
      (Outer (Subtype.val:RipsLetter m R→G) (Neighborhood m (·∈H) w) o:Set G)∈orbits seeds)
    (block:∀a:Arc (wordDistance m),∀i ≤ a.n,a.v i=1 →
      ¬WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m R→G))
        (fun x=>¬Neighborhood m (·∈H) w x) a.last a.first)
    (v:Orientation seeds) (reachable:(dualGraph seeds).Reachable (principal seeds 1) v)
    (r k:Nat→G) (base:r 0∈orientationStabilizer v) (inStab:∀i,k i∈orientationStabilizer v)
    (iso:∀i j,i ≤ j → (wordDistance m).d (r i) (r j)=j-i) (D:Nat)
    (close:∀i,(wordDistance m).d (r i) (k i) ≤ D) :
    ¬(∀z:G,∃n,∀i,n ≤ i → ¬Neighborhood m (·∈H) (w+D) (z⁻¹*r i)) := by
  intro escape
  obtain ⟨path⟩ := reachable
  obtain ⟨N,bound⟩ := stabilizer_bound v ⟨(walk_bound path).1,(walk_bound path.reverse).1⟩
  obtain ⟨F,large,n,sides⟩ := escaping_ray_walls m H w R pos seeds whole block r k iso D close escape (N+1)
  have small := bound (k n) (inStab n) (r 0) base F (fun U mem=>by
    obtain ⟨orb,base,tail⟩ := sides U mem
    exact ⟨orb,(tail n le_rfl).2,base⟩)
  omega

#print axioms no_fixed_escaping_ray
end WellNestedWordProblem.Geometry.Walls
