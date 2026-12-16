import WNGeometryBottleneck
import GroupTree

/-! The distance spheres of a (possibly infinitely valent) graph give a
rooted tree, using connected components outside successive open balls.
Bounded-geodesic-detour constants make the projection a quasi-isometry. -/
namespace WellNestedWordProblem.Geometry
namespace Layers
variable {V : Type} {E : V → V → Prop} {D : Distance V}

structure Segment (E : V → V → Prop) (D : Distance V) (x y : V) where
  pt : Nat → V
  start : pt 0 = x
  finish : pt (D.d x y) = y
  step : ∀ i, i<D.d x y → E (pt i) (pt (i+1))
  exactDist : ∀ i j, i≤j → j≤D.d x y → D.d (pt i) (pt j) = j-i

structure Graph (E : V → V → Prop) (D : Distance V) : Prop where
  reverse : ∀ x y, E x y → E y x
  unit : ∀ x y, E x y → D.d x y ≤ 1
  segments : ∀ x y, Nonempty (Segment E D x y)

def Bottleneck (E : V → V → Prop) (D : Distance V) (B : Nat) : Prop :=
  ∀ (g : Nat → V) (L m : Nat), m≤L →
    (∀ i, i<L → E (g i) (g (i+1))) →
    (∀ i j, i≤j → j≤L → D.d (g i) (g j) = j-i) →
    ¬ WalkIn E (fun v => B < D.d (g m) v) (g L) (g 0)

private theorem reverseWalk {x y : V} {A : V → Prop} (rev : ∀ x y, E x y → E y x)
    (p : WalkIn E A x y) : WalkIn E A y x := by
  induction p with
  | nil hx => exact .nil hx
  | snoc q e hz ih => exact (.snoc (.nil hz) (rev _ _ e) q.last : WalkIn E A _ _).trans ih

private theorem weaken {A B : V → Prop} {x y} (p : WalkIn E A x y)
    (h : ∀ v, A v → B v) : WalkIn E B x y := p.map id h (fun _ _ => id)

theorem piece {x y : V} (s : Segment E D x y)
    (i j : Nat) (ij : i≤j) (jl : j≤D.d x y) (A : V → Prop)
    (safe : ∀ q, i≤q → q≤j → A (s.pt q)) : WalkIn E A (s.pt i) (s.pt j) := by
  induction j with
  | zero =>
    have : i=0 := by omega
    subst i
    exact .nil (safe 0 (by omega) (by omega))
  | succ j ih =>
    by_cases earlier : i≤j
    · exact .snoc (ih earlier (by omega) (fun q hq hq' => safe q hq (by omega)))
        (s.step j (by omega)) (safe _ ij (by omega))
    · have : i=j+1 := by omega
      subst i
      exact .nil (safe _ (by omega) (by omega))

theorem along {x y : V} (s : Segment E D x y) {i : Nat} (hi : i≤D.d x y) :
    D.d x (s.pt i)=i := by simpa [s.start] using s.exactDist 0 i (Nat.zero_le _) hi

/-- Each spherical slice of one exterior component has uniformly bounded
diameter; there is no local finiteness assumption on the graph. -/
theorem shell_bound (X : Graph E D) {B : Nat} (blocked : Bottleneck E D B)
    (o x y : V) (n : Nat) (hx : D.d o x=n) (hy : D.d o y=n)
    (outside : WalkIn E (fun p => n≤D.d o p) x y) : D.d x y ≤ 4*B+2 := by
  by_cases small : n≤B+1
  · have tr := D.triangle x o y
    rw [D.symm x o,hx,hy] at tr
    omega
  obtain ⟨p⟩ := X.segments o x
  obtain ⟨q⟩ := X.segments o y
  let j := n-(B+1)
  have jl : j≤D.d o x := by dsimp [j]; omega
  have radial := along p jl
  have meet : ∃ i, i≤D.d o y ∧ D.d (p.pt j) (q.pt i)≤B := by
    apply Classical.byContradiction
    intro none
    let A := fun v : V => B < D.d (p.pt j) v
    have out : WalkIn E A x y := weaken outside (by
      intro v hv
      have tr := D.triangle o (p.pt j) v
      dsimp [A,j] at *
      omega)
    have returnPath := piece q 0 (D.d o y) (by omega) (by omega) A (by
      intro i _ hi
      exact Nat.lt_of_not_ge (fun short => none ⟨i,hi,short⟩))
    rw [q.start,q.finish] at returnPath
    have no := blocked p.pt (D.d o x) j jl p.step p.exactDist
    rw [p.finish,p.start] at no
    exact no (out.trans (reverseWalk X.reverse returnPath))
  obtain ⟨i,ih,close⟩ := meet
  have qradial := along q ih
  have pjx := p.exactDist j (D.d o x) jl (by omega)
  have qiy := q.exactDist i (D.d o y) ih (by omega)
  rw [p.finish] at pjx
  rw [q.finish] at qiy
  have radial2 := D.triangle o (q.pt i) (p.pt j)
  rw [D.symm (q.pt i) (p.pt j)] at radial2
  have first := D.triangle x (p.pt j) (q.pt i)
  rw [D.symm x (p.pt j)] at first
  have next := D.triangle x (q.pt i) y
  dsimp [j] at *
  omega

variable (X : Graph E D) (o : V)

def exterior (n : Nat) : Setoid {x : V // n≤D.d o x} where
  r u v := WalkIn E (fun z => n≤D.d o z) u.val v.val
  iseqv := ⟨fun x => .nil x.property, fun h => reverseWalk X.reverse h, fun p q => p.trans q⟩

abbrev Vertex := (n : Nat) × Quotient (exterior X o n)

def address (n : Nat) (x : V) (h : n ≤ D.d o x) : Vertex X o :=
  ⟨n,Quotient.mk _ ⟨x,h⟩⟩

def home (x : V) := address X o (D.d o x) x (Nat.le_refl _)

def parent (t : Vertex X o) : Vertex X o :=
  match t with
  | ⟨0,c⟩ => ⟨0,c⟩
  | ⟨n+1,c⟩ => ⟨n,Quotient.liftOn c
      (fun p => Quotient.mk _ (⟨p.val,by have := p.property; omega⟩ : {v // n≤D.d o v}))
      (by intro u v h; apply Quotient.sound; exact weaken (A:=fun z => n+1≤D.d o z) (B:=fun z => n≤D.d o z) h (by intro z hz; exact Nat.le_trans (Nat.le_succ _) hz))⟩

theorem parent_address (n : Nat) (x : V) (h : n+1≤D.d o x) :
    parent X o (address X o (n+1) x h) = address X o n x (by omega) := rfl

def root := address X o 0 o (Nat.zero_le _)

theorem zero_root (v : Vertex X o) (h : v.1=0) : v=root X o := by
  obtain ⟨n,c⟩ := v
  change n=0 at h
  subst n
  obtain ⟨x,rfl⟩ := Quotient.exists_rep c
  apply congrArg (Sigma.mk 0)
  apply Quotient.sound
  obtain ⟨s⟩ := X.segments x.val o
  have w := piece s 0 (D.d x.val o) (by omega) (by omega) (fun z => 0≤D.d o z)
    (fun _ _ _ => Nat.zero_le _)
  change WalkIn E (fun z => 0≤D.d o z) x.val o
  simpa only [s.start,s.finish] using w

def tree : MullerSchupp.GroupTree.Rooted (Vertex X o) where
  root := root X o
  parent := parent X o
  height := Sigma.fst
  root_zero := rfl
  zero_root := zero_root X o
  lower := by
    rintro ⟨_ | n,c⟩ notRoot
    · exact False.elim (notRoot (zero_root X o _ rfl))
    · rfl

theorem address_eq {n x y} {hx : n≤ D.d o x} {hy : n≤D.d o y}
    (p : WalkIn E (fun z => n≤D.d o z) x y) :
    address X o n x hx = address X o n y hy := congrArg (Sigma.mk n) (Quotient.sound p)

private theorem equal_home (x y : V) (h : home X o x = home X o y) :
    D.d o x=D.d o y ∧ WalkIn E (fun z => D.d o x≤D.d o z) x y := by
  have lev := congrArg Sigma.fst h
  change D.d o x=D.d o y at lev
  refine ⟨lev,?_⟩
  have address_y : address X o (D.d o x) y (Nat.le_of_eq lev) = home X o y := by
    unfold home; congr
  rw [← address_y] at h
  exact Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)

theorem home_surjective (t : Vertex X o) : ∃ x, home X o x=t := by
  obtain ⟨n,c⟩ := t
  obtain ⟨v,rfl⟩ := Quotient.exists_rep c
  obtain ⟨x,hx⟩ := v
  obtain ⟨s⟩ := X.segments o x
  have len := along s hx
  have path := piece s n (D.d o x) hx (by omega) (fun z => n≤D.d o z)
    (fun q hq ql => by rw [along s ql]; exact hq)
  rw [s.finish] at path
  refine ⟨s.pt n,?_⟩
  unfold home
  rw [show address X o (D.d o (s.pt n)) (s.pt n) (Nat.le_refl _) =
    address X o n (s.pt n) (Nat.le_of_eq len.symm) by congr]
  exact address_eq X o path

/-- Choose a vertex on the actual sphere for each exterior component. -/
noncomputable def sectionPoint (t : Vertex X o) : V := Classical.choose (home_surjective X o t)

theorem section_home (t : Vertex X o) : home X o (sectionPoint X o t)=t :=
  Classical.choose_spec (home_surjective X o t)

private theorem shell_move {B : Nat} (blocked : Bottleneck E D B) {x y : V}
    (h : home X o x=home X o y) : D.d x y≤4*B+2 := by
  obtain ⟨lev,walk⟩ := equal_home X o x y h
  exact shell_bound X blocked o x y _ rfl lev.symm walk

private theorem address_home (x : V) (n : Nat) (eq : D.d o x=n) :
    address X o n x (Nat.le_of_eq eq.symm) = home X o x := by subst n; rfl

private theorem layer_parent {x y : V} (step : E x y) (up : D.d o y=D.d o x+1) :
    parent X o (home X o y) = home X o x := by
  rw [←address_home X o y (D.d o x+1) up,parent_address]
  exact address_eq X o (.snoc (.nil (by omega)) (X.reverse _ _ step) (by omega))

theorem home_edge {x y : V} (step : E x y) :
    home X o x=home X o y ∨ (tree X o).Adj (home X o x) (home X o y) := by
  have forward := D.triangle o x y
  have back := D.triangle o y x
  have near := X.unit _ _ step
  rw [D.symm y x] at back
  rcases Nat.lt_trichotomy (D.d o x) (D.d o y) with down | same | up
  · right; right
    refine ⟨?_,layer_parent X o step (by omega)⟩
    intro h
    have := congrArg Sigma.fst h
    change D.d o y=0 at this
    omega
  · left
    rw [←address_home X o y _ same.symm]
    exact address_eq X o (.snoc (.nil (by omega)) step (by omega))
  · right; left
    refine ⟨?_,layer_parent X o (X.reverse _ _ step) (by omega)⟩
    intro h
    have := congrArg Sigma.fst h
    change D.d o x=0 at this
    omega

private theorem section_edge {B : Nat} (blocked : Bottleneck E D B) {u v : Vertex X o}
    (step : (tree X o).Adj u v) : D.d (sectionPoint X o u) (sectionPoint X o v) ≤ 4*B+3 := by
  have one {t : Vertex X o} (notRoot : t≠root X o) :
      D.d (sectionPoint X o t) (sectionPoint X o (parent X o t)) ≤ 4*B+3 := by
    let x := sectionPoint X o t
    have rep : home X o x=t := section_home X o t
    let n := D.d o x
    have pos : 0<n := by
      apply Classical.byContradiction
      intro zero
      apply notRoot
      apply zero_root
      rw [←rep]
      change n=0
      omega
    obtain ⟨s⟩ := X.segments o x
    have near := s.exactDist (n-1) n (by omega) (Nat.le_refl _)
    change D.d (s.pt (n-1)) (s.pt (D.d o x)) = _ at near
    rw [s.finish] at near
    have xy := s.step (n-1) (by dsimp [n] at *; omega)
    rw [show n-1+1=n by omega] at xy
    change E _ (s.pt (D.d o x)) at xy
    rw [s.finish] at xy
    have lo := along s (i:=n-1) (by dsimp [n]; omega)
    have move := layer_parent X o xy (by rw [lo]; dsimp [n] at *; omega)
    rw [rep] at move
    have diameter := shell_move X o blocked (move.symm.trans (section_home X o _).symm)
    have tr := D.triangle x (s.pt (n-1)) (sectionPoint X o (parent X o t))
    rw [D.symm x (s.pt _)] at tr
    change D.d x _ ≤ _; omega
  rcases step with ⟨pos,p⟩ | ⟨pos,p⟩
  · rw [←p]; exact one pos
  · rw [←p,D.symm]; exact one pos

/-- A graph quasi-isometry in edge form. The section is a coarse inverse;
the projection takes each edge to an edge or a point and the section takes
each tree edge to a uniformly bounded geodesic segment. -/
theorem quasi_tree_of_marked_polygons (X : Graph E D) (o : V) {O : V → V → Prop} {a b k K C : Nat}
    (law : MarkedPolygonLaw O D a b k K) (expansion : EdgeExpansion O E D C) :
    ∃ (T : Type) (t : MullerSchupp.GroupTree.Rooted T) (f : V → T) (s : T → V) (M : Nat),
      (∀ u, f (s u)=u) ∧ (∀ v, D.d v (s (f v))≤M) ∧
      (∀ x y, E x y → f x=f y ∨ t.Adj (f x) (f y)) ∧
      (∀ u v, t.Adj u v → D.d (s u) (s v) ≤ M) := by
  obtain ⟨B,blocked⟩ := bottleneck_of_endpoint_matching law expansion
  refine ⟨Vertex X o,tree X o,home X o,sectionPoint X o,4*B+3,section_home X o,?_,?_,?_⟩
  · intro v
    have small := shell_move X o blocked (section_home X o (home X o v)).symm
    omega
  · exact fun x y e => home_edge X o e
  · exact fun u v e => section_edge X o blocked e

#print axioms quasi_tree_of_marked_polygons
end Layers
end WellNestedWordProblem.Geometry
