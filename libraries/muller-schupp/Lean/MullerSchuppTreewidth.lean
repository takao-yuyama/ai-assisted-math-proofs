import MullerSchuppLayers

/-! A rooted tree decomposition, with uniformly finite bags, of the actual
Cayley graph. The tree is the tower of exterior components. Unlike the
invariant structure tree in Diekert–Weiß §5, this tree uses an origin. -/
namespace MullerSchupp.Treewidth

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry MullerSchupp.Layers
open MullerSchupp.GrammarDifferences (read)
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

/-- A parent presentation of a rooted tree. Heights strictly decrease to the
unique root. The support of each graph vertex is a star in this tree, a
stronger running-intersection condition than connected support. -/
structure Decomposition (adj : G → G → Prop) where
  Nodes : Type
  root : Nodes
  parent : Nodes → Nodes
  depth : Nodes → Nat
  atZero : ∀ v, depth v=0 ↔ v=root
  rootParent : parent root=root
  lower : ∀ v, v≠root → depth (parent v)+1=depth v
  bag : Nodes → G → Prop
  home : G → Nodes
  present : ∀ x, bag (home x) x
  edge : ∀ {x y}, adj x y → ∃ v, bag v x ∧ bag v y
  running : ∀ {v x}, bag v x → v=home x ∨ parent v=home x
  uniform : ∃ M, ∀ v, ∃ xs : List G, xs.length ≤ M ∧ ∀ x, bag v x → x ∈ xs

def exteriorSetoid (m : Marking ev) (n : Nat) : Setoid {g : G // n≤m.norm.len g} where
  r x y := Reach m n x.val y.val
  iseqv := ⟨fun x => .stay x.val x.property,fun path => path.reverse,fun first second => first.trans second⟩

abbrev Component (m : Marking ev) (n : Nat) := Quotient (exteriorSetoid m n)
abbrev Vertex (m : Marking ev) := (n : Nat) × Component m n

def address (m : Marking ev) (n : Nat) (x : G) (above : n≤m.norm.len x) : Vertex m :=
  ⟨n,Quotient.mk _ ⟨x,above⟩⟩

noncomputable def home (m : Marking ev) (x : G) := address m (m.norm.len x) x (Nat.le_refl _)

def parentComponent (m : Marking ev) (n : Nat) (v : Component m (n+1)) : Component m n :=
  Quotient.liftOn v (fun x => Quotient.mk _ (⟨x.val,by have := x.property; omega⟩ : {g : G // n≤m.norm.len g})) (by
    intro x y same; apply Quotient.sound; exact Reach.lower same (by omega))

def parent (m : Marking ev) (v : Vertex m) : Vertex m :=
  match v with
  | ⟨0,c⟩ => ⟨0,c⟩
  | ⟨n+1,c⟩ => ⟨n,parentComponent m n c⟩

theorem parent_address (m : Marking ev) (n : Nat) (x : G) (above : n+1≤m.norm.len x) :
    parent m (address m (n+1) x above)=address m n x (by omega) := rfl

def root (m : Marking ev) := address m 0 𝟙 (Nat.zero_le _)

theorem zero_root (m : Marking ev) (v : Vertex m) : v.1=0 ↔ v=root m := by
  constructor
  · obtain ⟨n,c⟩ := v
    intro eq; change n=0 at eq; subst n
    obtain ⟨x,rfl⟩ := Quotient.exists_rep c
    apply congrArg (Sigma.mk 0)
    exact Quotient.sound (Reach.zero m x.val 𝟙)
  · rintro rfl; rfl

theorem parent_depth (m : Marking ev) (v : Vertex m) (notRoot : v≠root m) :
    (parent m v).1+1=v.1 := by
  obtain ⟨n,c⟩ := v
  cases n with
  | zero => exact False.elim (notRoot ((zero_root m _).mp rfl))
  | succ n => rfl

theorem address_eq (m : Marking ev) {n x y} {hx : n≤m.norm.len x} {hy : n≤m.norm.len y} (path : Reach m n x y) :
    address m n x hx=address m n y hy := congrArg (Sigma.mk n) (Quotient.sound path)

theorem reach_of_address {m : Marking ev} {n x y} {hx : n≤m.norm.len x} {hy : n≤m.norm.len y}
    (eq : address m n x hx=address m n y hy) : Reach m n x y :=
  Quotient.exact (eq_of_heq (Sigma.mk.inj eq).2)

theorem address_home {m : Marking ev} {x : G} {n : Nat} (eq : m.norm.len x=n) :
    address m n x (by omega)=home m x := by subst n; rfl

theorem home_reach {m : Marking ev} {x y : G} (eq : home m x=home m y) :
    m.norm.len y=m.norm.len x ∧ Reach m (m.norm.len x) x y := by
  have same := (congrArg Sigma.fst eq).symm
  change m.norm.len y=m.norm.len x at same
  refine ⟨same,?_⟩
  apply reach_of_address (hx := Nat.le_refl _) (hy := Nat.le_of_eq same.symm)
  rw [address_home same]; exact eq

def bag (m : Marking ev) (v : Vertex m) (x : G) := v=home m x ∨ parent m v=home m x

theorem edge_size (m : Marking ev) {x y : G} (edge : Edge ev x y) : m.norm.len y≤m.norm.len x+1 := by
  obtain ⟨a,rfl⟩ := edge
  have unary : m.norm.len (ev a)≤1 := by simpa [MullerSchupp.GrammarDifferences.read] using m.read_le [a]
  have bound := m.norm.mult x (ev a); omega

theorem adjacent_parent (m : Marking ev) {x y : G} (edge : Edge ev x y) (up : m.norm.len y=m.norm.len x+1) :
    parent m (home m y)=home m x := by
  let n := m.norm.len x
  change m.norm.len y=n+1 at up
  rw [← address_home up,parent_address]
  exact address_eq m (.step (.stay y (by omega)) (edge.reverse m) (Nat.le_refl n))

theorem covers_edge (m : Marking ev) {x y : G} (edge : Edge ev x y) : ∃ v, bag m v x ∧ bag m v y := by
  have up := edge_size m edge
  have down := edge_size m (edge.reverse m)
  by_cases level : m.norm.len y=m.norm.len x
  · have same : home m x=home m y := by
      rw [← address_home level]
      exact address_eq m (.step (.stay x (Nat.le_refl _)) edge (Nat.le_of_eq level.symm))
    exact ⟨home m x,Or.inl rfl,Or.inl same⟩
  · by_cases order : m.norm.len x<m.norm.len y
    · exact ⟨home m y,Or.inr (adjacent_parent m edge (by omega)),Or.inl rfl⟩
    · exact ⟨home m x,Or.inl rfl,Or.inr (adjacent_parent m (edge.reverse m) (by omega))⟩

def finiteBall (m : Marking ev) (x : G) (K : Nat) : List G :=
  (ballWords m.letters K).map fun w => x ⋆ read ev w

theorem contains_ball (m : Marking ev) (x y : G) (K : Nat) (small : dist m.norm x y≤K) : y ∈ finiteBall m x K := by
  obtain ⟨w,eq,size⟩ := m.shortest (ι x ⋆ y)
  exact List.mem_map.mpr ⟨w,ball_contains m.letters m.all _ (Nat.le_trans (Nat.le_of_eq size) small),by simp [eq,MullerSchupp.PathGrowth.inv_left']⟩

theorem uniform_shell (m : Marking ev) {K : Nat} (triads : Triads m K) (v : Vertex m) :
    ∃ xs : List G, xs.length ≤ (ballWords m.letters (3*K)).length ∧ ∀ x, v=home m x → x ∈ xs := by
  classical
  by_cases meet : ∃ g, v=home m g
  · obtain ⟨g,rfl⟩ := meet
    refine ⟨finiteBall m g (3*K),by simp [finiteBall],?_⟩
    intro x same
    obtain ⟨equal,path⟩ := home_reach same
    exact contains_ball m g x _ (shell_diameter m triads rfl equal path)
  · exact ⟨[],by simp,fun x impossible => False.elim (meet ⟨x,impossible⟩)⟩

/-- A direct finite-width tree decomposition of the Cayley graph of a group
with context-free word problem, in its given finite symmetric marking. -/
theorem finite_treewidth (m : Marking ev) (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙)) :
    Nonempty (Decomposition (Edge ev)) := by
  obtain ⟨K,triads⟩ := cfl_triads m cfl
  refine ⟨⟨Vertex m, root m,parent m,Sigma.fst, zero_root m,rfl,parent_depth m,
    bag m,home m,fun _ => Or.inl rfl,fun e => covers_edge m e,fun e => e,?_⟩⟩
  refine ⟨2*(ballWords m.letters (3*K)).length,?_⟩; intro v
  obtain ⟨a,short,first⟩ := uniform_shell m triads v
  obtain ⟨b,tiny,second⟩ := uniform_shell m triads (parent m v)
  refine ⟨a++b,by simp only [List.length_append]; omega,?_⟩
  intro x belongs; rcases belongs with own | above
  · exact List.mem_append_left _ (first x own)
  · exact List.mem_append_right _ (second x above)

end MullerSchupp.Treewidth
