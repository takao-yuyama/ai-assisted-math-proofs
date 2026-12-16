import NestedWallTree
import PathGrowth

/-! The left group action on a tree of nested walls, its orbits, and the
properness criterion for finite stabilizers. No action on the origin-based
exterior-component decomposition is assumed. -/
namespace MullerSchupp.NestedWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
variable {G W : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

structure Invariant (S : System G W) : Prop where
  origin : S.origin=𝟙
  shift : ∀ g w, ∃ v, ∀ x, S.side v x=(S.side w (g ⋆ x) ^^ S.side w g)
  finiteAt : ∀ x, FiniteSupport (fun w => S.side w x)

variable {S : System G W} (I : Invariant S)

noncomputable def pull (g : G) (w : W) := Classical.choose (I.shift g w)

theorem pull_side (g : G) (w : W) (x : G) :
    S.side (pull I g w) x=(S.side w (g ⋆ x) ^^ S.side w g) := Classical.choose_spec (I.shift g w) x

theorem xor_cancel (a b : Bool) : ((a ^^ b) ^^ b)=a := by cases a <;> cases b <;> rfl

theorem xor_cross (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by cases a <;> cases b <;> cases c <;> rfl

theorem pull_one (w : W) : pull I 𝟙 w=w := by
  apply S.ext; intro x; rw [pull_side,GroupLaw.one_mul,← I.origin,S.zero]; simp

theorem pull_mul (g h : G) (w : W) : pull I (g ⋆ h) w=pull I h (pull I g w) := by
  apply S.ext; intro x; simp only [pull_side,GroupLaw.assoc]
  exact (xor_cross _ _ _).symm

theorem pull_restore (g : G) (w : W) : pull I (ι g) (pull I g w)=w := by
  rw [← pull_mul,GroupLaw.mul_inv,pull_one]

theorem pull_restore' (g : G) (w : W) : pull I g (pull I (ι g) w)=w := by
  rw [← pull_mul,GroupLaw.inv_mul,pull_one]

theorem pull_inj (g : G) {u v : W} (eq : pull I g u=pull I g v) : u=v := by
  simpa only [pull_restore] using congrArg (pull I (ι g)) eq

noncomputable def move (g : G) (p : Vertex S) : Vertex S where
  ori w := p.ori (pull I g w) ^^ S.side w g
  consistent u v := by
    obtain ⟨x,one,two⟩ := p.consistent (pull I g u) (pull I g v)
    refine ⟨g ⋆ x,?_,?_⟩
    · dsimp only; rw [← one,pull_side,xor_cancel]
    · dsimp only; rw [← two,pull_side,xor_cancel]
  finite := by
    obtain ⟨ws,atG⟩ := I.finiteAt g
    obtain ⟨vs,atP⟩ := p.finite
    refine ⟨ws++vs.map (pull I (ι g)),?_⟩; intro w hw
    change (p.ori (pull I g w) ^^ S.side w g)=true at hw
    cases face : S.side w g with
    | true => exact List.mem_append_left _ (atG w face)
    | false =>
      rw [face,Bool.xor_false] at hw
      exact List.mem_append_right _ (List.mem_map.mpr ⟨pull I g w,atP _ hw,pull_restore I g w⟩)

theorem move_one (p : Vertex S) : move I 𝟙 p=p := by
  apply Vertex.ext; intro w; change (p.ori (pull I 𝟙 w) ^^ S.side w 𝟙)=p.ori w
  rw [pull_one,← I.origin,S.zero,Bool.xor_false]

theorem move_mul (g h : G) (p : Vertex S) : move I (g ⋆ h) p=move I g (move I h p) := by
  apply Vertex.ext; intro w
  change (p.ori (pull I (g ⋆ h) w) ^^ S.side w (g ⋆ h)) =
    ((p.ori (pull I h (pull I g w)) ^^ S.side (pull I g w) h) ^^ S.side w g)
  rw [pull_mul,pull_side,Bool.xor_assoc,xor_cancel]

def FlipsAt {X : Type} (S : System X W) (p q : Vertex S) (w : W) :=
  p.ori w≠q.ori w ∧ ∀ v, v≠w → p.ori v=q.ori v

theorem moved_flip (g : G) {p q : Vertex S} {w : W} (edge : FlipsAt S p q w) :
    FlipsAt S (move I g p) (move I g q) (pull I (ι g) w) := by
  constructor
  · change (p.ori _ ^^ _) ≠ (q.ori _ ^^ _)
    rw [pull_restore']
    intro eq
    have undo := congrArg (fun a => a ^^ S.side (pull I (ι g) w) g) eq
    exact edge.1 (by simpa only [xor_cancel] using undo)
  · intro v different
    have ne : pull I g v≠w := fun eq => different (by rw [← eq,pull_restore])
    change (p.ori _ ^^ _)=(q.ori _ ^^ _)
    rw [edge.2 _ ne]

noncomputable def action : MullerSchupp.GroupTree.Action G (Vertex S) (tree S) where
  act := move I
  unit := move_one I
  mul := move_mul I
  edge g {p q} edge := by
    obtain ⟨w,hw⟩ := (flip_iff S p q).mpr edge
    exact (flip_iff S _ _).mp ⟨_,moved_flip I g hw⟩

theorem no_four {X : Type} (S : System X W) {u v : W} (_different : u≠v)
    (all : ∀ a b : Bool, ∃ x, S.side u x=a ∧ S.side v x=b) : False := by
  rcases S.nested u v (all true true) with uv | vu
  · obtain ⟨x,yes,no⟩ := all true false; have both := uv _ yes; rw [no] at both; contradiction
  · obtain ⟨x,no,yes⟩ := all false true; have both := vu _ yes; rw [no] at both; contradiction

theorem flip_corners {X : Type} (S : System X W) {u v : W} (vu : v≠u) {p q : Vertex S}
    (edge : FlipsAt S p q u) (a : Bool) : ∃ x, S.side u x=a ∧ S.side v x=p.ori v := by
  by_cases eq : p.ori u=a
  · obtain ⟨x,one,two⟩ := p.consistent u v; exact ⟨x,one.trans eq,two⟩
  · have other : q.ori u=a := by cases pu : p.ori u <;> cases qu : q.ori u <;> cases a <;> simp_all [FlipsAt]
    obtain ⟨x,one,two⟩ := q.consistent u v
    exact ⟨x,one.trans other,two.trans (edge.2 v vu).symm⟩

/-- One wall is dual to at most one unoriented tree edge. -/
theorem edge_unique {X : Type} (S : System X W) {w : W} {p q a b : Vertex S}
    (e : FlipsAt S p q w) (f : FlipsAt S a b w) : p=a ∨ p=b := by
  have same (v : W) (ne : v≠w) : p.ori v=a.ori v := by
    by_cases equal : p.ori v=a.ori v
    · exact equal
    · apply False.elim; apply no_four S (Ne.symm ne)
      intro k l
      by_cases hit : p.ori v=l
      · obtain ⟨x,one,two⟩ := flip_corners S ne e k; exact ⟨x,one,two.trans hit⟩
      · have other : a.ori v=l := by cases pv : p.ori v <;> cases av : a.ori v <;> cases l <;> simp_all
        obtain ⟨x,one,two⟩ := flip_corners S ne f k; exact ⟨x,one,two.trans other⟩
  by_cases wSame : p.ori w=a.ori w
  · apply Or.inl; apply Vertex.ext; intro v; by_cases ve : v=w
    · subst v; exact wSame
    · exact same v ve
  · have diff : p.ori w=b.ori w := by cases p0 : p.ori w <;> cases a0 : a.ori w <;> cases b0 : b.ori w <;> simp_all [FlipsAt]
    apply Or.inr; apply Vertex.ext; intro v; by_cases ve : v=w
    · subst v; exact diff
    · exact (same v ve).trans (f.2 v ve)

def WallOrbits := ∃ ws : List W, ∀ u, ∃ w ∈ ws, ∃ g : G, pull I g u=w

theorem finite_orbits (finite : WallOrbits I) : MullerSchupp.GroupTree.FiniteOrbits (action I) := by
  classical
  obtain ⟨ws,orbits⟩ := finite
  let hasEdge (w : W) := ∃ pq : Vertex S × Vertex S, FlipsAt S pq.1 pq.2 w
  let ends (w : W) := if h : hasEdge w then [((Classical.choose h).1),((Classical.choose h).2)] else []
  refine ⟨origin S :: ws.flatMap ends,?_⟩
  intro p; by_cases root : p=origin S
  · exact ⟨origin S,by simp,𝟙,(move_one I _).trans root.symm⟩
  obtain ⟨u,pu,qu,other⟩ := parent_down S root
  have first : FlipsAt S p (parent S p) u := ⟨by simp [pu,qu],other⟩
  obtain ⟨w,hw,g,eq⟩ := orbits u
  have flipped := moved_flip I (ι g) first
  rw [MullerSchupp.PathGrowth.inv_invol,eq] at flipped
  have existsEdge : hasEdge w := ⟨⟨_,_⟩,flipped⟩
  obtain left | right := edge_unique S flipped (Classical.choose_spec existsEdge)
  · refine ⟨(Classical.choose existsEdge).1,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w,hw,by simp [ends,existsEdge]⟩),g,?_⟩
    change move I g _=p; rw [← left,← move_mul,GroupLaw.mul_inv,move_one]
  · refine ⟨(Classical.choose existsEdge).2,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w,hw,by simp [ends,existsEdge]⟩),g,?_⟩
    change move I g _=p; rw [← right,← move_mul,GroupLaw.mul_inv,move_one]

def atPoint (x : G) : Vertex S := ⟨fun w => S.side w x,fun _ _ => ⟨x,rfl,rfl⟩,I.finiteAt x⟩

/-- Finitely many group elements lie at bounded wall-distance from the origin. -/
def ProperWalls := ∀ R, ∃ gs : List G, ∀ g, depth S (atPoint I g)≤R → g ∈ gs

theorem finite_stabilizers (proper : ProperWalls I) : MullerSchupp.GroupTree.FiniteStabilizers (action I) := by
  intro p
  obtain ⟨gs,bounded⟩ := proper (2*depth S p)
  refine ⟨gs,?_⟩; intro g fixed
  change move I g p=p at fixed
  apply bounded
  let xs := support S p
  have covered : support S (atPoint I g) ⊆ xs++xs.map (pull I (ι g)) := by
    intro w hw
    have positive : S.side w g=true := ((support_spec S (atPoint I g)).2 w).mp hw
    have same := congrArg (fun v : Vertex S => v.ori w) fixed
    change (p.ori (pull I g w) ^^ S.side w g)=p.ori w at same
    rw [positive] at same
    cases value : p.ori w with
    | true => exact List.mem_append_left _ (((support_spec S p).2 _).mpr value)
    | false =>
      have shifted : p.ori (pull I g w)=true := by cases h : p.ori (pull I g w) <;> simp_all
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,((support_spec S p).2 _).mpr shifted,pull_restore I g w⟩)
  have cap := (support_spec S (atPoint I g)).1.length_le_of_subset covered
  simp only [List.length_append,List.length_map] at cap
  change (support S (atPoint I g)).length≤2*xs.length
  omega

end MullerSchupp.NestedWallTree
