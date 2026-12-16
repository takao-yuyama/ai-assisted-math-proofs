import FiniteTightCuts
import NestedWallAction
import MullerSchuppTreewidth

/-! A translation-invariant nested selection of bounded tight Cayley cuts
has finitely many wall orbits and separates any fixed vertex pair by only
finitely many walls. The optimal-cut selection remains a geometric input. -/
namespace MullerSchupp.CayleyCutWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry MullerSchupp.Layers MullerSchupp.NestedWallTree MullerSchupp.FiniteTightCuts
open MullerSchupp.GrammarDifferences (read)
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

structure Chosen (ev : T → G) (k : Nat) where
  member : (G → Bool) → Prop
  normalized : ∀ {f}, member f → f 𝟙=false
  nontrivial : ∀ {f}, member f → ∃ x, f x=true
  tight : ∀ {f}, member f → Tight (Edge ev) f
  boundary : ∀ {f}, member f → BoundaryBound (Edge ev) k f
  shift : ∀ g {f}, member f → member (fun x => f (g ⋆ x) ^^ f g)
  laminar : ∀ {f h}, member f → member h → (∃ x, f x=true ∧ h x=true) →
    (∀ x, f x=true → h x=true) ∨ (∀ x, h x=true → f x=true)

variable {k : Nat} (C : Chosen ev k)

abbrev Wall := {f : G → Bool // C.member f}

def system : System G (Wall C) where
  origin := 𝟙
  side w := w.val
  zero w := C.normalized w.property
  ext same := Subtype.ext (funext same)
  nested u v both := C.laminar u.property v.property both

noncomputable def pack (f : G → Bool) : List (Wall C) := by
  classical
  exact if yes : C.member f then [⟨f,yes⟩] else []

theorem pack_self (w : Wall C) : w ∈ pack C w.val := by
  classical
  simp [pack,w.property]

theorem finite_point (x : G) : FiniteSupport (fun w : Wall C => w.val x) := by
  obtain ⟨fs,all⟩ := list_separators (Edge ev) 𝟙 x k
  refine ⟨fs.flatMap (pack C),?_⟩
  intro w hx
  exact List.mem_flatMap.mpr ⟨w.val,all _ (C.tight w.property) (C.boundary w.property)
    (C.normalized w.property) hx,pack_self C w⟩

theorem invariant : Invariant (system C) where
  origin := rfl
  finiteAt x := finite_point C x
  shift g w := ⟨⟨_,C.shift g w.property⟩,fun _ => rfl⟩

theorem crosses_somewhere (m : Marking ev) (w : Wall C) :
    ∃ g a, w.val g=false ∧ w.val (g ⋆ ev a)=true := by
  have firstRise (g : G) (word : List T) (off : w.val g=false) (on : w.val (g ⋆ read ev word)=true) :
      ∃ b a, w.val b=false ∧ w.val (b ⋆ ev a)=true := by
    induction word generalizing g with
    | nil => simp [off] at on
    | cons a word ih =>
      cases next : w.val (g ⋆ ev a) with
      | true => exact ⟨g,a,off,next⟩
      | false => exact ih _ next (by simpa only [MullerSchupp.GrammarDifferences.read,GroupLaw.assoc] using on)
  obtain ⟨x,on⟩ := C.nontrivial w.property; obtain ⟨u,rfl⟩ := m.generates x
  exact firstRise 𝟙 u (C.normalized w.property) (by simpa using on)

theorem cofinite (m : Marking ev) : WallOrbits (invariant C) := by
  classical
  let candidates (a : T) := Classical.choose (finite_point C (ev a))
  refine ⟨m.letters.flatMap candidates,?_⟩
  intro w; obtain ⟨g,a,off,on⟩ := crosses_somewhere C m w
  let transformed := pull (invariant C) g w
  have atGen : (system C).side transformed (ev a)=true := by
    rw [pull_side]; change (w.val (g ⋆ ev a) ^^ w.val g)=true; rw [off,on]; rfl
  have member : transformed ∈ candidates a := Classical.choose_spec (finite_point C (ev a)) _ atGen
  exact ⟨transformed,List.mem_flatMap.mpr ⟨a,m.all a,member⟩,g,rfl⟩

theorem finite_action_orbits (m : Marking ev) : MullerSchupp.GroupTree.FiniteOrbits (action (invariant C)) :=
  finite_orbits _ (cofinite C m)

/-- A zero-dimensional wall edge stabilizer is finite as soon as the wall's
edge boundary is finite, independently of local finiteness of the tree. -/
theorem finite_wall_stabilizer (m : Marking ev) (w : Wall C) :
    ∃ gs : List G, ∀ g, pull (invariant C) g w=w → g ∈ gs := by
  obtain ⟨x,a,off,on⟩ := crosses_somewhere C m w
  obtain ⟨bs,_,all⟩ := C.boundary w.property
  refine ⟨bs.map (fun e => e.1 ⋆ ι x),?_⟩
  intro g fixed
  have transformed (y : G) : w.val y=(w.val (g ⋆ y) ^^ w.val g) := by
    have eq := pull_side (invariant C) g w y; rw [fixed] at eq; exact eq
  have crossing : w.val (g ⋆ x)≠w.val ((g ⋆ x) ⋆ ev a) := by
    intro same; have c := transformed x; have d := transformed (x ⋆ ev a)
    rw [GroupLaw.assoc] at same
    rw [same,off] at c; rw [on] at d; exact Bool.noConfusion (c.trans d.symm)
  have hit := all (g ⋆ x,(g ⋆ x) ⋆ ev a) ⟨a,rfl⟩ crossing
  exact List.mem_map.mpr ⟨_,hit,by simp [GroupLaw.assoc]⟩

end MullerSchupp.CayleyCutWalls
