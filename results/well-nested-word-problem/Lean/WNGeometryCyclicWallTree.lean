import WNGeometryDeepVotes
import WNGeometryMultibandHalfspaces
import NestedWallAction

/-! A single compatible orbit of two-sided cuts with finite separation
gives an actual action on the tree of nested walls. Its edge labels
are the normalized translates, with repeated translates identified. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.RayBoundary
open Set MullerSchupp.NestedWallTree
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G]

private theorem comp_sym {X:Type} {S T:Set X} (h:Compatible S T) : Compatible T S := by
  rcases h with e|e|e|e
  · exact Or.inl e.symm
  · exact Or.inr (Or.inr (Or.inl e))
  · exact Or.inr (Or.inl e)
  · exact Or.inr (Or.inr (Or.inr ((union_comm T S).trans e)))

private theorem comp_compl {X:Type} {S T:Set X} (h:Compatible S T) : Compatible Sᶜ T := by
  classical
  rcases h with e|e|e|e
  · exact Or.inr (Or.inr (Or.inl (fun x t s=>Set.disjoint_left.mp e s t)))
  · right; right; right; apply eq_univ_of_forall; intro x; by_cases mem:x∈S
    · exact Or.inr (e mem)
    · exact Or.inl mem
  · exact Or.inl (Set.disjoint_left.mpr (fun x ns t=>ns (e t)))
  · right; left; intro x ns; exact (show x∈S∪T from e ▸ mem_univ x).resolve_left ns

theorem comp_preimage {X Y:Type} {S T:Set Y} (h:Compatible S T) (f:X→Y) :
    Compatible (f ⁻¹' S) (f ⁻¹' T) := by
  rcases h with e|e|e|e
  · exact Or.inl (Set.disjoint_left.mpr (fun _ a b=>Set.disjoint_left.mp e a b))
  · exact Or.inr (Or.inl (preimage_mono e))
  · exact Or.inr (Or.inr (Or.inl (preimage_mono e)))
  · right; right; right; rw [←preimage_union,e,preimage_univ]

def flip (f:G→Bool) (g x:G) := f (g*x) ^^ f g

def Wall (f:G→Bool) := {u:G→Bool // ∃g:G, u=flip f g}

def atWall (f:G→Bool) (g:G) : Wall f := ⟨flip f g,g,rfl⟩

private theorem raw_set (f:G→Bool) (g:G) : {x | flip f g x=true} =
    if f g then {x | f (g*x)=true}ᶜ else {x | f (g*x)=true} := by
  cases h:f g <;> ext x <;> simp [flip,h]

private theorem normalized_compatible {f:G→Bool}
    (raw:∀g h:G,Compatible {x:G | f (g*x)=true} {x:G | f (h*x)=true}) (g h:G) :
    Compatible {x:G | flip f g x=true} {x:G | flip f h x=true} := by
  rw [raw_set,raw_set]; have eq:=raw g h; cases f g <;> cases f h <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · exact eq
  · exact comp_sym (comp_compl (comp_sym eq))
  · exact comp_compl eq
  · exact comp_compl (comp_sym (comp_compl (comp_sym eq)))

def system (f:G→Bool) (raw:∀g h:G,Compatible {x:G | f (g*x)=true} {x:G | f (h*x)=true}) :
    System G (Wall f) where
  origin := 1
  side w := w.val
  zero := by rintro ⟨w,g,rfl⟩; simp [flip]
  ext := fun e=>Subtype.ext (funext e)
  nested := by
    rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ ⟨x,xg,xh⟩
    rcases normalized_compatible raw g h with d|s|s|all
    · exact False.elim (Set.disjoint_left.mp d xg xh)
    · exact Or.inl (fun _ hg=>s hg)
    · exact Or.inr (fun _ hh=>s hh)
    · have base : (1:G)∈{y | flip f g y=true}∪{y | flip f h y=true} := all ▸ mem_univ _
      simp [flip] at base

theorem shift (f:G→Bool) (g h x:G) : flip f (g*h) x=(flip f g (h*x) ^^ flip f g h) := by
  simp only [flip,mul_assoc]; cases f (g*(h*x)) <;> cases f (g*h) <;> cases f g <;> rfl

private theorem lifted {f:G→Bool} {h:G} (stable:∀k:Int,∀x:G,f (h^k*x)=f x) {g u:G}
    (eq:Schreier.vertex h g=Schreier.vertex h u) : flip f g=flip f u := by
  obtain ⟨k,rfl⟩ := (Schreier.same_coset h _ _).mp eq
  funext x; simp [flip,mul_assoc,stable]

theorem invariant (f:G→Bool) {h:G} (stable:∀k:Int,∀x:G,f (h^k*x)=f x)
    (raw:∀g u:G,Compatible {x:G | f (g*x)=true} {x:G | f (u*x)=true})
    {T:Type} {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev)
    (small:∀x:G,{v:Schreier.Vertex h | flip f (Schreier.normal m h v) x=true}.Finite) :
    Invariant (system f raw) where
  origin := rfl
  shift := by rintro a ⟨_,g,rfl⟩; exact ⟨atWall f (g*a),shift f g a⟩
  finiteAt := by
    intro x; classical
    let list := (small x).toFinset.toList
    refine ⟨list.map (fun v=>atWall f (Schreier.normal m h v)),?_⟩
    rintro ⟨_,g,rfl⟩ lives
    let v:=Schreier.vertex h g
    have same := lifted stable (Schreier.normal_coset m h v)
    have inL : v∈list := Finset.mem_toList.mpr ((small x).mem_toFinset.mpr (show flip f (Schreier.normal m h v) x=true from same ▸ lives))
    exact List.mem_map.mpr ⟨v,inL,Subtype.ext same⟩

#print axioms invariant
end WellNestedWordProblem.Geometry.CyclicWallTree
