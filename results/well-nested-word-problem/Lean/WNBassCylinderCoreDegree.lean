import WNBassCylinderCore
namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.VirtuallyFreeWords
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}
variable (live:LiveEdges a) (cyclic:CyclicEdges a) (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
local notation "A" => cylinderAction live cyclic m wp
local notation "D" => Cylinders.tree t (direction live)
variable (v:V) (branch:¬Pruning.Terminal (Cylinders.tree t (direction live)) (.inl v))
local notation "B" => trimmedAction live cyclic m wp v branch
local notation "C" => coreAction live cyclic m wp v branch
abbrev CoreNode:={x:keepOld live // keepCenter live v branch x}
variable (x y:CoreNode live v branch)
theorem core_adj : (core live v branch).Adj x y ↔ (D).Adj x.val.val y.val.val :=
  (Pruning.adj _ _ _ x y).trans (Pruning.adj _ _ _ x.val y.val)
theorem core_moved (g:G):((C).act g x).val.val=(A).act g x.val.val:=rfl
theorem core_fix : Fix C x=Fix A x.val.val:=by
  ext g
  exact ⟨fun eq=>congrArg (fun s:CoreNode live v branch=>s.val.val) eq,
    fun eq=>Subtype.ext (Subtype.ext eq)⟩

theorem core_stars {x:CoreNode live v branch} {c:Center t (direction live)} (hc:x.val.val=.inr c) :
    ∃p q:CoreNode live v branch,p≠q ∧ (core live v branch).Adj x p ∧ (core live v branch).Adj x q:=by
  have nt:¬Pruning.Terminal (trimmed live v branch) x.val:=by
    have h:=x.property
    simpa only [keepCenter,hc] using h
  obtain ⟨p,q,ne,hp,hq⟩:=Pruning.branch x.val nt
  have kept (y:keepOld live) (hy:(trimmed live v branch).Adj x.val y):keepCenter live v branch y:=by
    have e: (D).Adj x.val.val y.val:=(Pruning.adj _ _ _ ..).mp hy
    rw [hc] at e
    obtain ⟨_,_,ill,_⟩|⟨_,_,_,eq⟩:=bipartite _ _ e
    · cases ill
    · simp [keepCenter,eq]
  refine ⟨⟨p,kept p hp⟩,⟨q,kept q hq⟩,fun eq=>ne (congrArg Subtype.val eq),?_,?_⟩
  · exact (Pruning.adj _ _ _ ..).mpr hp
  · exact (Pruning.adj _ _ _ ..).mpr hq

include m wp in
theorem core_nonabelian {x:CoreNode live v branch} {w:V} (hx:x.val.val=.inl w):¬IsMulCommutative (Fix a w):=by
  intro ab
  have h:=x.val.property
  rw [hx] at h
  exact h (abelian_terminal live (WNPlane.no_plane m wp) w ab)

theorem core_finite (vs:FiniteOrbits a) (es:FiniteEdgeOrbits a) :
    FiniteOrbits C ∧ FiniteEdgeOrbits C:=by
  have vert:=Cylinders.finite_vertices a (direction live) (direction_preserved live (WNPlane.no_plane m wp) cyclic) vs es
  have edge:=Cylinders.finite_edges a (direction live) (direction_preserved live (WNPlane.no_plane m wp) cyclic) es
  exact ⟨Pruning.finite_vertices B _ _ _ _ (Pruning.finite_vertices A _ _ _ _ vert),
    Pruning.finite_edges B _ _ _ _ (Pruning.finite_edges A _ _ _ _ edge)⟩

theorem core_noflip : NoInversion C:=
  Pruning.no_flip B _ _ _ _ (Pruning.no_flip A _ _ _ _ (Cylinders.no_flip a _ _))
theorem core_unfixed (tf:∀x:G,IsOfFinOrder x→x=1) (bad:¬IsVirtuallyFree G) (nf:¬∃v,∀g,a.act g v=v):
    ¬∃x,∀g,(C).act g x=x:=
  Pruning.no_point B _ _ _ _ (Pruning.no_point A _ _ _ _ (Cylinders.no_point live cyclic m wp tf bad nf))

#print axioms core_stars
#print axioms core_finite
end WellNestedWordProblem.BassSerre.Cylinders
