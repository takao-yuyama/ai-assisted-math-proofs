import WellNestedWordProblem.RelativeSurfaceMaps.CoverForest

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open Function
variable {G Ω V I:Type} [Group G] [MulAction G Ω] [MulAction G V]
variable (left right:I→V) (allowed:I→Set Ω)

/-- The translates of each retained lift of an edge. The input
orientation only selects one representative of each geometric edge. -/
def edgeLifts (s:Ω) (x y:V):Prop:=
  ∃i:I,∃g:G,∃u∈allowed i,g•u=s ∧ g•left i=x ∧ g•right i=y

theorem transports_lift {s:Ω} {x y:V} (hit:edgeLifts (G:=G) left right allowed s x y) (h:G):
    edgeLifts (G:=G) left right allowed (h•s) (h•x) (h•y):=by
  obtain ⟨i,g,u,mem,rfl,rfl,rfl⟩:=hit
  exact ⟨i,h*g,u,mem,mul_smul ..,mul_smul ..,mul_smul ..⟩

variable (T:SimpleGraph V) (pres:WNPlane.TreeAction.Preserves G T) (edge:∀i,T.Adj (left i) (right i))

include pres edge in
theorem contained_lift {s:Ω} {x y:V} (hit:edgeLifts (G:=G) left right allowed s x y):T.Adj x y:=by
  obtain ⟨i,g,_,_,_,rfl,rfl⟩:=hit;exact pres g (edge i)

def liftedSubgraph (s:Ω):SimpleGraph V where
  Adj x y:=edgeLifts (G:=G) left right allowed s x y ∨ edgeLifts (G:=G) left right allowed s y x
  symm:=⟨fun _ _ h=>h.symm⟩
  loopless:=⟨fun x h=>T.loopless.irrefl x (contained_lift left right allowed T pres edge (h.elim id id))⟩

theorem exact_lift
    (separate:∀i j (g:G),g•left i=left j → g•right i=right j → i=j)
    (unflipped:∀i j (g:G),g•left i=right j → g•right i≠left j)
    (fix:∀i (g:G),g•left i=left i → ∀s:Ω,g•s=s) (j:I) (s:Ω):
    (liftedSubgraph left right allowed T pres edge s).Adj (left j) (right j) ↔ s∈allowed j:=by
  constructor
  · rintro (⟨i,g,u,mem,img,l,r⟩|⟨i,g,u,_,_,l,r⟩)
    · obtain rfl:=separate i j g l r
      exact (by simpa only [fix i g l] using img : u=s) ▸ mem
    · exact (unflipped i j g l r).elim
  · intro mem;exact Or.inl ⟨j,1,s,mem,one_smul ..,one_smul ..,one_smul ..⟩

theorem selected_component [Finite Ω] [Finite (MulAction.orbitRel.Quotient G V)] (tree:T.IsTree)
    (fix:∀(x:V) (g:G),g•x=x→∀s:Ω,g•s=s):
    let F:=liftedSubgraph left right allowed T pres edge
    ∀c:(sheetGraph F).ConnectedComponent, c.toSimpleGraph.IsTree ∧
      ∃(K:Subgroup G)(inst:MulAction K c),let _:=inst
        Finite (MulAction.orbitRel.Quotient K c) ∧ WNPlane.TreeAction.Preserves K c.toSimpleGraph ∧
        (∀v:c,(MulAction.stabilizer K v).map K.subtype=MulAction.stabilizer G v.val.2) ∧
        ∀v:c, K≤MulAction.stabilizer G v.val.1:=by
  let F:=liftedSubgraph left right allowed T pres edge
  have sub:∀s,F s≤T:=fun _ _ _ h=>h.elim (contained_lift left right allowed T pres edge)
    (fun q=>(contained_lift left right allowed T pres edge q).symm)
  have move:∀(g:G)(s:Ω){v w:V},(F s).Adj v w→(F (g•s)).Adj (g•v) (g•w):=by
    intro g s v w h;exact h.imp (fun q=>transports_lift left right allowed q g) (fun q=>transports_lift left right allowed q g)
  let _:=partAction (sheetGraph F) (preserves_sheets F move)
  dsimp only
  intro c
  let K:=MulAction.stabilizer G c
  obtain ⟨tr,inst,finite,preserves,full⟩:=component_action T F tree sub move c
  refine ⟨tr,K,inst,finite,preserves,?_,?_⟩
  · intro v
    rw [full]
    ext g
    constructor
    · intro hit;exact congrArg Prod.snd (show g•v.val=v.val from hit)
    · intro hit
      change g•v.val=v.val
      exact Prod.ext (fix _ g hit _) hit
  · intro v g hg
    have fixed:g•c=c:=hg
    have together:(sheetGraph F).Reachable (g•v.val) v.val:=SimpleGraph.ConnectedComponent.exact (by
      rw [vertex_moves (sheetGraph F) (preserves_sheets F move),v.property,fixed])
    exact stays_on_sheet F together

#print axioms exact_lift
#print axioms selected_component
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
