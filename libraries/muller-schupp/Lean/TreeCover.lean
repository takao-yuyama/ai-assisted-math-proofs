import TreeEdgeTransport

namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {G V F : Type} [GroupLaw G] {t : Rooted V} {a : Action G V t}

theorem VertexFiber.undo (b : VertexFiber a F) (g : G) (v : V) (x : F) :
    b.move g v (b.move (ι g) (a.act g v) x)=x := by
  have val := b.mul g (ι g) (a.act g v) x
  rw [GroupLaw.mul_inv,b.unit,← a.mul,GroupLaw.inv_mul,a.unit] at val
  exact val.symm

private def Fwd (b : VertexFiber a F) (r e : Edge t) (f : F → F) (x y : F) :=
  ∃ g v, e=a.onEdge g r ∧ x=b.move g r.src v ∧ y=b.move g r.dst (f v)

private def Lift (b : VertexFiber a F) (r e : Edge t) (c : Crossing b r) (x y : F) :=
  Fwd b r e c.go x y ∨ Fwd b r.rev e c.ungo x y

private theorem fwd_functional (b : VertexFiber a F) (r e : Edge t) (f : F → F)
    (equiv : ∀ k, a.onEdge k r=r → ∀ x, f (b.move k r.src x)=b.move k r.dst (f x))
    {x y z : F} (one : Fwd b r e f x y) (two : Fwd b r e f x z) : y=z := by
  obtain ⟨g,u,eg,xg,rfl⟩ := one
  obtain ⟨h,v,eh,xh,rfl⟩ := two
  let k := ι h⋆g
  have edges := eg.symm.trans eh
  have fixed : a.onEdge k r=r := by
    rw [show k=ι h⋆g from rfl,edge_mul,edges,← edge_mul,GroupLaw.inv_mul,edge_one]
  have eq : b.move k r.src u=v := by
    rw [show k=ι h⋆g from rfl,b.mul,show a.act g r.src=a.act h r.src from congrArg Edge.src edges,
      xg.symm.trans xh,← b.mul,GroupLaw.inv_mul,b.unit]
  have transport (s : F) : b.move h r.dst (b.move k r.dst s)=b.move g r.dst s := by
    have val := b.mul h k r.dst s
    rw [show a.act k r.dst=r.dst from congrArg Edge.dst fixed] at val
    simpa only [k,← GroupLaw.assoc,GroupLaw.mul_inv,GroupLaw.one_mul] using val.symm
  exact (congrArg (b.move h r.dst) (show f v=b.move k r.dst (f u) from eq ▸ equiv k fixed u) |>.trans
      (transport (f u))).symm

private theorem lift_functional (b : VertexFiber a F) (no : NoInversion a)
    (r e : Edge t) (c : Crossing b r) {x y z : F} (p : Lift b r e c x y) (q : Lift b r e c x z) : y=z := by
  rcases p with p | p <;> rcases q with q | q
  · exact fwd_functional b r e c.go c.go_equiv p q
  · obtain ⟨g,_,eg,_⟩ := p; obtain ⟨h,_,eh,_⟩ := q
    exact False.elim (opposite_impossible a no g h r (eg.symm.trans eh))
  · obtain ⟨g,_,eg,_⟩ := q; obtain ⟨h,_,eh,_⟩ := p
    exact False.elim (opposite_impossible a no g h r (eg.symm.trans eh))
  · apply fwd_functional b r.rev e c.ungo _ p q
    intro k hk
    have fix := congrArg Edge.rev hk
    exact c.ungo_equiv k fix

private theorem lift_rev (b : VertexFiber a F) (r e : Edge t) (c : Crossing b r) {x y : F}
    (p : Lift b r e c x y) : Lift b r e.rev c y x := by
  rcases p with ⟨g,s,rfl,rfl,rfl⟩ | ⟨g,s,rfl,rfl,rfl⟩
  · exact Or.inr ⟨g,c.go s,rfl,rfl,by rw [c.back]; rfl⟩
  · exact Or.inl ⟨g,c.ungo s,rfl,rfl,by rw [c.forth]; rfl⟩

private theorem fwd_move (b : VertexFiber a F) (r e : Edge t) (f : F → F) {x y : F}
    (p : Fwd b r e f x y) (g : G) :
    Fwd b r (a.onEdge g e) f (b.move g e.src x) (b.move g e.dst y) := by
  obtain ⟨h,s,rfl,rfl,rfl⟩ := p
  exact ⟨g⋆h,s,(edge_mul a ..).symm,(b.mul ..).symm,(b.mul ..).symm⟩

private theorem lift_move (b : VertexFiber a F) (r e : Edge t) (c : Crossing b r) {x y : F}
    (p : Lift b r e c x y) (g : G) :
    Lift b r (a.onEdge g e) c (b.move g e.src x) (b.move g e.dst y) :=
  p.elim (fun h => Or.inl (fwd_move b r e c.go h g)) (fun h => Or.inr (fwd_move b r.rev e c.ungo h g))

private theorem lift_exists (b : VertexFiber a F) (r e : Edge t) (c : Crossing b r)
    (orbit : (edgeOrbit a).r r e) (x : F) : ∃ y, Lift b r e c x y := by
  obtain ⟨g,rfl | rfl⟩ := orbit
  · let s := b.move (ι g) (a.act g r.src) x
    exact ⟨_,Or.inl ⟨g,s,rfl,(b.undo ..).symm,rfl⟩⟩
  · let s := b.move (ι g) (a.act g r.dst) x
    exact ⟨_,Or.inr ⟨g,s,rfl,(b.undo ..).symm,rfl⟩⟩

noncomputable def extendCrossings (b : VertexFiber a F) (c : ∀ e, Crossing b e) (no : NoInversion a) :
    Bundle a F := by
  classical
  let transport (e : Edge t) (x : F) := Classical.choose (lift_exists b (origin a e) e (c _) (origin_reaches a e) x)
  have exactMove (e : Edge t) (x : F) : Lift b (origin a e) e (c _) x (transport e x) :=
    Classical.choose_spec (lift_exists b (origin a e) e (c _) (origin_reaches a e) x)
  let across (v w : V) (x : F) := if h : t.Adj v w then transport ⟨v,w,h⟩ x else x
  have real (e : Edge t) (x : F) : across e.src e.dst x=transport e x := by
    simp [across,e.edge]
  refine ⟨b.move,b.unit,b.mul,across,?_,?_,b.free⟩
  · intro v w h x
    let e : Edge t := ⟨v,w,h⟩
    change across e.dst e.src (across e.src e.dst x)=x
    rw [real e]
    change across e.rev.src e.rev.dst (transport e x)=x
    rw [real e.rev]
    have val := exactMove e.rev (transport e x)
    rw [origin_rev] at val
    exact lift_functional b no _ _ _ val (lift_rev b _ _ _ (exactMove e x))
  · intro g v w h x
    let e : Edge t := ⟨v,w,h⟩
    change b.move g e.dst (across e.src e.dst x)=across (a.onEdge g e).src (a.onEdge g e).dst (b.move g e.src x)
    rw [real e,real (a.onEdge g e)]
    have val := exactMove (a.onEdge g e) (b.move g e.src x)
    rw [origin_move] at val
    exact lift_functional b no _ _ _ (lift_move b _ _ _ (exactMove e x) g) val

theorem vertex_free_finite_index (no : NoInversion a) (orbits : FiniteOrbits a) (finite : FiniteStabilizers a) :
    ∃ H : MullerSchupp.ParentCosets.Subgroup G, (∀ g, H.mem g → ∀ v, a.act g v=v → g=𝟙) ∧
      ∃ rs : List G, ∀ g, ∃ r ∈ rs, ∃ k, H.mem k ∧ g=k ⋆ r := by
  obtain ⟨F,fs,all,⟨x⟩,⟨b⟩⟩ := finite_vertex_fiber a orbits finite
  let c := extendCrossings (doubled b) (baseCross b) no
  let f := (x,x)
  let cs := fs.flatMap (fun x => fs.map (Prod.mk x))
  have covers (q : F×F) : q∈cs :=
    List.mem_flatMap.mpr ⟨q.1,all _,List.mem_map.mpr ⟨q.2,all _,rfl⟩⟩
  exact ⟨stab c f,fun g hg v fixed => stab_free c f hg fixed,finite_stab c f cs covers⟩

end MullerSchupp.GroupTree
