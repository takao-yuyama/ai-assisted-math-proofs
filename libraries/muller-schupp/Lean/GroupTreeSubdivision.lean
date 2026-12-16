import GroupTree
import PathGrowth

/-! Barycentric subdivision of a rooted tree with action, including
cocompactness and finite stabilizers of its new midpoint vertices. -/
namespace MullerSchupp.GroupTreeSubdivision
open MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
variable {V G : Type} [GroupLaw G] (t : Rooted V)

abbrev Upper := {v : V // v≠t.root}
abbrev Sub := Sum V (Upper t)

def Ends (u : Upper t) (x y : V) := (u.val=x ∧ t.parent u.val=y) ∨ (u.val=y ∧ t.parent u.val=x)

theorem Ends.swap {u : Upper t} {x y : V} (h : Ends t u x y) : Ends t u y x := h.symm

theorem no_cycle {u v : Upper t} (one : t.parent u.val=v.val) (two : t.parent v.val=u.val) : False := by
  have a := t.lower _ u.property; have b := t.lower _ v.property
  rw [one] at a; rw [two] at b; omega

theorem ends_unique {u v : Upper t} {x y : V} (a : Ends t u x y) (b : Ends t v x y) : u=v := by
  rcases a with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases b with ⟨one,two⟩ | ⟨one,two⟩
  · exact Subtype.ext one.symm
  · exact False.elim (no_cycle t one.symm two)
  · exact False.elim (no_cycle t one.symm two)
  · exact Subtype.ext one.symm

theorem endpoints {x y : V} (adj : t.Adj x y) : ∃u : Upper t, Ends t u x y := by
  rcases adj with ⟨hx,rfl⟩ | ⟨hy,rfl⟩
  · exact ⟨⟨x,hx⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨⟨y,hy⟩,Or.inr ⟨rfl,rfl⟩⟩

variable {t} (a : Action G V t)

noncomputable def moveEdge (g : G) (u : Upper t) : Upper t := Classical.choose
  (endpoints t (a.edge g (show t.Adj u.val (t.parent u.val) from Or.inl ⟨u.property,rfl⟩)))

theorem moveEdge_spec (g : G) (u : Upper t) :
    Ends t (moveEdge a g u) (a.act g u.val) (a.act g (t.parent u.val)) := by
  exact Classical.choose_spec (endpoints t (a.edge g (show t.Adj u.val (t.parent u.val) from Or.inl ⟨u.property,rfl⟩)))

theorem move_ends (g : G) {u : Upper t} {x y : V} (h : Ends t u x y) :
    Ends t (moveEdge a g u) (a.act g x) (a.act g y) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact moveEdge_spec a _ _
  · exact Ends.swap t (moveEdge_spec a _ _)

theorem moveEdge_one (u : Upper t) : moveEdge a GroupLaw.one u=u := by
  apply ends_unique t (x := u.val) (y := t.parent u.val) _ (Or.inl ⟨rfl,rfl⟩)
  simpa only [a.unit] using moveEdge_spec a GroupLaw.one u

theorem moveEdge_mul (g h : G) (u : Upper t) :
    moveEdge a (GroupLaw.mul g h) u=moveEdge a g (moveEdge a h u) := by
  apply ends_unique t (moveEdge_spec a _ _)
  simpa only [a.mul] using move_ends a g (moveEdge_spec a h u)

variable (t) in
noncomputable def subParent : Sub t → Sub t := by
  classical
  exact fun v => match v with
  | .inl x => if h : x=t.root then .inl x else .inr ⟨x,h⟩
  | .inr u => .inl (t.parent u.val)

variable (t) in
def subHeight : Sub t → Nat
  | .inl x => 2*t.height x
  | .inr u => 2*t.height u.val-1

variable (t) in
noncomputable def subdivided : Rooted (Sub t) where
  root := .inl t.root
  parent := subParent t
  height := subHeight t
  root_zero := by simp [subHeight,t.root_zero]
  zero_root v := by
    cases v with
    | inl x => intro h; exact congrArg Sum.inl (t.zero_root x (by simp [subHeight] at h; omega))
    | inr u => intro h; have lower := t.lower _ u.property; change 2*t.height u.val-1=0 at h; omega
  lower v separate := by
    classical
    cases v with
    | inl x =>
      have no : x≠t.root := fun eq => separate (by rw [eq])
      have height := t.lower x no
      simp [subParent,subHeight,no]; omega
    | inr u =>
      have h := t.lower _ u.property
      simp [subParent,subHeight]; omega

theorem incident (v : V) (u : Upper t) : (subdivided t).Adj (.inl v) (.inr u) ↔ v=u.val ∨ v=t.parent u.val := by
  classical
  constructor
  · rintro (⟨_,up⟩ | ⟨_,up⟩)
    · change (if h : v=t.root then Sum.inl v else Sum.inr ⟨v,h⟩)=Sum.inr u at up
      split at up
      · contradiction
      · exact Or.inl (congrArg Subtype.val (Sum.inr.inj up))
    · exact Or.inr (Sum.inl.inj up).symm
  · rintro (rfl | rfl)
    · exact Or.inl ⟨fun eq => u.property (Sum.inl.inj eq),by simp [subdivided,subParent,u.property]⟩
    · exact Or.inr ⟨by intro h; contradiction,rfl⟩

theorem adj_swap {U : Type} (t : Rooted U) {p q : U} (h : t.Adj p q) : t.Adj q p := h.symm

theorem different_types {x y : Sub t} (adj : (subdivided t).Adj x y) :
    (∃ v u, x=.inl v ∧ y=.inr u) ∨ (∃ v u, x=.inr u ∧ y=.inl v) := by
  classical
  cases x with
  | inl v =>
    cases y with
    | inr u => exact Or.inl ⟨v,u,rfl,rfl⟩
    | inl w =>
      rcases adj with ⟨nv,e⟩ | ⟨nw,e⟩
      · have non : v≠t.root := fun eq => nv (congrArg Sum.inl eq)
        simp [subdivided,subParent,non] at e
      · have non : w≠t.root := fun eq => nw (congrArg Sum.inl eq)
        simp [subdivided,subParent,non] at e
  | inr u =>
    cases y with
    | inl v => exact Or.inr ⟨v,u,rfl,rfl⟩
    | inr w =>
      rcases adj with ⟨_,e⟩ | ⟨_,e⟩ <;> contradiction

noncomputable def subMove (g : G) : Sub t → Sub t
  | .inl v => .inl (a.act g v)
  | .inr u => .inr (moveEdge a g u)

theorem move_incident (g : G) {u : Upper t} {v : V} (h : v=u.val ∨ v=t.parent u.val) :
    a.act g v=(moveEdge a g u).val ∨ a.act g v=t.parent (moveEdge a g u).val := by
  rcases moveEdge_spec a g u with ⟨one,two⟩ | ⟨one,two⟩ <;> rcases h with rfl | rfl
  · exact Or.inl one.symm
  · exact Or.inr two.symm
  · exact Or.inr two.symm
  · exact Or.inl one.symm

noncomputable def subdivide : Action G (Sub t) (subdivided t) where
  act := subMove a
  unit v := by cases v <;> simp [subMove,a.unit,moveEdge_one]
  mul g h v := by cases v <;> simp [subMove,a.mul,moveEdge_mul]
  edge g {x y} h := by
    rcases different_types h with ⟨v,u,rfl,rfl⟩ | ⟨v,u,rfl,rfl⟩
    · exact (incident _ _).mpr (move_incident a g ((incident _ _).mp h))
    · exact adj_swap _ ((incident _ _).mpr (move_incident a g ((incident _ _).mp (adj_swap _ h))))

theorem no_inversions : NoInversion (subdivide a) := by
  intro g v w adjacent exchanged
  rcases different_types adjacent with ⟨x,u,rfl,rfl⟩ | ⟨x,u,rfl,rfl⟩ <;> contradiction

def FiniteEdgeOrbits := ∃ es : List (Upper t), ∀ e, ∃ u ∈ es, ∃ g : G, moveEdge a g u=e

theorem finite_orbits (vertices : FiniteOrbits a) (edges : FiniteEdgeOrbits a) : FiniteOrbits (subdivide a) := by
  obtain ⟨vs,allV⟩ := vertices; obtain ⟨es,allE⟩ := edges
  refine ⟨vs.map Sum.inl++es.map Sum.inr,?_⟩
  intro v; cases v with
  | inl v =>
    obtain ⟨w,hw,g,eq⟩ := allV v
    exact ⟨.inl w,List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩),g,congrArg Sum.inl eq⟩
  | inr e =>
    obtain ⟨w,hw,g,eq⟩ := allE e
    exact ⟨.inr w,List.mem_append_right _ (List.mem_map.mpr ⟨w,hw,rfl⟩),g,congrArg Sum.inr eq⟩

theorem transporter (finite : FiniteStabilizers a) (x y : V) :
    ∃ gs : List G, ∀ g, a.act g x=y → g ∈ gs := by
  classical
  obtain ⟨gs,all⟩ := finite x
  by_cases possible : ∃u, a.act u x=y
  · obtain ⟨u,hu⟩ := possible
    refine ⟨gs.map (GroupLaw.mul u),?_⟩; intro g hg
    have stabilizes : a.act (GroupLaw.mul (GroupLaw.inv u) g) x=x := by
      rw [a.mul,hg,← hu,← a.mul,GroupLaw.inv_mul,a.unit]
    exact List.mem_map.mpr ⟨_,all _ stabilizes,MullerSchupp.PathGrowth.inv_left' _ _⟩
  · exact ⟨[],fun g eg => False.elim (possible ⟨g,eg⟩)⟩

theorem finite_stabilizers (finite : FiniteStabilizers a) : FiniteStabilizers (subdivide a) := by
  intro v; cases v with
  | inl v =>
    obtain ⟨xs,all⟩ := finite v
    exact ⟨xs,fun g fixed => all g (Sum.inl.inj fixed)⟩
  | inr u =>
    obtain ⟨xs,allX⟩ := finite u.val; obtain ⟨ys,allY⟩ := transporter a finite u.val (t.parent u.val)
    refine ⟨xs++ys,?_⟩; intro g hg
    have fixed : moveEdge a g u=u := Sum.inr.inj hg
    have ends := moveEdge_spec a g u
    rw [fixed] at ends
    rcases ends with ⟨same,_⟩ | ⟨_,same⟩
    · exact List.mem_append_left _ (allX _ same.symm)
    · exact List.mem_append_right _ (allY _ same.symm)


variable (t) in
def upperHalf (u : Upper t) : Upper (subdivided t) :=
  ⟨.inl u.val,fun eq => u.property (Sum.inl.inj eq)⟩

variable (t) in
def lowerHalf (u : Upper t) : Upper (subdivided t) :=
  ⟨.inr u,by intro eq; contradiction⟩

theorem upperHalf_ends (u : Upper t) :
    Ends (subdivided t) (upperHalf t u) (.inl u.val) (.inr u) := by
  apply Or.inl; exact ⟨rfl,by simp [subdivided,subParent,upperHalf,u.property]⟩

theorem lowerHalf_ends (u : Upper t) :
    Ends (subdivided t) (lowerHalf t u) (.inl (t.parent u.val)) (.inr u) :=
  Or.inr ⟨rfl,rfl⟩

theorem split_edge (e : Upper (subdivided t)) :
    ∃ (u : Upper t) (v : V), (v=u.val ∨ v=t.parent u.val) ∧
      Ends (subdivided t) e (.inl v) (.inr u) := by
  obtain ⟨v,nr⟩ := e
  cases v with
  | inl x =>
    let u : Upper t := ⟨x,fun eq => nr (congrArg Sum.inl eq)⟩
    exact ⟨u,x,Or.inl rfl,upperHalf_ends u⟩
  | inr u => exact ⟨u,t.parent u.val,Or.inr rfl,lowerHalf_ends u⟩

/-- At most two new edge orbits lie over each old edge orbit. -/
theorem finite_subedges (edges : FiniteEdgeOrbits a) : FiniteEdgeOrbits (subdivide a) := by
  obtain ⟨es,cover⟩ := edges
  refine ⟨es.flatMap (fun e => [upperHalf t e,lowerHalf t e]),?_⟩
  intro e
  obtain ⟨u,v,inc,ends⟩ := split_edge e
  obtain ⟨w,hw,g,maps⟩ := cover u
  have recover : moveEdge a (GroupLaw.inv g) u=w := by
    rw [← maps,← moveEdge_mul,GroupLaw.inv_mul,moveEdge_one]
  have lifted := move_ends (subdivide a) (GroupLaw.inv g) ends
  change Ends (subdivided t) _ (.inl (a.act (GroupLaw.inv g) v))
    (.inr (moveEdge a (GroupLaw.inv g) u)) at lifted
  rw [recover] at lifted
  have transported := move_incident a (GroupLaw.inv g) inc
  rw [recover] at transported
  have listed : moveEdge (subdivide a) (GroupLaw.inv g) e∈[upperHalf t w,lowerHalf t w] := by
    rcases transported with up | down
    · rw [up] at lifted
      simp [ends_unique (subdivided t) lifted (upperHalf_ends w)]
    · rw [down] at lifted
      simp [ends_unique (subdivided t) lifted (lowerHalf_ends w)]
  exact ⟨_,List.mem_flatMap.mpr ⟨w,hw,listed⟩,g,by rw [← moveEdge_mul,GroupLaw.mul_inv,moveEdge_one]⟩

end MullerSchupp.GroupTreeSubdivision
