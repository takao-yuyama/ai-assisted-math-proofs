import WNGraphPairSeparatingCuts

namespace WellNestedWordProblem.GraphPair.Splice
variable {V W P:Type}

/-- Every colouring constant along the surviving edges is constant on
the surviving vertices after deletion of any one vertex. -/
def Uncut {V:Type} (R:V→V→Prop) : Prop :=
  ∀(q:V) (c:V→Bool), (∀x y,x≠q → y≠q → R x y → c x=c y) →
    ∀x y,x≠q → y≠q → c x=c y

/-- The distinguished splicing vertex is represented by `none`.
The port index remembers parallel edges individually. -/
inductive AtPort (R:V→V→Prop) (f:P→V) : Option V→Option V→Prop
  | inner {x y:V} (edge:R x y) : AtPort R f (some x) (some y)
  | port (p:P) : AtPort R f none (some (f p))

inductive Joined (R:V→V→Prop) (S:W→W→Prop) (f:P→V) (g:P→W) : V⊕W→V⊕W→Prop
  | left {x y} (edge:R x y) : Joined R S f g (.inl x) (.inl y)
  | right {x y} (edge:S x y) : Joined R S f g (.inr x) (.inr y)
  | across (p:P) : Joined R S f g (.inl (f p)) (.inr (g p))

private theorem delete_left [Nonempty W] {R:V→V→Prop} {S:W→W→Prop} {f:P→V} {g:P→W}
    (left:Uncut (AtPort R f)) (right:Uncut (AtPort S g)) (q:V) (a:V→Bool) (b:W→Bool)
    (l:∀x y,x≠q → y≠q → R x y → a x=a y) (r:∀x y,S x y → b x=b y)
    (join:∀p,f p≠q → a (f p)=b (g p)) :
    ∃k:Bool,(∀x,x≠q → a x=k) ∧ ∀y,b y=k := by
  let o:=Classical.arbitrary W
  have same (y:W):b y=b o := by
    apply right none (fun t=>t.elim (b o) b) _ (some y) (some o) (by simp) (by simp)
    intro i j ni nj e
    cases e with
    | inner e => exact r _ _ e
    | port p => exact (ni rfl).elim
  refine ⟨b o,?_,same⟩
  intro x nx
  apply left (some q) (fun t=>t.elim (b o) a) _ (some x) none (by simpa using nx) (by simp)
  intro i j ni nj e
  cases e with
  | inner e => exact l _ _ (by simpa using ni) (by simpa using nj) e
  | port p => exact ((join p (by simpa using nj)).trans (same (g p))).symm

/-- Splicing two graphs with no separating vertex preserves the
one-vertex-deletion property, for any bijection of the two port sets
(encoded by their common index). -/
theorem uncut [Nonempty V] [Nonempty W] {R:V→V→Prop} {S:W→W→Prop} {f:P→V} {g:P→W}
    (left:Uncut (AtPort R f)) (right:Uncut (AtPort S g)) : Uncut (Joined R S f g) := by
  rintro (q|q) c h
  · obtain ⟨k,lv,rw'⟩:=delete_left left right q (fun x=>c (.inl x)) (fun y=>c (.inr y))
      (fun x y hx hy e=>h _ _ (by simpa using hx) (by simpa using hy) (.left e))
      (fun x y e=>h _ _ (by simp) (by simp) (.right e))
      (fun p hp=>h _ _ (by simpa using hp) (by simp) (.across p))
    have all (x:V⊕W) (n:x≠.inl q):c x=k := by
      cases x with
      | inl x => exact lv x (by simpa using n)
      | inr x => exact rw' x
    exact fun x y hx hy=>(all x hx).trans (all y hy).symm
  · obtain ⟨k,rw',lv⟩:=delete_left right left q (fun y=>c (.inr y)) (fun x=>c (.inl x))
      (fun x y hx hy e=>h _ _ (by simpa using hx) (by simpa using hy) (.right e))
      (fun x y e=>h _ _ (by simp) (by simp) (.left e))
      (fun p hp=>(h _ _ (by simp) (by simpa using hp) (.across p)).symm)
    have all (x:V⊕W) (n:x≠.inr q):c x=k := by
      cases x with
      | inl x => exact lv x
      | inr x => exact rw' x (by simpa using n)
    exact fun x y hx hy=>(all x hx).trans (all y hy).symm

end WellNestedWordProblem.GraphPair.Splice

namespace WellNestedWordProblem.GraphPair.Whitehead
variable {I E:Type} [Fintype I] [DecidableEq E] [Nontrivial E]

/-- Every local copy of a shortest rigid non-pants Whitehead graph
remains uncut after deleting one specified occurrence of a turn. -/
theorem uncut_without_turn {w:Multiword I E} (min:Minimal w) (unsplit:¬HasFreeSplitting w)
    (na:¬RelativeAmalgam w) (nh:¬RelativeHNN w) (np:¬PantsRows w) (edge:TurnIndex w) :
    Splice.Uncut (fun x y=>∃u:TurnIndex w,u≠edge ∧ endpoints w u=(x,y)) := by
  classical
  intro q c h x y xq yq
  let K (d:Direction E):=if d=q then false else decide (c d≠c (opposite q))
  have constant (d:Direction E) (dq:d≠q):c d=c (opposite q) := by
    by_contra dn
    have alt:=separating_vertex_and_edge min unsplit q K ⟨d,by simp [K,dq,dn]⟩
      (by simp [K]) (by simp [K,opposite_ne]) edge (by
        intro u ne l r
        have same:=h _ _ l r ⟨u,ne,Prod.ext rfl rfl⟩
        simp [K,l,r,same])
    exact alt.elim na (fun z=>z.elim nh np)
  exact (constant x xq).trans (constant y yq).symm

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Splice.uncut
#print axioms WellNestedWordProblem.GraphPair.Whitehead.uncut_without_turn
