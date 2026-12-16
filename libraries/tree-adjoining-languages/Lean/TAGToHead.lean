import ElementaryTAG
import HeadLanguage

namespace TreeAdjoiningLanguages.TAGToHead
open TreeAdjoiningLanguages.ElementaryTAG MullerSchupp.HeadSimulation MullerSchupp.HeadLanguage
variable {C I T : Type}
abbrev Packed (C I T : Type) := Sigma (Forest C I T)
inductive Name (C I T : Type) where
  | root | empty | tree (p : Packed C I T)

def nt {f : Option C} (t : Forest C I T f) : Name C I T := .tree ⟨f,t⟩
def aux (g : Grammar C I T) (i : I) := Forest.node (g.auxiliary i).root (g.auxiliary i).children

inductive Term : Name C I T → Option T → Option T → Prop where
  | empty : Term .empty none none
  | leaf : Term (nt (.leaf t)) t none
  | foot (ok : s.obligatory=false) : Term (nt (.foot s)) none none
inductive Left : Name C I T → Name C I T → Name C I T → Prop where
  | before : Left (nt (.before l r)) (nt l) (nt r)
inductive Right : Name C I T → Name C I T → Name C I T → Prop where
  | after : Right (nt (.after l r)) (nt l) (nt r)
inductive Wrap (g : Grammar C I T) : Name C I T → Name C I T → Name C I T → Prop where
  | root (mem : t ∈ g.initial) (start : t.root.cat=g.start) : Wrap g .root .empty (nt (.node t.root t.children))
  | node (ok : s.obligatory=false) : Wrap g (nt (.node s b)) .empty (nt b)
  | nodeAdj (can : g.admits s i) : Wrap g (nt (.node s b)) (nt (aux g i)) (nt b)
  | footAdj (can : g.admits s i) : Wrap g (nt (.foot s)) (nt (aux g i)) .empty

def rules (g : Grammar C I T) : HeadRules (Name C I T) T := ⟨Term,Left,Right,Wrap g⟩

def Fits (f : Option C) (t : Raw C T) (u v : List T) :=
  ∀ gap, t.front gap = match f with | none => u++v | some _ => (u++gap)++v

private theorem fit_before {f : Option C} {x y : Raw C T} {u v p q : List T}
    (a : Fits none x u v) (b : Fits f y p q) : Fits f (.beside x y) ((u++v)++p) q := by
  intro gap; rw [Raw.front,a gap,b gap]; cases f <;> simp [List.append_assoc]

private theorem fit_after {c : C} {x y : Raw C T} {u v p q : List T}
    (a : Fits (some c) x u v) (b : Fits none y p q) : Fits (some c) (.beside x y) u (v++(p++q)) := by
  intro gap; rw [Raw.front,a gap,b gap]; simp [List.append_assoc]

private theorem fit_graft {c : C} {f : Option C} {x y : Raw C T} {u v p q : List T}
    (a : Fits (some c) x u v) (b : Fits f y p q) : Fits f (Raw.graft y x) (u++p) (q++v) := by
  intro gap; rw [Raw.graft_front,a,b gap]; cases f <;> simp [List.append_assoc]

private def Meaning (g : Grammar C I T) : Name C I T → List T → List T → Prop
  | .root,u,v => Language g (u++v)
  | .empty,u,v => u=[] ∧ v=[]
  | .tree ⟨f,t⟩,u,v => ∃ x, Derived g t x ∧ Fits f x u v

theorem sound {g : Grammar C I T} {A u v} (d : Head (rules g) A u v) : Meaning g A u v := by
  induction d with
  | terminal rule =>
    cases rule with
    | empty => exact ⟨rfl,rfl⟩
    | leaf => exact ⟨_,.leaf,by intro gap; simp [Raw.front]⟩
    | foot ok => exact ⟨_,.foot ok,by intro gap; simp [Raw.front]⟩
  | left rule _ _ ih jh =>
    cases rule with
    | before =>
      obtain ⟨x,dx,mx⟩ := ih; obtain ⟨y,dy,my⟩ := jh
      exact ⟨_,.before dx dy,fit_before mx my⟩
  | right rule _ _ ih jh =>
    cases rule with
    | after =>
      obtain ⟨x,dx,mx⟩ := ih; obtain ⟨y,dy,my⟩ := jh
      exact ⟨_,.after dx dy,fit_after mx my⟩
  | wrap rule _ _ ih jh =>
    cases rule with
    | root mem start =>
      obtain ⟨rfl,rfl⟩ := ih; obtain ⟨y,dy,my⟩ := jh
      exact ⟨_,mem,start,y,dy,by simpa using my []⟩
    | node ok =>
      obtain ⟨rfl,rfl⟩ := ih; obtain ⟨y,dy,my⟩ := jh
      exact ⟨_,.node ok dy,by intro gap; simpa only [Raw.front,List.nil_append,List.append_nil] using my gap⟩
    | nodeAdj can =>
      obtain ⟨x,dx,mx⟩ := ih; obtain ⟨y,dy,my⟩ := jh
      exact ⟨_,.nodeAdj can dy dx,fit_graft mx my⟩
    | footAdj can =>
      obtain ⟨x,dx,mx⟩ := ih; obtain ⟨rfl,rfl⟩ := jh
      exact ⟨_,.footAdj can dx,fit_graft mx (by intro gap; simp [Raw.front])⟩

theorem complete {g : Grammar C I T} {f} {t : Forest C I T f} {x} (d : Derived g t x) :
    ∃ u v, Head (rules g) (nt t) u v ∧ Fits f x u v := by
  induction d with
  | leaf => exact ⟨_,_,.terminal Term.leaf,by intro gap; simp [Raw.front]⟩
  | before _ _ ih jh =>
    obtain ⟨u,v,du,mu⟩ := ih; obtain ⟨p,q,dp,mp⟩ := jh
    exact ⟨_,_,.left Left.before du dp,fit_before mu mp⟩
  | after _ _ ih jh =>
    obtain ⟨u,v,du,mu⟩ := ih; obtain ⟨p,q,dp,mp⟩ := jh
    exact ⟨_,_,.right Right.after du dp,fit_after mu mp⟩
  | foot ok => exact ⟨_,_,.terminal (.foot ok),by intro gap; simp [Raw.front]⟩
  | node ok _ ih =>
    obtain ⟨u,v,du,mu⟩ := ih
    exact ⟨_,_,.wrap (Wrap.node ok) (.terminal Term.empty) du,by intro gap; simpa only [Raw.front,Option.toList_none,List.nil_append,List.append_nil] using mu gap⟩
  | nodeAdj can _ _ ih jh =>
    obtain ⟨u,v,du,mu⟩ := ih; obtain ⟨p,q,dp,mp⟩ := jh
    exact ⟨_,_,.wrap (Wrap.nodeAdj can) dp du,fit_graft mp mu⟩
  | footAdj can _ ih =>
    obtain ⟨u,v,du,mu⟩ := ih
    exact ⟨_,_,.wrap (Wrap.footAdj can) du (.terminal Term.empty),fit_graft mu (by intro gap; simp [Raw.front])⟩

theorem root_exact (g : Grammar C I T) (w : List T) : Accepts (rules g) .root w ↔ Language g w := by
  constructor
  · rintro ⟨u,v,d,rfl⟩; exact sound d
  · rintro ⟨t,mem,start,x,dx,rfl⟩
    obtain ⟨u,v,du,mu⟩ := complete dx
    exact ⟨_,_,.wrap (Wrap.root mem start) (.terminal Term.empty) du,by simpa using (mu []).symm⟩

private def terms {f} (e : Forest C I T f) : List (Packed C I T) :=
  ⟨f,e⟩ :: match e with
   | .leaf _ | .foot _ => []
   | .before l r => terms l ++ terms r
   | .after l r => terms l ++ terms r
   | .node _ b => terms b

inductive Immediate : Packed C I T → Packed C I T → Prop where
  | beforeL : Immediate ⟨_,.before l r⟩ ⟨_,l⟩
  | beforeR : Immediate ⟨_,.before l r⟩ ⟨_,r⟩
  | afterL : Immediate ⟨_,.after l r⟩ ⟨_,l⟩
  | afterR : Immediate ⟨_,.after l r⟩ ⟨_,r⟩
  | node : Immediate ⟨_,.node s b⟩ ⟨_,b⟩

private theorem self_term {f} (e : Forest C I T f) : (⟨f,e⟩ : Packed C I T) ∈ terms e := by
  cases e <;> simp [terms]

private theorem child_term {p q : Packed C I T} (near : Immediate p q) : q ∈ terms p.2 := by
  cases near <;> simp [terms,self_term]

private theorem all_terms_down {f} (e : Forest C I T f) {p q : Packed C I T} (hp : p ∈ terms e)
    (near : Immediate p q) : q ∈ terms e := by
  induction e with
  | leaf a =>
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p; cases near
  | foot s =>
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at hp
    subst p; cases near
  | before l r il ir =>
    rcases List.mem_cons.mp hp with rfl|rest
    · exact child_term near
    · rcases List.mem_append.mp rest with left|right
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (il left)))
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (ir right)))
  | after l r il ir =>
    rcases List.mem_cons.mp hp with rfl|rest
    · exact child_term near
    · rcases List.mem_append.mp rest with left|right
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (il left)))
      · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr (ir right)))
  | node s b ih =>
    rcases List.mem_cons.mp hp with rfl|rest
    · exact child_term near
    · exact List.mem_cons_of_mem _ (ih rest)

private def origins (g : Grammar C I T) (indices : List I) : List (Packed C I T) :=
  (g.initial.map fun t => ⟨_,.node t.root t.children⟩) ++ (indices.map fun i => ⟨_,aux g i⟩)

private def addresses (g : Grammar C I T) (indices : List I) :=
  (origins g indices).flatMap fun p => terms p.2

private theorem address_down {g : Grammar C I T} {is : List I} {p q : Packed C I T}
    (hp : p ∈ addresses g is) (near : Immediate p q) : q ∈ addresses g is := by
  obtain ⟨o,ho,mem⟩ := List.mem_flatMap.mp hp
  exact List.mem_flatMap.mpr ⟨o,ho,all_terms_down o.2 mem near⟩

private def names (g : Grammar C I T) (indices : List I) :=
  Name.root :: Name.empty :: (addresses g indices).map Name.tree

private theorem tree_named {g : Grammar C I T} {is : List I} {p : Packed C I T} :
    Name.tree p ∈ names g is ↔ p ∈ addresses g is := by simp [names]

private theorem origin_named {g : Grammar C I T} {is : List I} (p : Packed C I T) (hp : p ∈ origins g is) :
    Name.tree p ∈ names g is :=
  tree_named.mpr (List.mem_flatMap.mpr ⟨p,hp,self_term p.2⟩)

private theorem children_named (g : Grammar C I T) (is : List I) (all : ∀ i, i ∈ is)
    {a b c : Name C I T} (mem : a ∈ names g is)
    (rule : (rules g).left a b c ∨ (rules g).right a b c ∨ (rules g).wrap a b c) :
    b ∈ names g is ∧ c ∈ names g is := by
  have down {p q : Packed C I T} (hp : Name.tree p ∈ names g is) (edge : Immediate p q) :=
    tree_named.mpr (address_down (tree_named.mp hp) edge)
  have empty : Name.empty ∈ names g is := by simp [names]
  have auxiliary (i : I) : nt (aux g i) ∈ names g is :=
    origin_named _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,all i,rfl⟩)))
  rcases rule with left|right|wrap
  · cases left; exact ⟨down mem .beforeL,down mem .beforeR⟩
  · cases right; exact ⟨down mem .afterL,down mem .afterR⟩
  · cases wrap with
    | root chosen startOK =>
      exact ⟨empty,origin_named _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,chosen,rfl⟩)))⟩
    | node => exact ⟨empty,down mem .node⟩
    | nodeAdj => exact ⟨auxiliary _,down mem .node⟩
    | footAdj => exact ⟨auxiliary _,empty⟩

/-- A finite closed set of source names suffices, even when the type of
all syntactically imaginable subtrees is infinite. -/
theorem from_closed_names {A T : Type} (h : HeadRules A T) (s : A) (ns : List A) (root : s ∈ ns)
    (closedNames : ∀ {a b c}, a ∈ ns → (h.left a b c ∨ h.right a b c ∨ h.wrap a b c) → b ∈ ns ∧ c ∈ ns) :
    IsHeadLanguage (Accepts h s) := by
  classical
  let index (a : A) (ha : a ∈ ns) := (List.mem_iff_get.mp ha).choose
  have get (a : A) (ha : a ∈ ns) : ns.get (index a ha)=a := (List.mem_iff_get.mp ha).choose_spec
  let out := pullHead h ns.get
  have lift {a u v} (t : Head h a u v) : ∀ ha : a ∈ ns, Head out (index a ha) u v := by
    induction t with
    | terminal r => intro ha; exact .terminal (by simpa only [out,pullHead,get] using r)
    | left r _ _ ih jh =>
      intro ha; obtain ⟨hb,hc⟩ := closedNames ha (Or.inl r)
      exact .left (by simpa only [out,pullHead,get] using r) (ih hb) (jh hc)
    | right r _ _ ih jh =>
      intro ha; obtain ⟨hb,hc⟩ := closedNames ha (Or.inr (Or.inl r))
      exact .right (by simpa only [out,pullHead,get] using r) (ih hb) (jh hc)
    | wrap r _ _ ih jh =>
      intro ha; obtain ⟨hb,hc⟩ := closedNames ha (Or.inr (Or.inr r))
      exact .wrap (by simpa only [out,pullHead,get] using r) (ih hb) (jh hc)
  refine ⟨ns.length,out,index s root,?_⟩
  intro w
  constructor
  · rintro ⟨u,v,t,rfl⟩; exact ⟨u,v,by simpa only [get] using decode_tree t,rfl⟩
  · rintro ⟨u,v,t,rfl⟩; exact ⟨u,v,lift t root,rfl⟩

theorem finite_head (g : Grammar C I T) (indices : List I) (all : ∀ i, i ∈ indices) : IsHeadLanguage (Language g) := by
  obtain ⟨n,h,s,eq⟩ := from_closed_names (rules g) .root (names g indices) (by simp [names])
    (children_named g indices all)
  exact ⟨n,h,s,fun w => (eq w).trans (root_exact g w)⟩

theorem of_tag {L : List T → Prop} (tag : IsTAL L) : IsHeadLanguage L := by
  obtain ⟨_,n,g,lang⟩ := tag
  obtain ⟨v,h,s,exact⟩ := finite_head g (List.finRange n) List.mem_finRange
  exact ⟨v,h,s,fun w => (exact w).trans (lang w)⟩

end TreeAdjoiningLanguages.TAGToHead
