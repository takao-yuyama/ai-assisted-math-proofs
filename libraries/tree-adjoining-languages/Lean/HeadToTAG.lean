import ElementaryTAG
import HeadLanguage
import HeadRegular

namespace TreeAdjoiningLanguages.HeadToTAG
open TreeAdjoiningLanguages.ElementaryTAG MullerSchupp.HeadLanguage MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences
variable {A I T : Type}

def stop (a : A) : Site A I := ⟨a,fun _ => False,false⟩
def need (a : A) : Site A I := ⟨a,fun _ => True,true⟩

def lhs : Production A T → A
  | .term a .. | .left a .. | .right a .. | .wrap a .. => a

def body (r : Production A T) : Forest A I T (some (lhs r)) :=
  match r with
  | .term a s t => .before (.leaf s) (.after (.foot (stop a)) (.leaf t))
  | .left a b c => .before (.node (need b) (.leaf none)) (.node (need c) (.foot (stop a)))
  | .right a b c => .after (.node (need b) (.foot (stop a))) (.node (need c) (.leaf none))
  | .wrap a b c => .node (need b) (.node (need c) (.foot (stop a)))

def grammar (rs : List (Production A T)) (s : A) : Grammar A (Fin rs.length) T where
  start := s
  initial := [⟨need s,.leaf none⟩]
  auxiliary i := ⟨stop (lhs (rs.get i)),body (rs.get i)⟩

private def Use (h : HeadRules A T) (s : Site A I) (inside out : List T) : Prop :=
  (s.obligatory=false ∧ out=inside) ∨
    ((∃ i, s.allow i) ∧ ∃ u v, Head h s.cat u v ∧ out=(u++inside)++v)

private def Interpreted (h : HeadRules A T) {f} : Forest A I T f → List T → List T → Prop
  | .leaf a,_,out => out=a.toList
  | .foot s,gap,out => Use h s gap out
  | .before l r,gap,out | .after l r,gap,out =>
    ∃ x y, Interpreted h l gap x ∧ Interpreted h r gap y ∧ out=x++y
  | .node s b,gap,out => ∃ x, Interpreted h b gap x ∧ Use h s x out

private theorem stopped {h : HeadRules A T} {a : A} {x y : List T} :
    Use h (stop a : Site A I) x y ↔ y=x := by simp [Use,stop]

private theorem needed {h : HeadRules A T} {a : A} {x y : List T}
    (yes : Use h (need a : Site A I) x y) :
    ∃ u v, Head h a u v ∧ y=(u++x)++v := by
  rcases yes with ⟨bad,_⟩|⟨_,go⟩
  · cases bad
  · exact go

private theorem production_interpretation {h : HeadRules A T} (r : Production A T) (valid : r.Valid h)
    (gap out : List T) (p : Interpreted h (body r : Forest A I T _) gap out) :
    ∃ u v, Head h (lhs r) u v ∧ out=(u++gap)++v := by
  cases r with
  | term a s t =>
    obtain ⟨_,_,rfl,⟨_,_,hole,rfl,rfl⟩,rfl⟩ := p
    obtain rfl := stopped.mp hole
    exact ⟨_,_,.terminal valid,by simp [List.append_assoc]⟩
  | left a b c =>
    obtain ⟨_,_,⟨_,rfl,first⟩,⟨_,foot,second⟩,rfl⟩ := p
    obtain rfl := stopped.mp foot
    obtain ⟨u,v,du,rfl⟩ := needed first
    obtain ⟨x,y,dx,rfl⟩ := needed second
    exact ⟨_,_,.left valid du dx,by simp [List.append_assoc]⟩
  | right a b c =>
    obtain ⟨_,_,⟨_,foot,first⟩,⟨_,rfl,second⟩,rfl⟩ := p
    obtain rfl := stopped.mp foot
    obtain ⟨u,v,du,rfl⟩ := needed first
    obtain ⟨x,y,dx,rfl⟩ := needed second
    exact ⟨_,_,.right valid du dx,by simp [List.append_assoc]⟩
  | wrap a b c =>
    obtain ⟨_,⟨_,foot,second⟩,first⟩ := p
    obtain rfl := stopped.mp foot
    obtain ⟨u,v,du,rfl⟩ := needed first
    obtain ⟨x,y,dx,rfl⟩ := needed second
    exact ⟨_,_,.wrap valid du dx,by simp [List.append_assoc]⟩

private theorem sound {h : HeadRules A T} (book : FiniteRules h) (s : A) {f e t}
    (derived : @Derived A (Fin book.all.length) T (grammar book.all s) f e t) :
    ∀ gap, Interpreted h e gap (t.front gap) := by
  let g := grammar book.all s
  have applyAux {i : Fin book.all.length} {site : Site A (Fin book.all.length)} (can : g.admits site i)
      {v a : List T} (interp : Interpreted h (.node (g.auxiliary i).root (g.auxiliary i).children) v a) :
      Use h site v a := by
    obtain ⟨inner,pp,op⟩ := interp
    have equal : a=inner := stopped.mp op
    obtain ⟨x,y,d,val⟩ := production_interpretation (book.all.get i)
      ((book.member_iff _).mp (List.get_mem _ i)) v inner pp
    have cat : lhs (book.all.get i)=site.cat := can.2
    exact Or.inr ⟨⟨i,can.1⟩,x,y,cat ▸ d,equal.trans val⟩
  induction derived with
  | leaf => intro _; rfl
  | before _ _ ih jh => exact fun gap => ⟨_,_,ih gap,jh gap,rfl⟩
  | after _ _ ih jh => exact fun gap => ⟨_,_,ih gap,jh gap,rfl⟩
  | foot ok => exact fun _ => Or.inl ⟨ok,rfl⟩
  | footAdj can _ ih =>
    intro gap; rw [Raw.graft_front]; exact applyAux can (ih gap)
  | node ok _ ih => exact fun gap => ⟨_,ih gap,Or.inl ⟨ok,rfl⟩⟩
  | nodeAdj can _ _ ih jh =>
    intro gap; rw [Raw.graft_front]; exact ⟨_,ih gap,applyAux can (jh _)⟩

theorem recognize_sound {h : HeadRules A T} (book : FiniteRules h) (s : A) {w : List T}
    (tree : Language (grammar book.all s) w) : Accepts h s w := by
  obtain ⟨init,member,_,t,dt,rfl⟩ := tree
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨_,rfl,inner⟩ := sound book s dt []
  obtain ⟨u,v,du,e⟩ := needed inner
  exact ⟨u,v,du,by simpa using e.symm⟩

private def Produces (g : Grammar A I T) {f} (e : Forest A I T f) (F : List T → List T) :=
  ∃ t, Derived g e t ∧ ∀ gap, t.front gap=F gap

private theorem produced_leaf (g : Grammar A I T) (a : Option T) :
    Produces g (.leaf a) (fun _ => a.toList) := ⟨_,.leaf,fun _ => rfl⟩
private theorem produced_foot (g : Grammar A I T) (a : A) :
    Produces g (.foot (stop a)) id := ⟨_,.foot rfl,fun _ => rfl⟩
private theorem produced_before {g : Grammar A I T} {f : Option A}
    {l : Forest A I T none} {r : Forest A I T f} {F V : List T → List T}
    (pl : Produces g l F) (pr : Produces g r V) :
    Produces g (.before l r) (fun w => F w ++ V w) := by
  obtain ⟨x,dx,hx⟩ := pl; obtain ⟨y,dy,hy⟩ := pr
  exact ⟨_,.before dx dy,fun w => by simp [Raw.front,hx,hy]⟩
private theorem produced_after {g : Grammar A I T} {a : A}
    {l : Forest A I T (some a)} {r : Forest A I T none} {F V : List T → List T}
    (pl : Produces g l F) (pr : Produces g r V) :
    Produces g (.after l r) (fun w => F w ++ V w) := by
  obtain ⟨x,dx,hx⟩ := pl; obtain ⟨y,dy,hy⟩ := pr
  exact ⟨_,.after dx dy,fun w => by simp [Raw.front,hx,hy]⟩

private def Real (g : Grammar A I T) (a : A) (u v : List T) := ∃ i : I,
  (g.auxiliary i).root.cat=a ∧
    Produces g (.node (g.auxiliary i).root (g.auxiliary i).children) (fun gap => (u++gap)++v)

private theorem insert {g : Grammar A I T} {a : A} {u v : List T} {f} {b : Forest A I T f}
    {F : List T → List T} (real : Real g a u v) (host : Produces g b F) :
    Produces g (.node (need a) b) (fun w => (u++F w)++v) := by
  obtain ⟨i,eq,t,dt,front⟩ := real; obtain ⟨x,dx,hx⟩ := host
  have can : g.admits (need a) i := ⟨trivial,eq⟩
  exact ⟨_,.nodeAdj can dx dt,by intro gap; rw [Raw.graft_front,front,Raw.front,hx]⟩

private theorem real_of_body {h : HeadRules A T} (book : FiniteRules h) (s : A)
    (r : Production A T) (valid : r.Valid h) {u v : List T}
    (yield : Produces (grammar book.all s) (body r) (fun gap => (u++gap)++v)) :
    Real (grammar book.all s) (lhs r) u v := by
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp ((book.member_iff r).mpr valid)
  obtain ⟨t,dt,front⟩ := yield
  refine ⟨i,congrArg lhs eq,?_⟩
  change Produces _ (.node (stop (lhs (book.all.get i))) (body (book.all.get i))) _
  rw [eq]
  exact ⟨_,.node rfl dt,front⟩

private theorem simulate {h : HeadRules A T} (book : FiniteRules h) (s : A) {a u v} (d : Head h a u v) :
    Real (grammar book.all s) a u v := by
  let g := grammar book.all s
  induction d with
  | @terminal a x y rule =>
    apply real_of_body book s (.term a x y) rule
    simpa only [body,lhs,stop,id_eq,List.append_assoc] using
      produced_before (produced_leaf g x) (produced_after (produced_foot g a) (produced_leaf g y))
  | @left a b c u v x y rule _ _ ih jh =>
    apply real_of_body book s (.left a b c) rule
    simpa only [body,lhs,stop,id_eq,List.append_assoc,Option.toList_none,List.nil_append] using
      produced_before (insert ih (produced_leaf g none)) (insert jh (produced_foot g a))
  | @right a b c u v x y rule _ _ ih jh =>
    apply real_of_body book s (.right a b c) rule
    simpa only [body,lhs,stop,id_eq,List.append_assoc,Option.toList_none,List.nil_append] using
      produced_after (insert ih (produced_foot g a)) (insert jh (produced_leaf g none))
  | @wrap a b c u v x y rule _ _ ih jh =>
    apply real_of_body book s (.wrap a b c) rule
    simpa only [body,lhs,stop,id_eq,List.append_assoc] using insert ih (insert jh (produced_foot g a))

theorem recognize_complete {h : HeadRules A T} (book : FiniteRules h) (s : A) {w : List T}
    (tree : Accepts h s w) : Language (grammar book.all s) w := by
  obtain ⟨u,v,d,rfl⟩ := tree
  obtain ⟨raw,dr,front⟩ := insert (simulate book s d) (produced_leaf _ none)
  exact ⟨⟨need s,.leaf none⟩,by simp [grammar],rfl,raw,dr,by simpa using front []⟩

theorem of_head {L : List T → Prop} (head : IsHeadLanguage L) (letters : List T) (all : ∀ t, t ∈ letters) :
    IsTAL L := by
  obtain ⟨n,h,s,lang⟩ := head
  let book := MullerSchupp.HeadRegular.bookOfFinite h (List.finRange n) List.mem_finRange letters all
  refine ⟨n,book.all.length,grammar book.all s,?_⟩
  intro w
  exact (Iff.intro (recognize_sound book s) (recognize_complete book s)).trans (lang w)

end TreeAdjoiningLanguages.HeadToTAG
