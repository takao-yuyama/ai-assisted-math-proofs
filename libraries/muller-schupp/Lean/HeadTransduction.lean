import GrammarDifferences

/-! Head-grammar transduction by a finite-state graph whose edges may read
or emit epsilon. A pair of paths follows the two components of a head. -/
namespace MullerSchupp.HeadTransduction
open MullerSchupp.HeadSimulation
variable {N T U Q : Type}
abbrev Edges (Q T U : Type) := Q → Option T → Option U → Q → Prop

inductive Path (E : Edges Q T U) : Q → List T → List U → Q → Prop where
  | nil (p) : Path E p [] [] p
  | cons {p a b q x y r} : E p a b q → Path E q x y r →
      Path E p (a.toList++x) (b.toList++y) r

theorem Path.join {E : Edges Q T U} {p q r u v x y}
    (a : Path E p u x q) (b : Path E q v y r) : Path E p (u++v) (x++y) r := by
  induction a with
  | nil => simpa using b
  | cons edge _ ih => simpa [List.append_assoc] using Path.cons edge (ih b)

theorem Path.split {E : Edges Q T U} {p q w out} (run : Path E p w out q)
    {u v : List T} (same : w = u++v) :
    ∃ t l r, out=l++r ∧ Path E p u l t ∧ Path E t v r q := by
  induction run generalizing u v with
  | nil p =>
    have e := List.append_eq_nil_iff.mp same.symm
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨p,[],[],rfl,.nil p,.nil p⟩
  | @cons p a b q x y r edge tail ih =>
    cases u with
    | nil =>
      simp only [List.nil_append] at same
      exact ⟨p,[],_,rfl,.nil p,same ▸ Path.cons edge tail⟩
    | cons c cs =>
      cases a with
      | none =>
        obtain ⟨t,l,r',e,first,second⟩ := ih same
        exact ⟨t,b.toList++l,r',by simp [e,List.append_assoc],.cons edge first,second⟩
      | some a =>
        simp at same
        obtain ⟨rfl,h⟩ := same
        obtain ⟨t,l,r',e,first,second⟩ := ih h
        exact ⟨t,b.toList++l,r',by simp [e,List.append_assoc],.cons edge first,second⟩

inductive Name (N Q T U : Type) where
  | tag (A : N) (p q r s : Q)
  | emitL (b : Option U)
  | emitR (b : Option U)
  | scanL (p : Q) (a : Option T) (q : Q)
  | scanR (p : Q) (a : Option T) (q : Q)
  | root
  deriving DecidableEq

inductive Terminal : Name N Q T U → Option U → Option U → Prop where
  | emitL (b) : Terminal (.emitL b) b none
  | emitR (b) : Terminal (.emitR b) none b
  | emptyL (p) : Terminal (.scanL p none p) none none
  | emptyR (p) : Terminal (.scanR p none p) none none

inductive Left (h : HeadRules N T) (E : Edges Q T U) (start : N) (first last : Q) :
    Name N Q T U → Name N Q T U → Name N Q T U → Prop where
  | join {A B C p i j q r s} : h.left A B C →
      Left h E start first last (.tag A p q r s) (.tag B p i i j) (.tag C j q r s)
  | leaf {A a b p q r s} : h.terminal A a b →
      Left h E start first last (.tag A p q r s) (.scanL p a q) (.scanR r b s)
  | scan {p i b t a j q} : E p i b t → i.toList ++ j.toList=a.toList →
      Left h E start first last (.scanL p a q) (.emitL b) (.scanL t j q)
  | root (t) : Left h E start first last .root (.emitL none) (.tag start first t t last)

inductive Right (h : HeadRules N T) (E : Edges Q T U) :
    Name N Q T U → Name N Q T U → Name N Q T U → Prop where
  | join {A B C p q r i j s} : h.right A B C →
      Right h E (.tag A p q r s) (.tag B p q r i) (.tag C i j j s)
  | scan {p i b t a j q} : E p i b t → i.toList ++ j.toList=a.toList →
      Right h E (.scanR p a q) (.emitR b) (.scanR t j q)

inductive Wrap (h : HeadRules N T) : Name N Q T U → Name N Q T U → Name N Q T U → Prop where
  | join {A B C p i q r j s} : h.wrap A B C →
      Wrap h (.tag A p q r s) (.tag B p i j s) (.tag C i q r j)

def grammar (h : HeadRules N T) (E : Edges Q T U) (start : N) (first last : Q) :
    HeadRules (Name N Q T U) U :=
  ⟨Terminal,Left h E start first last,Right h E,Wrap h⟩

def Meaning (h : HeadRules N T) (E : Edges Q T U) (start : N) (first last : Q) :
    Name N Q T U → List U → List U → Prop
  | .tag A p q r s, l, k => ∃ u v, Head h A u v ∧ Path E p u l q ∧ Path E r v k s
  | .emitL b, l, k => l=b.toList ∧ k=[]
  | .emitR b, l, k => l=[] ∧ k=b.toList
  | .scanL p a q, l, k => Path E p a.toList l q ∧ k=[]
  | .scanR p a q, l, k => l=[] ∧ Path E p a.toList k q
  | .root, l, k => ∃ u v, Head h start u v ∧ Path E first (u++v) (l++k) last

variable {h : HeadRules N T} {E : Edges Q T U} {start : N} {first last : Q}

theorem sound {name l k} (d : Head (grammar h E start first last) name l k) :
    Meaning h E start first last name l k := by
  induction d with
  | terminal rule =>
    cases rule with
    | emitL => exact ⟨rfl,rfl⟩
    | emitR => exact ⟨rfl,rfl⟩
    | emptyL => exact ⟨.nil _,rfl⟩
    | emptyR => exact ⟨rfl,.nil _⟩
  | left rule _ _ lb lc =>
    cases rule with
    | join rule =>
      obtain ⟨u,v,db,b₁,b₂⟩ := lb; obtain ⟨x,y,dc,c₁,c₂⟩ := lc
      exact ⟨_,_,.left rule db dc,(b₁.join b₂).join c₁,c₂⟩
    | leaf rule =>
      obtain ⟨b,rfl⟩ := lb; obtain ⟨rfl,c⟩ := lc
      exact ⟨_,_,.terminal rule,by simpa using b,c⟩
    | scan edge same =>
      obtain ⟨rfl,rfl⟩ := lb; obtain ⟨tail,rfl⟩ := lc
      exact ⟨by simpa [same] using Path.cons edge tail,rfl⟩
    | root =>
      obtain ⟨rfl,rfl⟩ := lb; obtain ⟨u,v,d,b,c⟩ := lc
      exact ⟨u,v,d,by simpa using b.join c⟩
  | right rule _ _ lb lc =>
    cases rule with
    | join rule =>
      obtain ⟨u,v,db,b₁,b₂⟩ := lb; obtain ⟨x,y,dc,c₁,c₂⟩ := lc
      exact ⟨_,_,.right rule db dc,b₁,b₂.join (c₁.join c₂)⟩
    | scan edge same =>
      obtain ⟨rfl,rfl⟩ := lb; obtain ⟨rfl,tail⟩ := lc
      exact ⟨rfl,by simpa [same] using Path.cons edge tail⟩
  | wrap rule _ _ lb lc =>
    cases rule with
    | join rule =>
      obtain ⟨u,v,db,b₁,b₂⟩ := lb; obtain ⟨x,y,dc,c₁,c₂⟩ := lc
      exact ⟨_,_,.wrap rule db dc,b₁.join c₁,c₂.join b₂⟩

private theorem scan_complete {p q w y} (path : Path E p w y q) (a : Option T) (eq : w=a.toList) :
    Head (grammar h E start first last) (.scanL p a q) y [] ∧
    Head (grammar h E start first last) (.scanR p a q) [] y := by
  induction path generalizing a with
  | nil =>
    cases a with
    | none => exact ⟨Head.terminal (h := grammar h E start first last) (Terminal.emptyL _),
        Head.terminal (h := grammar h E start first last) (Terminal.emptyR _)⟩
    | some t => simp at eq
  | @cons p i b t xs ys r edge tail ih =>
    have small : xs.length ≤ 1 := by
      have len := congrArg List.length eq
      have bound : a.toList.length ≤ 1 := by cases a <;> simp
      rw [List.length_append] at len; omega
    obtain ⟨j,hj⟩ : ∃ j : Option T, xs=j.toList := by
      cases xs with
      | nil => exact ⟨none,rfl⟩
      | cons c cs =>
        have empty : cs=[] := by simpa using small
        exact ⟨some c,by simp [empty]⟩
    obtain ⟨l,r⟩ := ih j hj
    have valid : i.toList++j.toList=a.toList := hj ▸ eq
    constructor
    · simpa using Head.left (h := grammar h E start first last) (.scan edge valid)
        (Head.terminal (.emitL b)) l
    · simpa using Head.right (h := grammar h E start first last) (.scan edge valid)
        (Head.terminal (.emitR b)) r

theorem complete {A u v} (d : Head h A u v) {p q r s l k}
    (a : Path E p u l q) (b : Path E r v k s) :
    Head (grammar h E start first last) (.tag A p q r s) l k := by
  induction d generalizing p q r s l k with
  | terminal rule =>
    simpa using Head.left (h := grammar h E start first last) (.leaf rule)
      (scan_complete a _ rfl).1 (scan_complete b _ rfl).2
  | left rule _ _ ih jh =>
    obtain ⟨j,uv,x,eq,pair,c₁⟩ := a.split rfl
    obtain ⟨i,u,v,eq',b₁,b₂⟩ := pair.split rfl
    subst l; subst uv
    exact .left (.join rule) (ih b₁ b₂) (jh c₁ b)
  | right rule _ _ ih jh =>
    obtain ⟨i,v,xy,eq,b₂,pair⟩ := b.split rfl
    obtain ⟨j,x,y,eq',c₁,c₂⟩ := pair.split rfl
    subst k; subst xy
    exact .right (.join rule) (ih a b₂) (jh c₁ c₂)
  | wrap rule _ _ ih jh =>
    obtain ⟨i,u,x,eq,b₁,c₁⟩ := a.split rfl
    obtain ⟨j,y,v,eq',c₂,b₂⟩ := b.split rfl
    subst l; subst k
    exact .wrap (.join rule) (ih b₁ b₂) (jh c₁ c₂)

def Accepted (h : HeadRules N T) (A : N) (w : List T) :=
  ∃ u v, Head h A u v ∧ u++v=w

theorem root_exact (w : List U) :
    Accepted (grammar h E start first last) .root w ↔
      ∃ u, Accepted h start u ∧ Path E first u w last := by
  constructor
  · rintro ⟨x,y,d,rfl⟩
    obtain ⟨u,v,tree,path⟩ := sound d
    exact ⟨u++v,⟨u,v,tree,rfl⟩,path⟩
  · rintro ⟨_,⟨u,v,tree,rfl⟩,path⟩
    obtain ⟨t,x,y,rfl,px,py⟩ := path.split rfl
    have d := Head.left (h := grammar h E start first last) (.root t)
      (Head.terminal (.emitL none)) (complete tree px py)
    exact ⟨x,y,by simpa using d,rfl⟩

end MullerSchupp.HeadTransduction
