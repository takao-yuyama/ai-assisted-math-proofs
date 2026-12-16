import SurfaceMCFGGroup
import SurfaceMCFGIncidence

/-! The involution which identifies the word Cayley graph with the dual
graph of the standard surface presentation. -/

namespace WellNestedWordProblem.SurfaceMCFG.Cayley
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Hom)
open MullerSchupp.PathGrowth
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.SurfaceMCFG.Cells (coface oriented_incidence)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] inv_product inv_invol inv_left inv_left'

def dualA {G : Type} [GroupLaw G] (a b : G) := a ⋆ ι b ⋆ ι a
def dualB {G : Type} [GroupLaw G] (a b : G) := comm a b ⋆ ι a

theorem dual_comm {G : Type} [GroupLaw G] (a b : G) :
    comm (dualA a b) (dualB a b)=ι(comm a b) := by
  simp [comm,dualA,dualB,GroupLaw.assoc]

theorem dual_AA {G : Type} [GroupLaw G] (a b : G) : dualA (dualA a b) (dualB a b)=a := by
  simp [comm,dualA,dualB,GroupLaw.assoc]

theorem dual_BB {G : Type} [GroupLaw G] (a b : G) : dualB (dualA a b) (dualB a b)=b := by
  simp [comm,dualA,dualB,GroupLaw.assoc]

def preceding (i : Fin g) := vertex (relPrefix g i.val (by omega))

def dualBasis : Axis g→Vertex g
  | .inl i => conj (preceding i) (dualA (standard (.inl i)) (standard (.inr i)))
  | .inr i => conj (preceding i) (dualB (standard (.inl i)) (standard (.inr i)))

theorem conj_comm {G : Type} [GroupLaw G] (t a b : G) : comm (conj t a) (conj t b)=conj t (comm a b) := by
  simp [comm,conj,GroupLaw.assoc]

theorem dual_prefix (n : Nat) (h : n≤g) :
    read (signedGen dualBasis) (relPrefix g n h)=ι(vertex (relPrefix g n h)) := by
  induction n with
  | zero =>
    change 𝟙=ι(𝟙 : Vertex g)
    exact inv_unique (by simp)
  | succ n ih =>
    let i : Fin g := ⟨n,by omega⟩
    change read (signedGen dualBasis) (relPrefix g n (by omega)++handle i)=ι(vertex (relPrefix g n (by omega)++handle i))
    rw [MullerSchupp.GrammarDifferences.read_append,ih,vertex_append,read_handle,vertex_handle]
    change ι(preceding i) ⋆ comm (conj _ _) (conj _ _)=ι(preceding i ⋆ _)
    rw [conj_comm,dual_comm]
    simp [conj,GroupLaw.assoc]

def polarity (g : Nat) : Hom (Vertex g) (Vertex g) := presentedHom dualBasis (by
  change read (signedGen dualBasis) (relPrefix g g (by omega))=𝟙
  rw [dual_prefix,show vertex (relPrefix g g _)=(𝟙 : Vertex g) from relator_one g]
  exact (inv_unique (by simp)).symm)

theorem polarity_standard (i : Axis g) : (polarity g).map (standard i)=dualBasis i := presented_on_standard .. 
theorem polarity_preceding (i : Fin g) : (polarity g).map (preceding i)=ι(preceding i) := dual_prefix .. 

private theorem hom_conj {G H : Type} [GroupLaw G] [GroupLaw H] (h : Hom G H) (x y : G) :
    h.map (conj x y)=conj (h.map x) (h.map y) := by simp [conj,h.mult,h.inverse]

private theorem hom_A {G H : Type} [GroupLaw G] [GroupLaw H] (h : Hom G H) (x y : G) :
    h.map (dualA x y)=dualA (h.map x) (h.map y) := by simp [dualA,h.mult,h.inverse]

private theorem hom_B {G H : Type} [GroupLaw G] [GroupLaw H] (h : Hom G H) (x y : G) :
    h.map (dualB x y)=dualB (h.map x) (h.map y) := by simp [dualB,comm,h.mult,h.inverse]

private theorem conj_A {G : Type} [GroupLaw G] (t a b : G) : dualA (conj t a) (conj t b)=conj t (dualA a b) := by
  simp [dualA,conj,GroupLaw.assoc]
private theorem conj_B {G : Type} [GroupLaw G] (t a b : G) : dualB (conj t a) (conj t b)=conj t (dualB a b) := by
  simp [dualB,comm,conj,GroupLaw.assoc]

theorem polarity_dual (i : Axis g) : (polarity g).map (dualBasis i)=standard i := by
  cases i with
  | inl i =>
    change (polarity g).map (conj (preceding i) (dualA _ _))=_
    rw [hom_conj,hom_A,polarity_preceding,polarity_standard,polarity_standard]
    change conj _ (dualA (conj _ _) (conj _ _))=_
    rw [conj_A,dual_AA]; simp [conj,GroupLaw.assoc]
  | inr i =>
    change (polarity g).map (conj (preceding i) (dualB _ _))=_
    rw [hom_conj,hom_B,polarity_preceding,polarity_standard,polarity_standard]
    change conj _ (dualB (conj _ _) (conj _ _))=_
    rw [conj_B,dual_BB]; simp [conj,GroupLaw.assoc]

theorem polarity_invol (v : Vertex g) : (polarity g).map ((polarity g).map v)=v := by
  induction v using Quotient.inductionOn with
  | _ w =>
    change (polarity g).map ((polarity g).map (vertex w))=vertex w
    induction w with
    | nil => simp [vertex_empty,(polarity g).unit]
    | cons s l ih =>
      change (polarity g).map ((polarity g).map (vertex ([s]++l)))=vertex ([s]++l)
      rw [vertex_append,(polarity g).mult,(polarity g).mult,ih]
      congr 1
      rw [vertex_letter]
      cases e : forward s <;> simp [signedGen,e,(polarity g).inverse,polarity_standard,polarity_dual]

private theorem handle_inside (g n : Nat) (h : n≤g) (i : Fin g) (hi : i.val<n) :
    ∃post, relPrefix g n h=relPrefix g i.val (by omega)++handle i++post := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i.val=n
    · subst n; exact ⟨[],by simp [relPrefix]⟩
    · obtain ⟨tail,z⟩ := ih (by omega) (by omega)
      refine ⟨tail++handle ⟨n,by omega⟩,?_⟩
      rw [relPrefix,z,List.append_assoc]

private theorem specific_coface (e : Edge g) (b : Bool) (pre post : Word g)
    (split : relator g=pre++generator e.2 b::post) :
    coface e b=follow e.1 (back (if b then pre else pre++[generator e.2 b])) := by
  let s := generator e.2 b
  let v := follow e.1 (back (if b then pre else pre++[s]))
  apply Eq.symm
  apply (oriented_incidence v e b).mp
  rw [split,walk_append]
  apply List.mem_append_right
  apply List.mem_cons.mpr
  apply Or.inl
  have loop (w : Word g) : follow e.1 (back w++w)=e.1 := (is_loop e.1 _).mpr (back_front w)
  cases b <;> simp [pointArc,v,s,advance,←follow_append,loop]

def across : Axis g→Vertex g
  | .inl i => dualBasis (.inl i)
  | .inr i => ι(dualBasis (.inr i))

/-- The two faces adjacent to each positively oriented Cayley edge. -/
theorem dual_edge (e : Edge g) : coface e false=coface e true ⋆ across e.2 := by
  obtain ⟨v,s⟩ := e
  cases s with
  | inl i =>
    let p := relPrefix g i.val (by omega)
    obtain ⟨tail,form⟩ := handle_inside g g (by omega) i i.isLt
    have plus : relator g=p++.a i true::.b i true::.a i false::.b i false::tail := by
      simpa only [p,relator,handle,List.append_assoc,List.cons_append,List.nil_append] using form
    have minus : relator g=(p++[.a i true,.b i true])++.a i false::.b i false::tail := by simpa [List.append_assoc] using plus
    rw [specific_coface (v,.inl i) false _ _ minus,specific_coface (v,.inl i) true _ _ plus]
    simp only [Bool.false_eq_true,ite_false,ite_true,follow_mul,vertex_back,vertex_append,inv_product]
    change v ⋆ (ι(vertex [Letter.a i false]) ⋆ (ι(vertex [Letter.a i true,Letter.b i true]) ⋆ ι(vertex p)))=_
    rw [word_read [Letter.a i false],word_read [Letter.a i true,Letter.b i true]]
    simp [across,dualBasis,conj,dualA,preceding,p,MullerSchupp.GrammarDifferences.read,signedGen,forward,axis,GroupLaw.assoc]
  | inr i =>
    let p := relPrefix g i.val (by omega)
    obtain ⟨tail,form⟩ := handle_inside g g (by omega) i i.isLt
    have raw : relator g=p++.a i true::.b i true::.a i false::.b i false::tail := by
      simpa only [p,relator,handle,List.append_assoc,List.cons_append,List.nil_append] using form
    have plus : relator g=(p++[.a i true])++.b i true::.a i false::.b i false::tail := by simpa [List.append_assoc] using raw
    have minus : relator g=(p++[.a i true,.b i true,.a i false])++.b i false::tail := by simpa [List.append_assoc] using raw
    rw [specific_coface (v,.inr i) false _ _ minus,specific_coface (v,.inr i) true _ _ plus]
    simp only [Bool.false_eq_true,ite_false,ite_true,follow_mul,vertex_back,vertex_append,inv_product]
    simp only [generator]
    rw [word_read [Letter.b i false],word_read [Letter.a i true,Letter.b i true,Letter.a i false],word_read [Letter.a i true]]
    simp [across,dualBasis,conj,dualB,comm,preceding,p,MullerSchupp.GrammarDifferences.read,signedGen,forward,axis,GroupLaw.assoc]

noncomputable def edgeAt (f : Vertex g) (s : Axis g) : Edge g :=
  (follow f (Cells.sideWord (generator s true)),s)

@[simp] theorem edgeAt_plus (f : Vertex g) (s : Axis g) : coface (edgeAt f s) true=f := by
  simp [Cells.coface,edgeAt]

@[simp] theorem edgeAt_coface (e : Edge g) : edgeAt (coface e true) e.2=e := by
  simp [Cells.coface,edgeAt]

def preserve (i : Axis g) : Bool := match i with | .inl _ => true | .inr _ => false

noncomputable def primalEdge (e : Edge g) : Edge g :=
  ((polarity g).map (coface e (preserve e.2)),e.2)

noncomputable def dualEdge (e : Edge g) : Edge g := edgeAt
  ((polarity g).map (if preserve e.2 then e.1 else advance e.1 (generator e.2 true))) e.2

theorem primal_ends (e : Edge g) :
    advance (primalEdge e).1 (generator e.2 true)=(polarity g).map (coface e (!preserve e.2)) := by
  obtain ⟨x,i⟩ := e
  cases i with
  | inl i =>
    change advance ((polarity g).map (coface (x,.inl i) true)) _=(polarity g).map (coface _ false)
    rw [dual_edge]
    simp [(polarity g).mult,across,polarity_dual,advance,follow_mul,signedGen]
  | inr i =>
    change advance ((polarity g).map (coface (x,.inr i) false)) _=(polarity g).map (coface _ true)
    rw [dual_edge]
    simp [advance,follow_mul,(polarity g).mult,(polarity g).inverse,across,polarity_dual,signedGen,GroupLaw.assoc]

theorem dual_primal (e : Edge g) : dualEdge (primalEdge e)=e := by
  have end_ := primal_ends e
  cases b : preserve e.2
  · change edgeAt ((polarity g).map (if preserve e.2 then _ else advance (primalEdge e).1 (generator e.2 true))) _=_
    rw [b,ite_eq_right (by decide),end_,b]
    simp
    rw [polarity_invol]; exact edgeAt_coface _
  · change edgeAt ((polarity g).map (if preserve e.2 then (polarity g).map (coface e (preserve e.2)) else _)) _=_
    rw [b,ite_eq_left (by decide),polarity_invol]
    exact edgeAt_coface _

theorem primal_dual (e : Edge g) : primalEdge (dualEdge e)=e := by
  obtain ⟨x,i⟩ := e
  cases i with
  | inl i =>
    change ((polarity g).map (coface (edgeAt ((polarity g).map x) (.inl i)) true), Sum.inl i)=(x,Sum.inl i)
    rw [edgeAt_plus,polarity_invol]
  | inr i =>
    change ((polarity g).map (coface (edgeAt ((polarity g).map (advance x (generator (.inr i) true))) (.inr i)) false),Sum.inr i)=(x,Sum.inr i)
    rw [dual_edge,edgeAt_plus,(polarity g).mult,polarity_invol]
    simp [across,edgeAt,(polarity g).inverse,polarity_dual,advance,follow_mul,signedGen,GroupLaw.assoc]

end WellNestedWordProblem.SurfaceMCFG.Cayley
