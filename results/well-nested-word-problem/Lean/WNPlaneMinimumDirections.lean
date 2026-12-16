import WNPlaneSyllableArcs
import WNPlaneAntipodalSupport

/-! Every coincidence of two prefix-conjugated directions in a shortest
cyclic relation occurs at two opposite positions. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (conj Related)
attribute [local instance] WNPlane.projectInstance
variable {G : Type} [Group G]

def direction (w : List G) (i : Fin w.length) := conj (w.take i.val).prod w[i.val]

private theorem conjugation (a b : G) : conj a b=a*b*a⁻¹ := rfl

private theorem forward_arc (z a p b : G) (r : Related (conj z a) (conj (z*a*p) b)) :
    Related a (conj p b) := by
  have hr := MullerSchupp.ParentCosets.related_conj (z*a)⁻¹ r
  have h₁ : conj (z*a)⁻¹ (conj z a)=a := by simp only [conjugation]; group
  have h₂ : conj (z*a)⁻¹ (conj (z*a*p) b)=conj p b := by simp only [conjugation]; group
  simpa only [h₁,h₂] using hr

private theorem reverse_arc (q a p b : G) (rel : Related a (conj p b)) (unit : q*a*p=b⁻¹) :
    Related b (conj q a) := by
  have h := MullerSchupp.ParentCosets.related_conj (q*a) rel
  have eq : conj (q*a) a=conj q a := by simp only [conjugation]; group
  have eb : conj (q*a) (conj p b)=b := by
    rw [←MullerSchupp.ParentCosets.conj_comp,show MullerSchupp.GroupComparisons.GroupLaw.mul (q*a) p=b⁻¹ from unit]
    simp only [conjugation]; group
  exact MullerSchupp.ParentCosets.related_symm (eb ▸ eq ▸ h)

theorem minimum_directions (S : PowerAlphabet G) (w : List G) (rel : CyclicRelation S w)
    (minimal : ∀v,CyclicRelation S v→w.length≤v.length) : OppositeOnly (direction w) := by
  intro i j ij coincide
  let z := w.take i.val
  let a := w[i.val]
  let b := w[j.val]
  let p := (w.drop (i.val+1)).take (j.val-(i.val+1))
  let y := w.drop (j.val+1)
  have lt : i.val<j.val := ij
  have split : w.take j.val=z++a::p := by
    have e := List.take_add (l:=w) (i:=i.val+1) (j:=j.val-(i.val+1))
    rw [show i.val+1+(j.val-(i.val+1))=j.val by omega,List.take_succ_eq_append_getElem i.isLt] at e
    simpa only [z,p,a,List.append_assoc,List.singleton_append] using e
  have total : w=z++a::(p++b::y) := by
    have e := (List.take_append_drop j.val w).symm
    rw [split,List.drop_eq_getElem_cons j.isLt] at e
    simpa [b,y,List.append_assoc] using e
  have plen : p.length=j.val-(i.val+1) := by simp [p]
  have zlen : z.length=i.val := by simp [z,Nat.le_of_lt i.isLt]
  have ylen : y.length=w.length-(j.val+1) := by simp [y]
  have front : Related a (conj p.prod b) := by
    apply forward_arc z.prod
    change Related (conj z.prod a) (conj (w.take j.val).prod b) at coincide
    simpa [split,mul_assoc] using coincide
  have eq := rel.2.2.2
  rw [total] at eq
  have turns : y.prod*(z.prod*a*p.prod*b)=1 := mul_eq_one_comm.mp (by simpa [mul_assoc] using eq)
  have back := reverse_arc (y++z).prod a p.prod b front
    (eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using turns))
  have chain := (sep_chain _).mp rel.2.2.1
  rw [total] at chain
  have h₁ : (z++((a::(p++[b]))++(y++(z++a::(p++b::y))))).IsChain (fun x y => ¬Related x y) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using chain
  have h₂ : ((z++a::p)++((b::((y++z)++[a]))++(p++b::y))).IsChain (fun x y => ¬Related x y) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using chain
  have all := rel.2.1
  rw [total] at all
  have mf (t : G) (ht : t∈a::(p++[b])) : t∈S.letters := by
    apply all t
    simp only [List.mem_cons,List.mem_append] at ht ⊢
    tauto
  have mb (t : G) (ht : t∈b::((y++z)++[a])) : t∈S.letters := by
    apply all t
    simp only [List.mem_cons,List.mem_append] at ht ⊢
    tauto
  obtain ⟨v,hv,len⟩ := reflected_relation S p mf ((sep_chain _).mpr h₁.right_of_append.left_of_append) front
  obtain ⟨u,hu,siz⟩ := reflected_relation S (y++z) mb ((sep_chain _).mpr h₂.right_of_append.left_of_append) back
  have f := minimal v hv; have k := minimal u hu
  rw [len,plen] at f
  rw [siz,List.length_append,ylen,zlen] at k
  have jl := j.isLt
  omega

#print axioms minimum_directions
end WNPlane.ShortCoset
