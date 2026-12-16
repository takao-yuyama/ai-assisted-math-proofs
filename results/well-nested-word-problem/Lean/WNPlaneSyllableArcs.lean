import WNPlaneCyclicRows

/-! A common direction between the ends of a reduced arc constructs
a cyclically reduced relation of twice its syllable distance. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder conj)
open WellNestedWordProblem.PowerRays (separated)
attribute [local instance] WNPlane.projectInstance
variable {G X Y : Type} [Group G]

structure PowerAlphabet (G : Type) [Group G] where
  letters : Set G
  inv : ∀a∈letters,a⁻¹∈letters
  pow : ∀a∈letters,∀n:ℕ,0<n→a^n∈letters

def CyclicRelation (S : PowerAlphabet G) (w : List G) :=
  w≠[] ∧ (∀a∈w,a∈S.letters) ∧ separated (w++w) ∧ w.prod=1

private theorem transport_sep {l r : List G} (rels : List.Forall₂ Related l r)
    (s : separated l) : separated r := by
  induction rels with
  | nil => trivial
  | @cons a b as_ bs h t ih =>
    cases t with
    | nil => trivial
    | cons ab t =>
      exact ⟨fun v => s.1 (MullerSchupp.ParentCosets.related_trans h (MullerSchupp.ParentCosets.related_trans v (MullerSchupp.ParentCosets.related_symm ab))),ih s.2⟩

private theorem chain_join {R : X→X→Prop} {p q : List X} {b : X}
    (left : (p++[b]).IsChain R) (right : (b::q).IsChain R) : (p++b::q).IsChain R := by
  induction p with
  | nil => exact right
  | cons a p ih =>
    cases p with
    | nil => exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp left).1,right⟩
    | cons c p =>
      obtain ⟨e,back⟩ := List.isChain_cons_cons.mp left
      exact List.isChain_cons_cons.mpr ⟨e,ih back⟩

def inverseList (w : List G) := w.reverse.map (·⁻¹)

theorem inverse_prod (w : List G) : (inverseList w).prod=w.prod⁻¹ := by
  induction w with
  | nil => simp [inverseList]
  | cons a w ih =>
    simp only [inverseList,List.reverse_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_inv_rev] at ih ⊢
    rw [ih]

private theorem replace_ends {a b u v : G} (p : List G) (au : Related a u) (bv : Related b v)
    (s : separated (a::(p++[b]))) : separated (u::(p++[v])) := by
  apply transport_sep (.cons au _) s
  clear s
  induction p with | nil => exact .cons bv .nil | cons g gs ih => exact .cons (MullerSchupp.ParentCosets.related_refl _) ih

private theorem around (a b : G) (p : List G) (s : separated (a::(p++[b]))) :
    separated (b::(inverseList p++[a])) := by
  have rev := signed_reduce _ s
  have can : b⁻¹::(inverseList p++[a⁻¹])=(a::(p++[b])).reverse.map (·⁻¹) := by simp [inverseList]
  exact replace_ends _ (inverse_line b) (inverse_line a) (can ▸ rev)

theorem reflected_relation (S : PowerAlphabet G) {a b : G} (p : List G)
    (mem : ∀x∈a::(p++[b]),x∈S.letters) (s : separated (a::(p++[b])))
    (r : Related a (conj p.prod b)) :
    ∃w,CyclicRelation S w ∧ w.length=2*(p.length+1) := by
  obtain ⟨u,v,hu,hv,sig⟩ := r
  let A := a^u
  let B := b^v
  have la : Related a A := MullerSchupp.ParentCosets.related_symm (by simpa only [A,natPow_project] using WellNestedWordProblem.PowerRays.related_power a hu)
  have lb : Related b B := MullerSchupp.ParentCosets.related_symm (by simpa only [B,natPow_project] using WellNestedWordProblem.PowerRays.related_power b hv)
  have ma := S.pow a (mem a (by simp)) u hu
  have mb := S.pow b (mem b (by simp)) v hv
  have witness : ∃V:G,Related b V ∧ V∈S.letters ∧ A*p.prod*V*p.prod⁻¹=1 := by
    rw [←MullerSchupp.ParentCosets.conj_pow,natPow_project,natPow_project] at sig
    change A=p.prod*B*p.prod⁻¹ ∨ A=(p.prod*B*p.prod⁻¹)⁻¹ at sig
    rcases sig with eq|eq
    · refine ⟨B⁻¹,MullerSchupp.ParentCosets.related_trans lb (MullerSchupp.ParentCosets.related_symm (inverse_line _)),S.inv _ mb,?_⟩
      rw [eq]; group
    · refine ⟨B,lb,mb,?_⟩; rw [eq]; group
  obtain ⟨V,lv,mv,eval⟩ := witness
  let front := A::p
  let rear := V::inverseList p
  have f := (sep_chain _).mp (replace_ends p la lv s)
  have back := (sep_chain _).mp (replace_ends (inverseList p) lv la (around a b p s))
  have close : ((front++rear)++[A]).IsChain (fun x y => ¬Related x y) :=
    by simpa [front,rear,List.append_assoc] using chain_join (p:=A::p) f back
  have cycle : ((front++rear)++(front++rear)).IsChain (fun x y => ¬Related x y) :=
    chain_join (p:=front++rear) close close.left_of_append
  refine ⟨front++rear,⟨by simp [front],?_,(sep_chain _).mpr cycle,?_⟩,by simp [front,rear,inverseList]; omega⟩
  · intro x hx
    change x∈(A::p)++V::inverseList p at hx
    rcases List.mem_append.mp hx with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact ma
      · exact mem _ (by simp [h])
    · rcases List.mem_cons.mp h with rfl|h
      · exact mv
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
        exact S.inv _ (mem _ (by simp [List.mem_reverse.mp hz]))
  · simpa [front,rear,inverse_prod,mul_assoc] using eval

#print axioms reflected_relation
end WNPlane.ShortCoset
