import WNPlaneGridConjugation
import WNGroupPowerGrid

/-! Transfer the sparse palette to any finite ordering of internal opening
and closing tags and leaf tags. The support bound does not depend on the
number of nodes in the forest. -/
namespace WNPlane.ForestGrid
open GridConjugation WellNestedMCFG WellNestedWordProblem.BoundedSlices
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T I L : Type} [Group G] {r s n : ℕ}

def letters (ord : Fin n≃Token I L) : List (Token I L) := (List.finRange n).map ord

def isInternal : Token I L → Bool
  | .leaf _ => false
  | _ => true

def base (a : I→G) (b : L→G) : Token I L→G
  | .enter i => a i
  | .exit i => (a i)⁻¹
  | .leaf j => b j

def exponent (u : I→ℕ) (f : L→ℕ) : Token I L→ℕ
  | .enter i | .exit i => u i
  | .leaf j => f j

private theorem atom (a : I→G) (b : L→G) (u : I→ℕ) (f : L→ℕ) (t : Token I L) :
    base a b t ^ exponent u f t=term a b u f t := by
  cases t <;> simp [base,term,exponent,inv_pow]

theorem eval_blocks (ord : Fin n≃Token I L) (a : I→G) (b : L→G) (u : I→ℕ) (f : L→ℕ) :
    read (base a b ∘ord) (blocks (exponent u f ∘ord))=value a b u f (letters ord) := by
  let g := base a b ∘ord
  have rep (i : Fin n) (t : ℕ) : read g (List.replicate t i)=g i^t := by
    induction t with
    | zero => exact (pow_zero _).symm
    | succ t ih => rw [List.replicate_succ,pow_succ']; exact congrArg (g i * ·) ih
  have h (l : List (Fin n)) : read g (l.flatMap (fun i => List.replicate (exponent u f (ord i)) i)) =
      (l.map (fun i => term a b u f (ord i))).prod := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons,MullerSchupp.GrammarDifferences.read_append,rep,List.map_cons,List.prod_cons,ih]
      exact congrArg (·*_) (atom a b u f (ord i))
  simpa only [GridConjugation.value,letters,List.map_map,blocks,Function.comp_def,g] using h (List.finRange n)

private def fixedSlots (ord : Fin n≃Token I L) := Finset.univ.filter (fun i => isInternal (ord i))

private theorem visible_bound (ord : Fin n≃Token I L) (u : I→Fin M) (k : ℕ) :
    ((blocks (exponent (fun j => (u j).val) (fun _ => k) ∘ord)).flatMap (WellNestedWordProblem.GroupPowerGrid.mask (fixedSlots ord))).length≤n*M := by
  let x := exponent (fun j => (u j).val) (fun _ : L => k) ∘ord
  let f := WellNestedWordProblem.GroupPowerGrid.mask (fixedSlots ord)
  have one (i : Fin n) : (List.flatMap f (List.replicate (x i) i)).length≤M := by
    by_cases hi : i∈fixedSlots ord
    · have h : x i≤M := by
        have int_ : isInternal (ord i)=true := (Finset.mem_filter.mp hi).2
        dsimp [x,Function.comp_apply]
        cases e : ord i with
        | enter j | exit j => exact Nat.le_of_lt (u j).isLt
        | leaf j => simp [e,isInternal] at int_
      have eq : f i=[i] := by simp [f,WellNestedWordProblem.GroupPowerGrid.mask,hi]
      have bind (t : ℕ) : (List.replicate t i).flatMap f=List.replicate t i := by
        induction t with | zero => rfl | succ t ih => simp [List.replicate_succ,eq,ih]
      simpa [bind] using h
    · have eq : f i=[] := by simp [f,WellNestedWordProblem.GroupPowerGrid.mask,hi]
      simp [List.flatMap_replicate,eq]
  have all (l : List (Fin n)) : ((l.flatMap (fun i => List.replicate (x i) i)).flatMap f).length≤l.length*M := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.flatMap_cons,List.flatMap_append,List.length_append,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (one i) ih).trans_eq (Nat.add_comm _ _)
  simpa only [List.length_finRange,blocks,f,x,Function.comp_def] using all (List.finRange n)

/-- A forest identity on independently conjugated internal nodes yields
one common sparse leaf increment, under each of the required changes to
a single node exponent. -/
theorem sparse_forest {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1}) :
    ∃K : ℕ,∀ {r s n : ℕ} (ord : Fin n≃Token (Fin r) (Fin s))
      (a : Fin r→G) (b : Fin s→G) (_leaf : Fin s)
      (_unit : ∀u q,value a b u (fun _ => q) (letters ord)=1) (threshold : ℕ),
      ∃ N>threshold, ∃u : Fin r→ℕ,∃e : Fin s→ℕ,(∃j,0<e j) ∧
        (Finset.univ.filter (fun j => 0<e j)).card≤2*K ∧
        (∀t:ℕ,value a b u (fun j => N+t*e j) (letters ord)=1) ∧
        ∀i:Fin r,∃v:Fin r→ℕ,u i≠v i ∧ (∀j,j≠i→u j=v j) ∧
          ∀t:ℕ,value a b v (fun j => N+t*e j) (letters ord)=1 := by
  classical
  obtain ⟨K,grid⟩ := WellNestedWordProblem.GroupPowerGrid.uniform_group_grid m wp
  refine ⟨K,?_⟩
  intro r s n ord a b leaf unit threshold
  let V := fixedSlots ord
  obtain ⟨colors,choose⟩ := grid n (base a b ∘ord) V
  let M := r*colors+1
  obtain ⟨cut,large⟩ := choose r M (by dsimp [M]; omega) (n*M)
  let N := max threshold cut + 1
  let emb (z : Fin r→Fin M) := fun i => (z i).val
  let x (z : Fin r→Fin M) := exponent (emb z) (fun _ : Fin s => N) ∘ord
  have accept (z : Fin r→Fin M) : read (base a b ∘ord) (blocks (x z))=1 :=
    (eval_blocks ord a b _ _).trans (unit _ _)
  have heavy (z : Fin r→Fin M) : cut<(blocks (x z)).length := by
    let j := ord.symm (.leaf leaf)
    have counted : (blocks (x z)).count j=x z j := by rw [←counts,counts_blocks]
    have high : x z j=N := by simp [x,j,exponent]
    have le := List.count_le_length (l:=blocks (x z)) (a:=j)
    rw [counted,high] at le
    dsimp [N] at le; omega
  obtain ⟨u,d,E,sparse,supp,nz,quiet,h₁,h₂⟩ := large x accept (fun z => visible_bound ord z N) heavy
  let e (j : Fin s) := d (ord.symm (.leaf j))
  have seam (z : Fin r→Fin M) (t : ℕ) :
      (fun i => x z i+t*d i)=exponent (emb z) (fun j => N+t*e j) ∘ord := by
    funext p
    cases h : ord p with
    | enter i|exit i =>
      have mem : p∈V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [h,isInternal]⟩
      simp [x,Function.comp_apply,h,exponent,quiet _ mem]
    | leaf j =>
      have back : ord.symm (.leaf j)=p := (ord.symm_apply_eq.mpr h.symm)
      simp [x,Function.comp_apply,h,exponent,e,back]
  have decode (z : Fin r→Fin M)
      (p : ∀t:ℕ,read (base a b ∘ord) (blocks (fun i => x z i+t*d i))=1) :
      ∀t:ℕ,value a b (emb z) (fun j => N+t*e j) (letters ord)=1 := by
    intro t; exact (eval_blocks ord a b _ _).symm.trans (seam z t ▸ p t)
  refine ⟨N,by dsimp [N]; omega,emb u,e,?_,?_,decode u h₁,?_⟩
  · by_contra! fail
    apply nz
    funext p
    cases h : ord p with
    | enter i|exit i => exact quiet _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [h,isInternal]⟩)
    | leaf j =>
      have back : ord.symm (.leaf j)=p := ord.symm_apply_eq.mpr h.symm
      simpa [e,back] using fail j
  · refine (Finset.card_le_card_of_injOn (fun j : Fin s => ord.symm (.leaf j)) ?_ ?_).trans sparse
    · intro j hj; exact supp _ (Finset.mem_filter.mp hj).2
    · intro i _ j _ h; exact Token.leaf.inj (ord.symm.injective h)
  · intro i
    obtain ⟨v,ne,agree,pump⟩ := h₂ i
    refine ⟨emb v,fun e => ne (funext fun j => ?_),fun j hj => congrArg Fin.val (agree j hj).symm,decode v pump⟩
    by_cases eq : j=i
    · subst j; exact Fin.ext e.symm
    · exact agree _ eq

#print axioms sparse_forest
end WNPlane.ForestGrid
