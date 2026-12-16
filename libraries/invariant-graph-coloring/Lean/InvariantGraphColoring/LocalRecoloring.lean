import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! Local, equivariant colour reduction on the bounded-degree graph of
walls used in Agol's colouring argument. The starting colouring need
not be proper. Every surviving monochromatic edge was monochromatic
at the start. -/
namespace InvariantGraphColoring

variable {V W:Type}

private theorem available (k:ℕ) (s:Finset ℕ) (small:s.card≤k) :
    ∃i:ℕ,i≤k ∧ i∉s := by
  by_contra! all_
  have sub:Finset.range (k+1)⊆s:=by
    intro x hx
    exact all_ x (by simpa using Finset.mem_range.mp hx)
  have card:=Finset.card_le_card sub
  simp only [Finset.card_range] at card
  omega

private noncomputable def missing (k:ℕ) (s:Finset ℕ) (small:s.card≤k) := Nat.find (available k s small)

private theorem hole (k:ℕ) (s:Finset ℕ) (small:s.card≤k) :
    missing k s small≤k ∧ missing k s small∉s := Nat.find_spec (available k s small)

variable (N:V→Finset V) (k:ℕ) (deg:∀x,(N x).card≤k)

noncomputable def lower (t:ℕ) (c:V→ℕ) (x:V):ℕ :=
  if c x=k+1+t then missing k ((N x).image c) (Finset.card_image_le.trans (deg x)) else c x

theorem lower_bound (t:ℕ) (c:V→ℕ) (limit:∀x,c x<k+1+(t+1)) (x:V) :
    lower N k deg t c x<k+1+t := by
  unfold lower
  split
  · have h:=(hole k ((N x).image c) (Finset.card_image_le.trans (deg x))).1; omega
  · have h:=limit x; omega

theorem lower_conflict (symm:∀u v,v∈N u → u∈N v) (t:ℕ) (c:V→ℕ)
    (x y:V) (adj:y∈N x) (same:lower N k deg t c x=lower N k deg t c y) : c x=c y := by
  classical
  by_cases a:c x=k+1+t <;> by_cases b:c y=k+1+t
  · exact a.trans b.symm
  · rw [lower,if_pos a,lower,if_neg b] at same
    apply False.elim ∘ (hole k ((N x).image c) (Finset.card_image_le.trans (deg x))).2
    rw [same]; exact Finset.mem_image_of_mem _ adj
  · rw [lower,if_neg a,lower,if_pos b] at same
    apply False.elim ∘ (hole k ((N y).image c) (Finset.card_image_le.trans (deg y))).2
    rw [←same]; exact Finset.mem_image_of_mem _ (symm x y adj)
  · simpa [lower,a,b] using same

noncomputable def reduce : ℕ→(V→ℕ)→V→ℕ
  | 0,c=>c
  | t+1,c=>reduce t (lower N k deg t c)

theorem reduced (n:ℕ) (c:V→ℕ) (limit:∀x,c x<k+1+n) : ∀x,reduce N k deg n c x≤k := by
  induction n generalizing c with
  | zero=>intro x; simpa [reduce] using limit x
  | succ n ih=>exact ih _ (lower_bound N k deg n c limit)

theorem conflict (symm:∀u v,v∈N u → u∈N v) (n:ℕ) (c:V→ℕ) (x y:V) (adj:y∈N x)
    (same:reduce N k deg n c x=reduce N k deg n c y) : c x=c y := by
  induction n generalizing c with
  | zero=>exact same
  | succ n ih=>exact lower_conflict N k deg symm n c x y adj (ih _ same)

open Classical in
noncomputable def halo (s:Finset V) := s∪s.biUnion N

open Classical in
noncomputable def window : ℕ→Finset V→Finset V
  | 0,s=>s
  | n+1,s=>halo N (window n s)

theorem local_rule (n:ℕ) (s:Finset V) (a b:V→ℕ) (eq:∀x∈window N n s,a x=b x) :
    ∀x∈s,reduce N k deg n a x=reduce N k deg n b x := by
  classical
  induction n generalizing a b with
  | zero=>exact eq
  | succ n ih=>
    apply ih
    intro x hx
    have at_x:=eq x (Finset.mem_union_left _ hx)
    have same:(N x).image a=(N x).image b:=Finset.image_congr (fun y hy=>eq y
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)))
    simp only [lower,at_x,same]

theorem equivariant [DecidableEq W] (M:W→Finset W) (deg':∀x,(M x).card≤k)
    (f:V→W) (natural:∀x,(N x).image f=M (f x)) (n:ℕ) (c:W→ℕ) :
    ∀x,reduce N k deg n (c∘f) x=reduce M k deg' n c (f x) := by
  induction n generalizing c with
  | zero=>exact fun _=>rfl
  | succ n ih=>
    have eq:lower N k deg n (c∘f)=(lower M k deg' n c)∘f:=by
      funext x
      have labels:(N x).image (c∘f)=(M (f x)).image c:=by rw [←Finset.image_image,natural]
      simp only [lower,Function.comp_apply,labels]
    intro x; simp only [reduce,eq,ih]

end InvariantGraphColoring
#print axioms InvariantGraphColoring.conflict
#print axioms InvariantGraphColoring.local_rule
#print axioms InvariantGraphColoring.equivariant
