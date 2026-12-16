import WNGraphPairMinimalMultiword
namespace WellNestedWordProblem.GraphPair.Whitehead
variable {E I:Type} [DecidableEq E]

abbrev Turn (E:Type) := Direction E × Direction E

def chain (first prev:Direction E) : List (Direction E)→List (Turn E)
  | [] => [(opposite prev,first)]
  | d::ds => (opposite prev,d)::chain first d ds

def ring : List (Direction E)→List (Turn E)
  | [] => []
  | d::ds => chain d d ds

def mass {X:Type} (p:X→ℕ) (w:List X) : ℕ := (w.map p).sum

def lamp (a v:Direction E) : ℕ := if v=a then 1 else 0

def incidence (a:Direction E) (z:Turn E) := lamp a z.1+lamp a z.2
def crosses (s:Direction E→Bool) (z:Turn E) : ℕ := if s z.1=s z.2 then 0 else 1

omit [DecidableEq E] in
theorem edge_mass (s:Direction E→Bool) (w:List (Direction E)) : mass (crosses s) (ring w)=changes s w := by
  have aux (d p:Direction E) (l:List (Direction E)) : mass (crosses s) (chain d p l)=turns s d p l := by
    induction l generalizing p with
    | nil => simp [mass,chain,turns,crosses,cut]
    | cons v vs ih => simpa only [chain,mass,List.map_cons,List.sum_cons,turns,cut,crosses] using congrArg (fun n=>cut s p v+n) (ih v)
  cases w with
  | nil => rfl
  | cons d ds => exact aux d d ds

theorem lamp_pair (a d:Direction E) : lamp a d+lamp a (opposite d)=(if d.1=a.1 then 1 else 0) := by
  rcases d with ⟨i,b⟩; rcases a with ⟨j,c⟩
  by_cases h:i=j
  · subst i; cases b <;> cases c <;> simp [lamp,opposite]
  · cases b <;> cases c <;> simp [lamp,opposite,h]

theorem incidence_mass (a:Direction E) (w:List (Direction E)) : mass (incidence a) (ring w)=multiplicity a w := by
  have aux (d p:Direction E) (l:List (Direction E)) :
      mass (incidence a) (chain d p l)=lamp a (opposite p)+lamp a d+multiplicity a l := by
    induction l generalizing p with
    | nil => simp [chain,mass,incidence,multiplicity]
    | cons v vs ih =>
      change (lamp a (opposite p)+lamp a v)+mass (incidence a) (chain d v vs)=_
      rw [ih,multiplicity,←lamp_pair a v]
      omega
  cases w with
  | nil => rfl
  | cons d ds =>
    change mass _ (chain d d ds)=_
    rw [aux,multiplicity,←lamp_pair a d]
    omega

/-- A cut that only crosses turns at the multiplier has no slack at
a minimizing marking. In particular, even one additional incident
turn on the same side contradicts minimality. -/
theorem tight_at_pivot [Fintype I] {w:Multiword I E} (min:Minimal w) (s:Direction E→Bool) (a:Direction E)
    (yes:s a=true) (no:s (opposite a)=false)
    (only_pivot:∀i,∀z∈ring (w i),crosses s z ≤ incidence a z) :
    ∀i,∀z∈ring (w i),crosses s z=incidence a z := by
  classical
  intro i z hz
  let gap (u:Turn E) := incidence a u-crosses s u
  have sums (j:I) : mass (incidence a) (ring (w j))=mass (crosses s) (ring (w j))+mass gap (ring (w j)) := by
    suffices h:∀l:List (Turn E),(∀u∈l,crosses s u ≤ incidence a u) →
        mass (incidence a) l=mass (crosses s) l+mass gap l from h _ (only_pivot j)
    intro l hl
    induction l with
    | nil => rfl
    | cons h t ih =>
      have he:=hl h (by simp)
      have it:=ih (fun u hu=>hl u (List.mem_cons_of_mem _ hu))
      simp only [mass,List.map_cons,List.sum_cons] at it ⊢
      dsimp [gap] at *
      omega
  have total:=cut_bound min s a yes no
  simp_rw [←incidence_mass,←edge_mass,sums,Finset.sum_add_distrib] at total
  have zero : mass gap (ring (w i))=0 := by
    have h:=Finset.single_le_sum (f:=fun j=>mass gap (ring (w j))) (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    omega
  have z0 : gap z=0 := (List.sum_eq_zero_iff.mp zero) _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  dsimp [gap] at z0
  exact Nat.le_antisymm (only_pivot i z hz) (Nat.sub_eq_zero_iff_le.mp z0)

end WellNestedWordProblem.GraphPair.Whitehead
#print axioms WellNestedWordProblem.GraphPair.Whitehead.tight_at_pivot
