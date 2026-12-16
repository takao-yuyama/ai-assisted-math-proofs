import WNGraphPairWhiteheadCycles
import WNGraphPairExpandedGraph
namespace WellNestedWordProblem.GraphPair
variable {A E T:Type}

/-- Finitely many stars suffice. A star specifies a central piece and
the neighbour across each occupied oriented germ; additional local
restrictions on splicing can be imposed before enumerating the stars. -/
def StarTypes (used:A→Finset T) (next:Equiv.Perm T) (dir:T→Direction E) (R:A→Direction E→A→Prop) :=
  {v:A×(Direction E→A) // ∀d,Socket used next dir v.1 d → R v.1 d (v.2 d)}

instance instFiniteStarTypes [Finite A] [Finite E] (used:A→Finset T) (next:Equiv.Perm T) (dir:T→Direction E) (R:A→Direction E→A→Prop) :
    Finite (StarTypes used next dir R) := by unfold StarTypes; infer_instance

def allStars (used:A→Finset T) (next:Equiv.Perm T) (dir:T→Direction E) (R:A→Direction E→A→Prop)
    (compatible:∀a d b,R a d b → Compatible used next dir a d b) :
    Pattern (StarTypes used next dir R) A E T :=
  ⟨used,next,dir,fun s=>s.val.1,fun s=>s.val.2,fun s d h=>compatible _ _ _ (s.property d h)⟩

namespace Pattern
variable {S:Type} [Fintype S] (B:Pattern S A E T)

omit [Fintype S] in
private theorem full_socket (a:A) (full:∀t:T,t∈B.used a) (e:E) :
    Socket B.used B.next B.dir a (e,true) ↔ Socket B.used B.next B.dir a (e,false) := by
  constructor
  · rintro ⟨t,⟨_,eq⟩|⟨_,eq⟩⟩
    · exact ⟨t,Or.inr ⟨full _,by rw [eq]; rfl⟩⟩
    · exact ⟨t,Or.inl ⟨full _,by rw [←opposite_twice (B.dir t),eq]; rfl⟩⟩
  · rintro ⟨t,⟨_,eq⟩|⟨_,eq⟩⟩
    · exact ⟨t,Or.inr ⟨full _,by rw [eq]; rfl⟩⟩
    · exact ⟨t,Or.inl ⟨full _,by rw [←opposite_twice (B.dir t),eq]; rfl⟩⟩

/-- A full unsplit rose star realizes the identity graph pair, so the
gluing cone is nonempty. No linear-feasibility assumption is needed. -/
theorem rose_seed (base:T) (s:S) (full:∀t:T,t∈B.used (B.core s))
    (same:∀d,B.neighbor s d=B.core s) : ∃x∈solutions (defect B.table base),x≠0 := by
  classical
  let x (j:S) : Nat := if j=s then 1 else 0
  have one (v:S→ℕ) : total v x=v s := by simp [total,x,ite_mul]
  refine ⟨x,(equations B.table base x).mpr ⟨?_,?_⟩,?_⟩
  · rintro ⟨e,j⟩
    rw [one,one]
    change B.multiplicity true s (e,j)=B.multiplicity false s (e,j)
    simp only [multiplicity,B.full_socket _ full e,pair,same]
  · intro t; rw [one,one]; simp [table,full]
  · intro h; have e := congrFun h s; simp [x] at e

/-- The maximal ratio for the expanded graph is realized with an
actual multicycle over the original labelled boundary, of constant
positive degree. -/
theorem maximal_cover [Fintype A] [Fintype E] (base:T) (L:Expansion B.table)
    (nonempty:∀s:S,(B.used (B.core s)).Nonempty)
    (s:S) (full:∀t:T,t∈B.used (B.core s)) (same:∀d,B.neighbor s d=B.core s) :
    ∃(w:S→ℕ) (g:Gluing B.table w) (n:ℕ),0<n ∧ (∀t,Nat.card (B.Occupied w t)=n) ∧
      (∀u:Σt,B.Occupied w t,(B.cycles g u).1=B.next u.1) ∧
      ∀(x:S→ℕ) (_:Gluing B.table x) (d:ℕ),0<d → (∀t,Nat.card (B.Occupied x t)=d) →
        ((Fintype.card (L.E x):ℚ)-Fintype.card (L.V x))/d≤((Fintype.card (L.E w):ℚ)-Fintype.card (L.V w))/n := by
  classical
  have hits (v:S) : ∃t,0<B.table.turns v t := by
    obtain ⟨t,ht⟩ := nonempty v; exact ⟨t,by simp [table,ht]⟩
  obtain ⟨w,g,n,hn,degree,maximal⟩ := maximal_graph L base hits (B.rose_seed base s full same)
  have eq (x:S→ℕ) (t:T) : Nat.card (B.Occupied x t)=Fintype.card (Incidences x (fun v=>B.table.turns v t)) := by
    rw [←Nat.card_congr (B.incidencesEquivOccupied x t),Nat.card_eq_fintype_card]
  exact ⟨w,g,n,hn,fun t=>(eq w t).trans (degree t),B.cycles_lift g,
    fun x h d hd hem=>maximal x h d hd (fun t=>(eq x t).symm.trans (hem t))⟩

end Pattern
end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.Pattern.maximal_cover
