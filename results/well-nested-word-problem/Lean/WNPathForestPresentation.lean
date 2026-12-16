import WNPathForestIntervals
import WNPathGraph

/-! A finite substitution path can be presented by a half-open interval.
On every nonempty subinterval the product of the typed arrows recovers
both endpoints and the shape of the actual substitution product. -/
namespace WellNestedWordProblem.PathCoefficients.Graph
open WellNestedWordProblem.PathShape WellNestedWordProblem.Factorization
variable {I V E G : Type} [Group G]

def tags (vertex : ℕ→V) (f : ℕ→Linear G I) (i : ℕ) : Arrow V (Shape I) :=
  .edge (vertex i) (vertex (i+1)) (f i).shape

theorem tags_value [DecidableEq V] (vertex : ℕ→V) (f : ℕ→Linear G I) {l r : ℕ} (lt : l<r) :
    wordValue (tags vertex f) l r=Arrow.edge (vertex l) (vertex r) (wordValue f l r).shape := by
  obtain ⟨n,eq⟩ : ∃n,r-l=n+1 := ⟨r-l-1,by omega⟩
  have ends : l+(n+1)=r := by omega
  unfold wordValue
  rw [eq]
  change letters (fun i => Arrow.edge _ _ _) l (n+1)=Arrow.edge _ _ (Linear.shapeHom (letters f l (n+1)))
  rw [map_letters,path_value,ends]
  rfl

private theorem shifted {M : Type} [Monoid M] (x : M) (f : ℕ→M) (n : ℕ) :
    letters (Nat.casesOn · x f) 1 n=letters f 0 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [letters,ih,Nat.one_add,Nat.zero_add]

theorem presentation (src dst : E→V) (edge : E→Linear G I) {u v a} (p : Path src dst edge u v a) :
    ∃ (vertex : ℕ→V) (f : ℕ→Linear G I) (n : ℕ), vertex 0=u ∧ vertex n=v ∧
      wordValue f 0 n=a ∧ ∀i<n,f i∈Set.range edge ∧ Path src dst edge (vertex i) (vertex (i+1)) (f i) := by
  induction p with
  | empty u =>
    exact ⟨fun _ => u,fun _ => 1,0,rfl,rfl,rfl,fun i h => (Nat.not_lt_zero _ h).elim⟩
  | step e tail ih =>
    obtain ⟨w,f,n,start,finish,eval,steps⟩ := ih
    let g : ℕ→Linear G I := fun i => Nat.casesOn i (edge e) f
    let v : ℕ→V := fun i => Nat.casesOn i (src e) w
    refine ⟨v,g,n+1,rfl,finish,?_,?_⟩
    · change letters g 0 (n+1-0)=_
      rw [Nat.sub_zero,Nat.add_comm n 1,letters_add]
      change (1*edge e)*letters (Nat.casesOn · (edge e) f) 1 n=_
      rw [one_mul,shifted]
      exact congrArg (fun z => edge e*z) (show letters f 0 n=_ by simpa [wordValue] using eval)
    · intro i hi
      cases i with
      | zero =>
        refine ⟨⟨e,rfl⟩,?_⟩
        change Path _ _ _ (src e) (w 0) (edge e)
        rw [start]
        simpa using Path.step e (Path.empty (dst e) : Path src dst edge (dst e) (dst e) 1)
      | succ k => exact steps k (Nat.lt_of_succ_lt_succ hi)

#print axioms tags_value
#print axioms presentation
end WellNestedWordProblem.PathCoefficients.Graph
