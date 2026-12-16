import WNPlaneCommensurator

/-! Swapping a single internal conjugating exponent in the same pumped
forest forces its subtree value to centralize a nonzero power of the node
label. The conclusion concerns the actual (already conjugated) node value. -/
namespace WNPlane.GridConjugation
open MullerSchupp.ParentCosets (pow conj E)
attribute [local instance] WNPlane.projectInstance
variable {G I L : Type} [Group G]

theorem centralizes (a core left right : G) (u v : ℕ) (different : u≠v)
    (old : left*conj (a^u) core*right=1) (new_ : left*conj (a^v) core*right=1) :
    ∃k:ℕ,0<k ∧ Commute (conj (a^u) core) (a^k) := by
  have eq : conj (a^u) core=conj (a^v) core := mul_left_cancel (mul_right_cancel (old.trans new_.symm))
  have powers (m n : ℕ) : conj (a^m) (conj (a^n) core)=conj (a^(m+n)) core := by
    rw [pow_add]
    exact (MullerSchupp.ParentCosets.conj_comp _ _ _).symm
  have commute (k : ℕ) (fixed : conj (a^k) (conj (a^u) core)=conj (a^u) core) :
      Commute (conj (a^u) core) (a^k) := by
    change (a^k)*(conj (a^u) core)*(a^k)⁻¹=conj (a^u) core at fixed
    symm
    change a^k*conj (a^u) core=conj (a^u) core*a^k
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using congrArg (·*(a^k)) fixed
  rcases lt_or_gt_of_ne different with lt|gt
  · refine ⟨v-u,by omega,commute _ ?_⟩
    rw [powers,Nat.sub_add_cancel lt.le,eq]
  · refine ⟨u-v,by omega,commute _ ?_⟩
    calc conj (a^(u-v)) (conj (a^u) core) = conj (a^(u-v)) (conj (a^v) core) := congrArg _ eq
         _ = conj (a^((u-v)+v)) core := powers _ _
         _ = _ := by rw [Nat.sub_add_cancel gt.le]

theorem stabilizer_of_commute {a y : G} {k:ℕ} (hk : 0<k) (comm : Commute y (a^k)) : E a y := by
  refine ⟨k,k,hk,hk,Or.inl ?_⟩
  rw [←MullerSchupp.ParentCosets.conj_pow,natPow_project]
  change a^k=y*a^k*y⁻¹
  rw [comm.eq,mul_inv_cancel_right]

inductive Token (I L : Type) where
  | enter (i:I)
  | exit (i:I)
  | leaf (j:L)
deriving DecidableEq

def term (a : I→G) (b : L→G) (u : I→ℕ) (f : L→ℕ) : Token I L→G
  | .enter i => a i ^ u i
  | .exit i => (a i ^ u i)⁻¹
  | .leaf j => b j ^ f j

def value (a : I→G) (b : L→G) (u : I→ℕ) (f : L→ℕ) (w : List (Token I L)) := (w.map (term a b u f)).prod

theorem isolated_node (a : I→G) (b : L→G) (u v : I→ℕ) (f : L→ℕ) (i : I)
    (diff : u i≠v i) (same : ∀j,j≠i→u j=v j) (outside inside rest : List (Token I L))
    (fresh : ∀t∈outside++inside++rest,t≠.enter i ∧ t≠.exit i)
    (one : value a b u f (outside++.enter i::inside++.exit i::rest)=1)
    (one' : value a b v f (outside++.enter i::inside++.exit i::rest)=1) :
    E (a i) (conj (a i^u i) (value a b u f inside)) := by
  have unaltered {w : List (Token I L)} (sub : ∀t∈w,t∈outside++inside++rest) :
      value a b u f w=value a b v f w := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro t ht
    obtain ⟨notB,notE⟩ := fresh t (sub t ht)
    cases t with
    | enter j => have e : j≠i := fun h => notB (congrArg Token.enter h); simp [term,same j e]
    | exit j => have e : j≠i := fun h => notE (congrArg Token.exit h); simp [term,same j e]
    | leaf j => rfl
  have out := unaltered (w:=outside) (by intro t ht; simp [ht])
  have mid := unaltered (w:=inside) (by intro t ht; simp [ht])
  have back := unaltered (w:=rest) (by intro t ht; simp [ht])
  have decomp (x : I→ℕ) :
      value a b x f (outside++.enter i::inside++.exit i::rest)=
      value a b x f outside*conj (a i^x i) (value a b x f inside)*value a b x f rest := by
    simp only [value,List.map_append,List.map_cons,List.prod_append,List.prod_cons,term]
    change _ = _ * ((a i^x i)*_*(a i^x i)⁻¹) * _
    simp only [mul_assoc]
  rw [decomp] at one one'
  rw [←out,←mid,←back] at one'
  obtain ⟨k,pos,com⟩ := centralizes _ _ _ _ _ _ diff one one'
  exact stabilizer_of_commute pos com

#print axioms isolated_node
end WNPlane.GridConjugation
