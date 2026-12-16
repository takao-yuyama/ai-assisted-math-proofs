import WNSurfaceGraphCoveredPeripherals
import WNSurfaceGraphCyclePowers
import WNSurfaceGraphGaugeCoordinates
namespace WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {V E J H:Type} [Group H] {src dst:E→V} (t:Choice src dst)
abbrev NonTree := {e:E // ¬inTree t e}
noncomputable def save (a:Lit E) : Word (NonTree t) := by
  classical exact if h:inTree t a.1 then [] else [(⟨a.1,h⟩,a.2)]
noncomputable def contract (w:Word E) := w.flatMap (save t)
def originalEdge (a:Lit (NonTree t)) : Lit E := (a.1.val,a.2)

theorem retained (w:Word E) (a:Lit (NonTree t)) : a∈contract t w ↔ originalEdge t a∈w := by
  classical
  induction w with
  | nil=>simp [contract]
  | cons b w ih=>
    change a∈save t b++contract t w ↔ _
    rw [List.mem_append,ih,List.mem_cons]
    apply or_congr_left
    by_cases h:inTree t b.1
    · simp only [save,dite_eq_left h,List.not_mem_nil,false_iff]
      intro eq; have key:a.1.val=b.1:=congrArg Prod.fst eq
      exact a.1.property (key.symm ▸ h)
    · simp only [save,dite_eq_right h,List.mem_singleton]
      constructor
      · rintro rfl; rfl
      · intro eq
        exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (fun s:Lit E=>s.2) eq)

theorem erase_sublist (w:Word E) : ((contract t w).map (originalEdge t)).Sublist w := by
  classical
  induction w with
  | nil=>exact .slnil
  | cons a w ih=>
    change ((save t a++contract t w).map _).Sublist _
    by_cases h:inTree t a.1
    · simpa [save,h] using ih.cons a
    · simpa [save,h,originalEdge] using ih.cons_cons a

theorem contract_complete (W:J→Word E) (once:Function.Bijective (letterAt W)) :
    Function.Bijective (letterAt (fun j=>contract t (W j))) := by
  constructor
  · rintro ⟨j,i⟩ ⟨k,l⟩ eq
    change (contract t (W j)).get i=(contract t (W k)).get l at eq
    have no (j:J) : (W j).Nodup := List.nodup_iff_injective_get.mpr (fun a b e=>by
      have both:(⟨j,a⟩:Occ W)=⟨j,b⟩:=once.injective e; simpa using both)
    obtain ⟨a,ha⟩:=List.mem_iff_get.mp ((retained t _ _).mp (List.get_mem _ i))
    obtain ⟨b,hb⟩:=List.mem_iff_get.mp ((retained t _ _).mp (List.get_mem _ l))
    have full:(⟨j,a⟩:Occ W)=⟨k,b⟩:=once.injective (ha.trans ((congrArg (originalEdge t) eq).trans hb.symm))
    obtain rfl:j=k := congrArg Sigma.fst full
    have simple := List.Nodup.of_map (originalEdge t) ((no j).sublist (erase_sublist t (W j)))
    obtain rfl:i=l := simple.injective_get eq
    rfl
  · intro a; obtain ⟨⟨j,i⟩,hi⟩:=once.surjective (originalEdge t a)
    obtain ⟨k,hk⟩:=List.mem_iff_get.mp ((retained t (W j) a).mpr (hi ▸ List.get_mem _ i))
    exact ⟨⟨j,k⟩,hk⟩

theorem eval_contract (f:E→H) (w:Word E) :
    value (fun x:NonTree t=>reduced t f x.val) (contract t w)=value (reduced t f) w := by
  classical
  induction w with
  | nil=>rfl
  | cons a w ih=>
    change value _ (save t a++contract t w)=_
    rw [val_append,val_cons,ih]
    by_cases h:inTree t a.1
    · simp [save,h,lit,signed,spanning_one t f _ h]
    · simp [save,h,lit]

def initialEnd (src dst:E→V) (a:Lit E) := if a.2 then src a.1 else dst a.1
theorem transports (f:E→H) (a:Lit E) : lit (reduced t f) a =
    gauge t f (initialEnd src dst a)*lit f a*(gauge t f (initialEnd src dst (flip a)))⁻¹ := by
  rcases a with ⟨e,b⟩; cases b <;> simp [reduced,initialEnd,Polygon.flip,lit,signed,mul_assoc]

theorem circuit_eval {T:Type} (s:Equiv.Perm T) (a:T→Lit E) (loc:T→V)
    (first:∀q,initialEnd src dst (a q)=loc q) (last:∀q,initialEnd src dst (flip (a q))=loc (s q))
    (f:E→H) (c:Ribbon.Cycles s) :
    value (fun x:NonTree t=>reduced t f x.val) (contract t (Ribbon.rows s a c))=
      gauge t f (loc (Ribbon.base s c))*value f (Ribbon.rows s a c)*(gauge t f (loc (Ribbon.base s c)))⁻¹ := by
  rw [eval_contract,Ribbon.read_orbit,Ribbon.read_orbit]
  have path (n:ℕ) (q:T) : Ribbon.read s (fun z=>lit (reduced t f) (a z)) q n =
      gauge t f (loc q)*Ribbon.read s (fun z=>lit f (a z)) q n*(gauge t f (loc (s^[n] q)))⁻¹ := by
    induction n generalizing q with
    | zero=>simp [Ribbon.read]
    | succ n ih=>rw [Ribbon.read,transports,first,last,ih,Ribbon.read,Function.iterate_succ_apply]; group
  rw [path]; congr 3; exact congrArg loc Function.iterate_minimalPeriod

#print axioms circuit_eval
end WellNestedWordProblem.SurfaceGraph.Spanning
