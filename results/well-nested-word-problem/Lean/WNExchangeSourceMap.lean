import WNExchangeRunsMap
import WNExchangeNormalizedReduction

/-! Coefficient relabeling by any group homomorphism transports the complete
list of junctions, so freezing unrelated cells gives the same switch list
as building the two auxiliary pairs directly on that fiber. -/
namespace WellNestedWordProblem.Exchange.SourceMap
open WellNestedWordProblem.Exchange.RunsMap WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.NormalizedReduction WellNestedWordProblem.Exchange.Switches WellNestedWordProblem.Exchange.Chain
variable {A B : Type} [Group A] [Group B]

theorem signed_map (f : A→*B) (b : Bool) (x : A) : f (signed b x)=signed b (f x) := by cases b <;> simp [signed]
theorem cong_map (f : A→*B) (c x : A) : f (conjugate c x)=conjugate (f c) (f x) := by simp [conjugate]
theorem left_map (f : A→*B) (s : Bool) (u v : A) : f (leftPart s u v)=leftPart s (f u) (f v) := by cases s <;> simp [leftPart]
theorem right_map (f : A→*B) (s : Bool) (u v : A) : f (rightPart s u v)=rightPart s (f u) (f v) := by cases s <;> simp [rightPart]

theorem constants_map (f : A→*B) (h u v : A) (ls : List (Letter A)) :
    f (constants u h v ls)=constants (f u) (f h) (f v) (ls.map (letter f)) := by
  simp [constants,map_list_prod,List.map_map,Function.comp_def,letter,cong_map,signed_map]

theorem central_map (f : A→*B) (h u v c : A) (b : Bool) (ls : List (Letter A)) :
    f (central h u v c b ls)=central (f h) (f u) (f v) (f c) b (ls.map (letter f)) := by
  simp [central,constants_map,left_map]

theorem connector_map (f : A→*B) (h u v c c' : A) (b b' : Bool) (ls : List (Letter A)) :
    f (connector u h v c c' b b' ls)=connector (f u) (f h) (f v) (f c) (f c') b b' (ls.map (letter f)) := by
  simp [connector,constants_map,left_map,right_map]

theorem edges_map (f : A→*B) (u h v : A) (a : Pick A) (ps : List (Pick A)) :
    (edges u h v a ps).map f=edges (f u) (f h) (f v) (pick f a) (ps.map (pick f)) := by
  induction ps generalizing a with
  | nil => rfl
  | cons b bs ih => by_cases same : a.1.2=b.1.2 <;> simp [edges,junction,same,letter,pick,ih,connector_map]

theorem sources_map (f : A→*B) (h u v u' v' : A) (pre : List (Letter A)) (a : Pick A) (ps : List (Pick A)) :
    (sources h u v u' v' pre a ps).map f=sources (f h) (f u) (f v) (f u') (f v') (pre.map (letter f)) (pick f a) (ps.map (pick f)) := by
  have reverse_ (xs : List A) : (xs.reverse.map (·⁻¹)).map f=((xs.map f).reverse.map (·⁻¹)) := by
    simp [List.map_map,Function.comp_def]
  simp only [sources,List.map_append,List.map_cons,List.map_nil,reverse_,map_mul,map_inv,edges_map,central_map,letter,pick]

#print axioms sources_map
end WellNestedWordProblem.Exchange.SourceMap
