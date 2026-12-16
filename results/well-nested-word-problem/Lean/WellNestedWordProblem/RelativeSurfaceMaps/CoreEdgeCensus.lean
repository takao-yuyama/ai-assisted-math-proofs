import WellNestedWordProblem.RelativeSurfaceMaps.DoubleUse
import WNSurfaceGraphSpineWalks
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.GraphPair.Whitehead
variable {I E V:Type} [Fintype I] [DecidableEq E] {src dst:E→V} (t:Choice src dst)
noncomputable def use (e:E) (w:Word E):=WellNestedWordProblem.GraphPair.Whitehead.multiplicity (e,true) w

theorem surviving (e:NonTree t) (w:Word E):
    WellNestedWordProblem.GraphPair.Whitehead.multiplicity (e,true) (contract t w)=use e.val w:=by
  classical
  induction w with
  | nil=>rfl
  | cons d w ih=>
    change WellNestedWordProblem.GraphPair.Whitehead.multiplicity _ (save t d++contract t w)=_ 
    by_cases keep:inTree t d.1
    · have ne:d.1≠e.val:=fun eq=>e.property (eq ▸ keep)
      simpa [save,keep,use,WellNestedWordProblem.GraphPair.Whitehead.multiplicity,ne] using ih
    · by_cases eq:d.1=e.val
      · have sub:(⟨d.1,keep⟩:NonTree t)=e:=Subtype.ext eq
        simp only [save,dif_neg keep,List.singleton_append,WellNestedWordProblem.GraphPair.Whitehead.multiplicity,use,if_pos eq,if_pos sub]
        exact congrArg (1+·) ih
      · have sub:(⟨d.1,keep⟩:NonTree t)≠e:=fun h=>eq (congrArg Subtype.val h)
        simpa [save,keep,WellNestedWordProblem.GraphPair.Whitehead.multiplicity,use,sub,eq] using ih

theorem chord_twice [Nontrivial (NonTree t)] (w:I→Word E) (irr:¬HasFreeSplitting (fun i=>contract t (w i))) (e:NonTree t):
    2≤∑i,use e.val (w i):=by
  classical
  simpa only [surviving] using double_use (fun i=>contract t (w i)) irr (e,true)

variable (side:V→Bool) (e:E)
private theorem crosses (straddles:side (src e)≠side (dst e)) (others:∀b,b≠e→side (src b)=side (dst b)) (a:Lit E):
    (side (initialEnd src dst a)=side (initialEnd src dst (WellNestedWordProblem.SurfaceGraph.Polygon.flip a))) ↔ a.1≠e:=by
  obtain ⟨b,s⟩:=a
  by_cases eq:b=e
  · subst b;cases s <;>simp [initialEnd,WellNestedWordProblem.SurfaceGraph.Polygon.flip,straddles,Ne.symm straddles]
  · cases s <;>simp [initialEnd,WellNestedWordProblem.SurfaceGraph.Polygon.flip,others b eq,eq]

private theorem zero_one {u v:V} {w:Word E} (straddles:side (src e)≠side (dst e))
    (others:∀b,b≠e→side (src b)=side (dst b)) (p:Trace src dst u w v):
    (use e w=0→side u=side v) ∧ (use e w=1→side u≠side v):=by
  induction p with
  | nil=>simp [use,WellNestedWordProblem.GraphPair.Whitehead.multiplicity]
  | cons a w v p ih=>
    have tr:=crosses side e straddles others a
    by_cases same:a.1=e
    · have changeSide:=mt tr.mp (not_not.mpr same)
      simp only [use,WellNestedWordProblem.GraphPair.Whitehead.multiplicity,if_pos same] at ⊢
      constructor
      · omega
      · intro eq
        have quiet:WellNestedWordProblem.GraphPair.Whitehead.multiplicity (e,true) w=0:=by omega
        exact fun sameEnd=>changeSide (sameEnd.trans (ih.1 quiet).symm)
    · have keep:=tr.mpr same
      simp only [use,WellNestedWordProblem.GraphPair.Whitehead.multiplicity,if_neg same,zero_add]
      exact ⟨fun z=>keep.trans (ih.1 z),fun z equ=>ih.2 z (keep.symm.trans equ)⟩

private theorem silent_side {u v:V} {w:Word E} (others:∀b,b≠e→side (src b)=side (dst b))
    (p:Trace src dst u w v) (silent:use e w=0):∀a∈w,side (src a.1)=side u:=by
  induction p with
  | nil=>simp
  | cons a w v p ih=>
    have ne:a.1≠e:=by
      intro eq; simp [use,WellNestedWordProblem.GraphPair.Whitehead.multiplicity,eq] at silent
    have z:use e w=0:=by simpa [use,WellNestedWordProblem.GraphPair.Whitehead.multiplicity,ne] using silent
    have first:side (initialEnd src dst a)=side (src a.1):=by cases a with | mk x s=>cases s <;>simp_all [initialEnd]
    have last:side (initialEnd src dst (WellNestedWordProblem.SurfaceGraph.Polygon.flip a))=side (src a.1):=by cases a with | mk x s=>cases s <;>simp_all [initialEnd,WellNestedWordProblem.SurfaceGraph.Polygon.flip]
    intro d mem
    rcases List.mem_cons.mp mem with rfl|inTail
    · exact first.symm
    · exact (ih z _ inTail).trans (last.trans first.symm)

/-- An edge separating two parts of positive graph rank also occurs
at least twice in the closed peripheral walks. Includes separating
edges that occur in every maximal tree. -/
theorem bridge_twice (w:I→Word E) (at_:I→V) (traces:∀i,Trace src dst (at_ i) (w i) (at_ i))
    (irr:¬HasFreeSplitting (fun i=>contract t (w i)))
    (straddles:side (src e)≠side (dst e)) (others:∀b,b≠e→side (src b)=side (dst b))
    (left:∃b:NonTree t,side (src b.val)=true) (right:∃b:NonTree t,side (src b.val)=false):
    2≤∑i,use e (w i):=by
  classical
  by_contra! small
  have quiet (i:I):use e (w i)=0:=by
    have le:=Finset.single_le_sum (fun j _=>Nat.zero_le (use e (w j))) (Finset.mem_univ i)
    have ne:use e (w i)≠1:=fun h=>(zero_one side e straddles others (traces i)).2 h rfl
    omega
  apply irr
  apply free_splitting (w:=fun i=>contract t (w i)) (v:=fun i=>contract t (w i)) ⟨MulEquiv.refl _,fun i=>⟨1,by simp⟩⟩
  refine ⟨fun b=>side (src b.val),left,right,fun i=>⟨side (at_ i),?_⟩⟩
  intro d hd
  exact silent_side side e others (traces i) (quiet i) _ ((retained t (w i) d).mp hd)

#print axioms chord_twice
#print axioms bridge_twice
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
