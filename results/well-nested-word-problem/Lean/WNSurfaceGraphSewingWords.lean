import WNSurfaceGraphSewingFree
import WNSurfaceGraphMultiPresentation
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon
variable {I E H:Type} {X:I→Type} [Group H] (D:Datum X E) (van:E→Prop)

abbrev Vert (X:I→Type) := (i:I)×X i
abbrev Alph (X:I→Type) (van:E→Prop) := Vert X ⊕ {e:E // ¬van e}
def tag (i:I) (j:X i) : Alph X van := .inl ⟨i,j⟩
noncomputable def arcWord (e:E) (b:Bool) : Word (Alph X van) := by
  classical
  exact if h:van e then [] else [(.inr ⟨e,h⟩,b)]
noncomputable def arc (a:Alph X van→H) (e:E) : H := by
  classical
  exact if h:van e then 1 else a (.inr ⟨e,h⟩)
noncomputable def circuit (e:E) : Word (Alph X van) :=
  rename (tag van (D.src e)) (D.front e) ++ arcWord van e true ++
    rename (tag van (D.dst e)) (D.back e) ++ arcWord van e false

theorem read_arc (a:Alph X van→H) (e:E) (b:Bool) : value a (arcWord van e b)=signed b (arc van a e) := by
  classical
  by_cases h:van e <;> simp [arcWord,arc,h,lit,signed]

theorem reads (a:Alph X van→H) (e:E) :
    value a (circuit D van e)=value (a∘tag van (D.src e)) (D.front e)*arc van a e*
      value (a∘tag van (D.dst e)) (D.back e)*(arc van a e)⁻¹ := by
  simp [circuit,rename_value,read_arc,signed,mul_assoc]

theorem law (a:Alph X van→H) (e:E) : value a (circuit D van e)=1 ↔
    value (a∘tag van (D.src e)) (D.front e)=arc van a e*(value (a∘tag van (D.dst e)) (D.back e))⁻¹*(arc van a e)⁻¹ := by
  rw [reads]
  generalize value (a∘tag van (D.src e)) (D.front e)=u
  generalize value (a∘tag van (D.dst e)) (D.back e)=v
  generalize arc van a e=k
  constructor
  · intro h
    calc u=(u*k*v*k⁻¹)*(k*v⁻¹*k⁻¹) := by group
         _=_ := by rw [h,one_mul]
  · intro h; rw [h]; group

def label (d:Values D van H) : Alph X van→H
  | .inl ⟨i,j⟩=>d.vertex i j
  | .inr e=>d.seam e.val

theorem arc_label (d:Values D van H) (e:E) : arc van (label D van d) e=d.seam e := by
  classical
  by_cases h:van e
  · simp [arc,h,d.trivial e h]
  · simp [arc,h,label]

variable (ls:List E) (all:∀e,e∈ls)
noncomputable def rows := ls.map (circuit D van)
abbrev GroupOf := MultiGroup (rows D van ls)

noncomputable def generated : Values D van (GroupOf D van ls) where
  vertex v := gen (rows D van ls)∘tag van v
  seam := arc van (gen (rows D van ls))
  gluing e := (law D van _ e).mp (gen_fits _ _ (List.mem_map_of_mem (all e)))
  trivial e h := by simp [arc,h]

noncomputable def wordModel : Represents D van (GroupOf D van ls) where
  gen := generated D van ls all
  lift d := by
    classical
    have good : Fits (rows D van ls) (label D van d) := by
      intro w hw; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
      apply (law D van _ e).mpr
      rw [arc_label]; exact d.gluing e
    let out:=multiHom (rows D van ls) _ good
    have on := multi_gen (rows D van ls) (label D van d) good
    refine ⟨out,?_,?_⟩
    · apply Values.ext
      · intro i j; exact congrFun on (tag van i j)
      · intro e
        by_cases h:van e
        · simp [Values.post,generated,arc,h,d.trivial e h]
        · change out (arc van (gen _) e)=_
          simp only [arc,dite_eq_right h]; exact congrFun on (.inr ⟨e,h⟩)
    · intro f same; apply PresentedGroup.ext
      rintro (⟨i,j⟩|⟨e,he⟩)
      · exact (congrArg (fun d:Values D van _=>d.vertex i j) same).trans (congrFun on (tag van i j)).symm
      · have eq := congrArg (fun d:Values D van _=>d.seam e) same
        change f (arc van (gen _) e)=_ at eq
        rw [arc,dite_eq_right he] at eq
        exact eq.trans (congrFun on (.inr ⟨e,he⟩)).symm

#print axioms wordModel
end WellNestedWordProblem.SurfaceGraph.Sewing
