import WNSurfaceGraphSewingWords
import WNSurfaceGraphNonfreeSeams
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Count WellNestedWordProblem.SurfaceGraph.Spanning
variable {I E P:Type} {X:I→Type} [Group P] {D:Datum X E}

def wordIn (i:I) (w:Word (X i)) : FreeGroup (Vert X) := value (fun j=>FreeGroup.of ⟨i,j⟩) w

theorem lift_word {H:Type} [Group H] (f:Vert X→H) (i:I) (w:Word (X i)) :
    FreeGroup.lift f (wordIn i w)=value (fun j=>f ⟨i,j⟩) w := by
  rw [wordIn,←val_map]; simp [Function.comp_def]

variable (m:Represents D (fun _=>False) P)
def seamData : Seams P (Vert X) E where
  vertex a := m.gen.vertex a.1 a.2
  seam := m.gen.seam
  first e := (wordIn (D.dst e) (D.back e))⁻¹
  second e := wordIn (D.src e) (D.front e)
  attaches e := by rw [map_inv,lift_word,lift_word,m.gen.gluing]; group
  generates f g vert same := post_inj m (Values.ext (fun i j=>vert ⟨i,j⟩) same)

theorem seam_rim (e:E) : (seamData m).rim e=value (m.gen.vertex (D.src e)) (D.front e) := lift_word .. 

theorem realizing : (seamData m).Realizes := by
  intro a t compatible
  let d:Full D Lamp := {
    vertex := fun v j=>a ⟨v,j⟩
    seam := t
    gluing := fun e=>by
      have equal:=compatible e
      change FreeGroup.lift a (wordIn _ _)⁻¹=FreeGroup.lift a (wordIn _ _) at equal
      rw [map_inv,lift_word,lift_word] at equal
      simp [←equal,mul_comm,mul_left_comm]
    trivial := fun _ h=>h.elim }
  let f:=extend m d
  have property : m.gen.post f=d := extension ..
  exact ⟨f,fun i=>congrArg (fun u:Full D Lamp=>u.vertex i.1 i.2) property,
     fun e=>congrArg (fun u:Full D Lamp=>u.seam e) property⟩

theorem abelian_value {Y H:Type} [CommGroup H] (w:Word Y) (h:Quadratic w) (a:Y→H) : value a w=1 := by
  rw [(normalForm w h).correct]
  simp [handles,WellNestedWordProblem.SurfaceOrientation.clashes,WellNestedWordProblem.SurfaceOrientation.cross,Function.comp_def]

variable [Fintype E]
theorem total_rows {van:E→Prop} (ls:List E) (no:ls.Nodup) (all:∀e,e∈ls)
    (quadratic:Quadratic (rows D van ls).flatten) (a:Vert X→Lamp) :
    (∏e,(value (fun j=>a ⟨D.dst e,j⟩) (D.back e))⁻¹)=∏e,value (fun j=>a ⟨D.src e,j⟩) (D.front e) := by
  classical
  let paint : Alph X van→Lamp := Sum.elim a (fun _=>1)
  have cancel (e:E) : arc van paint e=1 := by by_cases h:van e <;> simp [arc,h,paint]
  let U (e:E):=value (fun j=>a ⟨D.src e,j⟩) (D.front e)
  let W (e:E):=value (fun j=>a ⟨D.dst e,j⟩) (D.back e)
  have total (l:List E) : value paint (rows D van l).flatten=(l.map U).prod*(l.map W).prod := by
    induction l with
    | nil=>simp [rows]
    | cons e l ih=>
      change value paint (circuit D van e++(rows D van l).flatten)=_
      rw [val_append,ih,reads,cancel]
      simp [paint,tag,U,W,mul_assoc,mul_comm,mul_left_comm,Function.comp_def]
  have pair := (total ls).symm.trans (abelian_value _ quadratic paint)
  have enums : ls.toFinset=Finset.univ := by ext e; simp [all]
  have prodU : (ls.map U).prod=∏e,U e := by rw [←enums,List.prod_toFinset _ no]
  have prodW : (ls.map W).prod=∏e,W e := by rw [←enums,List.prod_toFinset _ no]
  rw [prodU,prodW] at pair
  change (∏e,(W e)⁻¹)=_
  rw [Finset.prod_inv_distrib]
  exact (mul_eq_one_iff_eq_inv.mp pair).symm

end WellNestedWordProblem.SurfaceGraph.Sewing
