import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSquareFaces
import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalFaceWords

/-! Divide each oriented edge at its midpoint in the face poset.
In a square all four edge paths run through a common face, which
gives exactly the four possible oriented square relations. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory
variable {L V:Type} {E:L→L→Prop} {X:Local E V}

abbrev Foot (p:Sheets X):=FreeGroupoid.mk (vertex p)
def incidence {C D:Cube X} (f:Face C D) : FreeGroupoid.mk C⟶FreeGroupoid.mk D :=
  FreeGroupoid.homMk (homOfLE f)

theorem incidence_trans {C D F:Cube X} (f:Face C D) (g:Face D F) :
    incidence (f.trans g)=incidence f≫incidence g := (FreeGroupoid.of _).map_comp _ _

def traverse {a:L} {p q:Sheets X} (e:(cover X).edge a p q) : Foot p⟶Foot q :=
  incidence (initial_face e) ≫ Groupoid.inv (incidence (final_face e))

theorem via {a:L} {p q:Sheets X} (e:(cover X).edge a p q) {C:Cube X} (sub:Face (line e) C) :
    traverse e=incidence ((initial_face e).trans sub) ≫ Groupoid.inv (incidence ((final_face e).trans sub)) := by
  rw [incidence_trans (initial_face e) sub,incidence_trans (final_face e) sub]
  simp [traverse,Groupoid.inv_eq_inv]

def signed (s:Bool) (a:L) {p q:Sheets X} (e:step (cover X) s a p q) : Foot p⟶Foot q :=
  match s with | true=>traverse e | false=>Groupoid.inv (traverse e)

theorem natural_square {a b:L} (comm:E a b) (rev:E b a) (apart:a≠b)
    {x y z w:Sheets X} (xy:(cover X).edge a x y) (xz:(cover X).edge b x z)
    (yw:(cover X).edge b y w) (zw:(cover X).edge a z w) :
    traverse xy ≫ traverse yw=traverse xz ≫ traverse zw := by
  obtain ⟨C,f,g,h,k⟩:=positive_square comm rev apart xy xz yw zw
  rw [via xy f,via yw h,via xz g,via zw k]
  simp

theorem signed_square {a b:L} (comm:E a b) (rev:E b a) (apart:a≠b) (s t:Bool)
    {x y z w:Sheets X} (xy:step (cover X) s a x y) (xz:step (cover X) t b x z)
    (yw:step (cover X) t b y w) (zw:step (cover X) s a z w) :
    signed s a xy ≫ signed t b yw=signed t b xz ≫ signed s a zw := by
  cases s <;> cases t
  · have e:=congrArg Groupoid.inv (natural_square comm rev apart zw yw xz xy)
    simpa [signed,Groupoid.inv_eq_inv] using e.symm
  · have e:=natural_square comm rev apart xy yw xz zw
    have moved:=congrArg (fun f=>Groupoid.inv (traverse xy) ≫ f ≫ Groupoid.inv (traverse zw)) e
    simpa [signed] using moved.symm
  · have e:=natural_square comm rev apart zw xz yw xy
    have moved:=congrArg (fun f=>Groupoid.inv (traverse xz) ≫ f ≫ Groupoid.inv (traverse yw)) e
    simpa [signed] using moved.symm
  · exact natural_square comm rev apart xy xz yw zw

#print axioms signed_square
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

