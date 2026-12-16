import WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCutAction

/-! The parts for the attachment forest of an actual lifted
stage are its monochromatic components. Every such part is
connected. No comparable pair can point from red to black. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {C:Type} [Preorder C]
variable (red:C→Prop)

def classify (x:C):Components (fun y=>¬red y)⊕Components red:=by
  classical
  exact if h:red x then .inr (classOf x h) else .inl (classOf x h)

theorem red_kind {x:C} (h:red x):classify red x=.inr (classOf x h):=by classical simp [classify,h]
theorem black_kind {x:C} (h:¬red x):classify red x=.inl (classOf x h):=by classical simp [classify,h]

theorem kind_up (up:∀{x y},x≤y→ red x→ red y) {x y:C} (h:x≤y):
    classify red x=classify red y ∨ ∃a b,classify red x=.inl a ∧ classify red y=.inr b:=by
  by_cases a:red x
  · have b:=up h a
    exact .inl ((red_kind red a).trans ((congrArg Sum.inr (show classOf x a=classOf y b from Quot.sound (r:=fun u v:{z//red z}=>u.val≤v.val) h)).trans (red_kind red b).symm))
  by_cases b:red y
  · exact .inr ⟨_,_,black_kind red a,red_kind red b⟩
  · exact .inl ((black_kind red a).trans ((congrArg Sum.inl (show classOf x a=classOf y b from Quot.sound (r:=fun u v:{z//¬red z}=>u.val≤v.val) h)).trans (black_kind red b).symm))

theorem class_path (P:C→Prop) {J:Type} (kind:C→J) (label:Components P→J)
    (eq:∀x:C,∀h:P x,kind x=label (classOf x h)) {x y:{v//P v}}
    (path:Relation.EqvGen (fun a b:{v//P v}=>a.val≤b.val) x y):
    ∀c:J,∀e:kind x.val=c,∃d:kind y.val=c,
      Nonempty (FreeGroupoid.mk (⟨x.val,e⟩:{v//kind v=c})⟶FreeGroupoid.mk (⟨y.val,d⟩:{v//kind v=c})):=by
  induction path with
  | rel x y h=>
    intro c e
    have d:kind y.val=c:=(eq _ _).trans ((congrArg label (show classOf x.val x.property=classOf y.val y.property from Quot.sound (r:=fun a b:{u//P u}=>a.val≤b.val) h).symm).trans ((eq _ _).symm.trans e))
    exact ⟨d,⟨FreeGroupoid.homMk (homOfLE (show (⟨x.val,e⟩:{v//kind v=c})≤⟨y.val,d⟩ from h))⟩⟩
  | refl x=>intro c e;exact ⟨e,⟨𝟙 _⟩⟩
  | symm x y p ih=>
    intro c d
    obtain ⟨same,_⟩:=ih (kind x.val) rfl
    obtain ⟨e,⟨q⟩⟩:=ih c (same.symm.trans d)
    exact ⟨same.symm.trans d,⟨inv q⟩⟩
  | trans _ _ _ _ _ ih jh=>
    intro c e
    obtain ⟨d,⟨q⟩⟩:=ih c e
    obtain ⟨k,⟨p⟩⟩:=jh c d
    exact ⟨k,⟨q≫p⟩⟩

theorem component_connected (j):ConnectedPart (fiber (classify red) j):=by
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  change classify red x=j at hx
  change classify red y=j at hy
  have both:=hx.trans hy.symm
  by_cases a:red x <;> by_cases b:red y
  · have ce:=Sum.inr.inj ((red_kind red a).symm.trans (both.trans (red_kind red b)))
    have path:=Quot.eqvGen_exact ce
    exact (class_path red (classify red) Sum.inr (fun _ h=>red_kind red h) path j hx).choose_spec
  · rw [red_kind red a,black_kind red b] at both;contradiction
  · rw [black_kind red a,red_kind red b] at both;contradiction
  · have ce:=Sum.inl.inj ((black_kind red a).symm.trans (both.trans (black_kind red b)))
    have path:=Quot.eqvGen_exact ce
    exact (class_path (fun v=>¬red v) (classify red) Sum.inl (fun _ h=>black_kind red h) path j hx).choose_spec

variable {L V I:Type} {E:L→L→Prop} {X:Local E V} (Z:I→Peripheral X)
variable {D:Finset (Hyperplane X)} {t:Mask X}
def redCell (x:Stage Z D t):Prop:=x.val.isRight
theorem redCell_up {x y:Stage Z D t} (le:x≤y):redCell Z x→ redCell Z y:=by
  have general {c d:Cell Z} (f:Cell.Face Z c d):c.isRight=true→d.isRight=true:=by cases f <;> simp
  exact general le

def liftedRed (P:Stage Z D t→Prop) (o:FreeGroupoid (Stage Z D t)) (x:Slice P o):Prop:=redCell Z x.val.face

theorem lifted_up (P:Stage Z D t→Prop) (o:FreeGroupoid (Stage Z D t)) {x y:Slice P o} (h:x≤y):
    liftedRed Z P o x→liftedRed Z P o y:=redCell_up Z h.choose

#print axioms component_connected
#print axioms lifted_up
end
end WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
