import WNGeometryAmalgamExtension
import WNGeometryAmalgamGrammar

/-! A nonempty alternating spelling representing an element of the
identified subgroup contains an actual syllable representing an element
of that subgroup.  The assertion also covers unequal numbers of each
kind of syllable. -/
namespace WellNestedWordProblem.Geometry.Amalgam
open Monoid
variable {G : Type} [Group G]

def factor (H J : Subgroup G) : Bool → Subgroup G
  | false => H
  | true => J

abbrev Syllable (H J : Subgroup G) := (i:Bool) × factor H J i

def baseMap (H J : Subgroup G) : ∀i:Bool, (H⊓J:Subgroup G) →* factor H J i
  | false => Subgroup.inclusion inf_le_left
  | true => Subgroup.inclusion inf_le_right

def factorMap (H J : Subgroup G) : ∀i:Bool, factor H J i →* (H⊔J:Subgroup G)
  | false => includeH H J
  | true => includeJ H J

theorem reducible_syllable (H J : Subgroup G) (injects:CyclicallyReducedInjects H J)
    (l:List (Syllable H J)) (non:l≠[]) (alt:l.IsChain (fun x y => x.1≠y.1))
    (inside:AmalgamGrammar.value (fun s:Syllable H J => s.2.val) l∈H⊓J) :
    ∃s∈l,s.2.val∈H⊓J := by
  classical
  let D := H⊓J
  let P := Monoid.PushoutI (baseMap H J)
  let JH (i:Bool) : factor H J i →* P := Monoid.PushoutI.of (φ:=baseMap H J) i
  have baseEq (i:Bool) (d:D) : JH i (baseMap H J i d)=Monoid.PushoutI.base (baseMap H J) d :=
    Monoid.PushoutI.of_apply_eq_base _ _ _
  obtain ⟨φ,⟨ph,pj⟩,_⟩ := unique_extension H J injects (JH false) (JH true) (by
    intro g hg jg
    let d : D := ⟨g,hg,jg⟩
    exact (baseEq false d).trans (baseEq true d).symm)
  have part (i:Bool) (x:factor H J i) : φ (factorMap H J i x)=JH i x := by
    cases i
    · exact DFunLike.congr_fun ph x
    · exact DFunLike.congr_fun pj x
  have fv (i:Bool) (y:factor H J i) : (factorMap H J i y).val=y.val := by cases i <;> rfl
  have bv (i:Bool) (d:D) : (baseMap H J i d).val=d.val := by cases i <;> rfl
  by_contra! external
  let w : Monoid.CoprodI.Word (fun i => factor H J i) := {
    toList := l
    ne_one := by
      intro s hs eq
      apply external s hs
      change s.2.val∈D
      rw [eq]; exact D.one_mem
    chain_ne := alt }
  have red : Monoid.PushoutI.Reduced (baseMap H J) w := by
    rintro s hs ⟨d,e⟩
    exact external s hs (show s.2.val∈D from ((bv _ d).symm.trans (congrArg Subtype.val e)) ▸ d.property)
  let lift (s:Syllable H J) := factorMap H J s.1 s.2
  let x := AmalgamGrammar.value lift l
  have xv : x.val=AmalgamGrammar.value (fun s:Syllable H J => s.2.val) l := by
    change (H⊔J:Subgroup G).subtype ((l.map lift).prod)=_
    simp [AmalgamGrammar.value,map_list_prod,List.map_map,lift,Function.comp_def,fv]
  let d : D := ⟨x.val,xv ▸ inside⟩
  have xd : x=factorMap H J false (baseMap H J false d) := Subtype.ext rfl
  have eq : (Monoid.PushoutI.ofCoprodI w.prod : P)=φ x := by
    simp only [Monoid.CoprodI.Word.prod,w,map_list_prod,List.map_map,Function.comp_def,Monoid.PushoutI.ofCoprodI_of]
    change _=φ ((l.map lift).prod)
    simp [map_list_prod,List.map_map,lift,Function.comp_def,part,JH]
  have mem : (Monoid.PushoutI.ofCoprodI w.prod : P)∈(Monoid.PushoutI.base (baseMap H J)).range := by
    refine ⟨d,?_⟩
    rw [eq,xd,part,baseEq]
  have inj (i:Bool) : Function.Injective (baseMap H J i) := by
    intro a b e
    exact Subtype.ext ((bv i a).symm.trans ((congrArg Subtype.val e).trans (bv i b)))
  have id := Monoid.PushoutI.Reduced.eq_empty_of_mem_range (φ:=baseMap H J) (w:=w) inj red mem
  exact non (congrArg Monoid.CoprodI.Word.toList id)

#print axioms reducible_syllable
end WellNestedWordProblem.Geometry.Amalgam
