import WNGeometryOrdinaryHyperbolicity

/-! Almost malnormality of the actual peripheral family, deduced directly
from the relative balls by spelling a conjugator and its inverse with
ordinary letters. -/
namespace WellNestedWordProblem.Geometry.Electric
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.Relative
variable {G T J I : Type} [GroupLaw G] {ev : T→G} {A : Axes G J I}
attribute [local instance] Combing.toGroup

def peripheralSubgroup (P : Presentation A) (i : J) : Subgroup G where
  carrier := Peripheral A i
  one_mem' := (P.subgroup i).unit
  mul_mem' := (P.subgroup i).mult
  inv_mem' := (P.subgroup i).inverse

private theorem detour_prefix (m : Marking ev) (P : Presentation A) (i : J)
    (w : List T) (x y : G) (n : Nat) (tail : Detour (withMarking m P) i (x*read ev w) y n) :
    Detour (withMarking m P) i x y (w.length+n) := by
  induction w generalizing x with
  | nil => simpa [show (read ev []:G)=1 by rfl] using tail
  | cons t w ih =>
    have e : ((x*ev t)*read ev w)=x*read ev (t::w) := mul_assoc .. 
    have p := ih (x*ev t) (e ▸ tail)
    have q := Detour.ordinary (ev t) (List.mem_map.mpr ⟨t,m.all t,rfl⟩) p
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using q

/-- Distinct translated peripheral cosets have finite stabilizer intersection
unless the tags agree and the conjugator already belongs to that subgroup. -/
theorem almost_malnormal (m : Marking ev) (P : Presentation A)
    (embedded : HyperbolicallyEmbedded m P) (i j : J) (g:G)
    (different : j=i → g∉peripheralSubgroup P i) :
    Finite (peripheralSubgroup P i ⊓ (peripheralSubgroup P j).map (MulAut.conj g).toMonoidHom : Subgroup G) := by
  classical
  obtain ⟨u,spu⟩ := m.generates g
  obtain ⟨v,spv⟩ := m.generates g⁻¹
  obtain ⟨xs,pool⟩ := embedded.2 i (u.length+(v.length+1))
  let H := peripheralSubgroup P i ⊓ (peripheralSubgroup P j).map (MulAut.conj g).toMonoidHom
  have closure (h:H) : h.val∈xs := by
    obtain ⟨k,hk,eq⟩ := h.property.2
    change g*k*g⁻¹=h.val at eq
    have stop : Detour (withMarking m P) i ((g*k)*read ev v) h.val 0 := by
      rw [spv,eq]; exact .nil _
    have last := detour_prefix m P i v (g*k) h.val 0 stop
    have last' : Detour (withMarking m P) i (g*k) h.val v.length := by simpa using last
    have jump : Detour (withMarking m P) i g h.val (v.length+1) :=
      .peripheral j k hk different last'
    have start := detour_prefix m P i u 1 h.val (v.length+1) (by simpa [spu] using jump)
    exact pool _ h.property.1 ⟨_,Nat.le_refl _,start⟩
  exact Finite.of_injective (fun h:H => (⟨h.val,closure h⟩ : {g:G // g∈xs}))
    (fun a b e => Subtype.ext (congrArg (fun z : {g:G // g∈xs} => z.val) e))

#print axioms almost_malnormal
end WellNestedWordProblem.Geometry.Electric
