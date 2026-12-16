import WNPlaneShiftedWords
import WNPlaneGenericPoint

/-! At a single reference red tuple, every shared factor of the shifted
blue words transports coherently throughout the piece. Each shared
factor also supplies an oriented coset or a single point test holding
on the whole piece. -/
namespace WNPlane.EvaluationProduct
open WellNestedWordProblem.EndpointFreeProduct WellNestedWordProblem.EndpointCover VirtualCentralizer OrientedCosets
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I T R X:Type} [Group F] [Group G]

noncomputable def shifted (A:Axes.System G) (f:I→F→*G) (rows:R→X→G)
    (w:R→List (Letter F (Moving f) A.Dir)) (x:X) (i:R) := (w i).map (shiftedLetter A f (rows i x))

structure Tracked (A:Axes.System G) (f:I→F→*G) (rows:R→X→G) (Q:Set X)
    (w:R→List (Letter F (Moving f) A.Dir)) (x:X) : Prop where
  shared : ∀i j k,k∈(shifted A f rows w x i).map Sigma.fst→k∈(shifted A f rows w x j).map Sigma.fst→
    (∀y∈Q,carry (rows i y*(rows i x)⁻¹) (rawValue A f (rawKey A f k false))=
      carry (rows j y*(rows j x)⁻¹) (rawValue A f (rawKey A f k false))) ∧
    ∃t:Test (Line A) G,∀y∈Q,t.holds Subtype.val ((rows i y)⁻¹*rows j y)

theorem tracked_reference [Finite R] [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (vc:VCCommensurators G) (A:Axes.System G) (f:I→F→*G)
    (rows:R→X→G) (Q:Set X) (gen:Generic (fun l:Line A => l.val) (fun p:R×R => fun x => (rows p.1 x)⁻¹*rows p.2 x) Q)
    (w:R→List (Letter F (Moving f) A.Dir)) : ∃x∈Q,Tracked A f rows Q w x := by
  classical
  let _ := Fintype.ofFinite R
  let raw (i:R) (s:Letter F (Moving f) A.Dir) (sg:Bool) : R×Raw A f := (i,rawKey A f s.1 sg)
  let occ := (Finset.univ:Finset R).toList.flatMap (fun i => (w i).flatMap (fun s => [raw i s false,raw i s true]))
  have used (i:R) (s:Letter F (Moving f) A.Dir) (hs:s∈w i) (sg:Bool) : raw i s sg∈occ :=
    List.mem_flatMap.mpr ⟨i,by simp,List.mem_flatMap.mpr ⟨s,hs,by cases sg <;> simp⟩⟩
  obtain ⟨x,hx,stable⟩ := generic_point tf m wp vc A f rows Q gen occ
  refine ⟨x,hx,⟨?_⟩⟩
  intro i j k hk hl
  have origin (i:R) (mem:k∈(shifted A f rows w x i).map Sigma.fst) :
      ∃s∈w i,∃sg:Bool,carry (rows i x) (rawValue A f (rawKey A f s.1 sg))=rawValue A f (rawKey A f k false) := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
    rw [shifted_key]
    obtain ⟨sg,eq⟩ := signed_key A f (rows i x) s.1
    exact ⟨s,hs,sg,eq⟩
  obtain ⟨s,hs,sg,si⟩ := origin i hk
  obtain ⟨t,ht,tg,tj⟩ := origin j hl
  obtain ⟨match_,test⟩ := stable (raw i s sg) (used _ _ hs _) (raw j t tg) (used _ _ ht _) (si.trans tj.symm)
  refine ⟨?_,test⟩
  intro y hy
  conv_lhs => rw [←si,carry_mul,mul_assoc,inv_mul_cancel,mul_one]
  conv_rhs => rw [←tj,carry_mul,mul_assoc,inv_mul_cancel,mul_one]
  exact match_ y hy

theorem transport_words (A:Axes.System G) (f:I→F→*G) (inj:Function.Injective (allEv A f))
    (rows:R→X→G) (Q:Set X) (w:R→List (Letter F (Moving f) A.Dir)) (x y:X)
    (tr:Tracked A f rows Q w x) (hy:y∈Q) :
    ∃φ:Formal A f→*Formal A f,∀i s,s.Sublist (w i)→
      φ (translate A f (rows i x) (spelling s))=translate A f (rows i y) (spelling s) := by
  let step (i:R) := translate A f (rows i y*(rows i x)⁻¹)
  let trans (i:R) (k:Key A f) := (step i).comp (Monoid.CoprodI.of (i:=k) (M:=Factor F))
  obtain ⟨φ,all⟩ := factor_transport (shifted A f rows w x) trans (fun i j k hi hj =>
    match_factor A f inj _ _ k ((tr.shared i j k hi hj).1 y hy))
  refine ⟨φ,?_⟩
  intro i s sub
  let l := s.map (shiftedLetter A f (rows i x))
  have result := all i l (sub.map _)
  have hom : (l.map (fun z : Letter F (Moving f) A.Dir => (trans i z.1) z.2)).prod=step i (spelling l) := by
    conv_rhs => rw [spelling,map_list_prod,List.map_map]
    rfl
  rw [hom] at result
  change φ (spelling (s.map _))=translate A f _ (spelling (s.map _)) at result
  rw [shifted_spelling,←translate_eq inj,mul_assoc,inv_mul_cancel,mul_one] at result
  exact result

#print axioms tracked_reference
#print axioms transport_words
end WNPlane.EvaluationProduct
