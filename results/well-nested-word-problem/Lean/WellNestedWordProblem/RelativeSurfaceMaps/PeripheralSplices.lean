import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralIncidences

/-! A physical edge of a folded graph splices the Whitehead pieces at
its ends, with all marked flags matching their actual crossings. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)

theorem folded_dart_eq (folded : Folded G.src G.dst G.label) {a b : Lit G.E'}
    (site : initialEnd G.src G.dst a = initialEnd G.src G.dst b)
    (label : G.dartLabel a = G.dartLabel b) : a = b := by
  rcases a with ⟨e,s⟩
  rcases b with ⟨f,t⟩
  have sign : s = t := congrArg Prod.snd label
  have caption : G.label e = G.label f := congrArg Prod.fst label
  subst t
  cases s
  · exact congrArg (fun a => (a,false)) (folded.incoming e f caption site)
  · exact congrArg (fun a => (a,true)) (folded.outgoing e f caption site)

section

variable [Fintype I]

theorem germ_injective (folded : Folded G.src G.dst G.label) (v : G.V) :
    Function.Injective (G.localPiece v).imageGerm := by
  intro a b eq
  exact Subtype.ext (G.folded_dart_eq folded ((G.dart_origin v a).trans (G.dart_origin v b).symm) eq)

private theorem one_germ (folded : Folded G.src G.dst G.label) (v : G.V)
    (d : Direction E) (a b : (G.localPiece v).Germs d) : a = b :=
  Subtype.ext (G.germ_injective folded v (a.property.trans b.property.symm))

theorem passes_forward (folded : Folded G.src G.dst G.label)
    (a : Lit G.E') (p : WellNestedWordProblem.GraphPair.Flag (Tag w)) (read : turnGerm (cyclicNext w) (cyclicDir w) p = G.dartLabel a)
    (used : p.1 ∈ G.used (initialEnd G.src G.dst a)) :
    (cross (cyclicNext w) p).1 ∈ G.used (initialEnd G.src G.dst (flip a)) := by
  let v := initialEnd G.src G.dst a
  let f : WellNestedWordProblem.GraphPair.Flag G.Visit := (G.visitOf v p.1 used, p.2)
  have phase : (G.phase f.1, f.2) = p := Prod.ext (G.visit_phase v p.1 used) rfl
  have site : initialEnd G.src G.dst (G.flagDart f) = v :=
    (G.flag_origin f).trans (G.visit_site v p.1 used)
  have label : G.dartLabel (G.flagDart f) = G.dartLabel a :=
    (G.flag_label f).trans ((congrArg (turnGerm (cyclicNext w) (cyclicDir w)) phase).trans read)
  have eq := G.folded_dart_eq folded site label
  have across := (G.flag_cross f).trans (congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip eq)
  have next := (G.phase_cross f).trans (congrArg (cross (cyclicNext w)) phase)
  exact G.mem_used.mpr ⟨(cross G.next f).1,
    (G.flag_origin _).symm.trans (congrArg (initialEnd G.src G.dst) across), congrArg Prod.fst next⟩

theorem passes (folded : Folded G.src G.dst G.label)
    (a : Lit G.E') (p : WellNestedWordProblem.GraphPair.Flag (Tag w)) (read : turnGerm (cyclicNext w) (cyclicDir w) p = G.dartLabel a) :
    p.1 ∈ G.used (initialEnd G.src G.dst a) ↔
      (cross (cyclicNext w) p).1 ∈ G.used (initialEnd G.src G.dst (flip a)) := by
  refine ⟨G.passes_forward folded a p read, fun h => ?_⟩
  have label : turnGerm (cyclicNext w) (cyclicDir w) (cross (cyclicNext w) p) = G.dartLabel (flip a) := by
    rw [cross_germ, read, G.label_flip]
  have mate := G.passes_forward folded (flip a) (cross (cyclicNext w) p) label h
  have flip_flip : flip (flip a) = a := opposite_twice a
  simpa only [WellNestedWordProblem.GraphPair.cross_cross, flip_flip] using mate

private theorem germ_mate (folded : Folded G.src G.dst G.label) (a : Lit G.E')
    (p : (G.localPiece (initialEnd G.src G.dst a)).Germs (G.dartLabel a)) :
    ∃ f : WellNestedWordProblem.GraphPair.Flag G.Visit, G.vertex f.1 = initialEnd G.src G.dst (flip a) ∧ G.flagDart f = flip a := by
  have eq : p.val.val = a := G.folded_dart_eq folded (G.dart_origin _ p.val) p.property
  have mate := G.dart_mate _ p.val
  rwa [eq] at mate

/-- Splicing along a physical oriented edge follows that edge and
interchanges its two marked flags. -/
noncomputable def splice (folded : Folded G.src G.dst G.label) (a : Lit G.E') :
    LocalPiece.Splice (G.localPiece (initialEnd G.src G.dst a))
      (G.localPiece (initialEnd G.src G.dst (flip a))) (G.dartLabel a) := by
  let u := initialEnd G.src G.dst a
  let v := initialEnd G.src G.dst (flip a)
  let d := G.dartLabel a
  let turn (p : (G.localPiece u).Germs d) : (G.localPiece v).Germs (opposite d) :=
    ⟨⟨flip a, G.germ_mate folded a p⟩, G.label_flip a⟩
  have onto : Function.Surjective turn := by
    intro q
    have back := G.germ_mate folded (flip a) q
    have flip_flip : flip (flip a) = a := opposite_twice a
    rw [flip_flip] at back
    exact ⟨⟨⟨a,back⟩,rfl⟩, G.one_germ folded v (opposite d) _ _⟩
  refine ⟨Equiv.ofBijective turn ⟨fun p q _ => G.one_germ folded u d p q, onto⟩, G.passes folded a, ?_⟩
  intro f h
  let p : Active (G.localPiece v).used :=
    ⟨cross (cyclicNext w) f.val, (G.passes folded a _ h).mp f.property⟩
  have read : (G.localPiece v).imageGerm ((G.localPiece v).owner p) = opposite d :=
    ((G.localPiece v).maps_to p).trans
      ((cross_germ (cyclicNext w) (cyclicDir w) f.val).trans (congrArg opposite h))
  exact congrArg Subtype.val (G.one_germ folded v (opposite d) _
    (⟨(G.localPiece v).owner p,read⟩ : (G.localPiece v).Germs (opposite d)))

theorem occupied_iff_germ (v : G.V) (e : E) (b : Bool) :
    Displayed.occupied G.localPiece v e b ↔ Nonempty ((G.localPiece v).Germs (e,b)) := by
  constructor
  · rintro ⟨t, ⟨h, dir⟩ | ⟨h, dir⟩⟩
    · exact ⟨(G.localPiece v).incident (e,b) ⟨(t,true),h⟩ dir⟩
    · refine ⟨(G.localPiece v).incident (e,b) ⟨(cyclicNext w t,false),h⟩ ?_⟩
      simpa only [turnGerm, Equiv.symm_apply_apply] using dir
  · rintro ⟨⟨a, read⟩⟩
    obtain ⟨f, eq⟩ := (G.localPiece v).full a
    have dir := ((G.localPiece v).maps_to f).symm.trans ((congrArg _ eq).trans read)
    obtain ⟨⟨t,b'⟩, h⟩ := f
    cases b'
    · refine ⟨(cyclicNext w).symm t, Or.inr ⟨?_, dir⟩⟩
      simpa only [Equiv.apply_symm_apply] using h
    · exact ⟨t, Or.inl ⟨h,dir⟩⟩

end

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.passes
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.splice
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.occupied_iff_germ
