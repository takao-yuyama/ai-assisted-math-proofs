import WellNestedWordProblem.CubicalGeometry.FillingLetterPaths

/-! Development of a cut tree as one connected polygon in the original
electric Cayley graph. Its signed charges are exactly the charges of
the written letters when its cuts avoid the tested coset. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}
  {N : (i : I) → Subgroup (P i)}

noncomputable def Tape.render (m : Marking ev) (x : G) : Tape P → List (TaggedArc m P)
  | .nil => []
  | .write a r => link m x a ++ r.render m (x*a.value)
  | .graft t _ b r => connector m P x (x*t) :: (b.render m (x*t) ++
      connector m P (x*t*b.walk) (x*t*b.walk*t⁻¹) :: r.render m (x*t*b.walk*t⁻¹))

theorem Tape.render_walk (s : Tape P) (x : G) : Chain x (x*s.walk) (s.render m x) := by
  induction s generalizing x with
  | nil => simp [render,walk,Chain]
  | write a r ih =>
    exact (chain_append _ _).mpr ⟨_,link_walk x a,by simpa [walk,mul_assoc] using ih (x*a.value)⟩
  | graft t i b r ib ir =>
    refine ⟨connector_first _ _,(chain_append _ _).mpr ⟨_,?_,connector_first _ _,?_⟩⟩
    · simpa [connector_last] using ib (x*t)
    · simpa [connector_last,walk,mul_assoc] using ir (x*t*b.walk*t⁻¹)

theorem Tape.render_length (s : Tape P) (x : G) (good : s.Good N) (small : ∀a∈s.outer,Small m a) :
    (s.render m x).length≤s.writes+2*s.holes := by
  induction s generalizing x with
  | nil => rfl
  | write a r ih =>
    have little := link_length x a (small a (by simp [outer]))
    have rest := ih (x*a.value) good (fun b hb => small b (by simp [outer,hb]))
    simp only [render,List.length_append,writes,holes]; omega
  | graft t i b r ib ir =>
    obtain ⟨gb,⟨w,eq,_⟩,gr⟩ := good
    have mid := ib (x*t) gb (by
      intro a ha; rw [eq] at ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha; trivial)
    have end_ := ir (x*t*b.walk*t⁻¹) gr small
    simp only [render,List.length_append,List.length_cons,writes,holes]; omega

noncomputable def siteSum (u : Coset P) (f : G → ℤ) (s : List (G × Letter P)) := (s.map (siteCharge u f)).sum
@[simp] theorem siteSum_append (u : Coset P) (f : G → ℤ) (s t : List (G × Letter P)) :
    siteSum u f (s++t)=siteSum u f s+siteSum u f t := by simp [siteSum]

theorem Tape.render_measure (s : Tape P) (x : G) (u : Coset P) (f : G → ℤ)
    (no : ¬s.meets (cutLength m P) u x) : (∀a∈s.render m x, Whole u a) ∧
    Charges u f (s.render m x) = siteSum u f (s.sites x)+siteSum u f (s.insideSites x) := by
  induction s generalizing x with
  | nil => simp [render,sites,insideSites,siteSum]
  | write a r ih =>
    obtain ⟨rest,trial⟩ := ih (x*a.value) no
    refine ⟨fun e he => (List.mem_append.mp he).elim (link_whole _ _ _ e) (rest e),?_⟩
    simp only [render,charges_append,link_charge,trial,sites,insideSites]
    change _=siteCharge _ _ _ + siteSum _ _ _ + _
    omega
  | graft t i b r ib ir =>
    let y := x*t*b.walk
    let z := y*t⁻¹
    let a := connector m P x (x*t)
    let c := connector m P y z
    have avoidA : a.avoids u := Classical.byContradiction (fun hit =>
      no (Or.inl (left_source x t b.walk a (connector_first ..) (connector_last ..) u hit)))
    have avoidC : c.avoids u := Classical.byContradiction (fun hit =>
      no (Or.inl (right_source x t b.walk c (connector_first ..) (connector_last ..) u hit)))
    obtain ⟨wb,cb⟩ := ib (x*t) (fun h => no (Or.inr (Or.inl h)))
    obtain ⟨wr,cr⟩ := ir z (fun h => no (Or.inr (Or.inr h)))
    have zero (p : TaggedArc m P) (safe : p.avoids u) : charge u f p=0 := by
      have no : ¬(p.path.n=1 ∧ p.tag 0=some u) := fun h => safe 0 (by omega) h.2
      simp [charge,no]
    refine ⟨?_,?_⟩
    · intro e mem
      change e∈a::(b.render m (x*t)++c::r.render m z) at mem
      simp only [List.mem_cons,List.mem_append] at mem
      rcases mem with rfl|h|rfl|h
      · exact fun bad => (bad avoidA).elim
      · exact wb _ h
      · exact fun bad => (bad avoidC).elim
      · exact wr _ h
    · change Charges u f (a::(b.render m (x*t)++c::r.render m z))=_
      simp only [charges_cons,charges_append,zero _ avoidA,zero _ avoidC,zero_add,cb,cr,sites,insideSites,siteSum_append]
      change _=siteSum u f (r.sites z)+(siteSum u f (b.sites (x*t))+siteSum u f (b.insideSites (x*t))+siteSum u f (r.insideSites z))
      omega

#print axioms Tape.render_measure
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
