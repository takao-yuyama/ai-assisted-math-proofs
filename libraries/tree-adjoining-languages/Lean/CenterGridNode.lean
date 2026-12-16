import CenterGeodesic
import CenterSlope

/-! Transfer both grammar rectangle estimates to the four actual cuts in
a lifted grid walk, in the format used by the parse projection. -/
namespace MullerSchupp.CenterGeometry

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.PathGrowth (WordLength)
open MullerSchupp.GrammarDifferences MullerSchupp.HeadSimulation
variable {G Q N T : Type} [GroupLaw G] [GroupLaw Q]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one

theorem grammar_grid_sides {ev : T → G} (m : Marking ev) (π : Hom G Q)
    (onto : ∀ y, ∃ x, π.map x=y) {z : G} (central : ∀ g, z ⋆ g=g ⋆ z) (kills : π.map z=𝟙)
    {h : HeadRules N T} {start : N} (base : Bases h start) (sound : RootSound ev h start)
    {D₀ Xwidth Yheight Y P D B : Nat}
    (boundG : ∀ A, labelError m.norm ev base A ≤ D₀)
    (boundQ : ∀ A, labelError (π.pull (m.project π onto).norm) ev base A ≤ D₀)
    (slope : SlopeAt m.norm z P D B) (room : D*(4*D₀)+2*(D*Xwidth+B+Yheight)<P*Y)
    (lift : Int → G) (walk : Nat → Point) (w : Word T)
    (atCut : ∀ i, i≤w.length → vertex lift z (walk 0) ⋆ read ev (w.take i)=vertex lift z (walk i))
    (geo : ∀ i, i≤w.length → ∀ j, j≤w.length →
      dist (m.project π onto).norm (π.map (lift (walk i).1)) (π.map (lift (walk j).1))=((walk j).1-(walk i).1).natAbs ∧
      dist m.norm (lift (walk i).1) (lift (walk j).1) ≤ Xwidth ∧ ((walk j).2-(walk i).2).natAbs ≤ Yheight)
    {A p t r u v} (ctx : Context h start A p t r) (tree : Head h A u v)
    (full : p++u++t++v++r=w) :
    SideCoordinates ((4*D₀ : Nat) : Int) ((Y : Int)-1) (walk p.length)
      (walk (p.length+u.length)) (walk (p.length+u.length+t.length)) (walk (p.length+u.length+t.length+v.length)) := by
  let a := walk p.length
  let b := walk (p++u).length
  let c := walk (p++u++t).length
  let d := walk (p++u++t++v).length
  have pref (x y : List T) (complete : x++y=w) :
      vertex lift z (walk 0) ⋆ read ev x=vertex lift z (walk x.length) := by
    have part : w.take x.length=x := by simp [← complete]
    have limit : x.length≤w.length := by simp [← complete]
    simpa only [part] using atCut x.length limit
  have ea := pref p (u++t++v++r) (by simpa only [List.append_assoc] using full)
  have eb := pref (p++u) (t++v++r) (by simpa only [List.append_assoc] using full)
  have ec := pref (p++u++t) (v++r) (by simpa only [List.append_assoc] using full)
  have ed := pref (p++u++t++v) r full
  have transport (norm : WordLength G) (bound : ∀ A, labelError norm ev base A ≤ D₀) :
      Opposite norm (4*D₀) (vertex lift z a) (vertex lift z b) (vertex lift z c) (vertex lift z d) := by
    have opp := (grammar_opposite_bounds norm ev base sound ctx tree (bound A)).translate norm (vertex lift z (walk 0))
    rwa [ea,eb,ec,ed] at opp
  have indices : ∀ g ∈ [a,b,c,d], ∃ k, k≤w.length ∧ walk k=g := by
    have cap := congrArg List.length full
    simp only [List.length_append] at cap
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_,by omega,rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_,by simp only [List.length_append]; omega,rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨_,by simp only [List.length_append]; omega,rfl⟩
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨_,by simp only [List.length_append]; omega,rfl⟩
  have pairs (x) (hx : x ∈ [a,b,c,d]) (y) (hy : y ∈ [a,b,c,d]) :
      dist (m.project π onto).norm (π.map (lift x.1)) (π.map (lift y.1))=(y.1-x.1).natAbs ∧
      dist m.norm (lift x.1) (lift y.1) ≤ Xwidth ∧ (y.2-x.2).natAbs ≤ Yheight := by
    obtain ⟨i,hi,rfl⟩ := indices _ hx
    obtain ⟨j,hj,rfl⟩ := indices _ hy
    exact geo i hi j hj
  have result := grid_sides π m.norm (m.project π onto).norm lift central kills a b c d slope room
    (fun x hx y hy => (pairs x hx y hy).1) (fun x hx y hy => (pairs x hx y hy).2.1)
    (fun x hx y hy => (pairs x hx y hy).2.2) (transport _ boundG) (transport _ boundQ)
  simpa only [a,b,c,d,List.length_append] using result

end MullerSchupp.CenterGeometry
