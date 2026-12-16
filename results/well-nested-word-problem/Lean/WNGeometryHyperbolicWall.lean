import WNGeometryOuterWall
import WNGeometryRips

/-! Finite generation of the stabilizers of components outside a thick
neighbourhood of a finitely generated subgroup of a hyperbolic group. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking dist)
open MullerSchupp.Layers (Edge)
open MullerSchupp.PathGrowth (SubgroupPredicate FinitelyGenerated Span)
open MullerSchupp.GrammarDifferences (read)
variable {G T : Type} [GroupLaw G] {ev : T→G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left' MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product

@[local simp] private theorem inv_unit : ι (𝟙 : G)=𝟙 := (MullerSchupp.PathGrowth.inv_unique (GroupLaw.one_mul _)).symm

abbrev RipsLetter (m : Marking ev) (R : Nat) := {g : G // m.norm.len g ≤ R}

private theorem short_letter (m : Marking ev) (a : T) : m.norm.len (ev a)≤1 := by
  simpa [MullerSchupp.GrammarDifferences.read] using m.read_le [a]

noncomputable def ripsMarking (m : Marking ev) (R : Nat) (pos : 1≤R) :
    Marking (Subtype.val : RipsLetter m R → G) := by
  classical
  let select (x : G) : Option (RipsLetter m R) :=
    if h : m.norm.len x≤R then some ⟨x,h⟩ else none
  refine ⟨(MullerSchupp.Treewidth.finiteBall m 𝟙 R).filterMap select,?_,?_,?_⟩
  · rintro ⟨x,hx⟩
    apply List.mem_filterMap.mpr
    refine ⟨x,MullerSchupp.Treewidth.contains_ball m 𝟙 x R ?_,?_⟩
    · simpa [dist] using hx
    · simp [select,hx]
  · rintro ⟨x,hx⟩
    exact ⟨⟨ι x,by simpa [m.norm.inverse] using hx⟩,rfl⟩
  · intro x
    obtain ⟨w,eq⟩ := m.generates x
    let letter (a : T) : RipsLetter m R := ⟨ev a,Nat.le_trans (short_letter m a) pos⟩
    have lift (v : List T) : read Subtype.val (v.map letter)=read ev v := by
      induction v with | nil => rfl | cons a v ih => change ev a ⋆ read Subtype.val (v.map letter) = ev a ⋆ read ev v; rw [ih]
    exact ⟨w.map letter,(lift w).trans eq⟩

private theorem rips_edge (m : Marking ev) (R : Nat) :
    Edge (Subtype.val : RipsLetter m R→G) = fun x y => dist m.norm x y≤R := by
  funext x y
  apply propext
  constructor
  · rintro ⟨⟨a,ha⟩,rfl⟩; simpa using ha
  · intro h
    exact ⟨⟨ι x⋆y,h⟩,by simp⟩

theorem word_geodesic (m : Marking ev) (x o : G) (k : Nat) (hk : k≤dist m.norm x o) :
    ∃ p, dist m.norm x p=k ∧ dist m.norm p o+k=dist m.norm x o := by
  obtain ⟨w,hw,size⟩ := m.shortest (ι x⋆o)
  have le : k≤w.length := by simpa only [size,dist] using hk
  have geo : w.length=m.norm.len (read ev w) := by rwa [hw]
  let p := x⋆read ev (w.take k)
  refine ⟨p,by simpa [p] using MullerSchupp.CenterGeometry.prefix_minimal m w geo le,?_⟩
  have last := MullerSchupp.CenterGeometry.segment_exact m w geo le (Nat.le_refl w.length)
  rw [List.take_length] at last
  have eq : o=x⋆read ev w := by simp [hw]
  have rest : dist m.norm p o=w.length-k := by
    calc dist m.norm p o = dist m.norm p (x⋆read ev w) := congrArg _ eq
         _ = w.length-k := by simpa [p] using last
  rw [rest, Nat.sub_add_cancel le]
  exact size

private theorem word_separated (m : Marking ev) (x y : G) (z : dist m.norm x y=0) : x=y := by
  obtain ⟨w,hw,size⟩ := m.shortest (ι x⋆y)
  obtain rfl : w=[] := List.eq_nil_of_length_eq_zero (size.trans z)
  simpa using congrArg (fun a => x⋆a) hw

theorem rips_simply_connected (m : Marking ev) (C R : Nat) (large : 2*C+1≤R)
    (hyp : Rips.FourPoint (wordDistance m) C) :
    CutFrontier.SimplyConnected (Edge (Subtype.val : RipsLetter m R → G)) := by
  rw [rips_edge]
  exact Rips.simply_connected (wordDistance m) C R large (word_separated m) hyp (word_geodesic m)

def Neighborhood (m : Marking ev) (H : G→Prop) (r : Nat) (x : G) :=
  ∃ h, H h ∧ dist m.norm h x≤r

private theorem neighborhood_invariant (m : Marking ev) (H : G→Prop) (sub : SubgroupPredicate H)
    (r : Nat) (h : G) (hh : H h) (x : G) : Neighborhood m H r (h⋆x) ↔ Neighborhood m H r x := by
  have im {g : G} (hg : H g) {x : G} : Neighborhood m H r x → Neighborhood m H r (g⋆x) := by
    rintro ⟨b,hb,near⟩
    exact ⟨g⋆b,sub.mult hg hb,by simpa using near⟩
  exact ⟨fun y => by simpa using im (sub.inverse hh) y,im hh⟩

private theorem ball_join (m : Marking ev) (H : G→Prop) (r R : Nat) (pos : 1≤R)
    {h : G} (hh : H h) {x : G} (near : dist m.norm h x≤r) :
    WalkIn (Edge (Subtype.val : RipsLetter m R→G)) (Neighborhood m H r) h x := by
  rw [rips_edge]
  obtain ⟨w,hw,size⟩ := m.shortest (ι h⋆x)
  let atPos i := h⋆read ev (w.take i)
  have seg (k : Nat) (le : k≤w.length) :
      WalkIn (fun u v => dist m.norm u v≤R) (Neighborhood m H r) h (atPos k) := by
    induction k with
    | zero => simpa [atPos] using (WalkIn.nil (show Neighborhood m H r h from ⟨h,hh,by simp⟩) :
        WalkIn (fun u v => dist m.norm u v≤R) _ h h)
    | succ k ih =>
      apply WalkIn.snoc (ih (by omega))
      · have s := MullerSchupp.CenterGeometry.segment_upper m w (i:=k) (j:=k+1) (by omega)
        simpa [atPos] using Nat.le_trans s (by omega : k+1-k≤R)
      · refine ⟨h,hh,?_⟩
        have b := m.read_le (w.take (k+1))
        have small : w.length≤r := Nat.le_trans (Nat.le_of_eq size) near
        simpa [atPos] using Nat.le_trans b (by simp; omega : (w.take (k+1)).length≤r)
  simpa [atPos,hw] using seg w.length (Nat.le_refl _)

private theorem neighborhood_connected (m : Marking ev) (H : G→Prop) (sub : SubgroupPredicate H)
    (fg : FinitelyGenerated H) (start R : Nat) (pos : 1≤R) :
    ∃ r, start≤r ∧ ∀ x y, Neighborhood m H r x → Neighborhood m H r y →
      WalkIn (Edge (Subtype.val : RipsLetter m R→G)) (Neighborhood m H r) x y := by
  obtain ⟨gens,hgen⟩ := fg
  let r := start+(gens.map m.norm.len).sum
  have bound {g : G} (hg : g∈gens) : m.norm.len g≤r := by
    have mem : m.norm.len g∈gens.map m.norm.len := List.mem_map.mpr ⟨g,hg,rfl⟩
    have small : ∀ (l : List Nat) (k : Nat), k∈l → k≤l.sum := by
      intro l k mem
      induction l with
      | nil => simp at mem
      | cons a l ih =>
        rcases List.mem_cons.mp mem with rfl|h <;> simp only [List.sum_cons] <;> first | omega | exact Nat.le_trans (ih h) (by omega)
    dsimp [r]; have := small _ _ mem; omega
  let U := Neighborhood m H r
  let F := Edge (Subtype.val : RipsLetter m R→G)
  have tr {g a b : G} (hg : H g) (w : WalkIn F U a b) : WalkIn F U (g⋆a) (g⋆b) := by
    apply w.map (fun x => g⋆x) (fun x hx => (neighborhood_invariant m H sub r g hg x).mpr hx)
    rintro x y ⟨l,rfl⟩; exact ⟨l,(GroupLaw.assoc ..).symm⟩
  have rev {a b : G} (w : WalkIn F U a b) : WalkIn F U b a :=
    w.reverse (fun _ _ => Edge.reverse (ripsMarking m R pos))
  have reach {g : G} (hg : Span gens g) : WalkIn F U 𝟙 g := by
    induction hg with
    | unit => exact .nil ⟨𝟙,sub.unit,by simp⟩
    | gen member => exact ball_join m H r R pos sub.unit (by simpa [dist] using bound member)
    | @mult x y hx hy ih jh => exact ih.trans (by simpa using tr ((hgen x).mpr hx) jh)
    | @inv x hx ih => simpa using tr (sub.inverse ((hgen x).mpr hx)) (rev ih)
  have all {x : G} (hx : U x) : WalkIn F U 𝟙 x := by
    obtain ⟨g,hg,b⟩ := hx
    exact (reach ((hgen g).mp hg)).trans (ball_join m H r R pos hg b)
  exact ⟨r,by dsimp [r]; omega,fun _ _ a b => (rev (all a)).trans (all b)⟩

/-- Given any prescribed minimum width, take one thick neighbourhood of H.
Every complementary component in the large Rips graph has finitely
generated stabilizer in H, with no assumption on the number of ends. -/
theorem outside_neighborhood_stabilizer (m : Marking ev) (C R : Nat) (large : 2*C+1≤R)
    (hyp : Rips.FourPoint (wordDistance m) C) (H : G→Prop) (sub : SubgroupPredicate H)
    (fg : FinitelyGenerated H) (start : Nat) :
    ∃ r, start≤r ∧ ∀ o, ¬Neighborhood m H r o →
      FinitelyGenerated (SideStabilizer H
        (Outer (Subtype.val : RipsLetter m R→G) (Neighborhood m H r) o)) := by
  have pos : 1≤R := by omega
  obtain ⟨r,size,connected⟩ := neighborhood_connected m H sub fg start R pos
  refine ⟨r,size,fun o high => ?_⟩
  apply outer_stabilizer_finitely_generated (ripsMarking m R pos) _ H sub
    (neighborhood_invariant m H sub r) 𝟙 o ⟨𝟙,sub.unit,by simp⟩ high connected
    (rips_simply_connected m C R large hyp) (MullerSchupp.Treewidth.finiteBall m 𝟙 r)
  rintro x ⟨h,hh,b⟩
  refine ⟨h,hh,ι h⋆x,MullerSchupp.Treewidth.contains_ball m 𝟙 _ _ ?_,by simp⟩
  simpa [dist] using b

#print axioms outside_neighborhood_stabilizer
end WellNestedWordProblem.Geometry.Walls
