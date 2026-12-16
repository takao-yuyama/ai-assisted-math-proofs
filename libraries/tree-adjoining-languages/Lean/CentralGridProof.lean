import CenterGridNode
import CenterQuotient
import ScaledShape
import GridProjection

namespace TreeAdjoiningLanguages.CentralGridProof

open TreeAdjoiningLanguages.KSObstruction TreeAdjoiningLanguages.ScaledWitness TreeAdjoiningLanguages.GridProjection MullerSchupp.GridRounding MullerSchupp.CenterGeometry
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences MullerSchupp.HeadSimulation
local infixl:70 " ⋆ " => GroupLaw.mul
variable {G N T : Type} [GroupLaw G]

theorem coordinate_balance (x y : Nat) {i j k l : Nat} (ord : InOrder (refine x y word).length i j k l)
    {eX eY : Int} (smallX : eX < (x:Int)+1) (smallY : eY < (y:Int)+1)
    (side : SideCoordinates eX eY (fine x y i) (fine x y j) (fine x y k) (fine x y l)) :
    Balanced (atCut (cut x y i)) (atCut (cut x y j)) (atCut (cut x y k)) (atCut (cut x y l)) := by
  have meet := coordinate_meet x y ord
  have bx := signed_bound side.horizontal₁ side.horizontal₂ meet.1
  have by' := signed_bound side.vertical₁ side.vertical₂ meet.2
  have offsets (n : Nat) : OneSidedError ((x:Int)+1) (fine x y n).1 (coarseX (cut x y n)) ∧
      OneSidedError ((y:Int)+1) (fine x y n).2 (coarseY (cut x y n)) := by
    obtain ⟨a,b,c,d⟩ := rounded_offset x y n
    exact ⟨⟨a,b⟩,c,d⟩
  have h := rounded_signed_bound (scale := (x:Int)+1) (by omega) (by unfold Within at bx; omega)
    (offsets i).1 (offsets j).1 (offsets k).1 (offsets l).1
  have v := rounded_signed_bound (scale := (y:Int)+1) (by omega) (by unfold Within at by'; omega)
    (offsets i).2 (offsets j).2 (offsets k).2 (offsets l).2
  simp only [Within,coarseX,coarseY] at h v
  simp only [Balanced,amount]
  omega

/-- A single finite nondecomposability assertion is the only combinatorial
input outside the given head grammar and the undistortion of the central power. -/
theorem no_infinite_quotient
    (no : ∀ j, ¬ Decomp (atCut 0) j j (atCut 87))
    {ev : T → G} (m : Marking ev) (z : G) (central : ∀ g, z ⋆ g = g ⋆ z)
    (pos : T) (value : ev pos = z) {C I : Nat}
    (linear : ∀ n, n ≤ I+C*m.norm.len (MullerSchupp.ParentCosets.pow z n))
    {h : HeadRules N T} {start : N} (base : Bases h start) (exactWP : WordProblem ev h start)
    (names : List N) (allNames : ∀ A, A ∈ names) : MullerSchupp.CenterQuotient.NoInfiniteQuotient z := by
  intro Q inst π onto kills infinite
  let D₀ := uniformError m.norm ev base names + uniformError (π.pull (m.project π onto).norm) ev base names
  have boundG (A : N) : labelError m.norm ev base A ≤ D₀ := by
    have h := labelError_le m.norm ev base (allNames A)
    dsimp [D₀]; omega
  have boundQ (A : N) : labelError (π.pull (m.project π onto).norm) ev base A ≤ D₀ := by
    have h := labelError_le (π.pull (m.project π onto).norm) ev base (allNames A)
    dsimp [D₀]; omega
  obtain ⟨X,Y,P,D,B,spaceX,spaceY,slope,room⟩ := select_grid_scales m.norm z linear 87 (4*D₀)
  cases X with
  | zero => omega
  | succ x =>
    cases Y with
    | zero => omega
    | succ y =>
      let L := (refine x y word).length
      let walk := fine x y
      let lo := -29*((x:Int)+1)
      let hi := 30*((x:Int)+1)
      obtain ⟨seg,geodesic⟩ := lifted_segment m π onto infinite lo hi
      have bounds (i : Nat) (cap : i ≤ L) : lo ≤ (walk i).1 ∧ (walk i).1 ≤ hi := by
        obtain ⟨a,b,_⟩ := coordinate_range x y cap
        exact ⟨a,b⟩
      obtain ⟨w,len,unit,pref⟩ := grid_word seg central pos value m.symmetric walk L bounds
        (fun i cap => unit_step x y i cap) (fine_closed x y)
      let f : Coarsening w.length := ⟨cut x y,cut_first x y,by simpa only [len,L] using cut_last x y,
        cut_mono x y,fun n _ => (cut_step x y n).2⟩
      have geo (i : Nat) (hi : i ≤ w.length) (j : Nat) (hj : j ≤ w.length) := by
        have iL : i ≤ L := len ▸ hi
        have jL : j ≤ L := len ▸ hj
        have a := bounds i iL
        have b := bounds j jL
        have g := geodesic (walk i).1 a.1 a.2 (walk j).1 b.1 b.2
        have sz := diameters x y iL jL
        exact And.intro g.1 (And.intro (Nat.le_trans g.2 sz.1) sz.2)
      have balanced : LocalBalance w f h start := by
        intro A p t r u v ctx tree full
        have side := grammar_grid_sides m π onto central kills base exactWP.sound boundG boundQ
          slope room seg.lift walk w (fun n hn => pref n (len ▸ hn)) geo ctx tree full
        have lengthEq := congrArg List.length full
        simp only [List.length_append, len] at lengthEq
        change Balanced (atCut (cut x y _)) (atCut (cut x y _)) (atCut (cut x y _)) (atCut (cut x y _))
        apply coordinate_balance x y _ _ _ side
        · unfold InOrder
          change _ ∧ _ ∧ _ ∧ _ ≤ L
          omega
        · omega
        · omega
      obtain ⟨u,v,d,hw⟩ := (exactWP w).mpr unit
      obtain ⟨j,contr⟩ := root_projects balanced d hw
      exact no j contr

end TreeAdjoiningLanguages.CentralGridProof
