import ProductGridPaths

namespace TreeAdjoiningLanguages.ProductGrid
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences MullerSchupp.HeadSimulation MullerSchupp.CenterGeometry TreeAdjoiningLanguages.KSObstruction TreeAdjoiningLanguages.ScaledWitness TreeAdjoiningLanguages.GridProjection
variable {H K A B X Y N T : Type} [GroupLaw H] [GroupLaw K] [GroupLaw A] [GroupLaw B]
local notation "𝟙" => GroupLaw.one
local infixl:70 " ⋆ " => GroupLaw.mul

private theorem axis_sides {ev : T → A} {h : HeadRules N T} {s : N} (base : Bases h s)
    (sound : RootSound ev h s) (w : List T) (v : Nat → A) (coord : Nat → Int)
    (norm : MullerSchupp.PathGrowth.WordLength A) (D : Nat) (err : ∀ n, labelError norm ev base n ≤ D)
    (pref : ∀ n, n≤w.length → v 0 ⋆ read ev (w.take n)=v n)
    (geo : ∀ i, i≤w.length → ∀ j, j≤w.length → dist norm (v i) (v j)=(coord j-coord i).natAbs)
    {a p t r u y} (ctx : Context h s a p t r) (tree : Head h a u y) (full : p++u++t++y++r=w) :
    let i := p.length
    let j := (p++u).length
    let k := (p++u++t).length
    let l := (p++u++t++y).length
    MullerSchupp.GridRounding.LengthsClose (4*D:Nat) (coord j-coord i) (coord l-coord k) ∧
    MullerSchupp.GridRounding.LengthsClose (4*D:Nat) (coord k-coord j) (coord i-coord l) := by
  dsimp only
  have cut (x rest : List T) (part : x++rest=w) : v 0 ⋆ read ev x=v x.length := by
    have eq : w.take x.length=x := by simp [← part]
    simpa only [eq] using pref x.length (by simp [← part])
  have e₁ := cut p (u++t++y++r) (by simpa only [List.append_assoc] using full)
  have e₂ := cut (p++u) (t++y++r) (by simpa only [List.append_assoc] using full)
  have e₃ := cut (p++u++t) (y++r) (by simpa only [List.append_assoc] using full)
  have e₄ := cut (p++u++t++y) r full
  have opp := (grammar_opposite_bounds norm ev base sound ctx tree (err _)).translate norm (v 0)
  rw [e₁,e₂,e₃,e₄] at opp
  have first := opp.first
  have second := opp.second
  have l₁ : p.length≤w.length := by simp [← full]
  have l₂ : (p++u).length≤w.length := by simp [← full]
  have l₃ : (p++u++t).length≤w.length := by simp [← full]
  have l₄ : (p++u++t++y).length≤w.length := by simp [← full]
  rw [geo _ l₁ _ l₂,geo _ l₃ _ l₄] at first
  rw [geo _ l₂ _ l₃,geo _ l₄ _ l₁] at second
  exact ⟨length_close first,length_close second⟩

/-- The lower language consists of all identities in H × K. Both quotient
coordinates vanish on every word of the upper head language. Two infinite
factor quotients would force a forbidden decomposition of the KS witness. -/
theorem not_two_infinite
    (no : ∀ j, ¬ Decomp (atCut 0) j j (atCut 87))
    {x : X → H} {y : Y → K} (mx : Marking x) (my : Marking y)
    (π : Hom H A) (ρ : Hom K B) (ontoX : ∀ a, ∃ g, π.map g=a) (ontoY : ∀ b, ∃ k, ρ.map k=b)
    {h : HeadRules N (X⊕Y)} {s : N} (base : Bases h s) (names : List N) (all : ∀ a, a ∈ names)
    (soundX : RootSound (fun t => (firstProjection π).map (pairLetter x y t)) h s)
    (soundY : RootSound (fun t => (secondProjection ρ).map (pairLetter x y t)) h s)
    (complete : ∀ w, read (pairLetter x y) w=𝟙 → ∃ l r, Head h s l r ∧ l++r=w) :
    ¬ ((∀ xs : List A, ∃ a, a ∉ xs) ∧ (∀ xs : List B, ∃ b, b ∉ xs)) := by
  rintro ⟨largeX,largeY⟩
  let projectX : Hom (H×K) A := firstProjection π
  let projectY : Hom (H×K) B := secondProjection ρ
  let markX := mx.project π ontoX
  let markY := my.project ρ ontoY
  let evX := fun c => projectX.map (pairLetter x y c)
  let evY := fun c => projectY.map (pairLetter x y c)
  let D := uniformError markX.norm evX base names + uniformError markY.norm evY base names
  have boundX (n : N) : labelError markX.norm evX base n ≤ D := by
    have b := labelError_le markX.norm evX base (all n); dsimp [D]; omega
  have boundY (n : N) : labelError markY.norm evY base n ≤ D := by
    have b := labelError_le markY.norm evY base (all n); dsimp [D]; omega
  let n := 4*D
  let lo := -29*((n:Int)+1)
  let hi := 30*((n:Int)+1)
  let L := (refine n n word).length
  let walk := fine n n
  obtain ⟨sx,gx⟩ := lifted_segment mx π ontoX largeX lo hi
  obtain ⟨sy,gy⟩ := lifted_segment my ρ ontoY largeY lo hi
  have bounds (j : Nat) (hj : j≤L) := coordinate_range n n hj
  obtain ⟨w,len,unit,cutWord⟩ := closed_word sx sy mx.symmetric my.symmetric walk L bounds
    (fun i cap => unit_step n n i cap) (fine_closed n n)
  let F : Coarsening w.length := ⟨cut n n,cut_first n n,by simpa only [len,L] using cut_last n n,
    cut_mono n n,fun k _ => (cut_step n n k).2⟩
  let V := fun j => (sx.lift (walk j).1,sy.lift (walk j).2)
  have cutX (j : Nat) (hj : j≤w.length) :
      projectX.map (V 0) ⋆ read evX (w.take j)=projectX.map (V j) := by
    have e := congrArg projectX.map (cutWord j (len ▸ hj))
    rw [projectX.mult,projectX.read] at e
    exact e
  have cutY (j : Nat) (hj : j≤w.length) :
      projectY.map (V 0) ⋆ read evY (w.take j)=projectY.map (V j) := by
    have e := congrArg projectY.map (cutWord j (len ▸ hj))
    rw [projectY.mult,projectY.read] at e
    exact e
  have balanced : LocalBalance w F h s := by
    intro a p t r u v ctx d full
    have ax := axis_sides base soundX w (fun j => projectX.map (V j)) (fun j => (walk j).1)
      markX.norm D boundX cutX (fun i hi j hj => (gx _ (bounds i (len ▸ hi)).1 (bounds i (len ▸ hi)).2.1
        _ (bounds j (len ▸ hj)).1 (bounds j (len ▸ hj)).2.1).1) ctx d full
    have ay := axis_sides base soundY w (fun j => projectY.map (V j)) (fun j => (walk j).2)
      markY.norm D boundY cutY (fun i hi j hj => (gy _ (bounds i (len ▸ hi)).2.2.1 (bounds i (len ▸ hi)).2.2.2
        _ (bounds j (len ▸ hj)).2.2.1 (bounds j (len ▸ hj)).2.2.2).1) ctx d full
    have cap := congrArg List.length full; simp only [List.length_append,len] at cap
    apply TreeAdjoiningLanguages.CentralGridProof.coordinate_balance n n (eX := (4*D:Nat)) (eY := (4*D:Nat))
    · unfold MullerSchupp.GridRounding.InOrder; change _ ∧ _ ∧ _ ∧ _ ≤ L; omega
    · dsimp [n]; omega
    · dsimp [n]; omega
    · simpa only [List.length_append] using
        (show SideCoordinates (4*D:Nat) (4*D:Nat) (walk p.length) (walk (p++u).length)
          (walk (p++u++t).length) (walk (p++u++t++v).length) from ⟨ax.1,ax.2,ay.1,ay.2⟩)
  obtain ⟨u,v,d,e⟩ := complete w unit
  obtain ⟨j,impossible⟩ := root_projects balanced d e
  exact no j impossible

end TreeAdjoiningLanguages.ProductGrid
