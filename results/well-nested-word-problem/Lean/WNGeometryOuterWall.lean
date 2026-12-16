import WNGeometryCutStabilizer

/-! For a component outside a connected cocompact neighbourhood, both
sides of its vertex cut are connected.  A translate preserving the low
neighbourhood and carrying one point of the component back into it
stabilizes the entire component. These facts give finite generation of
the actual component stabilizer. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Layers (Edge)
open MullerSchupp.PathGrowth (SubgroupPredicate FinitelyGenerated)
variable {G T : Type} [GroupLaw G] {ev : T → G}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left' MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product

def Outer (ev : T → G) (low : G→Prop) (o v : G) := WalkIn (Edge ev) (fun x => ¬ low x) o v

def SideStabilizer (H : G→Prop) (U : G→Prop) (h : G) := H h ∧ ∀ x, U (h⋆x) ↔ U x

private theorem side_group {H U : G→Prop} (sub : SubgroupPredicate H) :
    SubgroupPredicate (SideStabilizer H U) where
  unit := ⟨sub.unit,by simp⟩
  mult := by
    intro x y hx hy
    exact ⟨sub.mult hx.1 hy.1,fun z => by rw [GroupLaw.assoc,hx.2,hy.2]⟩
  inverse := by
    intro x hx
    refine ⟨sub.inverse hx.1,fun z => ?_⟩
    exact (by simpa using (hx.2 (ι x ⋆ z)).symm)

private theorem translate_edge {x y : G} (e : Edge ev x y) (g : G) :
    Edge ev (g⋆x) (g⋆y) := by
  obtain ⟨a,rfl⟩ := e
  exact ⟨a,(GroupLaw.assoc ..).symm⟩

private theorem hit_stabilizes (m : Marking ev) (low H : G→Prop) (sub : SubgroupPredicate H)
    (preserve : ∀ h, H h → ∀ z, low (h⋆z) ↔ low z) (o a h : G)
    (hh : H h) (hit : Outer ev low o a) (again : Outer ev low o (h⋆a)) :
    SideStabilizer H (Outer ev low o) h := by
  have into {g u : G} (hg : H g) (uIn : Outer ev low o u) (gu : Outer ev low o (g⋆u))
      {z : G} (zIn : Outer ev low o z) : Outer ev low o (g⋆z) := by
    have between := (uIn.reverse (fun _ _ => Edge.reverse m)).trans zIn
    exact gu.trans (between.map (fun x => g⋆x)
      (fun x hx => fun hl => hx ((preserve g hg x).mp hl)) (fun _ _ e => translate_edge e g))
  refine ⟨hh,fun z => ⟨?_,into hh hit again⟩⟩
  intro hz
  have recover : Outer ev low o (ι h ⋆ (h⋆a)) := by simpa using hit
  simpa using into (sub.inverse hh) again recover hz

private theorem boundary_shape (m : Marking ev) (low : G→Prop) (o x y : G)
    (e : Edge ev x y) (xOut : ¬ Outer ev low o x) (yIn : Outer ev low o y) : low x := by
  apply Classical.byContradiction
  intro high
  exact xOut (.snoc yIn (e.reverse m) high)

private theorem joined_high (m : Marking ev) (low : G→Prop) (o : G) {x y}
    (hx : Outer ev low o x) (hy : Outer ev low o y) :
    WalkIn (Edge ev) (Outer ev low o) x y := by
  have lift {z : G} (p : Outer ev low o z) : WalkIn (Edge ev) (Outer ev low o) o z := by
    induction p with
    | nil h => exact .nil (.nil h)
    | snoc p edge h ih => exact .snoc ih edge (.snoc p edge h)
  exact ((lift hx).reverse (fun _ _ => Edge.reverse m)).trans (lift hy)

private theorem to_low (m : Marking ev) (low : G→Prop) (o : G) {a : G} (ha : low a)
    {x : G} (path : CutFrontier.Path (Edge ev) x a) (outside : ¬Outer ev low o x) :
    ∃ y, low y ∧ WalkIn (Edge ev) (fun z => ¬ Outer ev low o z) x y := by
  induction path with
  | nil => exact ⟨_,ha,.nil outside⟩
  | @cons x y a e path ih =>
    by_cases lx : low x
    · exact ⟨_,lx,.nil outside⟩
    have outY : ¬Outer ev low o y := fun join => outside (.snoc join (e.reverse m) lx)
    obtain ⟨z,lz,p⟩ := ih ha outY
    exact ⟨_,lz,(.snoc (.nil outside) e outY : WalkIn (Edge ev) (fun v => ¬Outer ev low o v) x y).trans p⟩

private theorem edgepaths (m : Marking ev) (x y : G) : Nonempty (CutFrontier.Path (Edge ev) x y) := by
  have walk (x : G) (w : List T) : Nonempty (CutFrontier.Path (Edge ev) x (x⋆MullerSchupp.GrammarDifferences.read ev w)) := by
    induction w generalizing x with
    | nil => simpa [MullerSchupp.GrammarDifferences.read] using Nonempty.intro (CutFrontier.Path.nil x : CutFrontier.Path (Edge ev) x x)
    | cons a w ih =>
      obtain ⟨p⟩ := ih (x⋆ev a)
      exact ⟨(show (x⋆ev a)⋆MullerSchupp.GrammarDifferences.read ev w=x⋆MullerSchupp.GrammarDifferences.read ev (a::w) from
        GroupLaw.assoc ..) ▸ CutFrontier.Path.cons (show Edge ev x (x⋆ev a) from ⟨a,rfl⟩) p⟩
  obtain ⟨w,hw⟩ := m.generates (ι x⋆y)
  simpa [hw] using walk x w

private theorem from_walk {S : G→Prop} {b : Bool} (c : G→Bool)
    (val : ∀ x, S x → c x=b) {x y : G} (p : WalkIn (Edge ev) S x y) :
    ∃ q : CutFrontier.Path (Edge ev) x y, q.Within c b := by
  have extend {x y z : G} (q : CutFrontier.Path (Edge ev) x y) (good : q.Within c b)
      (e : Edge ev y z) (endVal : c z=b) : (q.append (CutFrontier.one e)).Within c b := by
    induction q with
    | nil => exact ⟨good,endVal⟩
    | cons _ q ih => exact ⟨good.1,ih good.2 e⟩
  induction p with
  | nil h => exact ⟨.nil _,val _ h⟩
  | snoc p e hz ih =>
    obtain ⟨q,good⟩ := ih
    exact ⟨_,extend q good e (val _ hz)⟩

open Classical in
private theorem outer_sides (m : Marking ev) (low : G→Prop) (o : G) {a : G} (ha : low a)
    (connected : ∀ x y, low x → low y → WalkIn (Edge ev) low x y) :
    ∀ b x y, (decide (Outer ev low o x) : Bool)=b → (decide (Outer ev low o y) : Bool)=b →
      ∃ p : CutFrontier.Path (Edge ev) x y, p.Within (fun z => decide (Outer ev low o z)) b := by
  intro b x y hx hy
  cases b with
  | true =>
    exact from_walk _ (fun _ hz => decide_eq_true hz) (joined_high m low o (of_decide_eq_true hx) (of_decide_eq_true hy))
  | false =>
    obtain ⟨px⟩ := edgepaths m x a
    obtain ⟨py⟩ := edgepaths m y a
    obtain ⟨sx,ls,p⟩ := to_low m low o ha px (of_decide_eq_false hx)
    obtain ⟨sy,lt,q⟩ := to_low m low o ha py (of_decide_eq_false hy)
    have join : WalkIn (Edge ev) (fun z => ¬Outer ev low o z) sx sy :=
      (connected _ _ ls lt).map id (fun (x : G) (lx : low x) (hx : Outer ev low o x) => hx.last lx) (fun _ _ e => e)
    exact from_walk _ (fun _ h => decide_eq_false h) ((p.trans join).trans (q.reverse (fun _ _ => Edge.reverse m)))

private noncomputable def baseShift (H U : G→Prop) (a : G) : G := by
  classical
  exact if h : ∃ g, H g ∧ U (g⋆a) then Classical.choose h else 𝟙

private theorem baseShift_spec (H U : G→Prop) {a h : G} (hh : H h) (inU : U (h⋆a)) :
    H (baseShift H U a) ∧ U (baseShift H U a ⋆ a) := by
  classical
  have existsH : ∃ t, H t ∧ U (t⋆a) := ⟨h,hh,inU⟩
  simpa [baseShift,existsH] using Classical.choose_spec existsH

theorem outer_crossing (m : Marking ev) (low : G→Prop) (o a : G) (high : ¬low o) (inside : low a) :
    ∃ x y, Edge ev x y ∧ ¬Outer ev low o x ∧ Outer ev low o y := by
  obtain ⟨p⟩ := edgepaths m a o
  have crossing {x y} (p : CutFrontier.Path (Edge ev) x y) (out : ¬Outer ev low o x) (hit : Outer ev low o y) :
      ∃ x y, Edge ev x y ∧ ¬Outer ev low o x ∧ Outer ev low o y := by
    induction p with
    | nil => exact False.elim (out hit)
    | @cons x y z e p ih =>
      by_cases hy : Outer ev low o y
      · exact ⟨x,y,e,out,hy⟩
      · exact ih hy hit
  exact crossing p (fun p => p.last inside) (.nil high)

open Classical in
/-- The boundary of one outer component is cocompact under its own stabilizer. -/
theorem outer_frontier_cover (m : Marking ev) (low H : G→Prop)
    (sub : SubgroupPredicate H) (preserve : ∀ h, H h → ∀ z, low (h⋆z) ↔ low z)
    (a o : G) (inside : low a) (high : ¬low o)
    (reps : List G)
    (cover : ∀ x, low x → ∃ h, H h ∧ ∃ b∈reps, x=h⋆b) :
    (∃ x, Support ev (fun z => decide (Outer ev low o z)) x) ∧
    ∃ pool : List G, ∀ x, Support ev (fun z => decide (Outer ev low o z)) x →
      ∃ k, SideStabilizer H (Outer ev low o) k ∧ ∃ b∈pool, x=k⋆b := by
  classical
  let U := Outer ev low o
  let K := SideStabilizer H U
  let both (b : G) (t : T) := [baseShift H U (b⋆ev t) ⋆ b,baseShift H U (b⋆ev t) ⋆ (b⋆ev t)]
  let pool := reps.flatMap (fun b => m.letters.flatMap (both b))
  have coverEdge {x y : G} (e : Edge ev x y) (outside : ¬U x) (inc : U y) :
      ∃ h, K h ∧ ∃ b b', b∈pool ∧ b'∈pool ∧ x=h⋆b ∧ y=h⋆b' := by
    have lowX := boundary_shape m low o x y e outside inc
    obtain ⟨h,hh,b,mb,ex⟩ := cover x lowX
    obtain ⟨t,ey⟩ := e
    let u := b⋆ev t
    let g := baseShift H U u
    have yu : y=h⋆u := by rw [ey,ex,GroupLaw.assoc]
    have hIn : U (h⋆u) := yu ▸ inc
    obtain ⟨hg,gIn⟩ := baseShift_spec H U hh hIn
    have ko : K (h⋆ι g) := by
      apply hit_stabilizes m low H sub preserve o (g⋆u) _ (sub.mult hh (sub.inverse hg)) gIn
      change U ((h⋆ι g)⋆(g⋆u))
      simpa [GroupLaw.assoc] using hIn
    have inPool (v : G) (hv : v∈both b t) : v∈pool := List.mem_flatMap.mpr ⟨b,mb,
      List.mem_flatMap.mpr ⟨t,m.all t,hv⟩⟩
    exact ⟨_,ko,g⋆b,g⋆u,inPool _ (by simp [both,g,u]),inPool _ (by simp [both,g,u]),
      by simp [ex,GroupLaw.assoc],by simp [yu,GroupLaw.assoc]⟩
  obtain ⟨x,y,e,outside,hit⟩ := outer_crossing m low o a high inside
  refine ⟨⟨x,y,e,by change decide (U x)≠decide (U y); simp [U,outside,hit]⟩,pool,?_⟩
  · rintro x ⟨y,e,cut⟩
    by_cases hx : U x
    · have hy : ¬U y := fun q => cut (by change decide (U x)=decide (U y); simp [hx,q])
      obtain ⟨h,hk,_,b,_,hb,_,eq⟩ := coverEdge (e.reverse m) hy hx
      exact ⟨_,hk,b,hb,eq⟩
    · have hy : U y := by
        apply Classical.byContradiction
        intro q
        exact cut (by change decide (U x)=decide (U y); simp [hx,q])
      obtain ⟨h,hk,b,_,hb,_,eq,_⟩ := coverEdge e hx hy
      exact ⟨_,hk,b,hb,eq⟩

/-- No cocompactness of the particular component stabilizer is assumed.
It follows from finite ordinary valence and the finite cover of the low
vertices by right cosets of the ambient subgroup. -/
theorem outer_stabilizer_finitely_generated (m : Marking ev) (low H : G→Prop)
    (sub : SubgroupPredicate H) (preserve : ∀ h, H h → ∀ z, low (h⋆z) ↔ low z)
    (a o : G) (inside : low a) (high : ¬low o)
    (connected : ∀ x y, low x → low y → WalkIn (Edge ev) low x y)
    (simple : CutFrontier.SimplyConnected (Edge ev)) (reps : List G)
    (cover : ∀ x, low x → ∃ h, H h ∧ ∃ b∈reps, x=h⋆b) :
    FinitelyGenerated (SideStabilizer H (Outer ev low o)) := by
  classical
  let U := Outer ev low o
  let c (x : G) := decide (U x)
  obtain ⟨sep,pool,covered⟩ := outer_frontier_cover m low H sub preserve a o inside high reps cover
  apply frontier_stabilizer_finitely_generated m c simple (outer_sides m low o inside connected)
    (SideStabilizer H U) (side_group sub) (by
      intro h hh x
      change decide (U (h⋆x))=decide (U x)
      simp [hh.2 x]) sep pool covered

#print axioms outer_stabilizer_finitely_generated
end WellNestedWordProblem.Geometry.Walls
