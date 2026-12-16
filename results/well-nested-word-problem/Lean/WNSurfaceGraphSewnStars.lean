import WNSurfaceGraphSewnPaths
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.PathImmersion MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {I E U H:Type} {X:I→Type} [Group H] (D:Datum X E) (ls:List E) (all:∀e,e∈ls)
variable {t:Rooted U} (a:Action H U t) (φ:Core D ls→*H) (site:I→U)

abbrev Out (v:I) := (w:I)×Arrow D v w
noncomputable def opposite {u v:I} (e:Arrow D u v) : Arrow D v u := (reversed D ls all).rev e
noncomputable def near {v:I} (e:Out D v) : U := a.act (φ ((diagram D ls all).jump e.snd)) (site e.fst)

noncomputable def peripheral : {v w:I} → Arrow D v w → Core D ls
  | _,_,.front e=>value ((names D ls all).vertex (D.src e)) (D.front e)
  | _,_,.rear e=>value ((names D ls all).vertex (D.dst e)) (D.back e)

theorem side_member {v w:I} (e:Arrow D v w) : peripheral D ls all e∈(diagram D ls all).localGroup v := by
  cases e with
  | front e=>exact ⟨value FreeGroup.of (D.front e),by rw [←val_map]; congr 1⟩
  | rear e=>exact ⟨value FreeGroup.of (D.back e),by rw [←val_map]; congr 1⟩

theorem side_conjugate {v w:I} (e:Arrow D v w) :
    (diagram D ls all).jump e * peripheral D ls all (opposite D ls all e) *
      ((diagram D ls all).jump e)⁻¹=(peripheral D ls all e)⁻¹ := by
  cases e with
  | front e=>
    change (names D ls all).seam e*value _ _*((names D ls all).seam e)⁻¹=(value _ (D.front e))⁻¹
    rw [(names D ls all).gluing e]; group
  | rear e=>
    change ((names D ls all).seam e)⁻¹*value _ (D.front e)*(((names D ls all).seam e)⁻¹)⁻¹=_
    rw [(names D ls all).gluing e]; change _=(value _ _)⁻¹; group

theorem absorbs {v w:I} (e:Arrow D v w) (k:Core D ls) (h:k∈Subgroup.zpowers (peripheral D ls all (opposite D ls all e))) :
    (diagram D ls all).jump e*k*(diagram D ls all).jump (opposite D ls all e)∈(diagram D ls all).localGroup v := by
  obtain ⟨n,rfl⟩:=h
  have on:=congrArg (fun z:Core D ls=>z^n) (side_conjugate D ls all e)
  have pw:=map_zpow (MulAut.conj ((diagram D ls all).jump e)) (peripheral D ls all (opposite D ls all e)) n
  change _*_*((diagram D ls all).jump e)⁻¹=(_*_*_)^n at pw
  have jumpBack : (diagram D ls all).jump (opposite D ls all e)=((diagram D ls all).jump e)⁻¹ := (reversed D ls all).inverse e
  change (diagram D ls all).jump e*peripheral D ls all (opposite D ls all e)^n*(diagram D ls all).jump (opposite D ls all e)∈_
  rw [jumpBack,pw,on]
  exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (side_member D ls all e)) _

/-- The orbit criterion at each vertex, with the cyclic attaching subgroup
as the stabilizer of an incident target edge in the source vertex group. -/
def StarCondition := ∀{v:I} (x y:Out D v) (k:(diagram D ls all).localGroup v),
    a.act (φ (k:Core D ls)) (near D ls all a φ site x)=near D ls all a φ site y →
      x=y ∧ (k:Core D ls)∈Subgroup.zpowers (peripheral D ls all y.snd)

noncomputable def targetOfStars
    (fixed:∀v (k:(diagram D ls all).localGroup v),a.act (φ (k:Core D ls)) (site v)=site v)
    (adjacent:∀{v w:I} (e:Arrow D v w),t.Adj (site v) (a.act (φ ((diagram D ls all).jump e)) (site w)))
    (stars:StarCondition D ls all a φ site) : Target (diagram D ls all) a φ where
  site := site
  fixed := fixed
  adjacency := adjacent
  fold := by
    intro u v w e k d hit
    change Arrow D u v at e; change Arrow D v w at d
    have same : a.act (φ (k:Core D ls)) (near D ls all a φ site ⟨w,d⟩)=near D ls all a φ site ⟨u,opposite D ls all e⟩ := by
      have back:=congrArg (a.act (φ ((diagram D ls all).jump e))⁻¹) hit
      change _=a.act (φ ((diagram D ls all).jump (opposite D ls all e))) (site u)
      rw [opposite,(reversed D ls all).inverse e,map_inv]
      simpa only [map_mul,←act_mul,inv_mul_cancel_left,near,mul_assoc] using back
    obtain ⟨loc,member⟩:=stars _ _ k same
    have ends:w=u := congrArg Sigma.fst loc
    subst w
    have equal:d=opposite D ls all e := eq_of_heq (Sigma.mk.inj loc).2
    rw [equal]; exact ⟨rfl,absorbs D ls all e _ member⟩

#print axioms targetOfStars
end WellNestedWordProblem.SurfaceGraph.Sewing
