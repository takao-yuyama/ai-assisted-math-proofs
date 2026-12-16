import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticFamilies
import WNBassCyclicFrames
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G V J:Type} [Group G] {t:Rooted V} {a:Action G V t}
variable (d:Domain a) (o:Orbit a) (z:∀q,Rim (a:=a) (representative d q))
variable (C:QuadraticChart (valueAtPort d o z) J)
noncomputable abbrev hom:FreeGroup C.X→*G:=(Fix a (d.point o)).subtype.comp C.map.hom
noncomputable abbrev neighbor (j:J):=a.act (C.map.turn j) (germ d o (C.map.port j)).dst

theorem stars (no:NoInversion a) (spans:∀q (x:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=x)
    (j k:J) (x:FreeGroup C.X) (eq:a.act (hom d o z C x) (neighbor d o z C j)=neighbor d o z C k):
    j=k ∧ x∈Subgroup.zpowers (value FreeGroup.of (C.word k)):=by
  let y:Fix a (d.point o):=(C.map.turn k)⁻¹*C.map.hom x*C.map.turn j
  have hit:a.act (y:G) (germ d o (C.map.port j)).dst=(germ d o (C.map.port k)).dst:=by
    change a.act (((C.map.turn k:G)⁻¹*(hom d o z C x))*(C.map.turn j:G)) _=_
    simpa only [neighbor,←act_mul,mul_assoc,inv_mul_cancel,act_one,hom] using congrArg (a.act (C.map.turn k:G)⁻¹) eq
  obtain ⟨same,within⟩:=ground d o z no spans _ _ y hit
  exact C.map.essential j k x same within

theorem frame_value (j:J) (g:Fix a (d.point (far d o (C.map.port j)))) (n:ℕ) (s:Bool)
    (reads:valueAtPort d (far d o (C.map.port j)) z (opposite d o (C.map.port j))=signed s (g^n)) (r:ℤ):
    hom d o z C (value FreeGroup.of (C.word j))=
    let f:=socketFrame d o (C.map.port j) (C.map.turn j) g r
    f*signed (s==C.map.sign j) ((g:G)^(n*C.map.degree j))*f⁻¹:=by
  let i:=C.map.port j
  let v:=valueAtPort d o z i
  let m:=C.map.degree j
  let h:=C.map.turn j
  let u:ℤ:=if s then n else -(n:ℤ)
  let k:ℤ:=if C.map.sign j then m else -(m:ℤ)
  have source:hom d o z C (value FreeGroup.of (C.word j))=(h:G)*(signed (C.map.sign j) (v:G))^m*(h:G)⁻¹:=by
    have eq:=congrArg Subtype.val (C.map.reads j)
    cases b:C.map.sign j <;>simpa [b,signed,hom,h,v,m,i] using eq
  have ex:valueAtPort d (far d o i) z (opposite d o i)=g^u:=by cases b:s <;>simpa [signed,u,b] using reads
  have scale:(signed (C.map.sign j) (v:G))^m=(v:G)^k:=by cases b:C.map.sign j <;>simp [signed,k,b,inv_pow]
  have degree:(g:G)^(u*k)=signed (s==C.map.sign j) ((g:G)^(n*m)):=by
    have cast:(n:ℤ)*(m:ℤ)=(n*m:ℕ):=by exact_mod_cast (rfl:n*m=n*m)
    cases b:s <;> cases c:C.map.sign j <;> simp only [u,k,b,c,ite_true,ite_false,Bool.false_eq_true,neg_mul,mul_neg,neg_neg,cast,zpow_natCast,zpow_neg] <;> rfl
  rw [source,scale,socket_value d o i h g z r u k ex,degree]

#print axioms stars
#print axioms frame_value
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
