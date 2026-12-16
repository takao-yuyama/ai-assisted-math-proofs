import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralLeaves
namespace WellNestedWordProblem.BassSerre.PathImmersion.Peripheral
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G H V U I:Type} [Group G] [Group H] {t:Rooted U} {A:Diagram V G} {a:Action H U t} {φ:G→*H}
variable (m:Target A a φ) (d:Reverse A) (v:I→V) (r:I→G) (point:I→U)

def LeafData.ofOutgoing (belongs:∀j,r j∈A.localGroup (v j)) (fixed:∀j,a.act (φ (r j)) (point j)=point j)
    (adj:∀j,t.Adj (m.site (v j)) (point j))
    (away:∀{u w} (e:A.arc u w) (i:I),u=v i→∀k:A.localGroup u,
       a.act (φ (k:G)) (a.act (φ (A.jump e)) (m.site w))≠point i)
    (separate:∀i j (u:V),u=v i→u=v j→∀k:A.localGroup u,
       a.act (φ (k:G)) (point j)=point i→i=j ∧ (k:G)∈Subgroup.zpowers (r i)):LeafData m v r point where
  belongs:=belongs
  fixed:=fixed
  adjacent:=adj
  separated:=separate
  outgoing:=by
    intro u w e i hu k
    simpa only [map_mul,act_mul] using away e i hu k
  incoming:=by
    intro w u e i hu k hit
    apply away (d.rev e) i hu k⁻¹
    rw [d.inverse,←act_mul,←map_mul]
    change a.act (φ ((k:G)⁻¹*(A.jump e)⁻¹)) (m.site w)=point i
    rw [←mul_inv_rev,←hit,←act_mul,←map_mul,inv_mul_cancel,map_one,act_one]
#print axioms LeafData.ofOutgoing
end WellNestedWordProblem.BassSerre.PathImmersion.Peripheral
