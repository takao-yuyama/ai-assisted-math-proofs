import WNSurfaceGraphBased
import WNBassReroot
namespace WellNestedWordProblem.BassSerre.PathImmersion
open MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {G H V D:Type} [Group G] [Group H] {t:Rooted D}
variable {A:Diagram V G} {a:Action H D t} {φ:G→*H}

noncomputable def Target.recenter (m:Target A a φ) (o:D):Target A (Reroot.action t a o) φ where
  site:=m.site
  fixed:=m.fixed
  adjacency e:=((Reroot.at_ t o).edges ..).mpr (m.adjacency e)
  fold:=m.fold

theorem Target.vertex_coset (m:Target A a φ) {u v:V} (w:Word A u v)
    (hit:a.act (φ w.value) (m.site v)=m.site u):u=v ∧ w.value∈A.localGroup u:=by
  let O:=m.site u
  let T:=Reroot.at_ t O
  let A':=Reroot.action t a O
  let M:=m.recenter O
  obtain ⟨z,clean,same⟩:=normalize M w
  have start:loc M 1 u=T.tree.root:=by
    change a.act (φ 1) (m.site u)=T.tree.root
    rw [map_one,act_one]; exact T.base.symm
  have up:Up M 1 z:=by
    cases z with
    | vertex=>trivial
    | step p e tail=>
      have edge:=target_edge M 1 p e
      rcases edge with he|he
      · exact (he.1 start).elim
      · change T.tree.height _=T.tree.height _+1
        rw [←he.2]
        exact (T.tree.lower _ he.1).symm
  have dist:=ascent M z 1 clean up
  have close:loc M (1*z.value) v=loc M 1 u:=by
    change a.act (φ (1*z.value)) (m.site v)=a.act (φ 1) (m.site u)
    rw [one_mul,same,map_one,act_one];exact hit
  rw [close] at dist
  have zero:z.length=0:=by omega
  cases z with
  | vertex p=>
    refine ⟨rfl,?_⟩
    exact same ▸ p.property
  | step p e z=>simp [Word.length] at zero

theorem between (d:Reverse A) (o:V) (reach:∀v,∃w:Word A o v,w.value=1)
    (generate:Subgroup.closure (generators A)=⊤) (u v:V) (x:G):
    ∃w:Word A u v,w.value=x:=by
  obtain ⟨l,hl⟩:=reach u;obtain ⟨r,hr⟩:=reach v
  obtain ⟨c,hc⟩:=all_based d o reach generate x
  exact ⟨concat (concat (flip d l) c) r,by simp [concat_value,flip_value,hl,hr,hc]⟩

theorem Target.cosets (m:Target A a φ) (d:Reverse A) (o:V) (reach:∀v,∃w:Word A o v,w.value=1)
    (generate:Subgroup.closure (generators A)=⊤) (u v:V) (x:G)
    (hit:a.act (φ x) (m.site v)=m.site u):u=v ∧ x∈A.localGroup u:=by
  obtain ⟨w,rfl⟩:=between d o reach generate u v x
  exact m.vertex_coset w hit
#print axioms Target.cosets
end WellNestedWordProblem.BassSerre.PathImmersion
