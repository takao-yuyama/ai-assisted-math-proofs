import WNBassVertexGerms
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)

theorem reverse_location (v:V) : a.act (coord d v)⁻¹ v=home d v := by
  have h:=congrArg (a.act (coord d v)⁻¹) (locates d v)
  rwa [←act_mul,inv_mul_cancel,act_one,eq_comm] at h

theorem normalized_rim (e:Edge t) (z:Rim (a:=a) e) (span:∀h:Rim (a:=a) e,∃n:ℤ,z^n=h)
    (x:Fix a (d.point (orbitOf a e.src))) (fix:a.act x (a.act (coord d e.src)⁻¹ e.dst)=a.act (coord d e.src)⁻¹ e.dst) :
    x∈Subgroup.zpowers (leftRim d e z) := by
  let c:=coord d e.src
  let g:=c*(x:G)*c⁻¹
  have translate (v:V) (h:a.act x (a.act c⁻¹ v)=a.act c⁻¹ v):a.act g v=v:=by
    change a.act (c*(x:G)*c⁻¹) v=v
    rw [act_mul,act_mul,h,←act_mul,mul_inv_cancel,act_one]
  have source:a.act x (a.act c⁻¹ e.src)=a.act c⁻¹ e.src:=by
    change a.act x (a.act (coord d e.src)⁻¹ e.src)=_
    rw [reverse_location]; exact x.property
  let lift:Rim (a:=a) e:=⟨g,translate _ source,translate _ fix⟩
  obtain ⟨n,eq⟩:=span lift
  refine Subgroup.mem_zpowers_iff.mpr ⟨n,?_⟩
  rw [←map_zpow,eq]
  apply Subtype.ext
  change c⁻¹*(c*(x:G)*c⁻¹)*c=(x:G)
  group

def reverseRim (e:Edge t) : Rim (a:=a) e≃*Rim (a:=a) e.rev:=MulEquiv.subgroupCongr (inf_comm _ _)
variable (o:Orbit a) (z:∀q,Rim (a:=a) (representative d q))
theorem germ_stabilizer (span:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=w)
    (i:Ports d o) (x:Fix a (d.point o)) (hit:a.act x (germ d o i).dst=(germ d o i).dst) :
    x∈Subgroup.zpowers (valueAtPort d o z i) := by
  rcases i with ⟨q,h⟩|⟨q,h⟩
  · subst o; exact normalized_rim d _ (z q) (span q) x hit
  · subst o
    let e:=representative d q
    let rev:=reverseRim (a:=a) e
    have spans (w:Rim (a:=a) e.rev):∃n:ℤ,rev (z q)^n=w:=by
      obtain ⟨n,hn⟩:=span q (rev.symm w)
      exact ⟨n,by rw [←map_zpow,hn,MulEquiv.apply_symm_apply]⟩
    have result:=normalized_rim d e.rev (rev (z q)) spans x hit
    have eq:leftRim d e.rev (rev (z q))=rightRim d e (z q):=by
      apply Subtype.ext
      change (coord d e.dst)⁻¹*(rev (z q):G)*coord d e.dst=(coord d e.dst)⁻¹*(z q:G)*coord d e.dst
      have coe_same {H K:Subgroup G} (id:H=K) (w:H):(((MulEquiv.subgroupCongr id) w:K):G)=(w:G):=by subst K; rfl
      rw [show (rev (z q):G)=(z q:G) from coe_same _ _]
    rwa [eq] at result

theorem ground (no:NoInversion a) (span:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=w)
    (i j:Ports d o) (x:Fix a (d.point o)) (hit:a.act x (germ d o i).dst=(germ d o j).dst) :
    i=j ∧ x∈Subgroup.zpowers (valueAtPort d o z j) := by
  obtain rfl:=different_germs d o no x hit
  exact ⟨rfl,germ_stabilizer d o z span i x hit⟩

#print axioms ground
end WellNestedWordProblem.BassSerre.CyclicVertex
