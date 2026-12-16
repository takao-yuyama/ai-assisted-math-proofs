import WNBassCyclicResidues
import WNBassNonabelianVertex
namespace WellNestedWordProblem.BassSerre.CyclicVertex.Residues
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a)
local notation "H" => Fix a (d.point o)
variable (z:∀q,Rim (a:=a) (representative d q))
variable (span:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=w)

theorem positive_power {K:Type} [Group K] (base x:K) (non:x≠1) (gen:∀x:K,∃k:ℤ,base^k=x) :
    ∃n:ℕ,0<n ∧ (x=base^n ∨ x=(base^n)⁻¹) ∧ Subgroup.zpowers (base^(n:ℤ))=Subgroup.zpowers x:=by
  obtain ⟨k,rfl⟩:=gen x
  cases k with
  | ofNat n=>
    have pos:0<n:=by
      by_contra! bad
      obtain rfl:n=0:=by omega
      exact non (by simp)
    exact ⟨n,pos,Or.inl (zpow_natCast ..),rfl⟩
  | negSucc n=>
    exact ⟨n+1,Nat.succ_pos _,Or.inr (zpow_negSucc ..),by rw [zpow_negSucc,Subgroup.zpowers_inv,zpow_natCast]⟩

include span in
theorem data_ (tf:∀x:G,IsOfFinOrder x→x=1) (live:LiveRims a) (no:NoInversion a) (cyc:IsCyclic H)
    (inf:∃h:H,h≠1) :
    ∃(base:H) (index:Ports d o→ℕ),(∀i,0 < index i) ∧
      (∀i,valueAtPort d o z i=base^(index i) ∨ valueAtPort d o z i=(base^(index i))⁻¹) ∧
      (∀h:H,∃k:ℤ,base^k=h) ∧ Function.Bijective (enumerate d o base index):=by
  obtain ⟨g,hg⟩:=isCyclic_iff_exists_zpowers_eq_top.mp cyc
  have gen (x:H):∃k:ℤ,g^k=x:=Subgroup.mem_zpowers_iff.mp (show x∈Subgroup.zpowers g by rw [hg]; trivial)
  obtain ⟨h,non⟩:=inf
  have faithful:Function.Injective (fun k:ℤ=>g^k):=by
    apply injective_zpow_iff_not_isOfFinOrder.mpr
    intro tor
    obtain ⟨n,pos,eq⟩:=tor.exists_pow_eq_one
    have killed:g=1:=Subtype.ext (tf _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val eq⟩))
    obtain ⟨k,p⟩:=gen h
    exact non (by rw [←p,killed,one_zpow])
  choose n pos sign powers using fun i=>positive_power g _ (port_ne d o z live span i) gen
  exact ⟨g,n,pos,sign,gen,catalog d o z g n powers span no faithful gen pos⟩
#print axioms data_
end WellNestedWordProblem.BassSerre.CyclicVertex.Residues
