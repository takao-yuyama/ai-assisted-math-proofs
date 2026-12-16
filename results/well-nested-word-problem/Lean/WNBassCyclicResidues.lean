import WNBassGermCoverage
import WNBassNonemptyPorts
namespace WellNestedWordProblem.BassSerre.CyclicVertex.Residues
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a)
local notation "H" => Fix a (d.point o)
variable (z:∀q,Rim (a:=a) (representative d q)) (base:Fix a (d.point o))
variable (index:Ports d o→ℕ)
noncomputable def shift (i:Ports d o) (k:ℤ) : V:=a.act (base.val^k) (germ d o i).dst
variable (powers:∀i,Subgroup.zpowers (base^(index i:ℤ))=Subgroup.zpowers (valueAtPort d o z i))
variable (span:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=w)
theorem adjust (i:Ports d o) (k l:ℤ) : a.act (base.val^l) (shift d o base i k)=shift d o base i (l+k):=by
  rw [shift,shift,←act_mul,zpow_add]

include powers span in
theorem collision (no:NoInversion a) (one:Function.Injective (fun k:ℤ=>base^k)) (i j:Ports d o) (k l:ℤ) :
    shift d o base i k=shift d o base j l ↔ i=j ∧ (index i:ℤ)∣k-l:=by
  have zero (v:Ports d o):shift d o base v 0=(germ d o v).dst:=by simp [shift,act_one]
  constructor
  · intro eq
    have back:=congrArg (a.act (base.val^(-l))) eq
    rw [adjust,adjust,neg_add_cancel,zero,show -l+k=k-l by omega] at back
    obtain ⟨rfl,mem⟩:=ground d o z no span i j (base^(k-l)) back
    rw [←powers] at mem
    obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp mem
    exact ⟨rfl,n,(one (by change base^((index i:ℤ)*n)=base^(k-l); rw [zpow_mul]; exact hn)).symm⟩
  · rintro ⟨rfl,n,div⟩
    have mem:(base^(k-l))∈Subgroup.zpowers (valueAtPort d o z i):=by
      rw [←powers,div,zpow_mul]; exact Subgroup.zpow_mem_zpowers _ _
    obtain ⟨f,eq⟩:=Subgroup.mem_zpowers_iff.mp mem
    let K:=Fix a (germ d o i).dst
    have inside:(valueAtPort d o z i:G)∈K:=rim_moves d o z i
    have fixed:=K.zpow_mem inside f
    have value:(valueAtPort d o z i:G)^f=base.val^(k-l):=congrArg Subtype.val eq
    rw [value] at fixed
    have step:shift d o base i (k-l)=(germ d o i).dst:=fixed
    have left:=congrArg (a.act (base.val^l)) step
    rw [adjust,show l+(k-l)=k by omega] at left
    exact left

theorem neighbor (i:Ports d o) (k:ℤ):t.Adj (d.point o) (shift d o base i k):=by
  have h:=a.edge (base.val^k) (germ d o i).edge
  have back:(base.val^k)∈H:=(Fix a (d.point o)).zpow_mem base.property k
  rwa [starts,show a.act (base.val^k) (d.point o)=d.point o from back] at h

noncomputable def enumerate (p:(i:Ports d o)×Fin (index i)) : {v:V // t.Adj (d.point o) v} :=
  ⟨shift d o base p.1 (p.2.val:ℤ),neighbor d o base _ _⟩
include powers span in
theorem catalog (no:NoInversion a) (one:Function.Injective (fun k:ℤ=>base^k))
    (gen:∀x:H,∃k:ℤ,base^k=x) (pos:∀i,0 < index i):Function.Bijective (enumerate d o base index):=by
  constructor
  · rintro ⟨i,k⟩ ⟨j,l⟩ eq
    obtain ⟨rfl,div⟩:=(collision d o z base index powers span no one i j _ _).mp (congrArg Subtype.val eq)
    change (index i:ℤ)∣(k.val:ℤ)-l.val at div
    have ident:k.val=l.val:=by
      by_contra ne
      have diff:(k.val:ℤ)-l.val≠0:=by omega
      have bound:=Int.natAbs_le_of_dvd_ne_zero div diff
      have lessK:=k.isLt
      have lessL:=l.isLt
      omega
    exact congrArg (Sigma.mk i) (Fin.ext ident)
  · rintro ⟨y,edge⟩
    obtain ⟨i,h,hy⟩:=germ_cover d o y edge
    obtain ⟨k,hk⟩:=gen h
    have equality:shift d o base i k=y:=by change a.act ((base^k:H):G) _=y; rw [hk]; exact hy
    let v:=k%(index i:ℤ)
    have pos':0<(index i:ℤ):=by exact_mod_cast pos i
    have lo:0≤v:=Int.emod_nonneg _ (by omega)
    have small:v<(index i:ℤ):=Int.emod_lt_of_pos _ pos'
    let s:Fin (index i):=⟨v.toNat,by omega⟩
    have sd:(s.val:ℤ)=v:=Int.toNat_of_nonneg lo
    have diff:(index i:ℤ)∣k-(s.val:ℤ):=by rw [sd]; exact ⟨k/(index i:ℤ),by dsimp [v]; have:=Int.emod_add_mul_ediv k (index i:ℤ); omega⟩
    exact ⟨⟨i,s⟩,Subtype.ext (((collision d o z base index powers span no one i i k _).mpr ⟨rfl,diff⟩).symm.trans equality)⟩
#print axioms catalog
end WellNestedWordProblem.BassSerre.CyclicVertex.Residues
