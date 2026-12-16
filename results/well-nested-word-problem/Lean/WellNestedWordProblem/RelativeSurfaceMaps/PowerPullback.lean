import WellNestedWordProblem.RelativeSurfaceMaps.PowerPhases
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam
variable {G H I J K:Type} [Group G] [Group H] {a:I→H} {r:K→G}
variable (F:Hom a r) (p:J→I) (d:J→ℕ)

theorem old_coset (b:H) (v u:ℕ) (y:H) {t:ℕ}
    (h:(b^v)⁻¹*y*b^u∈Subgroup.zpowers (b^t)):y∈Subgroup.zpowers b:=by
  let A:=Subgroup.zpowers b
  have base:b∈A:=Subgroup.mem_zpowers _
  have h':(b^v)⁻¹*y*b^u∈A:=(Subgroup.zpowers_le.mpr (A.pow_mem base t)) h
  have done:=A.mul_mem (A.mul_mem (A.pow_mem base v) h') (A.inv_mem (A.pow_mem base u))
  have eq:b^v*((b^v)⁻¹*y*b^u)*(b^u)⁻¹=y:=by group
  exact eq ▸ done

theorem rim_image (j:J) (k:K) (same:F.port k=p j) (div:d j∣F.degree k) (x:G) (within:x∈Subgroup.zpowers (r k)):
    (F.turn k)⁻¹*F.hom x*F.turn k∈Subgroup.zpowers (a (p j)^d j):=by
  let A:=Subgroup.zpowers (a (p j)^d j)
  let h:=(MulAut.conj (F.turn k)⁻¹).toMonoidHom.comp F.hom
  have contained:r k∈A.comap h:=by
    change (F.turn k)⁻¹*(F.hom (r k))*((F.turn k)⁻¹)⁻¹∈A
    rw [read_divisible F p d j k same div]
    rw [show (F.turn k)⁻¹*(F.turn k*(signed (F.sign k) (a (p j)^d j))^(F.degree k/d j)*(F.turn k)⁻¹)*((F.turn k)⁻¹)⁻¹=(signed (F.sign k) (a (p j)^d j))^(F.degree k/d j) by group]
    have inside:signed (F.sign k) (a (p j)^d j)∈A:=by
      cases s:F.sign k <;> simp [signed,A,Subgroup.mem_zpowers]
    exact A.pow_mem inside _
  have found:= (Subgroup.zpowers_le.mpr contained) within
  change (F.turn k)⁻¹*F.hom x*((F.turn k)⁻¹)⁻¹∈A at found
  simpa only [inv_inv] using found

def Hom.phaseMap (live:∀i,Function.Injective (fun z:ℤ=>(a i)^z))
    (factor:∀j k,F.port k=p j→d j∣F.degree k):
    Hom (Cover.powered a p d) (r∘phaseSource F p d) where
  hom:=F.hom
  faithful:=F.faithful
  port:=Sigma.fst
  degree z:=F.degree (phaseSource F p d z)/d z.1
  positive z:=Nat.div_pos (Nat.le_of_dvd (F.positive _) (factor _ _ z.2.1.property)) (by have:=z.2.2.isLt;omega)
  sign z:=F.sign (phaseSource F p d z)
  turn:=phaseTurn F p d
  reads z:=phase_reads F p d z (factor _ _ z.2.1.property)
  essential:=by
    rintro ⟨j,⟨k,hk⟩,u⟩ ⟨j',⟨l,hl⟩,v⟩ x same hit
    change j=j' at same;subst j'
    let b:=a (p j)
    let y:=(F.turn l)⁻¹*F.hom x*F.turn k
    have shifted:(b^v.val)⁻¹*y*b^u.val∈Subgroup.zpowers (b^d j):=by
      simpa only [phaseTurn,phaseSource,Cover.powered,y,b,mul_inv_rev,mul_assoc] using hit
    have original:y∈Subgroup.zpowers (a (F.port l)):=hl.symm ▸ old_coset b _ _ y shifted
    obtain ⟨id,belongs⟩:=F.essential k l x (hk.trans hl.symm) original
    subst l
    have base:y∈Subgroup.zpowers (b^d j):=rim_image F p d j k hk (factor _ _ hk) x belongs
    obtain rfl:u=v:=separate_phase b (live _) u v y base shifted
    exact ⟨rfl,belongs⟩
#print axioms Hom.phaseMap
end WellNestedWordProblem.RelativeSurfaceMaps.Relative
