import WNGraphPairSurvivorObstruction

namespace WellNestedWordProblem.GraphPair.Whitehead
open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {I E Q B:Type} [Group Q]
variable (w:Multiword I E) (π:FreeGroup E→*Q)

noncomputable def basedElevation (x:FreeGroup E) (t:Tag w):π.ker:=
  ⟨x*elevationWord w t^orderOf (π (elevationWord w t))*x⁻¹,by
    change π _=1; simp [pow_orderOf_eq_one]⟩

theorem elevation_live [Fintype I] [Finite Q] [DecidableEq E] (min:Minimal w)
    (x:FreeGroup E) (t:Tag w):basedElevation w π x t≠1:=by
  let a:=elevationWord w t
  let n:=orderOf (π a)
  let k:=LoopCover.period (cyclicNext w) t
  have pos:0<k:=permutation_period_pos _ _
  have non:a≠1:=by
    have read:vertex (positive _ _ (immersed_multicycle min) t) k=a:=pos_shift .. 
    have eq:=radius (positive _ _ (immersed_multicycle min) t) k
    rw [read] at eq
    intro dead; simp [dead] at eq; omega
  have hn:0<n:=orderOf_pos _
  have len:=power_length non n
  intro killed
  have eq:x*a^n*x⁻¹=1:=congrArg Subtype.val killed
  have small:a^n=1:=by simpa [mul_assoc] using congrArg (fun y:FreeGroup E=>x⁻¹*y*x) eq
  simp [small] at len
  omega

abbrev Position (t:Tag w):= Fin (orderOf (LoopCover.loop (cyclicNext w) (cyclicDir w)
  (fun e=>π (FreeGroup.of e)) t)) × Fin (LoopCover.period (cyclicNext w) t)

noncomputable def sheetAt (t:Tag w) (q:Q) (p:Position w π t):Q:=
  q*(LoopCover.loop (cyclicNext w) (cyclicDir w) (fun e=>π (FreeGroup.of e)) t)^p.1.val*
    LoopCover.prefixProduct (cyclicNext w) (cyclicDir w) (fun e=>π (FreeGroup.of e)) t p.2.val

/-- Every occurrence, at a sheet of the cover, belonging to the one
elevation starting at q and the marked cyclic position t. -/
def onElevation (t:Tag w) (q:Q) (q':Q) (u:Tag w):Prop:=
  ∃p:Position w π t,sheetAt w π t q p=q' ∧ (cyclicNext w)^[p.2.val] t=u

def follows (ρ:Q→*Equiv.Perm (Tag w)):Prop:=
  ∀t,((ρ (LoopCover.signed (fun e=>π (FreeGroup.of e)) (cyclicDir w t)))⁻¹) t=cyclicNext w t

theorem delete_one_per_sheet (ρ:Q→*Equiv.Perm (Tag w)) (h:follows w π ρ) (t:Tag w) (q:Q):
    ∃skip:Q→Tag w,∀q' u,onElevation w π t q q' u → u=skip q':=by
  classical
  have inj:Injective (sheetAt w π t q):=LoopCover.clean _ _ _ ρ h t q
  let skip (s:Q):Tag w:=if h':∃p:Position w π t,sheetAt w π t q p=s then
    (cyclicNext w)^[h'.choose.2.val] t else t
  refine ⟨skip,?_⟩
  rintro s u ⟨p,hp,rfl⟩
  have h':∃p:Position w π t,sheetAt w π t q p=s:=⟨p,hp⟩
  simp only [skip,dif_pos h']
  rw [show p=h'.choose from inj (hp.trans h'.choose_spec.symm)]

theorem clean_regular_deletion [Fintype I] [DecidableEq E] [Fintype E] [Nontrivial E]
    [Finite Q] [Finite B] [DecidableEq B] (min:Minimal w) (ns:¬HasFreeSplitting w)
    (na:¬RelativeAmalgam w) (nh:¬RelativeHNN w) (np:¬PantsRows w)
    (onto:Surjective π) (ρ:Q→*Equiv.Perm (Tag w)) (h:follows w π ρ)
    (t:Tag w) (q:Q) (f:π.ker≃*FreeGroup B) (b:B→Bool)
    (carried:∀(x:FreeGroup E)(u:Tag w),¬onElevation w π t q (π x) u →
      ∃(k:FreeGroup B)(v:Bool),k⁻¹*f (basedElevation w π x u)*k∈sideSubgroup b v):
    ∀i j:B,b i=b j:=by
  classical
  let r (v:Q):FreeGroup E:=if v=1 then 1 else (onto v).choose
  have rl:∀v,π (r v)=v:=by intro v; by_cases e:v=1 <;> simp [r,e,(onto v).choose_spec]
  obtain ⟨skip,unique⟩:=delete_one_per_sheet w π ρ h t q
  apply survivor_obstruction min ns na nh np π r rl (by simp [r]) f b skip
  intro x u ne
  exact ⟨_,orderOf_pos _,basedElevation w π x u,rfl,elevation_live w π min x u,
    carried x u (fun mem=>ne (unique (π x) u mem))⟩

theorem canonical_follows [Fintype I] (min:Minimal w):
    let φ:=LoopCover.quotientMap _ _ (immersed_multicycle min)
    follows w φ.rangeRestrict φ.range.subtype:=by
  intro φ u
  have eq:=LoopCover.quotient_follows _ _ (immersed_multicycle min) u
  rcases hd:cyclicDir w u with ⟨e,s⟩
  cases s <;> simpa [hd,LoopCover.signed,φ] using eq

#print axioms clean_regular_deletion
#print axioms canonical_follows
end WellNestedWordProblem.GraphPair.Whitehead
