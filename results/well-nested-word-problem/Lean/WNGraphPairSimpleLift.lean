import WNGraphPairSchreierSheets

namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets
open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {I E:Type} [Fintype I] (w:Multiword I E) (H:Subgroup (FreeGroup E))

noncomputable abbrev lengthAt (t:Tag w) (q:Sheet H):=minimalPeriod (travel H (elevationWord w t)) q
noncomputable abbrev prefixWordAt (t:Tag w) (k:ℕ):=LoopCover.prefixProduct (cyclicNext w) (cyclicDir w) FreeGroup.of t k

abbrev LiftPos (t:Tag w) (q:Sheet H):=Fin (lengthAt w H t q)×Fin (LoopCover.period (cyclicNext w) t)

noncomputable def position (t:Tag w) (q:Sheet H) (p:LiftPos w H t q):Sheet H:=
  advance H (prefixWordAt w t p.2.val) ((travel H (elevationWord w t))^[p.1.val] q)

def deleted (t:Tag w) (q s:Sheet H) (u:Tag w):Prop:=
  ∃p:LiftPos w H t q,position w H t q p=s ∧ (cyclicNext w)^[p.2.val] t=u

noncomputable def elevated (x:FreeGroup E) (t:Tag w):H:=
  ⟨x*(elevationWord w t)^lengthAt w H t (atSheet H x)*x⁻¹,by
    apply (same H).mp
    have ret:=(@iterate_minimalPeriod _ (travel H (elevationWord w t)) (atSheet H x))
    rw [laps,advance_at] at ret
    exact ret.symm⟩

noncomputable abbrev cleanMap (min:Minimal w):=
  LoopCover.quotientMap _ _ (immersed_multicycle min)

theorem clean_prefix (min:Minimal w) (t:Tag w) (k:ℕ):
    ((cleanMap w min (prefixWordAt w t k))⁻¹) t=(cyclicNext w)^[k] t:=by
  let φ:=cleanMap w min
  have rule (u:Tag w):(φ (LoopCover.signed FreeGroup.of (cyclicDir w u)))⁻¹ u=cyclicNext w u:=by
    have eq:=LoopCover.quotient_follows _ _ (immersed_multicycle min) u
    rcases hd:cyclicDir w u with ⟨e,s⟩
    cases s <;> simpa [hd,LoopCover.signed,φ,cleanMap] using eq
  exact LoopCover.projects _ _ _ φ rule t k

theorem simple_lift (min:Minimal w) (sub:H≤(cleanMap w min).ker) (t:Tag w) (q:Sheet H):
    Injective (position w H t q):=by
  let a:=elevationWord w t
  let φ:=cleanMap w min
  have fixA (j:ℕ):((φ (a^j))⁻¹) t=t:=by
    have base:((φ a)⁻¹) t=t:=(clean_prefix w min t (LoopCover.period (cyclicNext w) t)).trans iterate_minimalPeriod
    induction j with
    | zero=>simp
    | succ j ih=>simp only [pow_succ,map_mul,mul_inv_rev,Equiv.Perm.mul_apply,ih,base]
  let x:=rep H q
  have qx:atSheet H x=q:=represents H q
  have coord (p:LiftPos w H t q):position w H t q p=atSheet H (x*(a^p.1.val*prefixWordAt w t p.2.val)):=by
    rw [position,laps,←advance_mul]
    exact congrArg (advance H (a^p.1.val*prefixWordAt w t p.2.val)) qx.symm
  rintro ⟨j,k⟩ ⟨j',k'⟩ samePoint
  have eq:atSheet H (x*(a^j.val*prefixWordAt w t k.val))=atSheet H (x*(a^j'.val*prefixWordAt w t k'.val)):=
    (coord _).symm.trans (samePoint.trans (coord _))
  have inKer:=sub ((same H).mp eq)
  have images:φ (a^j'.val*prefixWordAt w t k'.val)=φ (a^j.val*prefixWordAt w t k.val):=by
    change φ ((x*(a^j'.val*prefixWordAt w t k'.val))*(x*(a^j.val*prefixWordAt w t k.val))⁻¹)=1 at inKer
    rw [map_mul,map_inv,mul_inv_eq_one] at inKer
    simpa only [map_mul,mul_right_inj] using inKer
  have tags:=congrArg (fun z:Equiv.Perm (Tag w)=>z⁻¹ t) images
  simp only [map_mul,mul_inv_rev,Equiv.Perm.mul_apply,fixA] at tags
  have idk:k=k':=Fin.ext (iterate_injOn_Iio_minimalPeriod k.isLt k'.isLt
    ((clean_prefix w min t k.val).symm.trans (tags.symm.trans (clean_prefix w min t k'.val))))
  subst k'
  have phases:((travel H a)^[j.val] q)=((travel H a)^[j'.val] q):=
    (travel H (prefixWordAt w t k.val)).injective samePoint
  exact Prod.ext (Fin.ext (iterate_injOn_Iio_minimalPeriod j.isLt j'.isLt phases)) rfl

theorem deleted_tag (min:Minimal w) (sub:H≤(cleanMap w min).ker) (t:Tag w) (q:Sheet H):
    ∃skip:Sheet H→Tag w,∀s u,deleted w H t q s u → u=skip s:=by
  classical
  have inj:=simple_lift w H min sub t q
  let skip (s:Sheet H):Tag w:=if h:∃p:LiftPos w H t q,position w H t q p=s then
    (cyclicNext w)^[h.choose.2.val] t else t
  refine ⟨skip,?_⟩
  rintro s u ⟨p,hp,rfl⟩
  have h:∃p:LiftPos w H t q,position w H t q p=s:=⟨p,hp⟩
  simp only [skip,dite_eq_left h]
  rw [show p=h.choose from inj (hp.trans h.choose_spec.symm)]

#print axioms simple_lift
end WellNestedWordProblem.GraphPair.Whitehead.Sheets
