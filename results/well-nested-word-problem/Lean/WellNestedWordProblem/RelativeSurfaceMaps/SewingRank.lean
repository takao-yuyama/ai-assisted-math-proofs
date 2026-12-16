import WNSurfaceGraphSewnSurface
import WellNestedWordProblem.RelativeSurfaceMaps.CoverRank
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Count WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon
variable {I E P N B:Type} [Group P] [Group N] {X:I→Type} {D:Datum X E}
variable (m:Represents D (fun _=>False) P) (n:Represents D (inTree D.tree) N)

noncomputable def fullBasis (basis:FreeGroup B≃*N):FreeGroup (B⊕Side D)≃*P:=by
  let at_:=inclusion m n
  let b:=basis.toMonoidHom
  let maps:B⊕Side D→P:=Sum.elim (at_∘b∘FreeGroup.of) (coord m)
  let read:=FreeGroup.lift maps
  let into:N→*FreeGroup (B⊕Side D):=(FreeGroup.map Sum.inl).comp basis.symm.toMonoidHom
  let tag:Side D→FreeGroup (B⊕Side D):=FreeGroup.of∘Sum.inr
  let back:=extend m (full (n.gen.post into) tag)
  have loc:back.comp at_=into:=by
    apply post_inj n
    rw [based_part,show m.gen.post back=full (n.gen.post into) tag from extension ..,norm_full]
  have frame (s:Side D):back (coord m s)=tag s:=by
    rw [side_part,show m.gen.post back=full (n.gen.post into) tag from extension ..,full_gauge]
    simp [sectionAt,s.property]
  have left:back.comp read=MonoidHom.id _:=by
    apply FreeGroup.ext_hom
    rintro (i|s)
    · change back (FreeGroup.lift maps (FreeGroup.of (.inl i)))=_
      rw [FreeGroup.lift_apply_of]
      change (back.comp at_) (basis (FreeGroup.of i))=FreeGroup.of (.inl i)
      rw [loc];simp [into]
    · change back (FreeGroup.lift maps (FreeGroup.of (.inr s)))=_
      rw [FreeGroup.lift_apply_of];exact frame s
  have section_:read.comp into=at_:=by
    have eq:(read.comp into).comp b=at_.comp b:=by
      apply FreeGroup.ext_hom
      intro i
      change FreeGroup.lift maps (FreeGroup.map Sum.inl (basis.symm (basis (FreeGroup.of i))))=_
      simp [maps,b]
    ext x
    obtain ⟨k,rfl⟩:=basis.surjective x
    exact DFunLike.congr_fun eq k
  have right:read.comp back=MonoidHom.id _:=by
    apply full_part m n
    · change read.comp (back.comp at_)=at_;rw [loc,section_]
    · intro s
      change read (back (coord m s))=coord m s
      rw [frame];exact FreeGroup.lift_apply_of ..
  exact ⟨⟨read,back,DFunLike.congr_fun left,DFunLike.congr_fun right⟩,read.map_mul⟩

theorem map_finite {A B':Type} [Group A] [Group B'] (f:A→*B') {x:A} (hx:IsOfFinOrder x):IsOfFinOrder (f x):=by
  obtain ⟨n,p,h⟩:=isOfFinOrder_iff_pow_eq_one.mp hx
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,p,by rw [←map_pow,h,map_one]⟩

variable [Fintype I] [Fintype E] [∀i,Fintype (X i)] [Fintype B] (D:Datum X E)
theorem upper_rank (l:List E) (all:∀e,e∈l) (f:FreeGroup B≃*BasedGroup D l)
    (live:∀e,¬IsOfFinOrder (value ((generated D (inTree D.tree) l all).vertex (D.src e)) (D.front e))):
    Nat.card B+Fintype.card I≤Nat.card (Vert X)+1:=by
  classical
  let m:=wordModel D (fun _=>False) l all
  let n:=wordModel D (inTree D.tree) l all
  let s:=seamData m
  let k:=extend m (ignoreTree D n.gen)
  have eq:m.gen.post k=ignoreTree D n.gen:=extension ..
  have infinite (e:E):¬IsOfFinOrder (s.rim e):=by
    intro h
    apply live e
    have reads:k (s.rim e)=value (n.gen.vertex (D.src e)) (D.front e):=by
      rw [seam_rim,←val_map]
      exact congrArg (fun v:Full D _=>value (v.vertex (D.src e)) (D.front e)) eq
    change IsOfFinOrder (value (n.gen.vertex (D.src e)) (D.front e))
    rw [←reads]; exact map_finite k h
  have upper:=rank_of_free s (fullBasis m n f) infinite
  rw [Nat.card_sum] at upper
  have leaves:1+Nat.card (Side D)=Nat.card I:=by
    simpa only [Nat.card_sum,Nat.card_eq_fintype_card (α:={i:I // i=D.tree.tree.root}),Fintype.card_subtype_eq] using Nat.card_congr (Equiv.sumCompl (fun i:I=>i=D.tree.tree.root))
  rw [←Nat.card_eq_fintype_card (α:=I)];omega
#print axioms upper_rank
end WellNestedWordProblem.SurfaceGraph.Sewing
