import WellNestedWordProblem.RelativeSurfaceMaps.CorePhysicalTicks
import WellNestedWordProblem.RelativeSurfaceMaps.CoreEdgeCensus
import WellNestedWordProblem.RelativeSurfaceMaps.CoreVolume
import Mathlib.Logic.Equiv.Fin.Rotate
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.Tracks
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
variable {V E B Z I:Type} [DecidableEq B] {H:Subgroup (FreeGroup B)} {src dst:E→V} {label:E→B}
variable {R:Roots H Z I} {S:Seats H src dst label} (T:Tracks R S)

private theorem count_steps [DecidableEq E] (e:E) (w:Word E):
    use e w=∑k:Fin w.length,(if w[k.val].1=e then 1 else 0):=by
  induction w with
  | nil=>simp [use,WellNestedWordProblem.GraphPair.Whitehead.multiplicity]
  | cons a w ih=>
    change (if a.1=e then 1 else 0)+use e w=_
    rw [ih]
    simp only [List.length_cons,Fin.sum_univ_succ,List.getElem_cons_zero,Fin.val_zero,Fin.val_succ,List.getElem_cons_succ]
    congr 1


private theorem count_ticks [DecidableEq E] (e:E) (i:I):
    use e (T.paths i)=∑k:Fin (R.elevations.span i),(if (T.literal i k).1=e then 1 else 0):=by
  rw [count_steps]
  exact Fintype.sum_equiv (finCongr (T.width i)) _ _ (fun _=>rfl)

abbrev Point (R:Roots H Z I):=(i:I)×Fin (R.elevations.span i)
noncomputable def visit (x:Point R) (yes:Bool):R.elevations.Visit:=
  ⟨x.1,if yes then x.2 else finRotate _ x.2,yes⟩
noncomputable def fromVisit (p:R.elevations.Visit):Point R:=
  ⟨p.1,if p.2.2 then p.2.1 else (finRotate _).symm p.2.1⟩
theorem from_visit (x:Point R) (b:Bool):fromVisit (visit x b)=x:=by
  rcases x with ⟨i,k⟩;cases b
  · exact congrArg (Sigma.mk i) ((finRotate _).symm_apply_apply k)
  · rfl

private theorem successor {n:ℕ} (k:Fin n):
    (finRotate n k).val=k.val+1 ∨ ((finRotate n k).val=0 ∧ k.val+1=n):=by
  cases n with
  | zero=>exact k.elim0
  | succ n=>
    by_cases last:k=Fin.last n
    · subst k;simp
    · exact Or.inl (coe_finRotate_of_ne_last last)

theorem align (i:I) (k:Fin (R.elevations.span i)):
    atSheet H ((R.line i).at_ (finRotate _ k).val)=atSheet H ((R.line i).at_ (k.val+1)) ∧
      (R.line i).step ((finRotate _ k).val-1)=(R.line i).step k.val:=by
  rcases successor k with yes|⟨zero,last⟩
  · rw [yes,Nat.cast_succ,add_sub_cancel_right];exact ⟨rfl,rfl⟩
  · rw [zero,Nat.cast_zero]
    have lastInt:(k.val:ℤ)+1=R.elevations.span i:=by exact_mod_cast last
    have travel:=R.elevations.advance i 0
    simp only [zero_add] at travel
    have per:Function.Periodic (R.line i).step (R.elevations.span i:ℤ):=by
      change Function.Periodic (Cyclic.track (R.word (R.root i))).step ((R.degree i*(R.word (R.root i)).length:ℕ):ℤ)
      rw [Nat.cast_mul]
      exact (Cyclic.period _ (R.positive _)).nat_mul _
    have around:=per (-1)
    rw [show (-1:ℤ)+(R.elevations.span i:ℤ)=k.val by omega] at around
    refine ⟨?_,by simpa using around.symm⟩
    rw [lastInt];change atSheet H ((R.elevations.line i).at_ 0)=atSheet H ((R.elevations.line i).at_ _)
    rw [travel,WellNestedWordProblem.GraphPair.Whitehead.Sheets.translate]

private theorem oriented (a:Lit E) (x:Point R) (hit:(T.literal x.1 x.2).1=a.1):
    ∃b:Bool,atSheet H (R.elevations.location (visit x b))=S.site (initialEnd src dst a) ∧
      (R.elevations.viewed (visit x b)).step 0=FreeGroup.mk [(label a.1,a.2)]:=by
  obtain ⟨i,k⟩:=x
  let d:=T.literal i k
  rcases WellNestedWordProblem.SurfaceGraph.Polygon.signs (x:=d) (y:=a) hit.symm with eq|eq
  · subst a
    exact ⟨true,T.edge_site i k,by change (R.line i).step (k.val+0)=_;rw [add_zero,T.edge_step]⟩
  · subst a
    have step:=T.edge_step i k
    have site:=T.edge_site i k
    obtain ⟨after_,prev⟩:=align (R:=R) i k
    have nxt:=S.read_edge d
    rw [←site,advance_at,←step,←(R.line i).move] at nxt
    refine ⟨false,after_.trans nxt,?_⟩
    change ((R.line i).step ((finRotate _ k).val-0-1))⁻¹=_
    rw [sub_zero,prev,step,FreeGroup.inv_mk];rfl

theorem double_at [Fintype I] [DecidableEq E] (a:Lit E) (twice:2≤∑i,use a.1 (T.paths i)):
    R.DoubleVisit (S.site (initialEnd src dst a)):=by
  classical
  let A:=Finset.univ.filter (fun x:Point R=>(T.literal x.1 x.2).1=a.1)
  have count:(∑i,use a.1 (T.paths i))=A.card:=by
    simp_rw [T.count_ticks]
    let f (x:Point R):ℕ:=if (T.literal x.1 x.2).1=a.1 then 1 else 0
    change (∑i,∑k,f ⟨i,k⟩)=_
    rw [←Fintype.sum_sigma];simp [f,A]
  rw [count] at twice
  obtain ⟨p,hp,q,hq,ne⟩:=Finset.one_lt_card.mp twice
  obtain ⟨b,site,read⟩:=T.oriented a p (Finset.mem_filter.mp hp).2
  obtain ⟨c,site',read'⟩:=T.oriented a q (Finset.mem_filter.mp hq).2
  refine ⟨visit p b,visit q c,?_,site,site',read.trans read'.symm⟩
  intro eq
  exact ne (by simpa only [from_visit] using congrArg (fromVisit (R:=R)) eq)
#print axioms double_at
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph.Tracks
