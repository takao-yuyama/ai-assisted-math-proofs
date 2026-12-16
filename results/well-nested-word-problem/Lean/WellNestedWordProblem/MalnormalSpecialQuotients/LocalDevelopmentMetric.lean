import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMetricMedians
import CenterGeodesic

/-! The full local development with its proper geodesic metric.
Distances use ambient Artin words; every metric segment between
developed sites stays in the development. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
noncomputable section
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

theorem metric_convex (o:V) {x y z:Artin E} (hx:x∈sites X o) (hz:z∈sites X o)
    (between:dist E x y+dist E y z=dist E x z):y∈sites X o:=by
  obtain ⟨u,eu,mu,lu⟩:=geodesic_word E x y
  obtain ⟨v,ev,mv,lv⟩:=geodesic_word E y z
  have e:eval E (u++v)=x⁻¹*z:=by rw [app_eval,eu,ev,mul_assoc,mul_inv_cancel_left]
  have minimal:=optimal_of_length E (u++v) (by rw [e,List.length_append,lu,lv];exact between)
  simpa only [eu,mul_inv_cancel_left] using convex X o hx hz u v e minimal

def metric (o:V):Distance (sites X o) where
  d x y:=dist E x.val y.val
  refl x:=(wordMetric E).refl _
  symm _ _:=(wordMetric E).symm _ _
  triangle _ _ _:=(wordMetric E).triangle _ _ _

theorem metric_sep {o:V} (x y:sites X o) (eq:(metric X o).d x y=0):x=y:=
  Subtype.ext (inv_mul_eq_one.mp (size_separates E _ eq))

theorem at_distance (o:V) (x y:sites X o) (k:Nat) (small:k≤(metric X o).d x y):
    ∃z:sites X o,(metric X o).d x z=k ∧ (metric X o).d x z+(metric X o).d z y=(metric X o).d x y:=by
  obtain ⟨w,e,m,len⟩:=geodesic_word E x.val y.val
  let u:=w.take k
  let v:=w.drop k
  have cut:u++v=w:=List.take_append_drop ..
  have mu:Minimal E u:=minimal_subword E [] u v (by rw [List.nil_append,cut];exact m)
  have mv:Minimal E v:=minimal_subword E u v [] (by rw [List.append_nil,cut];exact m)
  let z:=x.val*eval E u
  have zmem:z∈sites X o:=convex X o x.property y.property u v (cut ▸ e) (cut ▸ m)
  have middle:z⁻¹*y.val=eval E v:=by
    have eq:=e
    rw [←cut,app_eval] at eq
    simp only [z,mul_inv_rev,mul_assoc,←eq,inv_mul_cancel_left]
  have lxy:(metric X o).d x ⟨z,zmem⟩=u.length:=by
    change size E (x.val⁻¹*(x.val*eval E u))=_
    rw [inv_mul_cancel_left,size_eq E _ mu]
  have ly:(metric X o).d ⟨z,zmem⟩ y=v.length:=by change size E (z⁻¹*y.val)=_;rw [middle,size_eq E _ mv]
  refine ⟨⟨z,zmem⟩,?_,?_⟩
  · rw [lxy,List.length_take,Nat.min_eq_left (small.trans_eq len.symm)]
  · rw [lxy,ly,←List.length_append,cut];exact len

theorem geodesic (o:V):Geodesic (metric X o):=by
  let D:=metric X o
  let dist_:=D.d
  intro x y
  have make (n:Nat) (x:sites X o) (en:D.d x y=n):∃p:Arc D,p.first=x ∧ p.last=y ∧ p.n=n:=by
    induction n generalizing x with
    | zero=>
      obtain rfl:=metric_sep X x y en
      exact ⟨⟨0,fun _=>x,fun i j hi hj=>by rw [D.refl];omega⟩,rfl,rfl,rfl⟩
    | succ n ih=>
      obtain ⟨z,one,between⟩:=at_distance X o x y 1 (by change _≤D.d x y;omega)
      change D.d x z=1 at one
      change D.d x z+D.d z y=D.d x y at between
      obtain ⟨p,base,last,length⟩:=ih z (by omega)
      let v:Nat→sites X o|0=>x | i+1=>p.v i
      refine ⟨⟨n+1,v,?_⟩,rfl,by change p.v n=y;rw [←length];exact last,rfl⟩
      intro i j ij hj
      cases i with
      | zero=>
        cases j with
        | zero=>exact D.refl _
        | succ j=>
          have a:=p.iso 0 j (by omega) (by omega)
          have b:=p.iso j p.n (by omega) (le_refl _)
          change D.d p.first (p.v j)=j-0 at a
          change D.d (p.v j) p.last=p.n-j at b
          rw [base,Nat.sub_zero] at a;rw [last,length] at b
          have m:=D.triangle x z (p.v j)
          have k:=D.triangle x (p.v j) y
          change D.d x (p.v j)=j+1-0
          omega
      | succ i=>
        cases j with
        | zero=>omega
        | succ j=>exact (p.iso i j (by omega) (by omega)).trans (by omega)
  exact make _ x rfl

theorem ball_finite [Finite L] (o:V) (x:sites X o) (R:Nat):{y:sites X o|(metric X o).d x y≤R}.Finite:=by
  classical
  letI:=Fintype.ofFinite L
  let words:=MullerSchupp.CenterGeometry.ballWords (Finset.univ.toList:List (L×Bool)) R
  let points:=words.map (fun w=>x.val*eval E w)
  have fin:(↑points.toFinset:Set (Artin E)).Finite:=points.toFinset.finite_toSet
  apply (fin.preimage (f:=fun z:sites X o=>z.val) Subtype.val_injective.injOn).subset
  intro y small
  obtain ⟨w,ev,_,l⟩:=geodesic_word E x.val y.val
  have bound:w.length≤R:=l ▸ small
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,MullerSchupp.CenterGeometry.ball_contains _ (by simp) _ bound,by rw [ev,mul_inv_cancel_left]⟩)

#print axioms geodesic
#print axioms ball_finite
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development
