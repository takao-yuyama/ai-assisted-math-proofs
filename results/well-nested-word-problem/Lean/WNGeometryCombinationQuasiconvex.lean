import WNGeometryAlternatingQuasiconvex
import WNGeometryAmalgamSpelling

/-! Quasiconvexity of the same amalgam that satisfies the universal
property.  Only two end pairs must be handled outside the deep core. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Amalgam
variable {G T : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

private theorem translated_link (m : Marking ev) (S : Subgroup G) (g:G) (hg:g∈S) {x y:G} {B:Nat}
    (h:ArcNear (wordDistance m) S x y B) : ArcNear (wordDistance m) S (g*x) (g*y) B := by
  intro a a0 a1 i hi
  let b := translateArc m g⁻¹ a
  have b0 : b.first=x := by change g⁻¹*a.first=x; rw [a0]; group
  have b1 : b.last=y := by change g⁻¹*a.last=y; rw [a1]; group
  obtain ⟨z,hz,dz⟩ := h b b0 b1 i hi
  refine ⟨g*z,S.mul_mem hg hz,?_⟩
  have eq := MullerSchupp.CenterGeometry.dist_translate m.norm g (b.v i) z
  change (wordDistance m).d (g*(g⁻¹*a.v i)) (g*z)=(wordDistance m).d (b.v i) z at eq
  simpa using (show (wordDistance m).d (g*(g⁻¹*a.v i)) (g*z)≤B from eq ▸ dz)

/-- The length threshold is chosen before the finite-index subgroup K.
Every sufficiently deep finite-index refinement preserving the intersection
gives a quasiconvex subgroup H ∨ K. -/
theorem quasiconvex_of_deep (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H J : Subgroup G) [Finite (H⊓J : Subgroup G)] {P Q : Nat}
    (qh : IsQuasiconvex m H P) (qj : IsQuasiconvex m J Q)
    (malnormal : ∀ h, h∉J → Finite (J⊓J.map (MulAut.conj h).toMonoidHom : Subgroup G)) :
    ∃R,∀(J₀ : Subgroup J),J₀.FiniteIndex →
      let K := J₀.map J.subtype
      H⊓K=H⊓J → (∀k:K,k.val∉H → R≤m.norm.len k.val) →
      ∃N,IsQuasiconvex m (H⊔K) N := by
  classical
  obtain ⟨loss,turn⟩ := double_junction m C hyp H J qh qj malnormal
  let slope := loss+2*Q+4*C+10
  let R := 2*(slope+Q)+2
  refine ⟨R,?_⟩
  intro J₀ fi
  let K := J₀.map J.subtype
  let S := H⊔K
  have ks : K≤S := le_sup_right
  have hs : H≤S := le_sup_left
  have kj : K≤J := by rintro _ ⟨x,_,rfl⟩; exact x.property
  change H⊓K=H⊓J → (∀k:K,k.val∉H → R≤m.norm.len k.val) → ∃N,IsQuasiconvex m S N
  intro inter deep
  obtain ⟨W,near⟩ := finite_index_near m J J₀
  let B := max P (Q+W)
  let A := B+6*Q+24*C
  let D := wordDistance m
  let amb := written K H K.subtype H.subtype
  have unitLink : ArcNear D S 1 1 P := by
    have q := coset_link m H S P 0 qh (fun h hh => ⟨h,hs hh,by rw [D.refl]⟩) 1 S.one_mem 1 1 H.one_mem H.one_mem
    simpa using q
  have middle (w : List (K×H)) (red : ∀v∈w,v.1.val∉H ∧ v.2.val∉K) : ArcNear D S 1 (amb w) A := by
    by_cases empty : w=[]
    · subst w; exact arc_mono unitLink (by dsimp [A,B]; omega)
    let n := w.length
    have pos : 0<n := List.length_pos_iff.mpr empty
    let d : K×H := (1,1)
    let entry := fun i => w.getD (i%n) d
    let j := fun i => (entry i).1.val
    let h := fun i => (entry i).2.val
    have memb (i) : entry i∈w := by simp [entry,List.getD,show i%n<w.length from Nat.mod_lt _ pos]
    have regular (i) : R≤m.norm.len (j i) := deep _ (red _ (memb i)).1
    have external (i) : h i∉J := by
      intro v
      have q : h i∈H⊓J := ⟨(entry i).2.property,v⟩
      rw [←inter] at q
      exact (red _ (memb i)).2 q.2
    have cuts (i) : ∃u∈J,∃v∈J,j i=u*v ∧ slope≤m.norm.len u ∧ slope≤m.norm.len v ∧
        m.norm.len u+m.norm.len v≤m.norm.len (j i)+2*Q := by
      obtain ⟨u,hu,v,hv,e,lu,lv,t⟩ := split_long m J qj (j i) (kj (entry i).1.property)
      have dep : 2*(slope+Q)+2≤m.norm.len (j i) := regular i
      exact ⟨u,hu,v,hv,e,by omega,by omega,t⟩
    choose l hl r hr split dl dr straight using cuts
    have mix (i) := turn _ (entry i).2.property (external i) _ (hr i) _ (hl (i+1))
    have path := alternating_near m C hyp H J K qh qj near j h l r
      (fun i => ⟨(entry i).1.property,kj (entry i).1.property⟩) (fun i => (entry i).2.property)
      hl split straight dl dr mix n pos
    let rawJ := fun i => (w.getD i d).1.val
    let rawH := fun i => (w.getD i d).2.val
    have eq (z) (hz:z≤n) : bases j h z=bases rawJ rawH z := by
      induction z with
      | zero => rfl
      | succ k ih =>
        rw [bases,bases,ih (by omega)]
        have e : j k=rawJ k := by simp only [j,rawJ,entry,Nat.mod_eq_of_lt (show k<n by omega)]
        have f : h k=rawH k := by simp only [h,rawH,entry,Nat.mod_eq_of_lt (show k<n by omega)]
        rw [e,f]
    have endp : bases rawJ rawH n=amb w := list_bases w (fun p=>p.1.val) (fun p=>p.2.val) d
    rwa [eq n (le_refl _),endp] at path
  let pair (p:K×H) := p.1.val*p.2.val
  have pairs (p:K×H) : ArcNear D S 1 (pair p) (B+2*C) := by
    have j := coset_link m J S Q W qj (fun j hj => by
      obtain ⟨k,hk,e⟩ := near j hj; exact ⟨k,ks hk,e⟩) 1 S.one_mem 1 p.1.val J.one_mem (kj p.1.property)
    have h := coset_link m H S P 0 qh (fun h hh => ⟨h,hs hh,by rw [D.refl]⟩)
      p.1.val (ks p.1.property) 1 p.2.val H.one_mem p.2.property
    simp only [one_mul,mul_one,Nat.add_zero] at j h
    exact join_near (OrdinaryHyperbolicity.geodesic m) C hyp S 1 p.1.val (pair p) B
      (arc_mono j (Nat.le_max_right ..)) (arc_mono h (Nat.le_max_left ..))
  have pm (p:K×H) : pair p∈S := S.mul_mem (ks p.1.property) (hs p.2.property)
  have wm (w:List (K×H)) : amb w∈S := by
    induction w with
    | nil => exact S.one_mem
    | cons p w ih => exact S.mul_mem (pm p) ih
  have fromUnit (g:G) (hg:g∈S) : ArcNear D S 1 g (A+4*C) := by
    obtain ⟨p,q,w,e,red⟩ := reduced_middle H K hg
    have e' : pair p*amb w*pair q=g := by simpa [pair,amb,mul_assoc] using e
    have core := translated_link m S (pair p) (pm p) (middle w red)
    have last := translated_link m S (pair p*amb w) (S.mul_mem (pm p) (wm w)) (pairs q)
    simp only [mul_one] at core last
    have pA : B+2*C≤A := by dsimp [A]; omega
    have first := join_near (OrdinaryHyperbolicity.geodesic m) C hyp S 1 _ _ A (arc_mono (pairs p) pA) core
    rw [←e']
    exact arc_mono (join_near (OrdinaryHyperbolicity.geodesic m) C hyp S _ _ _ _ first (arc_mono last (by omega))) (by omega)
  refine ⟨A+4*C,?_⟩
  intro a a0 a1 i hi
  let g := a.first⁻¹*a.last
  have path := translated_link m S a.first a0 (fromUnit g (S.mul_mem (S.inv_mem a0) a1))
  exact path a (by simp) (by simp [g]) i hi

#print axioms quasiconvex_of_deep
end WellNestedWordProblem.Geometry.Quasiconvex
