import WNGeometryPeripheralSubgroups
import WNGeometryPolygonTracking

/-! An ordinary geodesic spanned by a short admissible electric path
lies close, in the ordinary metric, to points reachable by short
admissible paths from its origin. The peripheral labels retain their
forbidden-coset test throughout. -/
namespace WellNestedWordProblem.Geometry.ElectricAdmissible
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem prefix_word (m:Marking ev) (P:Presentation A) (j:J) (w:List T) (x y:G) (n:Nat)
    (tail:Detour (withMarking m P) j (x*read ev w) y n) : Detour (withMarking m P) j x y (w.length+n) := by
  induction w generalizing x with
  | nil => simpa [show (read ev []:G)=1 by rfl] using tail
  | cons t w ih =>
    have eq : (x*ev t)*read ev w=x*read ev (t::w) := mul_assoc ..
    have rest := ih (x*ev t) (eq ▸ tail)
    simpa only [List.length_cons,Nat.succ_add] using Detour.ordinary (ev t) (List.mem_map_of_mem (m.all t)) rest

private theorem step_hull (m:Marking ev) (P:Presentation A) (C M:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (j:J) (x v y:G) (n:Nat)
    (edge:∀{u l},Detour (withMarking m P) j v u l → Detour (withMarking m P) j x u (l+1))
    (first:∀b:Arc (wordDistance m),b.first=x → b.last=v → ∀i≤b.n,
      ∃u:G,∃l≤1,Detour (withMarking m P) j x u l ∧ (wordDistance m).d (b.v i) u≤M)
    (tail:∀b:Arc (wordDistance m),b.first=v → b.last=y → ∀i≤b.n,
      ∃u:G,∃l≤n,Detour (withMarking m P) j v u l ∧ (wordDistance m).d (b.v i) u≤n*(2*C+M))
    (a:Arc (wordDistance m)) (ax:a.first=x) (ay:a.last=y) (i:Nat) (hi:i≤a.n) :
    ∃u:G,∃l≤n+1,Detour (withMarking m P) j x u l ∧ (wordDistance m).d (a.v i) u≤(n+1)*(2*C+M) := by
  let O := wordDistance m
  obtain ⟨b,bx,bv,_⟩ := OrdinaryHyperbolicity.geodesic m x v
  obtain ⟨c,cy,cv,_⟩ := OrdinaryHyperbolicity.geodesic m y v
  rcases triangle_near C hyp a b c (ax.trans bx.symm) (ay.trans cy.symm) (bv.trans cv.symm) i hi
    with ⟨t,bt,near⟩|⟨t,ct,near⟩
  · obtain ⟨u,l,hl,det,du⟩ := first b bx bv t bt
    refine ⟨u,l,by omega,det,?_⟩
    have tr := O.triangle (a.v i) (b.v t) u
    change O.d (a.v i) (b.v t)≤2*C at near; change O.d (b.v t) u≤M at du
    change O.d (a.v i) u≤(n+1)*(2*C+M); rw [Nat.succ_mul]; omega
  · have middle := tail c.rev (c.rev_first.trans cv) (c.rev_last.trans cy) (c.n-t) (Nat.sub_le ..)
    obtain ⟨u,l,hl,det,du⟩ := middle
    change O.d (c.v (c.n-(c.n-t))) u≤n*(2*C+M) at du
    rw [Nat.sub_sub_self ct] at du
    refine ⟨u,l+1,by omega,edge det,?_⟩
    have tr := O.triangle (a.v i) (c.v t) u
    change O.d (a.v i) (c.v t)≤2*C at near
    change O.d (a.v i) u≤(n+1)*(2*C+M); rw [Nat.succ_mul]; omega

theorem detour_hull (m:Marking ev) (P:Presentation A) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (Q:Nat) (pos:1≤Q) (conv:∀k,IsQuasiconvex m (peripheralSubgroup P k) Q)
    (j:J) {x y:G} {n:Nat} (det:Detour (withMarking m P) j x y n)
    (a:Arc (wordDistance m)) (ax:a.first=x) (ay:a.last=y) (i:Nat) (hi:i≤a.n) :
    ∃u:G,∃l≤n,Detour (withMarking m P) j x u l ∧ (wordDistance m).d (a.v i) u≤n*(2*C+Q) := by
  let O := wordDistance m
  induction det generalizing a i with
  | nil x =>
    have len := a.endpoints; rw [ax,ay,O.refl] at len
    have index:i=0 := by omega
    refine ⟨x,0,le_rfl,.nil _,?_⟩
    rw [index]; change O.d a.first x≤_; rw [ax,O.refl]; omega
  | @ordinary x y n c hc det ih =>
    apply step_hull m P C Q hyp j x (x*c) y n (fun k=>.ordinary c hc k) _ ih a ax ay i hi
    intro b bx bc t tv
    obtain ⟨s,_,sc⟩ := List.mem_map.mp hc
    have small := m.read_le [s]
    change m.norm.len (ev s*1)≤1 at small; rw [mul_one,sc] at small
    have len := b.endpoints; rw [bx,bc] at len
    change m.norm.len (x⁻¹*(x*c))=b.n at len; rw [inv_mul_cancel_left] at len
    refine ⟨x,0,by omega,.nil _,?_⟩
    rw [←bx,O.symm,b.from_first t tv]; omega
  | @peripheral x y n k p hp ok det ih =>
    apply step_hull m P C Q hyp j x (x*p) y n (fun u=>.peripheral k p hp ok u) _ ih a ax ay i hi
    intro b bx bc t tv
    let H := peripheralSubgroup P k
    have first : b.first∈(x*·) '' (H:Set G) := ⟨1,H.one_mem,by change x*1=b.first; rw [bx,mul_one]⟩
    have last : b.last∈(x*·) '' (H:Set G) := ⟨p,hp,bc.symm⟩
    obtain ⟨_,⟨s,hs,rfl⟩,near⟩ := translate m (H:Set G) Q (conv k) x b first last t tv
    exact ⟨x*s,1,le_rfl,.peripheral k s hs ok (.nil _),near⟩

theorem bounded_entry (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (j:J) (k r:Nat) :
    ∃M:Nat,∀x y:G,Peripheral A j x → ∀n≤k,Detour (withMarking m P) j x y n →
      ∀a:Arc (wordDistance m),a.first=x → a.last=y → ∀i≤a.n,
        (wordDistance m).d 1 (a.v i)≤r → (wordDistance m).d 1 x≤M := by
  classical
  let O := wordDistance m
  choose d qc using fun j=>(PeripheralQuasiconvex.peripheral_data m P sound big embedded j).1
  let Q := (P.tags.map d).sum+1
  have conv (j:J) : IsQuasiconvex m (peripheralSubgroup P j) Q := by
    intro a h0 h1 i hi
    obtain ⟨v,hv,dist⟩ := qc j a h0 h1 i hi
    have e : d j≤(P.tags.map d).sum := List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem (P.allTags j))
    exact ⟨v,hv,dist.trans (by dsimp [Q]; omega)⟩
  let R := r+k*(2*C+Q)
  obtain ⟨ends,covers⟩ := embedded.2 j (R+k)
  refine ⟨(ends.map (O.d 1)).sum,?_⟩
  intro x y hx n bound walk a ax ay i hi low
  obtain ⟨u,l,ll,path,dist⟩ := detour_hull m P C hyp Q (by dsimp [Q]; omega) conv j walk a ax ay i hi
  have t := O.triangle 1 (a.v i) u
  change O.d 1 (a.v i)≤r at low
  change O.d (a.v i) u≤n*(2*C+Q) at dist
  have cap : O.d 1 u≤R := t.trans (Nat.add_le_add low (dist.trans (Nat.mul_le_mul_right _ bound)))
  obtain ⟨w,eq,len⟩ := m.shortest u
  have rear := path.reverse
  have translated : Detour (withMarking m P) j (1*read ev w) x l := by simpa [eq] using rear
  have full := prefix_word m P j w 1 x l translated
  have length : w.length=O.d 1 u := by change w.length=m.norm.len (1⁻¹*u); simpa using len
  have mem := covers x hx ⟨_,Nat.add_le_add (length ▸ cap) (ll.trans bound),full⟩
  exact List.single_le_sum (fun a _=>Nat.zero_le a) _ (List.mem_map_of_mem mem)

#print axioms bounded_entry
end WellNestedWordProblem.Geometry.ElectricAdmissible
