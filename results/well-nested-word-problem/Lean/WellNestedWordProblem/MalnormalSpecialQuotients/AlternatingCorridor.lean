import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutCorners
import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutMarks
import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutProgress

/-! Alternating between separated black carriers along geodesics
in red carriers with bounded pairwise overlap produces a long
path with bounded cancellation at every turn. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
variable {V:Type} {D:Distance V}

def allowance (C Q M:Nat):Nat:=3*C+M+1+Q+4*C+1

structure Corridor (D:Distance V) (C Q M n:Nat) where
  black:Nat→Set V
  red:Nat→Set V
  cross:Nat→Arc D
  black_convex:∀i,i≤n→SetConvex D (black i) Q
  red_convex:∀i,i<n→SetConvex D (red i) Q
  inside:∀i,i<n→∀j≤(cross i).n,(cross i).v j∈red i
  start:∀i,i<n→(cross i).first∈black i
  finish:∀i,i<n→(cross i).last∈black (i+1)
  separated:∀i,i<n→∀x∈black i,∀y∈black (i+1),2*allowance C Q M+3*C < D.d x y
  overlap:∀i,i+1<n→OverlapBound D (red i) (red (i+1)) (Q+4*C) M

variable {C Q M n:Nat} (c:Corridor D C Q M n)

theorem wide_indices (W:Nat) (wide:∀i,i<n→∀x∈c.black i,∀y∈c.black (i+1),2*allowance C Q M+W < D.d x y):∃l r:Nat→Nat,∀i,i<n→
    l i<r i ∧ r i≤(c.cross i).n ∧ W < r i-l i ∧
      (∀u∈c.black i,allowance C Q M≤D.d ((c.cross i).v (l i)) u) ∧
        ∀u∈c.black (i+1),allowance C Q M≤D.d ((c.cross i).v (r i)) u:=by
  classical
  have each (i:Nat):∃l r:Nat,i<n→l<r ∧ r≤(c.cross i).n ∧ W < r-l ∧
      (∀u∈c.black i,allowance C Q M≤D.d ((c.cross i).v l) u) ∧ ∀u∈c.black (i+1),allowance C Q M≤D.d ((c.cross i).v r) u:=by
    by_cases h:i<n
    · obtain ⟨l,r,f⟩:=marks (c.cross i) (c.black i) (c.black (i+1)) (allowance C Q M) W
        (by unfold allowance;omega) (c.start i h) (c.finish i h) (wide i h)
      exact ⟨l,r,fun _=>f⟩
    · exact ⟨0,0,fun e=>False.elim (h e)⟩
  choose l r h using each
  exact ⟨l,r,h⟩

theorem indices:∃l r:Nat→Nat,∀i,i<n→
    l i<r i ∧ r i≤(c.cross i).n ∧ 3*C < r i-l i ∧
      (∀u∈c.black i,allowance C Q M≤D.d ((c.cross i).v (l i)) u) ∧
        ∀u∈c.black (i+1),allowance C Q M≤D.d ((c.cross i).v (r i)) u:=wide_indices c (3*C) c.separated

theorem wide_links (geo:Geodesic D) (hyp:Rips.FourPoint D C) (W:Nat) (long:3*C≤W)
    (width:∀i,i<n→∀x∈c.black i,∀y∈c.black (i+1),2*allowance C Q M+W < D.d x y):
    ∃l r:Nat→Nat,(∀i,i<n→l i<r i ∧ r i≤(c.cross i).n ∧ W<r i-l i ∧
      (∀u∈c.black i,allowance C Q M≤D.d ((c.cross i).v (l i)) u) ∧
        ∀u∈c.black (i+1),allowance C Q M≤D.d ((c.cross i).v (r i)) u) ∧
      Links D C (fun i=>(c.cross i).v (l i)) (fun i=>(c.cross i).v (r i)) n:=by
  obtain ⟨l,r,h⟩:=wide_indices c W width
  let p (i:Nat):=(c.cross i).v (l i)
  let q (i:Nat):=(c.cross i).v (r i)
  have corners (i:Nat) (hi:i+1<n):
      3*C < D.d (q i) (p (i+1)) ∧
      D.d (p i) (q i)+D.d (q i) (p (i+1))≤D.d (p i) (p (i+1))+C ∧
      D.d (q i) (p (i+1))+D.d (p (i+1)) (q (i+1))≤D.d (q i) (q (i+1))+C:=by
    let j:=i+1
    have vi:i<n:=by omega
    have vj:j<n:=hi
    obtain ⟨li,ri,_,_,fi⟩:=h i vi
    obtain ⟨lj,rj,_,fj,_⟩:=h j vj
    have hi0:=c.inside i vi 0 (Nat.zero_le _)
    have hi1:=c.inside i vi (c.cross i).n (le_refl _)
    have hj0:=c.inside j vj 0 (Nat.zero_le _)
    have near_i:=c.inside i vi (r i) ri
    have near_j:=c.inside j vj (l j) (lj.le.trans rj)
    have allowance' (d:Nat) (cap:allowance C Q M≤d):3*C+M+1+Q+4*C<d:=by unfold allowance at cap; omega
    have linF:D.d (c.cross j).first (p j)+D.d (p j) (q j)=D.d (c.cross j).first (q j):=by
      change D.d (c.cross j).first ((c.cross j).v (l j))+D.d ((c.cross j).v (l j)) ((c.cross j).v (r j))=D.d (c.cross j).first ((c.cross j).v (r j))
      rw [(c.cross j).from_first _ (lj.le.trans rj),(c.cross j).iso _ _ lj.le rj,(c.cross j).from_first _ rj]; omega
    have linB:D.d (c.cross i).last (q i)+D.d (q i) (p i)=D.d (c.cross i).last (p i):=by
      rw [D.symm (c.cross i).last (q i),D.symm (q i) (p i),D.symm (c.cross i).last (p i)]
      change D.d ((c.cross i).v (r i)) (c.cross i).last+D.d ((c.cross i).v (l i)) ((c.cross i).v (r i))=D.d ((c.cross i).v (l i)) (c.cross i).last
      rw [(c.cross i).to_last _ ri,(c.cross i).iso _ _ li.le ri,(c.cross i).to_last _ (li.le.trans ri)]; omega
    have f:=shortcut_corner geo C Q (3*C) M hyp (c.black j) (c.red i) (c.red j) (c.black_convex j vj.le)
      (c.red_convex i vi) (c.red_convex j vj) (c.overlap i hi) (c.finish i vi) hi1 (c.start j vj) hj0 near_j near_i
      (fun s hs=>allowance' _ (fj s hs)) (by omega) linF
    have rev:OverlapBound D (c.red j) (c.red i) (Q+4*C) M:=
      fun x hx y hy=>c.overlap i hi x ⟨hx.2,hx.1⟩ y ⟨hy.2,hy.1⟩
    have b:=shortcut_corner geo C Q (3*C) M hyp (c.black j) (c.red j) (c.red i) (c.black_convex j vj.le)
      (c.red_convex j vj) (c.red_convex i vi) rev (c.start j vj) hj0 (c.finish i vi) hi1 near_i near_j
      (fun s hs=>allowance' _ (fi s hs)) (by omega) linB
    refine ⟨b.1,?_,f.2⟩
    simpa only [D.symm (p i) (q i),D.symm (q i) (p j),D.symm (p i) (p j),Nat.add_comm (D.d (q i) (p i)),j] using b.2
  refine ⟨l,r,h,?_,fun i hi=>(corners i hi).1,fun i hi=>(corners i hi).2.1,fun i hi=>(corners i hi).2.2⟩
  intro i hi
  obtain ⟨l0,r0,gap,_,_⟩:=h i hi
  rw [(c.cross i).iso _ _ l0.le r0]
  exact long.trans_lt gap

theorem links (geo:Geodesic D) (hyp:Rips.FourPoint D C):
    ∃l r:Nat→Nat,(∀i,i<n→l i<r i ∧ r i≤(c.cross i).n) ∧
      Links D C (fun i=>(c.cross i).v (l i)) (fun i=>(c.cross i).v (r i)) n:=by
  obtain ⟨l,r,valid,chain⟩:=wide_links c geo hyp (3*C) le_rfl c.separated
  exact ⟨l,r,fun i hi=>⟨(valid i hi).1,(valid i hi).2.1⟩,chain⟩

#print axioms wide_links
#print axioms links
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

