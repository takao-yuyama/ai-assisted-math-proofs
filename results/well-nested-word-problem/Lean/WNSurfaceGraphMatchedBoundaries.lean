import WNSurfaceGraphSewingCensus
import WNSurfaceGraphCoverOccurrences
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {I E J A:Type} {X:I→Type} {C:I→Type} (D:Datum X E)

def bundled (W:(i:I)→C i→Word (X i)) (s:(i:I)×C i) : Word (Vert X) :=
  rename (Sigma.mk s.1) (W s.1 s.2)

noncomputable def bundlePos (W:(i:I)→C i→Word (X i)) :
    Occ (bundled W) ≃ (i:I)×Occ (W i) where
  toFun | ⟨⟨i,c⟩,k⟩=>⟨i,⟨c,Fin.cast (by simp [bundled,rename]) k⟩⟩
  invFun | ⟨i,⟨c,k⟩⟩=>⟨⟨i,c⟩,Fin.cast (by simp [bundled,rename]) k⟩
  left_inv := by rintro ⟨⟨i,c⟩,k⟩; rfl
  right_inv := by rintro ⟨i,⟨c,k⟩⟩; rfl

def bundleLit : ((i:I)×Lit (X i)) ≃ Lit (Vert X) where
  toFun | ⟨i,(x,s)⟩=>(⟨i,x⟩,s)
  invFun | (⟨i,x⟩,s)=>⟨i,(x,s)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem bundle_complete (W:(i:I)→C i→Word (X i)) (once:∀i,Function.Bijective (letterAt (W i))) :
    Function.Bijective (letterAt (bundled W)) := by
  let e:Occ (bundled W)≃Lit (Vert X) := (bundlePos W).trans
    ((Equiv.sigmaCongrRight (fun i=>Equiv.ofBijective (letterAt (W i)) (once i))).trans bundleLit)
  have eq : letterAt (bundled W)=(e : _→_) := by
    funext p; obtain ⟨⟨i,c⟩,k⟩ := p
    change Fin (List.map _ (W i c)).length at k
    change (List.map _ (W i c)).get k=_
    simp only [List.get_eq_getElem,List.getElem_map]
    rfl
  rw [eq]; exact e.bijective

theorem distinct_faces (W:J→Word A) (once:Function.Bijective (letterAt W)) (i j:J) (unlike:i≠j) :
    ∀a∈W i,∀b∈W j,a≠b := by
  intro a ha b hb eq
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp ha
  obtain ⟨l,hl⟩ := List.mem_iff_get.mp hb
  have full : (⟨i,k⟩:Occ W)=⟨j,l⟩ := once.injective (hk.trans (eq.trans hl.symm))
  exact unlike (congrArg Sigma.fst full)

theorem gathered (W:J→Word A) (once:Function.Bijective (letterAt W)) (ls:List J)
    (no:ls.Nodup) (all:∀j,j∈ls) : Quadratic (ls.flatMap W) := by
  have simple (q:J) : (W q).Nodup := List.nodup_iff_injective_get.mpr (fun i j h=>by
    have eq : (⟨q,i⟩:Occ W)=⟨q,j⟩ := once.injective h
    simpa using eq)
  have nodup (l:List J) (h:l.Nodup) : (l.flatMap W).Nodup := by
    induction l with
    | nil=>exact .nil
    | cons q l ih=>
      obtain ⟨new,tail⟩ := List.nodup_cons.mp h
      apply List.nodup_append.mpr
      refine ⟨simple q,ih tail,?_⟩
      intro a ha b hb eq
      obtain ⟨j,hj,hit⟩ := List.mem_flatMap.mp hb
      exact distinct_faces W once q j (fun e=>new (e ▸ hj)) _ ha _ hit eq
  refine ⟨nodup ls no,?_⟩
  intro x _
  obtain ⟨⟨j,i⟩,reads⟩ := once.surjective (flip x)
  exact List.mem_flatMap.mpr ⟨j,all j,reads ▸ List.get_mem (W j) i⟩

def sides (s:E×Bool) : Word (Vert X) := if s.2 then frontWord D s.1 else backWord D s.1
def ends (l:List E) := l.flatMap (fun e=>[(e,true),(e,false)])

theorem ends_all (l:List E) (all:∀e,e∈l) (a:E×Bool) : a∈ends l := by
  refine List.mem_flatMap.mpr ⟨a.1,all _,?_⟩; rcases a with ⟨e,b⟩; cases b <;> simp

theorem ends_nodup (l:List E) (no:l.Nodup) : (ends l).Nodup := by
  induction l with
  | nil=>exact .nil
  | cons e l ih=>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp no
    change ((e,true)::(e,false)::ends l).Nodup
    have first (b:Bool) : (e,b)∉ends l := by
      rintro hit; obtain ⟨j,hj,occ⟩ := List.mem_flatMap.mp hit
      simp at occ; rcases occ with eq|eq <;> exact fresh (eq.1 ▸ hj)
    simp [first,ih tail]

theorem ends_words (l:List E) : (ends l).flatMap (sides D)=vertexWords D l := by
  induction l with | nil=>rfl | cons e l ih=>simp [ends,sides,vertexWords,List.append_assoc] at ih ⊢; exact ih

/-- Exact matching of local boundary components uses each oriented
generator of every vertex group once in the glued surface system. -/
theorem matched (W:(i:I)→C i→Word (X i)) (once:∀i,Function.Bijective (letterAt (W i)))
    (pair:E×Bool ≃ (i:I)×C i) (labels:∀s,sides D s=bundled W (pair s))
    (l:List E) (no:l.Nodup) (all:∀e,e∈l) : Quadratic (vertexWords D l) := by
  let faces:=(ends l).map pair
  have noDup:faces.Nodup := (ends_nodup l no).map pair.injective
  have covers (p:(i:I)×C i) : p∈faces := by
    obtain ⟨s,rfl⟩ := pair.surjective p; exact List.mem_map_of_mem (ends_all l all s)
  have q:=gathered (bundled W) (bundle_complete W once) faces noDup covers
  rw [←ends_words D l]
  have eq : sides D=bundled W∘pair := funext labels
  simpa [faces,eq,List.flatMap_map,Function.comp_def] using q

#print axioms matched
end WellNestedWordProblem.SurfaceGraph.Sewing
