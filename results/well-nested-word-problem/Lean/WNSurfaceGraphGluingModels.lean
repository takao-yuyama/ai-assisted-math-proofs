import WNSurfaceGraphJoin
import WNSurfaceGraphHandle
import WNSurfaceGraphModels
import WNSurfaceGraphEdgeGroups

namespace WellNestedWordProblem.SurfaceGraph
open WellNestedWordProblem.SurfaceOrientation
variable {A B G H:Type} [Group A] [Group B] [Group G] [Group H]
variable {g h b c:ℕ}

def Join.map (f:G→*H) (x:Join g h b c G) : Join g h b c H :=
  ⟨x.fst.map f,x.snd.map f,(congrArg f x.opposite).trans (map_inv _ _)⟩
def Bend.map (f:G→*H) (x:Bend g b G) : Bend g b H :=
  ⟨x.piece.map f,f x.stable,by simpa [Data.map,conj] using congrArg f x.opposite⟩

private theorem fmap_append {α β:Type} (f:α→β) (u:Fin n→α) (v:Fin m→α) :
    f∘Fin.append u v=Fin.append (f∘u) (f∘v) := by
  funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

private theorem fmap_snoc {α β:Type} (f:α→β) (u:Fin n→α) (v:α) :
    f∘Fin.snoc u v=Fin.snoc (f∘u) (f v) := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp

private theorem cp_map (f:G→*H) (z:G) (x:G×G) : pairMap f (cp z x)=cp (f z) (pairMap f x) := by
  simp [cp,pairMap,conj]

theorem combine_map (f:G→*H) (x:Join g h b c G) : combine (x.map f)=(combine x).map f := by
  apply Data.ext
  · change Fin.append _ _=pairMap f∘Fin.append _ _
    rw [fmap_append]
    congr 1
    funext i
    change cp (edges (f∘Fin.init x.fst.boundary)) _=pairMap f (cp _ _)
    rw [←map_edges,cp_map]; rfl
  · change Fin.append _ _=f∘Fin.append _ _
    rw [fmap_append]; rfl

theorem bend_map (f:G→*H) (x:Bend g b G) : bend (x.map f)=(bend x).map f := by
  apply Data.ext
  · change Fin.snoc _ _=pairMap f∘Fin.snoc _ _
    rw [fmap_snoc]
    congr 1
    change cp (edges (f∘rim x.piece.boundary)) _=pairMap f (cp _ _)
    rw [←map_edges,cp_map]; rfl
  · rfl

def leftEnd (m:Model A g (b+1)) := m.generators.boundary (Fin.last b)
def rightEnd (m:Model A g (b+2)) := m.generators.boundary (Fin.last (b+1))
def frontEnd (m:Model A g (b+2)) := firstOfPair m.generators.boundary

theorem sound_boundary (m:Model A g b) (f:A→*H) (i:Fin b) : (m.param f).boundary i=f (m.generators.boundary i) := by rw [m.apply]; rfl

noncomputable def jointMaps (m:Model A g (b+1)) (n:Model B h (c+1)) :
    (Edge.Union (leftEnd m) (leftEnd n)→*G) ≃ Join g h b c G where
  toFun f := ⟨m.param (f.comp (Edge.lhs ..)),n.param (f.comp (Edge.rhs ..)),by
    rw [sound_boundary,sound_boundary]
    exact (congrArg f (Edge.opposite (leftEnd m) (leftEnd n))).trans (map_inv _ _)⟩
  invFun x := Edge.merge (m.param.symm x.fst) (n.param.symm x.snd) (by
    simpa only [←sound_boundary,m.param.apply_symm_apply,n.param.apply_symm_apply,leftEnd] using x.opposite)
  left_inv f := Edge.union_ext (by apply m.param.injective; simp only [Edge.mergeL,m.param.apply_symm_apply]) (by apply n.param.injective; simp only [Edge.mergeR,n.param.apply_symm_apply])
  right_inv x := Join.ext (by simp only [Edge.mergeL,m.param.apply_symm_apply]) (by simp only [Edge.mergeR,n.param.apply_symm_apply])

noncomputable def jointModel (m:Model A g (b+1)) (n:Model B h (c+1)) :
    Model (Edge.Union (leftEnd m) (leftEnd n)) (g+h) (b+c) where
  param := (jointMaps m n).trans joining
  natural f k := by
    change combine ((jointMaps m n) (k.comp f))=(combine ((jointMaps m n) f)).map k
    rw [←combine_map]
    apply congrArg combine
    exact Join.ext (m.natural (f.comp (Edge.lhs _ _)) k) (n.natural (f.comp (Edge.rhs _ _)) k)

noncomputable def loopMaps (m:Model A g (b+2)) :
    (Edge.Loop (frontEnd m) (rightEnd m)→*G) ≃ Bend g b G where
  toFun f := ⟨m.param (f.comp (Edge.vertex ..)),f (Edge.stable ..),by
    rw [sound_boundary,sound_boundary]
    have h := congrArg f (Edge.relation (frontEnd m) (rightEnd m))
    rw [map_mul,map_mul,map_inv,map_inv] at h
    exact h⟩
  invFun x := Edge.close (m.param.symm x.piece) x.stable (by
    have e := x.opposite
    rw [←m.param.apply_symm_apply x.piece] at e
    simpa only [sound_boundary,frontEnd,rightEnd,firstOfPair,conj] using e)
  left_inv f := Edge.loop_ext (by apply m.param.injective; simp only [Edge.close_vertex,m.param.apply_symm_apply]) (by exact Edge.close_stable ..)
  right_inv x := Bend.ext (by simp only [Edge.close_vertex,m.param.apply_symm_apply]) (by exact Edge.close_stable ..)

noncomputable def loopModel (m:Model A g (b+2)) : Model (Edge.Loop (frontEnd m) (rightEnd m)) (g+1) b where
  param := (loopMaps m).trans handleAddition
  natural f k := by
    change bend ((loopMaps m) (k.comp f))=(bend ((loopMaps m) f)).map k
    rw [←bend_map]
    apply congrArg bend
    exact Bend.ext (m.natural (f.comp (Edge.vertex _ _)) k) rfl
#print axioms jointModel
#print axioms loopModel
end WellNestedWordProblem.SurfaceGraph
