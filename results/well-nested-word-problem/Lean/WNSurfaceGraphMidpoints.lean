import WNSurfaceGraphSewnStars
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.PathImmersion MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {I E:Type} {X:I→Type} (D:Datum X E) (ls:List E) (all:∀e,e∈ls)
inductive Half : I⊕E→I⊕E→Type
  | enter (e:E) : Half (.inl (D.src e)) (.inr e)
  | escape (e:E) : Half (.inr e) (.inl (D.src e))
  | leave (e:E) : Half (.inr e) (.inl (D.dst e))
  | return_ (e:E) : Half (.inl (D.dst e)) (.inr e)

noncomputable def first (e:E) := peripheral D ls all (.front e)
noncomputable def last (e:E) := peripheral D ls all (.rear e)
noncomputable def seam (e:E) := (names D ls all).seam e

noncomputable def graph : Diagram (I⊕E) (Core D ls) where
  arc:=Half D
  localGroup
    | .inl i=>(diagram D ls all).localGroup i
    | .inr e=>Subgroup.zpowers (first D ls all e)
  jump a:=match a with
    | .enter _=>1
    | .escape _=>1
    | .leave e=>seam D ls all e
    | .return_ e=>(seam D ls all e)⁻¹

def rev : {u v:I⊕E}→Half D u v→Half D v u
  | _,_,.enter e=>.escape e
  | _,_,.escape e=>.enter e
  | _,_,.leave e=>.return_ e
  | _,_,.return_ e=>.leave e

noncomputable def reversible : Reverse (graph D ls all) :=
  ⟨rev D,by intro _ _ a; cases a <;> simp [graph,rev]⟩

theorem expand {v w:I} (z:PathImmersion.Word (diagram D ls all) v w) :
    ∃y:PathImmersion.Word (graph D ls all) (.inl v) (.inl w),y.value=z.value := by
  induction z with
  | vertex p=>exact ⟨.vertex p,rfl⟩
  | step p e z ih=>
    obtain ⟨tail,same⟩:=ih
    cases e with
    | front e=>exact ⟨.step p (.enter e) (.step 1 (.leave e) tail),by
        simpa [PathImmersion.Word.value,graph,seam,diagram,mul_assoc] using same⟩
    | rear e=>exact ⟨.step p (.return_ e) (.step 1 (.escape e) tail),by
        simpa [PathImmersion.Word.value,graph,seam,diagram,mul_assoc] using same⟩

variable {H U:Type} [Group H] {t:Rooted U} {a:Action H U t}
theorem embedded (φ:Core D ls→*H) (real:Target (graph D ls all) a φ)
    (base:real.site (.inl D.tree.tree.root)=t.root)
    (faithful:Function.Injective (φ.comp (FreeGroup.lift ((names D ls all).vertex D.tree.tree.root)))) : Function.Injective φ := by
  apply develop_injective real (.inl D.tree.tree.root) base
  · intro g
    obtain ⟨z,h⟩:=all_based (reversed D ls all) D.tree.tree.root (reaches D ls all) (generates D ls all) g
    obtain ⟨y,same⟩:=expand D ls all z; exact ⟨y,same.trans h⟩
  · intro p one
    obtain ⟨x,h⟩:=p.property
    change FreeGroup.lift _ x=p.val at h
    have eq:x=1:=faithful (show φ (FreeGroup.lift _ x)=φ (FreeGroup.lift _ (1:FreeGroup (X D.tree.tree.root))) by simp [h,one])
    rw [←h,eq,map_one]

noncomputable def rim : {u v:I⊕E}→Half D u v → Core D ls
  | _,_,.enter e|_,_,.escape e|_,_,.leave e=>first D ls all e
  | _,_,.return_ e=>last D ls all e

theorem rim_mem {u v:I⊕E} (h:Half D u v) : rim D ls all h∈(graph D ls all).localGroup u := by
  cases h with
  | enter e=>exact side_member D ls all (.front e)
  | escape e=>exact Subgroup.mem_zpowers _
  | leave e=>exact Subgroup.mem_zpowers _
  | return_ e=>exact side_member D ls all (.rear e)

theorem transport_back {u v:I⊕E} (h:Half D u v) (k:Core D ls) (belongs:k∈Subgroup.zpowers (rim D ls all (rev D h))) :
    (graph D ls all).jump h*k*(graph D ls all).jump (rev D h)∈(graph D ls all).localGroup u := by
  cases h with
  | enter e=>
    obtain ⟨n,hn⟩:=belongs
    change 1*k*1∈_; simp only [one_mul,mul_one]
    rw [←hn]; exact Subgroup.zpow_mem _ (side_member D ls all (.front e)) _
  | escape e=>simpa [graph,rev,rim] using belongs
  | return_ e=>exact absorbs D ls all (.rear e) k belongs
  | leave e=>
    obtain ⟨n,rfl⟩:=belongs
    change seam D ls all e*(last D ls all e)^n*(seam D ls all e)⁻¹∈Subgroup.zpowers (first D ls all e)
    have base := side_conjugate D ls all (Arrow.front e)
    change seam D ls all e*last D ls all e*(seam D ls all e)⁻¹=(first D ls all e)⁻¹ at base
    have power:=map_zpow (MulAut.conj (seam D ls all e)) (last D ls all e) n
    simp only [MulAut.conj_apply] at power
    rw [power,base]; exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _

#print axioms embedded
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
