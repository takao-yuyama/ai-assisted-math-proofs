import WNSurfaceGraphBoundaryOrders
namespace WellNestedWordProblem.SurfaceGraph.Polygon
variable {G X:Type} [Group G]

abbrev Entry (X G:Type) := Word X × List G
abbrev Chart (X G:Type) := List (Entry X G)
def sheets (L:Chart X G) : Rows X := L.map Prod.fst
def raw (L:Chart X G) := (sheets L).flatten
def ValidPacket (d:Grade G) (p:List G) := ∀z∈p,z≠1 ∧ 2<d.size z
def Input (d:Grade G) (f:X→G) (L:Chart X G) :=
  ∀z∈L,ValidPacket d z.2 ∧ Attains (fun s u=>Conjugate u s) z.2 (value f z.1)
def Solved (d:Grade G) (L:Chart X G) :=
  ∃(Q:Type) (_:Group Q) (_:Finite Q) (f:X→Q),∀z∈L,Attains (Graded d.size) z.2 (value f z.1)

theorem combine_isolated (d:Grade G) (z:Entry X G) (L:Chart X G)
    (sep:∀i,uses z.1 i→¬uses (raw L) i)
    (single:Solved d [z]) (rest:Solved d L) : Solved d (z::L) := by
  classical
  obtain ⟨P,_,_,f,first⟩:=single; obtain ⟨Q,_,_,g,more⟩:=rest
  let left : P→*P×Q := (MonoidHom.id P).prod (1:P→*Q)
  let right : Q→*P×Q := (1:Q→*P).prod (.id Q)
  have hl : Function.Injective left := fun _ _ e=>congrArg Prod.fst e
  have hr : Function.Injective right := fun _ _ e=>congrArg Prod.snd e
  let v (x:X) := if uses z.1 x then left (f x) else right (g x)
  refine ⟨P×Q,inferInstance,inferInstance,v,?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with head|tail
  · subst t; rw [val_eq z.1 (f:=v) (j:=left∘f) (fun i hi=>by simp [v,hi]),val_map]
    exact attains_hom _ _ left (graded_embedding d.size left hl) _ (first _ (by simp))
  · have out (i:X) (hi:uses t.1 i) : ¬uses z.1 i := by
      intro inside; apply sep i inside
      obtain ⟨s,hs⟩:=hi
      exact ⟨s,List.mem_flatten.mpr ⟨t.1,List.mem_map.mpr ⟨t,tail,rfl⟩,hs⟩⟩
    rw [val_eq t.1 (f:=v) (j:=right∘g) (fun i hi=>by simp [v,out i hi]),val_map]
    exact attains_hom _ _ right (graded_embedding d.size right hr) _ (more t tail)

theorem terminal (d:Grade G) (f:X→G) (z:Entry X G) (quad:Quadratic z.1)
    (valid:ValidPacket d z.2) (old:Attains (fun s u=>Conjugate u s) z.2 (value f z.1)) : Solved d [z] := by
  by_cases zero:value FreeGroup.of z.1=1
  · rw [erased _ zero f] at old
    obtain ⟨Q,_,_,att⟩:=flat_packet d z.2 (fun x h=>(valid x h).1) (fun x h=>(valid x h).2) old
    refine ⟨Q,inferInstance,inferInstance,fun _=>1,?_⟩
    intro t ht; have e:t=z:=by simpa using ht
    subst t; rw [erased _ zero]; exact att
  · obtain ⟨Q,_,_,g,h⟩:=handle_packet z.1 quad zero d.size z.2 (fun x h=>by have:=(valid x h).2; omega)
    exact ⟨Q,inferInstance,inferInstance,g,fun t ht=>by simpa [List.mem_singleton.mp ht] using h⟩

#print axioms terminal
end WellNestedWordProblem.SurfaceGraph.Polygon
