import WellNestedWordProblem.CubicalGeometry.FillingDevelopment
import WellNestedWordProblem.CubicalGeometry.PolygonLinearCharge

/-! Distance potentials realizing the full ordinary lengths of all
distinct interior labels at once. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}
  {N : (i : I) → Subgroup (P i)}

private theorem filter_injective {A B : Type} (f : A → Option B) (s : List A) (nd : (s.filterMap f).Nodup)
    {p q : A} (hp : p∈s) (hq : q∈s) {b : B} (ep : f p=some b) (eq : f q=some b) : p=q := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rcases List.mem_cons.mp hp with rfl|hpTail
    · rcases List.mem_cons.mp hq with rfl|hqTail
      · rfl
      · simp only [List.filterMap_cons,ep,List.nodup_cons] at nd
        exact (nd.1 (List.mem_filterMap.mpr ⟨q,hqTail,eq⟩)).elim
    · rcases List.mem_cons.mp hq with rfl|hqTail
      · simp only [List.filterMap_cons,eq,List.nodup_cons] at nd
        exact (nd.1 (List.mem_filterMap.mpr ⟨p,hpTail,ep⟩)).elim
      · exact ih (by cases e : f a <;> simp [e] at nd <;> aesop) hpTail hqTail

theorem Tape.inner_peripheral (s : Tape P) (x : G) (good : s.Good N) :
    ∀p∈s.insideSites x, ∃u,siteTag p=some u := by
  induction s generalizing x with
  | nil => simp [insideSites]
  | write a r ih => exact ih _ good
  | graft t i b r ib ir =>
    obtain ⟨gb,⟨w,eq,_⟩,gr⟩ := good
    intro p hp
    simp only [insideSites,List.mem_append] at hp
    rcases hp with (top|mid)|tail
    · have val : p.2∈b.outer := b.site_values (x*t) ▸ List.mem_map_of_mem top
      rw [eq] at val
      obtain ⟨j,_,tag⟩ := List.mem_map.mp val
      obtain ⟨v,a⟩ := p
      change Letter.peripheral i j=a at tag
      subst a
      exact ⟨_,rfl⟩
    · exact ib _ gb _ mid
    · exact ir _ gr _ tail

theorem distance_potentials (m : Marking ev) (s : List (G × Letter P)) (nd : (s.filterMap Tape.siteTag).Nodup)
    (pure : ∀q∈s,∃u,Tape.siteTag q=some u) :
    ∃v : Potentials m P, (∀u, u∈v.active ↔ u∈s.filterMap Tape.siteTag) ∧
      ∑u∈v.active,siteSum u (v.value u) s = ((s.map (weight m)).sum : Nat) := by
  classical
  let A := (s.filterMap Tape.siteTag).toFinset
  have source (u : Coset P) (hu : u∈A) : ∃p∈s,Tape.siteTag p=some u :=
    List.mem_filterMap.mp (List.mem_toFinset.mp hu)
  let x (u : Coset P) := if h : u∈A then (source u h).choose.1 else 1
  let O := wordDistance m
  let φ (u : Coset P) (g : G) : ℤ := O.d (x u) g
  let v : Potentials m P := ⟨A,φ,by
    intro u _ y z
    have tri := O.triangle (x u) z y
    rw [O.symm z y] at tri
    change (↑(O.d (x u) y):ℤ)-(↑(O.d (x u) z):ℤ)≤↑(O.d y z)
    omega⟩
  have measure (q) (hq : q∈s) : ∑u∈A,siteCharge u (φ u) q=(weight m q : ℤ) := by
    obtain ⟨u,tag⟩ := pure _ hq
    have inside : u∈A := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q,hq,tag⟩)
    obtain ⟨mem,eq⟩ := (source u inside).choose_spec
    have orig : x u=q.1 := by
      simp [x,inside]
      exact congrArg Prod.fst (filter_injective Tape.siteTag s nd mem hq eq tag)
    rw [Finset.sum_eq_single u]
    · simp only [siteCharge,tag,ite_true,φ,orig,O.refl,Nat.cast_zero,sub_zero]
      exact_mod_cast MullerSchupp.CenterGeometry.dist_offset m.norm q.1 q.2.value
    · intro b _ ne
      simp [siteCharge,tag,Ne.symm ne]
    · exact fun out => (out inside).elim
  have add (t : List (G × Letter P)) (sub : ∀q∈t,q∈s) :
      ∑u∈A,siteSum u (φ u) t=((t.map (weight m)).sum:Nat) := by
    induction t with
    | nil => simp [siteSum]
    | cons q t ih =>
      have a := measure q (sub _ (by simp))
      have b := ih (fun p hp => sub p (by simp [hp]))
      simp only [siteSum,List.map_cons,List.sum_cons,Finset.sum_add_distrib,Nat.cast_add] at *
      omega
  exact ⟨v,fun u => List.mem_toFinset,add s (fun _ h => h)⟩

#print axioms distance_potentials
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
