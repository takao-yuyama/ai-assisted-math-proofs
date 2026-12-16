import SurfaceMCFGIncidence
import SurfaceMCFGObstruction

/-! The coarea inequality for signed-area bounds. Positive layers of a finite
integer face chain suffice for this one-sided estimate. -/

namespace WellNestedWordProblem.SurfaceMCFG.Cells
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Binary (Point Upper Dom)

open Classical in
noncomputable def mark (d : List A) (v : A) : Int := if v∈d then 1 else 0

noncomputable def boundary (d : List (Vertex g)) (e : Edge g) := mark d (coface e true)-mark d (coface e false)

noncomputable def perimeter (d : List (Vertex g)) (es : List (Edge g)) : Int :=
  sumZ es (fun e => ((boundary d e).natAbs:Int))

def Covers (d : List (Vertex g)) (es : List (Edge g)) :=
  ∀f∈d,∀a∈walk f (relator g),a.1∈es

noncomputable def edgeList (d : List (Vertex g)) : List (Edge g) :=
  unique (d.flatMap (fun f => (walk f (relator g)).map Prod.fst))

theorem edges_cover (d : List (Vertex g)) : Covers d (edgeList d) := by
  intro f hf a ha
  exact (mem_unique ..).mpr (List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨a,ha,rfl⟩⟩)

def FaceUpper (g : Nat) (r : Point) : Prop := ∀d : List (Vertex g),d.Nodup→
  ∀es : List (Edge g),es.Nodup→Covers d es→(d.length:Int)*(r.len:Int)≤r.cost*perimeter d es

noncomputable def support (c : Chain g) := unique (c.map Prod.fst)

theorem no_height {c : Chain g} {f : Vertex g} (out : f∉support c) : heightAt c f=0 := by
  have nowhere (a : Vertex g×Int) (ha : a∈c) : a.1≠f := by
    intro eq
    apply out
    exact (mem_unique ..).mpr (List.mem_map.mpr ⟨a,ha,eq⟩)
  unfold heightAt
  rw [sumZ_eq _ (h := fun _ => 0) (fun a ha => by simp [delta,nowhere a ha]),sumZ_const,Int.mul_zero]

theorem coefficient_by_face (c : Chain g) : coefficient c=sumZ (support c) (heightAt c) := by
  unfold coefficient heightAt
  rw [sumZ_swap]
  apply sumZ_eq
  intro a ha
  rw [sumZ_mul]
  have member : a.1∈support c := (mem_unique ..).mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have unit := delta_total (support c) (unique_nodup _) a.1
  simp [unit,member]

noncomputable def layers (f : A→Int) (v : List A) (j : Nat) := v.filter (fun a => decide (j<(f a).toNat))

def over (n j : Nat) : Int := if j<n then 1 else 0

theorem layer_mark {c : Chain g} (j : Nat) (f : Vertex g) :
    mark (layers (heightAt c) (support c) j) f=over (heightAt c f).toNat j := by
  classical
  by_cases inside : f∈support c
  · simp [mark,layers,over,inside]
  · simp [mark,layers,over,inside,no_height inside]

theorem levels (a n : Nat) (h : a≤n) : sumZ (List.range n) (over a)=(a:Int) := by
  induction n generalizing a with
  | zero =>
    have eq : a=0 := by omega
    simp [eq]
  | succ n ih =>
    rw [List.range_succ,sumZ_append,sumZ_cons,sumZ_nil,Int.add_zero]
    by_cases le : a≤n
    · simp [ih a le,over,show ¬n<a by omega]
    · have eq : a=n+1 := by omega
      subst a
      have all (i : Nat) (hi : i∈List.range n) : over (n+1) i=1 := by
        have := List.mem_range.mp hi; simp [over,show i<n+1 by omega]
      rw [sumZ_eq _ all,sumZ_const]
      simp [over]

theorem sumZ_filter (l : List A) (p : A→Bool) :
    ((l.filter p).length:Int)=sumZ l (fun a => if p a then 1 else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e,ih] <;> omega

theorem sum_layer_sizes (c : Chain g) (M : Nat) (inside : ∀f∈support c,(heightAt c f).toNat≤M) :
    coefficient c≤sumZ (List.range M) (fun i => ((layers (heightAt c) (support c) i).length:Int)) := by
  have each (i : Nat) (_ : i∈List.range M) :
      ((layers (heightAt c) (support c) i).length:Int)=sumZ (support c) (fun f => over (heightAt c f).toNat i) := by
    simp [layers,sumZ_filter,over]
  rw [sumZ_eq _ each,sumZ_swap,coefficient_by_face]
  apply sumZ_le
  intro f hf; rw [levels _ _ (inside f hf)]
  omega

private theorem scalar_coarea (u v : Int) (M : Nat) (hu : u.toNat≤M) (hv : v.toNat≤M) :
    sumZ (List.range M) (fun i => ((over u.toNat i-over v.toNat i).natAbs:Int))≤((u-v).natAbs:Int) := by
  have orient (a b : Nat) (ba : b≤a) (ha : a≤M) (hb : b≤M) :
      sumZ (List.range M) (fun i => ((over a i-over b i).natAbs:Int))=(a:Int)-(b:Int) := by
    have one (i : Nat) (_ : i∈List.range M) : ((over a i-over b i).natAbs:Int)=over a i-over b i := by
      apply Int.natAbs_of_nonneg
      by_cases x : i<a <;> by_cases y : i<b <;> simp [over,x,y] <;> omega
    rw [sumZ_eq _ one,sumZ_sub,levels _ _ ha,levels _ _ hb]
  by_cases le : v.toNat≤u.toNat
  · rw [orient _ _ le hu hv]
    have p := Int.le_natAbs (a := u-v)
    have m := Int.le_natAbs (a := -(u-v))
    rw [Int.natAbs_neg] at m
    omega
  · have flip (i : Nat) (_ : i∈List.range M) :
        ((over u.toNat i-over v.toNat i).natAbs:Int)=((over v.toNat i-over u.toNat i).natAbs:Int) := by
      rw [←Int.natAbs_neg (over u.toNat i-over v.toNat i)]
      congr 2; omega
    rw [sumZ_eq _ flip,orient _ _ (by omega) hv hu]
    have m := Int.le_natAbs (a := -(u-v)); rw [Int.natAbs_neg] at m
    omega

theorem sum_perimeters (c : Chain g) (M : Nat) (cap : ∀f,(heightAt c f).toNat≤M) (es : List (Edge g)) :
    sumZ (List.range M) (fun i => perimeter (layers (heightAt c) (support c) i) es) ≤
      sumZ es (fun e => ((evaluation c (delta e)).natAbs:Int)) := by
  unfold perimeter
  rw [sumZ_swap]
  apply sumZ_le
  intro e _
  simp only [boundary,layer_mark,chain_coordinate]
  exact scalar_coarea _ _ M (cap _) (cap _)

private theorem signed_coordinate_bound (es : List (Edge g)) (nd : es.Nodup) (arcs : List (Arc g)) :
    sumZ es (fun e => ((sumZ arcs (arcEval (delta e))).natAbs:Int))≤(arcs.length:Int) := by
  induction arcs with
  | nil => simp [sumZ_const]
  | cons a arcs ih =>
    have triangle (e : Edge g) (_ : e∈es) :
        ((sumZ (a::arcs) (arcEval (delta e))).natAbs:Int)≤
        delta a.1 e+((sumZ arcs (arcEval (delta e))).natAbs:Int) := by
      have h := Int.natAbs_add_le (arcEval (delta e) a) (sumZ arcs (arcEval (delta e)))
      have eabs : ((arcEval (delta e) a).natAbs:Int)=delta a.1 e := by
        unfold arcEval
        by_cases same : e=a.1 <;> cases a.2 <;> simp [delta,same,Ne.symm]
      rw [sumZ_cons]; omega
    have h := sumZ_le es triangle
    rw [sumZ_add,delta_total es nd] at h
    split at h <;> simp at * <;> omega

private theorem upper_height (c : Chain g) : ∃M,∀f,(heightAt c f).toNat≤M := by
  let sizes := (support c).map (fun f => (heightAt c f).toNat)
  refine ⟨sizes.sum,fun f => ?_⟩
  by_cases inside : f∈support c
  · exact WellNestedWordProblem.ThreeTree.Grammar.nsum_member (support c) (fun v => (heightAt c v).toNat) inside
  · simp [no_height inside]

theorem word_upper_of_face {g : Nat} (pos : 0<g) (r : Point) (nonneg : 0≤r.cost)
    (face : FaceUpper g r) : Upper (spectrumSet g) r := by
  rintro p ⟨w,hw,len,area⟩
  obtain ⟨c,sz,eval⟩ := fills_null hw (origin g) pos
  let fs := support c
  let es := edgeList fs
  have nd := unique_nodup (fs.flatMap (fun f => (walk f (relator g)).map Prod.fst))
  change es.Nodup at nd
  obtain ⟨M,cap⟩ := upper_height c
  let L := layers (heightAt c) fs
  have each (i : Nat) (_ : i∈List.range M) : ((L i).length:Int)*(r.len:Int)≤r.cost*perimeter (L i) es := by
    have incl (v : Vertex g) (hv : v∈L i) : v∈fs := (List.mem_filter.mp hv).1
    exact face _ (List.Pairwise.filter _ (unique_nodup _)) es nd (fun v hv => edges_cover fs v (incl v hv))
  have added := sumZ_le (List.range M) each
  rw [sumZ_mul_right,sumZ_mul] at added
  have lower := Int.mul_le_mul_of_nonneg_right (sum_layer_sizes c M (fun _ _ => cap _)) (show 0≤(r.len:Int) by omega)
  have h := sum_perimeters c M cap es
  have bound := signed_coordinate_bound es nd (walk (origin g) w)
  have matchEdges (e : Edge g) (_ : e∈es) : ((evaluation c (delta e)).natAbs:Int)=
      ((sumZ (walk (origin g) w) (arcEval (delta e))).natAbs:Int) := by rw [←eval]; rfl
  rw [sumZ_eq _ matchEdges] at h
  rw [walk_length,len] at bound
  have fin := Int.mul_le_mul_of_nonneg_left (Int.le_trans h bound) nonneg
  rw [sz,area] at lower
  exact Int.le_trans lower (Int.le_trans added fin)

end WellNestedWordProblem.SurfaceMCFG.Cells
