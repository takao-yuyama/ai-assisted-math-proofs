import HeadSimulation

/-! A finite set of requests suffices even when some symbols have infinitely
many possible middle values. Candidates are collected once, followed by
intersection with each actual success set. -/

namespace TreeAdjoiningLanguages.HeadResources

open MullerSchupp.HeadSimulation

variable {G N T Q : Type}

structure Input (N G : Type) where
  names : List N
  allNames : ∀ A, A ∈ names
  one : G
  middle : N → G → Prop
  smallGaps : N → List G
  result : N → G → G
  finiteComponents : N → List G
  terminals : List G

def simple (data : Input N G) : List G := data.names.flatMap data.smallGaps

def candidates (data : Input N G) : List G :=
  data.one :: (simple data ++ data.names.flatMap (fun C => (simple data).map (data.result C)))

noncomputable def requests (data : Input N G) (A : N) : List G := by
  classical
  exact (candidates data).filter fun t => decide (data.middle A t)

def atoms (data : Input N G) : List G :=
  candidates data ++ data.terminals ++ data.names.flatMap data.finiteComponents ++
    data.names.flatMap (fun A => (candidates data).map (data.result A))

@[simp] theorem requests_iff (data : Input N G) (A : N) (t : G) :
    t ∈ requests data A ↔ t ∈ candidates data ∧ data.middle A t := by
  classical
  simp [requests]

theorem one_requested (data : Input N G) {A : N} (real : data.middle A data.one) :
    data.one ∈ requests data A := (requests_iff ..).mpr ⟨by simp [candidates], real⟩

theorem request_known {data : Input N G} {A : N} {t : G} (req : t ∈ requests data A) :
    t ∈ atoms data := by simp [atoms, ((requests_iff ..).mp req).1]

theorem result_known {data : Input N G} {A : N} {t : G} (req : t ∈ requests data A) :
    data.result A t ∈ atoms data := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨A, data.allNames A, List.mem_map.mpr ⟨_, ((requests_iff ..).mp req).1, rfl⟩⟩

theorem component_known (data : Input N G) {A : N} {c : G} (h : c ∈ data.finiteComponents A) :
    c ∈ atoms data := by
  have : c ∈ data.names.flatMap data.finiteComponents := List.mem_flatMap.mpr ⟨A, data.allNames A, h⟩
  simp [atoms, this]

theorem terminal_known (data : Input N G) {c : G} (h : c ∈ data.terminals) : c ∈ atoms data := by
  simp [atoms, h]

theorem one_known (data : Input N G) : data.one ∈ atoms data := by simp [atoms, candidates]

theorem carry {data : Input N G} {A C : N} {t : G} (req : t ∈ requests data A)
    (real : data.middle C t) : t ∈ requests data C := (requests_iff ..).mpr ⟨((requests_iff ..).mp req).1, real⟩

theorem wrapping {data : Input N G} {A B C : N} {t : G} (req : t ∈ requests data A)
    (bounded : ∀ x, data.middle A x → x ∈ data.smallGaps A)
    (realInner : data.middle C t) (realOuter : data.middle B (data.result C t)) :
    t ∈ requests data C ∧ data.result C t ∈ requests data B := by
  refine ⟨carry req realInner, (requests_iff ..).mpr ⟨?_, realOuter⟩⟩
  have inSimple : t ∈ simple data := List.mem_flatMap.mpr
    ⟨A, data.allNames A, bounded t ((requests_iff ..).mp req).2⟩
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨C, data.allNames C, List.mem_map.mpr ⟨_, inSimple, rfl⟩⟩))

/-- These are exactly the resource and propagation conditions used by the
three finite-gap clauses of Certificates; there is no recursive saturation. -/
noncomputable def plan (data : Input N G) (mode : N → Mode Q) : Plan N G Q where
  mode := mode
  gaps := requests data
  result := data.result

end TreeAdjoiningLanguages.HeadResources
