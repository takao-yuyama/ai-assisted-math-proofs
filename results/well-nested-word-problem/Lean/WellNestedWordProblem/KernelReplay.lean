import LeanChecker

open Lean

/-- Collect the types and bodies needed by a declaration, including
the rest of each required inductive block. -/
partial def proofClosure (env : Environment) (todo : List Name)
    (collected : Std.HashMap Name ConstantInfo := {}) : IO (Std.HashMap Name ConstantInfo) := do
  match todo with
  | [] => pure collected
  | n :: rest =>
    if collected.contains n then
      proofClosure env rest collected
    else
      let some info := env.find? n | throw <| IO.userError s!"Missing declaration {n}"
      let structuralDeps := match info with
        | .inductInfo info => info.all
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all
        | .quotInfo _ => [`Eq]
        | _ => []
      let mut next := structuralDeps ++ rest
      for dep in info.getUsedConstantsAsSet do
        next := dep :: next
      proofClosure env next (collected.insert n info)

unsafe def replayProofClosure (mod : Name) (targets : List Name) : IO Unit :=
  Lean.withImportModules #[{module := mod}] {} fun env => do
    let constants ← proofClosure env targets
    let mut axioms := #[]
    for (name, info) in constants.toList do
      match info with
      | .axiomInfo _ =>
        unless #[`propext, `Classical.choice, `Quot.sound].contains name do
          throw <| IO.userError s!"Unapproved axiom {name} in the proof closure"
        axioms := axioms.push name
      | _ =>
        if info.isUnsafe || info.isPartial then
          throw <| IO.userError s!"Cannot replay unsafe or partial declaration {name}"
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay constants
    for n in targets do
      unless (checked.find? n).isSome do
        throw <| IO.userError s!"Replay did not generate {n}"
    IO.println s!"Fresh kernel replay succeeded for {mod}'s proof closure ({constants.size} declarations; axioms {axioms})."

#eval! replayProofClosure `WellNestedWordProblem.Main
  [`WellNestedWordProblem.hasWellNestedWordProblem_iff_exists_finiteIndex_and_isFreeGroup]
