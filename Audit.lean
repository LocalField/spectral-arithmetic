import SpectralArithmetic

/-! # Axiom audit

Every declaration of this library may depend only on `propext`, `Classical.choice` and `Quot.sound`.
Run `lake env lean Audit.lean`: it prints the counts, or fails and names each offender. -/

open Lean Elab Command

run_cmd liftTermElabM do
  let env ← getEnv
  let std := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut thms := 0
  let mut others := 0
  let mut bad : Array MessageData := #[]
  for i in [0:env.header.moduleNames.size] do
    unless (`SpectralArithmetic).isPrefixOf env.header.moduleNames[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      let some info := env.find? n | continue
      if info matches .thmInfo _ then thms := thms + 1 else others := others + 1
      let extra := (← collectAxioms n).filter (!std.contains ·)
      unless extra.isEmpty do bad := bad.push m!"{n}: {extra}"
  unless bad.isEmpty do throwError "non-standard axioms:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"{thms} theorems and {others} other declarations, standard axioms only"
