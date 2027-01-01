import Examples

/-! Starting from the two entry points, traverse every imported project module, including private and auto-generated declarations. -/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut state : CollectAxioms.State := {}
  let mut total := 0
  let mut thms := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`GeneralConic).isPrefixOf mod || (`Examples).isPrefixOf mod do continue
    for info in data.constants do
      if info.isAxiom then
        throwError "Unapproved postulate {info.name} in {mod}"
      -- The compiler also generates runtime code outside the kernel proofs; all theorems and private proofs are still checked.
      if info.isUnsafe && info.name.isInternal then continue
      total := total + 1
      if info.isTheorem then thms := thms + 1
      -- Reuse Lean's built-in dependency collector; declarations share dependencies already traversed.
      let (_, next) := ((CollectAxioms.collect info.name).run env).run state
      for ax in next.axioms do
        unless allowed.contains ax do
          throwError "Unapproved dependency {ax} in {info.name} ({mod})"
      state := next
  if thms == 0 then throwError "No project theorems found"
  logInfo m!"Audited {total} declarations, {thms} of them theorems. Axioms used: {state.axioms}"
