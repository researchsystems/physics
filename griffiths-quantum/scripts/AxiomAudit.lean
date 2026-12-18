import GriffithsQuantum
/-!
Axiom audit: every declaration in the `Griffiths` and `Quantum` namespaces may
depend only on the three standard axioms `propext`, `Classical.choice`,
`Quot.sound`. Run with `lake env lean scripts/AxiomAudit.lean`.
-/
open Lean Elab Command

elab "#audit_axioms" : command => do
  let env ← getEnv
  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count : Nat := 0
  for (n, _) in env.constants.toList do
    if (`Griffiths).isPrefixOf n || (`Quantum).isPrefixOf n then
      if n.isInternal then continue
      count := count + 1
      let axs ← liftCoreM <| Lean.collectAxioms n
      for a in axs do
        unless ok.contains a do bad := bad.push (n, a)
  if bad.isEmpty then
    logInfo m!"axiom audit OK: {count} declarations, only standard axioms"
  else
    logError m!"axiom audit FAILED ({bad.size}): {bad.toList.take 100}"

#audit_axioms
