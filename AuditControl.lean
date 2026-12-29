import Lean
/-! Positive control for AuditOrderedPairs.lean: the same `collectAxioms` call must report axioms on
constants known to use them. Run: `lake env lean AuditControl.lean`. -/
open Lean in
#eval show CoreM Unit from do
  for n in [`Classical.em, `funext, `Nat.add_right_cancel] do
    let axs ← collectAxioms n
    IO.println s!"control {n}: {axs}"
