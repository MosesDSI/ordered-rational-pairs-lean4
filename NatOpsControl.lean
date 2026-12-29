/-! Positive control for zero_axiom_natops.py: must flag written Nat subtraction (`HSub.hSub`).
Excluded from `defaultTargets` so it never enters OrderedRationalPairs. -/

namespace NatOpsControl

def sampleNatSub (a b : Nat) : Nat := a - b

end NatOpsControl
