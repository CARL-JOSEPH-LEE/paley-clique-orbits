import Effective
import FiniteParity
import Taylor
import Arithmetic
import Incidence
import Branch
import ThirdPeak
import ConsecutiveIntegralSizes

/-!
Run with `lake env lean Audit.lean` after `lake build`.
Inspect the transitive axiom dependencies of all theorem declarations
(including private and generated ones) in the local library.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut mods : NameSet := {}
  for (n, ci) in env.constants do
    unless ci.isTheorem do continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`Conjectures.ArxivProblems).isPrefixOf m ||
        [`Branch, `ThirdPeak, `ConsecutiveIntegralSizes, `Taylor, `Orders, `Arithmetic, `Incidence, `FiniteParity, `Effective].contains m do continue
    mods := mods.insert m
    decls := decls.push n
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  for n in decls do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
      found := found.insert ax
  unless mods.toList.length == 74 do throwError "Unexpected module count: {mods.toList}"
  logInfo m!"Checked {decls.size} theorems in {mods.toList.length} modules. Axioms: {found.toList}"

#print axioms Conjectures.ArxivProblems.PaleyCliqueOrbits
#print axioms Conjectures.ArxivProblems.PaleyPrimeOrbits
#print axioms Conjectures.ArxivProblems.HyperellipticHeight
#print axioms Conjectures.ArxivProblems.PaleyThirdSpectrum
#print axioms Conjectures.ArxivProblems.ConsecutiveIntegralSizes
#print axioms PaleyIV.endpoint
#print axioms BranchApplication.rigid_bound
#print axioms ThirdPeak.certificate
#print axioms Taylor.one_orbit
#print axioms PaleySizes.gap
#print axioms PaleySizes.spectrum
#print axioms PaleySizes.consecutive
#print axioms PaleySizes.top_two
#print axioms PaleySizes.neighbours
#print axioms PaleySizes.Parity.obstruction
#print axioms PaleyIncidence.multiplicity
#print axioms PaleySizes.Parity.interpolation
#print axioms PaleySizes.Parity.no_successor
#print axioms PaleySizes.Parity.third
#print axioms EffectiveSizes.adjacent
#print axioms EffectiveSizes.lift_iff
#print axioms EffectiveSizes.point_sets
