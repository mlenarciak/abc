import Lean
import IntegerABC

/- Program to record direct project dependencies and their frontier along
   proof terms of four endpoints of IntegerABC. External terminators are
   library declarations. No theorem is admitted here. -/

open Lean

def externalModule (n : Name) : Bool :=
  ["Lean", "Std", "Init", "Mathlib", "Qq", "Aesop", "Batteries", "Plausible",
    "ImportGraph", "ProofWidgets", "LeanSearchClient"].contains (n.getRoot.toString)

def emitDeps (env : Environment) (h : IO.FS.Handle) (start : Array Name) : Elab.Command.CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut todo : Array Name := start
  let mods := env.header.moduleNames
  while !todo.isEmpty do
    let d := todo.back!
    todo := todo.pop
    if seen.contains d then continue
    seen := seen.insert d
    let some j := env.getModuleIdxFor? d | throwError s!"missing module for {d}"
    let m := mods[j.toNat]!
    let some ci := env.checked.get.find? d | throwError s!"missing body {d} in {m}"
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    if kind == "axiom" && !externalModule m then throwError s!"missing private theorem {d} in {m}"
    let lines := match ← findDeclarationRanges? d with
      | some r => s!"{r.selectionRange.pos.line}-{r.range.endPos.line}"
      | none => "-"
    h.putStrLn s!"{m}\t{d}\t{kind}\t{lines}"
    if externalModule m then continue
    let deps := ci.getUsedConstantsAsSet
    for x in deps do
      h.putStrLn s!"edge\t{d}\t{x}"
      if !seen.contains x then todo := todo.push x

run_cmd do
  let env := (← getEnv).setExporting false
  let h ← IO.FS.Handle.mk "roots.tsv" .write
  emitDeps env h #[
    `IntegerABC.integer_abc,
    `IntegerABC.classicalABCInt,
    `IntegerABC.integer_abc_power,
    `ABCHeight.Direct.positive]
  h.flush
