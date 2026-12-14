/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Sebastian Ullrich

Modified from Lean 4.34.1's LeanChecker.lean for the proof of four
exponentials. Select the imports visible during compilation of a module.
Read every data part of the target itself, including its private proofs.
Use the same Lean.Kernel.Environment.replay without changing the kernel.
-/
import Lean

open Lean

private unsafe def replayModule (name : Name) : IO Unit := do
  let file ← findOLean name
  let parts ← readModuleDataParts #[
    file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
  let some (mod, _) := parts[0]? |
    throw <| IO.userError s!"No module data for {name}"
  unless mod.isModule do
    throw <| IO.userError s!"Expected the Lean module system for {name}"
  let (_, state) ← importModulesCore mod.imports (globalLevel := .exported) |>.run
  let env ← finalizeImport state mod.imports {} 0 false false (level := .exported)
  let some (target, _) := parts[2]? |
    throw <| IO.userError s!"Expected private proof data for {name}"
  unless target.constNames.size == target.constants.size do
    throw <| IO.userError s!"Inconsistent constant table for {name}"
  let mut decls := {}
  for key in target.constNames, info in target.constants do
    unless key == info.name do
      throw <| IO.userError s!"Incorrect declaration name {key}"
    decls := decls.insert key info
  discard <| env.toKernelEnv.replay decls
  env.freeRegions

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if args.isEmpty then
    throw <| IO.userError "Supply explicit module names"
  for arg in args do
    IO.println s!"Checking {arg}"
    (← IO.getStdout).flush
    replayModule arg.toName
    IO.println s!"Replayed {arg}"
    (← IO.getStdout).flush
  return 0
