#!/usr/bin/env bash
set -eu
# Run after lake build in the directory containing lakefile.toml.
lake env lean --stdin <<'LEAN'
import SchoenbergStarter
import audit
import Lean.Util.CollectAxioms
open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut forbidden : Array Name := #[]
  let modules := env.header.moduleNames
  for idx in [:modules.size] do
    let m := modules[idx]!
    unless [`SchoenbergStarter, `PolynomialGeometry, `audit].any (fun top => top.isPrefixOf m) do
      continue
    for n in env.header.moduleData[idx]!.constNames do
      match getOriginalConstKind? env n with
      | some .axiom => forbidden := forbidden.push n
      | some .thm => names := names.push n
      | _ => pure ()
  unless forbidden.isEmpty do throwError "Project axioms: {forbidden}"
  if names.isEmpty then throwError "No project theorem declarations were found"
  let state := (((names.forM CollectAxioms.collect).run env).run {}).2
  let expected := [`propext, `Classical.choice, `Quot.sound]
  unless expected.all state.axioms.contains && state.axioms.all expected.contains do
    throwError "Unexpected theorem-closure axioms: {state.axioms}"
  logInfo m!"{names.size} compiled theorem declarations (including compiler-generated and private theorems); axioms: {state.axioms}"
LEAN
