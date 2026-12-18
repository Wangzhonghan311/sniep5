module
import Lean
open Lean

-- Audit only. Traverse the checked declarations without adding any proof.
public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Persistent.Main, importAll := true}] {}
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[`Persistent.sniep5]
  let mut count := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot != `Persistent && m.getRoot != `Sniep5 then continue
    let some c := env.checked.get.find? n | throw (IO.userError s!"missing {n}")
    IO.println s!"{m} {n}"
    count := count + 1
    todo := todo ++ c.type.getUsedConstants
    match c with
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
  if count < 100 then throw (IO.userError s!"incomplete dependency trace {count}")
  for n in [`Persistent.criterion_iff, `Persistent.Weighted.degree98, `Persistent.Change.degree45,
      `Persistent.pair45, `Persistent.reflection16, `Persistent.lift, `Persistent.sparse] do
    unless seen.contains n do throw (IO.userError s!"missing {n}")
  for n in [`Sniep5.Sniep5Criterion, `Sniep5.BranchCCondition, `Sniep5.BranchRCondition,
      `Sniep5.AdmissiblePair] do
    if seen.contains n then throw (IO.userError s!"unexpected {n}")
