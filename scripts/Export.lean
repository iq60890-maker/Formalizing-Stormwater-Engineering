/-
Exports every declaration of the StormwaterLean library to JSON, for the theorem
network diagrams, the axiom audit and (later) the website.

Run from the repository root, after `lake build`:

    lake env lean --run scripts/Export.lean build/decls.json

For each user-written declaration it records: name, kind (def/theorem), module,
source line, docstring, the project declarations it uses, and the axioms it
depends on. The script exits with an error if any declaration depends on an axiom
other than `propext`, `Classical.choice`, `Quot.sound` (so `sorryAx` fails it).
-/
import Lean
open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Module of a constant, if it lives in the `StormwaterLean` library. -/
def projectModule? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let mod ← env.header.moduleNames[idx.toNat]?
  if (`StormwaterLean).isPrefixOf mod then some mod else none

/-- Walk up the name until we reach a user-written declaration
(maps `NRCS.S.eq_1` or `NRCS.foo._proof_1` to `NRCS.S` / `NRCS.foo`). -/
partial def userRoot? (users : NameSet) (n : Name) : Option Name :=
  if users.contains n then some n
  else match n with
    | .anonymous => none
    | _ => userRoot? users n.getPrefix

/-- Project declarations used by `n`, looking through auxiliary constants. -/
partial def projectDeps (env : Environment) (users : NameSet) (self : Name) : NameSet := Id.run do
  let mut out : NameSet := {}
  let mut seen : NameSet := {}
  let mut todo : List Name := [self]
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | continue
    for d in ci.getUsedConstantsAsSet do
      if (projectModule? env d).isNone then continue
      match userRoot? users d with
      | some r =>
        if r != self then out := out.insert r
        -- look inside auxiliary constants (equation lemmas, `_proof_n`), not real decls
        if r != d then todo := d :: todo
      | none => todo := d :: todo
  return out

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | _ => "other"

def run (outPath : System.FilePath) : CoreM UInt32 := do
  let env ← getEnv
  -- user-written declarations: in the library and with a source range
  let mut users : Array (Name × Name × DeclarationRanges) := #[]
  for (n, _) in env.constants.toList do
    let some mod := projectModule? env n | continue
    if n.isInternal then continue
    let some rng ← findDeclarationRanges? n | continue
    users := users.push (n, mod, rng)
  users := users.qsort (fun a b => a.2.1.toString < b.2.1.toString ||
    (a.2.1 == b.2.1 && a.2.2.range.pos.line < b.2.2.range.pos.line))
  let userSet : NameSet := users.foldl (fun s (n, _, _) => s.insert n) {}
  let mut entries : Array Json := #[]
  let mut bad : Array String := #[]
  for (n, mod, rng) in users do
    let ci := (env.find? n).get!
    let axs ← collectAxioms n
    let extra := axs.filter (fun a => !allowedAxioms.contains a)
    unless extra.isEmpty do
      bad := bad.push s!"{n}: {extra.toList}"
    let doc ← findDocString? env n
    let deps := (projectDeps env userSet n).toList.map (·.toString) |>.toArray.qsort (· < ·)
    entries := entries.push <| Json.mkObj [
      ("name", toJson n.toString),
      ("kind", toJson (kindOf ci)),
      ("module", toJson mod.toString),
      ("line", toJson rng.range.pos.line),
      ("doc", toJson doc),
      ("deps", toJson deps),
      ("axioms", toJson (axs.map (·.toString)))]
  let out := Json.mkObj [
    ("allowedAxioms", toJson (allowedAxioms.map (·.toString))),
    ("declarations", Json.arr entries)]
  if let some dir := outPath.parent then IO.FS.createDirAll dir
  IO.FS.writeFile outPath (out.pretty ++ "\n")
  IO.println s!"Exported {entries.size} declarations to {outPath}"
  if bad.isEmpty then
    IO.println "Axiom audit passed: only propext, Classical.choice, Quot.sound."
    return 0
  else
    IO.eprintln "Axiom audit FAILED:"
    for b in bad do IO.eprintln s!"  {b}"
    return 1

unsafe def main (args : List String) : IO UInt32 := do
  let outPath : System.FilePath := args.headD "build/decls.json"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `StormwaterLean }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<export>", fileMap := default }
  let (code, _) ← (run outPath).toIO ctx { env }
  return code
