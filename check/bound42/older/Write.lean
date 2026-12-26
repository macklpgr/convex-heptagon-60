import GenM
import GenA
import GenT

/-!
Writes one of the eleven older formulas behind the bound 42 as a DIMACS file.

    write11 NAME FILE      one formula
    write11 list           the eleven names

The formulas are those of the Lean definitions in this folder. This file only gives them names and adds the header.
They are eleven of the 62 formulas in the folder for "Every 65 points contain a convex heptagon".
-/

open Sym

abbrev Writer := System.FilePath → IO (Nat × Nat)

def table : List (String × Writer) :=
  [("T24", exportCNF GenT.blocks),
   ("Y0_12", exportCNF (GenA.blocks ⟨false, 12⟩))] ++
  ((upto 3 12).map fun h => (s!"S23_{h}", exportCNF (GenM.blocks ⟨.S, 23, h⟩)))

/-- The clauses go to a second file first, because the header needs their number. -/
def write (w : Writer) (file : String) : IO Unit := do
  let body : System.FilePath := file ++ ".body"
  let (vars, clauses) ← w body
  let out ← IO.FS.Handle.mk file .write
  out.putStr s!"p cnf {vars} {clauses}\n"
  let inp ← IO.FS.Handle.mk body .read
  repeat
    let b ← inp.read 4194304
    if b.isEmpty then break
    out.write b
  IO.FS.removeFile body

def main : List String → IO UInt32
  | ["list"] => do
    for (n, _) in table do IO.println n
    return 0
  | [name, file] => do
    match table.lookup name with
    | some w => write w file; return 0
    | none => IO.eprintln s!"unknown formula {name}"; return 1
  | _ => do IO.eprintln "usage: write11 NAME FILE | write11 list"; return 2
