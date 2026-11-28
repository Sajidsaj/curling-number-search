
open Curling in
def showBits (T : List Nat) : String := String.mk (T.map (fun x => Char.ofNat (48 + x)))

open Curling in
def main (args : List String) : IO Unit := do
  match args with
  | ["search", a, b] =>
    for n in [a.toNat!:b.toNat!+1] do
      match searchTopF 3000 (n - 1) with
      | some (m, nodes) => IO.println s!"n={n} Omega={m} nodes={nodes}"
      | none => IO.println s!"n={n} FAILED"
  | ["stdin"] =>
    let stdin ← IO.getStdin
    let mut line ← stdin.getLine
    while line != "" do
      let parts := (line.trim.splitOn " ")
      match parts with
      | [ts, bs] =>
        let T := ts.toList.map (fun ch => ch.toNat - 48)
        match trajF 3000 bs.toNat! T.toArray with
        | some (t, d2, d3) => IO.println s!"{ts} {bs} {t} {d2} {d3}"
        | none => IO.println s!"{ts} {bs} none"
      | _ => pure ()
      line ← stdin.getLine
  | ["sub"] =>
    let stdin ← IO.getStdin
    let mut line ← stdin.getLine
    while line != "" do
      let parts := (line.trim.splitOn " ")
      match parts with
      | [ts, bs] =>
        let T := ts.toList.map (fun ch => ch.toNat - 48)
        match searchF 3000 bs.toNat! T with
        | some (m, nodes) => IO.println s!"{ts} {bs} {m} {nodes}"
        | none => IO.println s!"{ts} {bs} none"
      | _ => pure ()
      line ← stdin.getLine
  | ["chunk", n, d, i0, i1] =>
    let n := n.toNat!; let d := d.toNat!
    for idx in [i0.toNat!:i1.toNat!] do
      let T0 := (List.range d).map (fun j => 2 + ((idx >>> j) % 2))
      match searchF 3000 (n - d) T0 with
      | some (m, nodes) => IO.println s!"{idx} {m} {nodes}"
      | none => IO.println s!"{idx} none"
  | _ => IO.println "usage"
