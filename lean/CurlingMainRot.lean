
open Curling in
def main (args : List String) : IO Unit := do
  match args with
  | ["rot", a, b] =>
    for m in [a.toNat!:b.toNat!+1] do
      match rotTop 3000 m with
      | some (r, d) => IO.println s!"M={m} rotten={r} doubly={d}"
      | none => IO.println s!"M={m} FAILED"
  | ["rotchunk", m, d, i0, i1] =>
    let m := m.toNat!; let d := d.toNat!
    for idx in [i0.toNat!:i1.toNat!] do
      let T0 := (List.range d).map (fun j => 2 + ((idx >>> j) % 2))
      match rotSearch 3000 (m - d) T0 with
      | some (r, dd) => IO.println s!"{idx} {r} {dd}"
      | none => IO.println s!"{idx} none"
  | _ => IO.println "usage"
