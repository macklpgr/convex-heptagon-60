module

public import Heptagon.Cnf.Basic

/-!
# The formula with one block of variables for each label (`own70.cpp`)

For sets of `n` points in a line order with signs on triples, without a cap of `ca + 2` points, without a cup of `cb + 2` points, and without a cap and a
cup with common ends and nine points together. The idea of variables for labels instead of points is Jiho Lee's (erdos-szekeres-lean, ETV7SAT20261113).

The label of a point `y` is a list `f₁ ≥ f₂ ≥ … ≥ f_ca` of numbers `≤ cb`: `f_a` is the largest number of edges of a cup that ends with some edge `x, y` such that
a cap with at least `a` edges ends with `x, y` too (0 if there is none). Different points have different labels, so a point is named by its label.

`Cf.base` is the list of all clauses. It has the clauses of `own70.cpp` with any of its options for the four-point rule (the file with `SIG0` leaves
out the clauses `slopeC` and `fourC`). `Cf.units X`: the unit clauses of the piece `X`, where `X` are the labels of the last points, the very last first.
`Cf.pieces`: the pieces with three last points, one of each pair that is exchanged by swapping cups and caps. `Cf.Closed X`: the piece `X` is refuted by one run, or all
its children are.
-/

@[expose] public section

namespace Heptagon.Own

open Heptagon.Cnf

/-- A label `f₁ ≥ f₂ ≥ …`. -/
abbrev St := List ℕ

namespace St

/-- `f_a`, for `a ≥ 1`. -/
def h (s : St) (a : ℕ) : ℕ := s.getD (a - 1) 0

/-- Number of `a` with `f_a > 0`. -/
def width (s : St) : ℕ := s.countP (0 < ·)

/-- The label lies in the label `t`. -/
def le (s t : St) : Bool := (List.range s.length).all fun i => Nat.ble (s.getD i 0) (t.getD i 0)

/-- A number for each label, increasing in the order of the program: first the sum, then the entries. -/
def code (s : St) : ℕ := s.foldl (fun r x => 8 * r + x) s.sum

/-- The label with cups and caps exchanged. -/
def tr (cb : ℕ) (s : St) : St := (List.range cb).map fun b => s.countP (b < ·)

end St

/-- Decreasing lists of `k` numbers `≤ m`. -/
def desc : ℕ → ℕ → List St
  | 0, _ => [[]]
  | k + 1, m => (List.range (m + 1)).flatMap fun x => (desc k x).map (x :: ·)

/-- The class: `ca`, `cb` as above, `n` points, and at most `row` points in each of the four rows (no such clauses if `none`). -/
structure Cf where
  ca : ℕ
  cb : ℕ
  n : ℕ
  row : Option ℕ

/-- The names of the variables. -/
inductive Va
  /-- some point has the label `s` -/
  | occ (s : St)
  /-- the point with label `s` is before the point with label `t` -/
  | lt (s t : St)
  /-- a chain of colour `u` (`true`: cup) with at least `k` edges ends with the edge `s, t` -/
  | inc (u : Bool) (s t : St) (k : ℕ)
  /-- the edge `s, t` has the corner `(a, f_a)` of `t` -/
  | cor (s t : St) (a : ℕ)
  /-- the triple is a cup; the names are sorted by `code` -/
  | sg (x y z : St)
  /-- a chain of colour `u` with `m` points starts at `x` and has the last edge `y, z` -/
  | ch (u : Bool) (m : ℕ) (x y z : St)
  /-- a cup with `m` points goes from `s` to `t` -/
  | cupTo (m : ℕ) (s t : St)
  /-- at least `j` of the first `i` literals of the list number `r` are true -/
  | cnt (r i j : ℕ)
  deriving DecidableEq, Repr

abbrev Li := Lit Va
abbrev Cl := List Li

/-- The literal for `true`, its opposite for `false`. -/
def colL (u : Bool) (x : Li) : Li := if u then x else x.not

def isFalse : Li → Bool
  | .ff => true
  | _ => false

/-- The sign of three labels in any order. -/
def sgL (i j k : St) : Li :=
  if i.code < j.code then
    if j.code < k.code then .pos (.sg i j k) else if i.code < k.code then .pos (.sg i k j) else .pos (.sg k i j)
  else
    if i.code < k.code then .pos (.sg j i k) else if j.code < k.code then .pos (.sg j k i) else .pos (.sg k j i)

namespace Cf

variable (C : Cf)

/-- All labels, sorted by `code`. -/
def states : List St := (List.range (C.ca * C.cb + 1)).flatMap fun q => (desc C.ca C.cb).filter fun s => s.sum == q

/-- The pairs (edges of a longest cap, edges of a longest cup) that the edge `s, t` may have. -/
def cells (s t : St) : List (ℕ × ℕ) :=
  (List.range C.ca).flatMap fun a => ((List.range C.cb).filter fun b =>
    Nat.ble a s.width && Nat.ble b (s.h 1) && Nat.blt b (t.h (a + 1)) && Nat.ble (s.h (a + 1)) b).map fun b => (a + 1, b + 1)

/-- The point `s` may be before the point `t`. -/
def fe (s t : St) : Bool := !(C.cells s t).isEmpty

/-- The rank of colour `u` in a pair. -/
def part (u : Bool) (c : ℕ × ℕ) : ℕ := if u then c.2 else c.1

def mx (u : Bool) (s t : St) : ℕ := ((C.cells s t).map (part u)).foldr max 0
def mn (u : Bool) (s t : St) : ℕ := ((C.cells s t).map (part u)).foldr min 99

/-- `P[s][t]`. -/
def ltL (s t : St) : Li := if C.fe s t then .pos (.lt s t) else .ff

/-- `cu(s,t,k)` for `u = true`, `ca(s,t,k)` for `u = false`; `k ≥ 1`. -/
def rkL (u : Bool) (s t : St) (k : ℕ) : Li :=
  if C.fe s t && Nat.ble k (C.mx u s t) then (if Nat.ble k (C.mn u s t) then .pos (.lt s t) else .pos (.inc u s t k)) else .ff

/-- Bound of the ranks of colour `u`. -/
def top (u : Bool) : ℕ := if u then C.cb else C.ca

/-- Order. -/
def orderC (s t : St) : List Cl :=
  if s = t then [] else
  [[(C.ltL s t).not, .pos (.occ s)], [(C.ltL s t).not, .pos (.occ t)], [(C.ltL s t).not, (C.ltL t s).not],
    [.neg (.occ s), .neg (.occ t), C.ltL s t, C.ltL t s]] ++
  if C.fe s t then (C.states.filter (C.fe t)).map fun r => [(C.ltL s t).not, (C.ltL t r).not, C.ltL s r] else []

/-- The pair of the edge `s, t` lies in the label `t` and not in the label `s`. -/
def labelC (s t : St) : List Cl :=
  if C.fe s t then
    ([true, false].flatMap fun u => (List.range (C.top u)).map fun k => [(C.rkL u s t (k + 2)).not, C.rkL u s t (k + 1)]) ++
    (List.range C.ca).flatMap fun a =>
      [(C.rkL false s t (a + 1)).not, (C.rkL true s t (t.h (a + 1) + 1)).not] ::
      if 0 < s.h (a + 1) then [[(C.ltL s t).not, C.rkL false s t (a + 2), C.rkL true s t (s.h (a + 1) + 1)]] else []
  else []

/-- Every corner of the label `t` is the pair of some edge into `t`. -/
def cornerC (t : St) : List Cl :=
  (List.range C.ca).flatMap fun a =>
    if t.h (a + 1) = 0 ∨ (a + 1 < C.ca ∧ t.h (a + 2) = t.h (a + 1)) then [] else
    let S := C.states.filter fun s => !isFalse (C.rkL false s t (a + 1)) && !isFalse (C.rkL true s t (t.h (a + 1)))
    (.neg (.occ t) :: S.map fun s => .pos (.cor s t (a + 1))) ::
      S.flatMap fun s => [[.neg (.cor s t (a + 1)), C.rkL false s t (a + 1)], [.neg (.cor s t (a + 1)), C.rkL true s t (t.h (a + 1))]]

/-- The labels of the first two points. -/
def zero : St := List.replicate C.ca 0
def one : St := 1 :: List.replicate (C.ca - 1) 0

/-- A turn `x, y, z` of colour `u` makes the chain longer. -/
def growC (x y z : St) : List Cl :=
  [true, false].flatMap fun u => (List.range (C.top u)).map fun k =>
    [(colL u (sgL x y z)).not, (C.rkL u x y (k + 1)).not, (C.ltL y z).not, C.rkL u y z (k + 2)]

/-- Slope order; needs the four-point rule. Not in the file with `SIG0`. -/
def slopeC (x y z : St) : List Cl :=
  [true, false].flatMap fun u => (List.range (C.top u)).flatMap fun k =>
    [[(colL u (sgL x y z)).not, (C.rkL u x y (k + 1)).not, (C.ltL y z).not, C.rkL u x z (k + 1)],
      [colL u (sgL x y z), (C.rkL u x z (k + 1)).not, (C.ltL x y).not, (C.ltL y z).not, C.rkL u x y (k + 1)]]

/-- Numbers of points (cap, cup) of a convex heptagon. -/
def gons : List (ℕ × ℕ) := [(4, 5), (5, 4)].filter fun p => Nat.ble p.1 (C.ca + 1) && Nat.ble p.2 (C.cb + 1)

/-- Chains with 4 and 5 points that end with the edge `y, z`. -/
def chainC (x y z : St) : List Cl :=
  ([true, false].flatMap fun u => [4, 5].map fun m => [.neg (.ch u m x y z), C.rkL u y z (m - 1)]) ++
  C.gons.flatMap fun p => [[.neg (.ch true p.2 x y z), .pos (.cupTo p.2 x z)], [.neg (.ch false p.1 x y z), .neg (.cupTo p.2 x z)]]

/-- One more point. -/
def pathC (x y z w : St) : List Cl :=
  [true, false].flatMap fun u =>
    [[(C.ltL x y).not, (C.ltL y z).not, (C.ltL z w).not, (colL u (sgL x y z)).not, (colL u (sgL y z w)).not, .pos (.ch u 4 x z w)],
      [.neg (.ch u 4 x y z), (C.ltL z w).not, (colL u (sgL y z w)).not, .pos (.ch u 5 x z w)]]

/-- The four-point rule. Not in the file with `SIG0`. -/
def fourC (x y z w : St) : List Cl :=
  let a := (C.ltL x y).not
  let b := (C.ltL y z).not
  let c := (C.ltL z w).not
  let s := sgL x y z
  let t := sgL x y w
  let p := sgL x z w
  let q := sgL y z w
  [true, false].flatMap fun u =>
    [[a, b, c, (colL u s).not, colL u t, (colL u p).not], [a, b, c, (colL u s).not, colL u t, (colL u q).not],
      [a, b, c, (colL u s).not, colL u p, (colL u q).not], [a, b, c, (colL u t).not, colL u p, (colL u q).not]]

/-- All clauses that begin with the labels `x, y`. -/
def turnC (x y : St) : List Cl :=
  if C.fe x y then
    (C.states.filter fun z => C.fe y z && C.fe x z).flatMap fun z =>
      C.growC x y z ++ C.slopeC x y z ++ C.chainC x y z ++
        (C.states.filter fun w => C.fe z w && C.fe y w && C.fe x w).flatMap fun w => C.pathC x y z w ++ C.fourC x y z w
  else []

/-- Counter: at least `j` of the first `i` literals of list `r` are true. -/
def cntL (r i j : ℕ) : Li := if j = 0 then .tt else if i < j then .ff else .pos (.cnt r i j)

/-- At most `m` labels `s` of `L` with `occ s = b`. -/
def countC (r : ℕ) (b : Bool) (L : List St) (m : ℕ) : List Cl :=
  (List.range L.length).flatMap fun i =>
    let l := (colL b (.pos (.occ (L.getD i [])))).not
    [l, (cntL r i m).not] ::
      (List.range m).flatMap fun j => [[l, (cntL r i j).not, cntL r (i + 1) (j + 1)], [(cntL r i (j + 1)).not, cntL r (i + 1) (j + 1)]]

/-- The four rows: no longest cup ends; a longest cap ends; no longest cap ends; a longest cup ends. -/
def rowA : List St := C.states.filter fun s => Nat.blt (s.h 1) C.cb
def rowB : List St := C.states.filter fun s => Nat.ble 1 (s.h C.ca)
def rowC : List St := C.states.filter fun s => Nat.ble (s.h C.ca) 0
def rowE : List St := C.states.filter fun s => s.h 1 == C.cb

/-- Exactly `n` points; at most `R` in each row. -/
def sizeC : List Cl :=
  countC 0 false C.states (C.states.length - C.n) ++
  match C.row with
  | none => []
  | some R => countC 1 true C.rowA R ++ countC 2 true C.rowB R ++ countC 3 true C.rowC R ++ countC 4 true C.rowE R ++ countC 5 true C.states C.n

/-- **The formula of `own70.cpp`.** -/
def base : List Cl :=
  [[.pos (.occ C.zero)], [.pos (.occ C.one)]] ++ (C.states.flatMap C.cornerC) ++
    (C.states.flatMap fun s => C.states.flatMap fun t => C.orderC s t ++ C.labelC s t ++ C.turnC s t) ++ C.sizeC

/-! ### Pieces -/

/-- With the labels `X` of the last points (last first): the label `h` is not taken, because its point would come after a point of `X`. `pre`: the later points. -/
def holeIn : List St → List St → St → Bool
  | _, [], _ => false
  | pre, x :: X, h => (x.le h && x != h && !pre.contains h) || holeIn (x :: pre) X h

/-- Clauses "nothing but later points of `X` comes after `x`". -/
def lastC : List St → List St → List Cl
  | _, [] => []
  | pre, x :: X => (C.states.filter fun s => !(x :: pre).contains s).map (fun s => [(C.ltL x s).not]) ++ lastC (x :: pre) X

/-- The unit clauses of the piece `X`. -/
def units (X : List St) : List Cl :=
  X.map (fun x => [.pos (.occ x)]) ++ (C.states.filter (holeIn [] X)).map (fun h => [.neg (.occ h)]) ++ C.lastC [] X

/-- No later point has a label inside the label of an earlier point. -/
def orderly : List St → Bool
  | [] => true
  | x :: X => X.all (fun y => !x.le y) && orderly X

/-- `n` points fit into the labels that are left. -/
def room (X : List St) : Bool :=
  let free := fun L : List St => (L.filter fun s => !holeIn [] X s).length
  Nat.ble C.n (free C.states) &&
  match C.row with
  | none => true
  | some R => Nat.ble C.n (min (free C.rowA) R + min (free C.rowE) R) && Nat.ble C.n (min (free C.rowB) R + min (free C.rowC) R)

/-- The labels `X` may be those of the last points. -/
def good (X : List St) : Bool :=
  orderly X && (C.zero :: C.one :: X).all (fun x => !holeIn [] X x) && C.room X

/-- The children of a piece: one more last point. -/
def kids (X : List St) : List (List St) := (C.states.map fun x => X ++ [x]).filter C.good

/-- The piece isn't later in the order than the piece with cups and caps exchanged. -/
def first (X : List St) : Bool := !decide (List.Lex (· < ·) (X.map fun x => (x.tr C.cb).code) (X.map St.code))

/-- The pieces with three last points. -/
def pieces : List (List St) := ((C.kids []).flatMap fun X => (C.kids X).flatMap C.kids).filter C.first

/-- The piece `X` is refuted: by one formula, or by all its children. -/
inductive Closed : List St → Prop
  | run {X : List St} : Unsat (C.base ++ C.units X) → Closed X
  | cut {X : List St} : X.length < C.n → (∀ Y ∈ C.kids X, Closed Y) → Closed X

end Cf

/-- Sets without a 5-cap, a 6-cup and a convex heptagon: 26 points. The formula `own70 3 4 7 26 SIG0`. -/
def c26 : Cf := ⟨3, 4, 26, none⟩

/-- Sets without a 6-cap, a 6-cup and a convex heptagon: 43 points. The formula `own70 4 4 7 43 SIG0 ROWS 25 25 25 25`. -/
def c43 : Cf := ⟨4, 4, 43, some 25⟩

end Heptagon.Own
