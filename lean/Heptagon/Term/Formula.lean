module

public import Heptagon.Own.Formula

/-!
# The formula for one side (`term44.cpp`)

For a set `X` of points in a line order with signs on triples, and four more points `q₀ < q₁ < q₂ < q₃` after it, such that the last point `y` of `X` and the four points are a
cup. All of them together have no 6-cup, no 6-cap and no cup and cap with common ends and nine points together. No point of `X` ends both a 5-cup and a 5-cap of `X`.
The numbers of points of `X` that end no 5-cap and that end no 5-cup are together at least `w` (points in both count twice), and between `lo` and `hi` points are in both.

A point of `X` has as its name its label of `Heptagon.Own`: a decreasing list `f₁ ≥ f₂ ≥ f₃ ≥ f₄` of numbers `≤ 4`. A 5-cup ends there if `f₁ = 4`, a 5-cap if `f₄ > 0`; the 50 labels
that don't say both are `states`. The point `qᵢ` has as its name the list `[5 + i]`, which is not a label.

`base p` is the list of all clauses: those of `term44 4 4 7 20 OUT CUP SIG2 NOBOTH W w [YU|YP] U lo hi RC rc RA ra`, and some more that are true as well. `units p M`: the unit
clauses of the piece `M`, where `M` are the first `20 - hi` labels without a 5-chain that do not occur. `pieces p`: all such `M`.
-/

@[expose] public section

namespace Heptagon.Term

open Heptagon.Cnf Heptagon.Own

/-- What is said about the last point `y` of `X`. -/
inductive Last
  /-- nothing -/
  | any
  /-- `y` ends no 5-chain of `X` (option `YU`) -/
  | low
  /-- `y` ends a 5-chain of `X` (option `YP`) -/
  | through
  deriving DecidableEq, Repr

/-- The numbers in the call of the program. -/
structure Par where
  /-- weight: points that end no 5-cap and points that end no 5-cup, together -/
  w : ℕ
  /-- at least so many points end no 5-chain -/
  lo : ℕ
  /-- at most so many points end no 5-chain -/
  hi : ℕ
  /-- at most so many points end no 5-cap -/
  rc : ℕ
  /-- at most so many points end no 5-cup -/
  ra : ℕ
  last : Last
  /-- the pieces name the missing labels from the largest one down -/
  desc : Bool := false

/-- Labels are decreasing lists of four numbers `≤ 4`. -/
def box : Cf := ⟨4, 4, 0, none⟩

/-- No 5-cup ends at a point with this label. -/
def noCupEnd (s : St) : Bool := Nat.blt (s.h 1) 4

/-- No 5-cap ends at a point with this label. -/
def noCapEnd (s : St) : Bool := s.h 4 == 0

/-- The 50 labels, sorted by `code`. -/
def states : List St := box.states.filter fun s => noCupEnd s || noCapEnd s

/-- The name of `qᵢ`. -/
def q (i : ℕ) : St := [5 + i]

def tails : List St := [q 0, q 1, q 2, q 3]

def isTail (s : St) : Bool := tails.contains s

/-- The 54 names. -/
def names : List St := states ++ tails

/-- The point `s` may be before the point `t`. -/
def may (s t : St) : Bool := if isTail t then !isTail s || Nat.blt s.sum t.sum else !isTail s && box.fe s t

/-- The name `s` is taken. -/
def occL (s : St) : Li := if isTail s then .tt else .pos (.occ s)

/-- `P[s][t]`: the point `s` is before the point `t`. -/
def ltL (s t : St) : Li := if may s t then (if isTail t then occL s else .pos (.lt s t)) else .ff

/-- `cu(s,t,k)` for `u = true`, `ca(s,t,k)` for `u = false`: a chain of colour `u` with at least `k` edges ends with the edge `s, t`; `k ≥ 1`. -/
def rkL (u : Bool) (s t : St) (k : ℕ) : Li :=
  if isTail t then (if may s t && Nat.ble k 4 then (if Nat.ble k 1 then occL s else .pos (.inc u s t k)) else .ff)
  else if isTail s then .ff else box.rkL u s t k

/-- Order. -/
def orderC (s t : St) : List Cl :=
  if s = t then [] else
  [[(ltL s t).not, occL s], [(ltL s t).not, occL t], [(ltL s t).not, (ltL t s).not], [(occL s).not, (occL t).not, ltL s t, ltL t s]] ++
  if may s t then (names.filter (may t)).map fun r => [(ltL s t).not, (ltL t r).not, ltL s r] else []

/-- A rank `k` includes the smaller ones. -/
def rankC (s t : St) : List Cl :=
  [true, false].flatMap fun u => (List.range 4).flatMap fun k => [[(rkL u s t (k + 1)).not, ltL s t], [(rkL u s t (k + 2)).not, rkL u s t (k + 1)]]

/-- The pair of the edge `s, t` lies in the label `t` and not in the label `s`. -/
def labelC (s t : St) : List Cl :=
  if isTail s || isTail t then [] else
  (List.range 4).flatMap fun a =>
    [(rkL false s t (a + 1)).not, (rkL true s t (t.h (a + 1) + 1)).not] ::
      if 0 < s.h (a + 1) then [[(ltL s t).not, rkL false s t (a + 2), rkL true s t (s.h (a + 1) + 1)]] else []

/-- Every corner of the label `t` is the pair of some edge into `t`. -/
def cornerC (t : St) : List Cl :=
  (List.range 4).flatMap fun a =>
    if t.h (a + 1) = 0 ∨ (a + 1 < 4 ∧ t.h (a + 2) = t.h (a + 1)) then [] else
    let S := states.filter fun s => !isFalse (rkL false s t (a + 1)) && !isFalse (rkL true s t (t.h (a + 1)))
    ((occL t).not :: S.map fun s => .pos (.cor s t (a + 1))) ::
      S.flatMap fun s => [[.neg (.cor s t (a + 1)), rkL false s t (a + 1)], [.neg (.cor s t (a + 1)), rkL true s t (t.h (a + 1))]]

/-- A turn `x, y, z` of colour `u` makes the chain longer. -/
def growC (x y z : St) : List Cl :=
  [true, false].flatMap fun u => (List.range 4).map fun k => [(colL u (sgL x y z)).not, (rkL u x y (k + 1)).not, (ltL y z).not, rkL u y z (k + 2)]

/-- Slope order. -/
def slopeC (x y z : St) : List Cl :=
  [true, false].flatMap fun u => (List.range 4).flatMap fun k =>
    [[(colL u (sgL x y z)).not, (rkL u x y (k + 1)).not, (ltL y z).not, rkL u x z (k + 1)],
      [colL u (sgL x y z), (rkL u x z (k + 1)).not, (ltL x y).not, (ltL y z).not, rkL u x y (k + 1)]]

/-- Numbers of points (cap, cup) of a convex heptagon. -/
def gons : List (ℕ × ℕ) := [(4, 5), (5, 4)]

/-- Chains with 4 and 5 points that end with the edge `y, z`. -/
def chainC (x y z : St) : List Cl :=
  ([true, false].flatMap fun u => [4, 5].map fun m => [.neg (.ch u m x y z), rkL u y z (m - 1)]) ++
  gons.flatMap fun p => [[.neg (.ch true p.2 x y z), .pos (.cupTo p.2 x z)], [.neg (.ch false p.1 x y z), .neg (.cupTo p.2 x z)]]

/-- One more point. -/
def pathC (x y z w : St) : List Cl :=
  [true, false].flatMap fun u =>
    [[(ltL x y).not, (ltL y z).not, (ltL z w).not, (colL u (sgL x y z)).not, (colL u (sgL y z w)).not, .pos (.ch u 4 x z w)],
      [.neg (.ch u 4 x y z), (ltL z w).not, (colL u (sgL y z w)).not, .pos (.ch u 5 x z w)]]

/-- The four-point rule. -/
def fourC (x y z w : St) : List Cl :=
  let a := (ltL x y).not
  let b := (ltL y z).not
  let c := (ltL z w).not
  let s := sgL x y z
  let t := sgL x y w
  let p := sgL x z w
  let r := sgL y z w
  [true, false].flatMap fun u =>
    [[a, b, c, (colL u s).not, colL u t, (colL u p).not], [a, b, c, (colL u s).not, colL u t, (colL u r).not],
      [a, b, c, (colL u s).not, colL u p, (colL u r).not], [a, b, c, (colL u t).not, colL u p, (colL u r).not]]

/-- All clauses that begin with the names `x, y`. -/
def turnC (x y : St) : List Cl :=
  if may x y then
    (names.filter fun z => may y z && may x z).flatMap fun z =>
      growC x y z ++ slopeC x y z ++ chainC x y z ++ (names.filter fun w => may z w && may y w && may x w).flatMap fun w => pathC x y z w ++ fourC x y z w
  else []

/-- The points of `X` that may come after `s`. -/
def laterL (s : St) : List Li := (states.filter (may s)).map (ltL s)

/-- The last point of `X` and the points `qᵢ` are a cup. -/
def tailC : List Cl :=
  [[sgL (q 0) (q 1) (q 2)], [sgL (q 1) (q 2) (q 3)]] ++ states.map fun s => (occL s).not :: sgL s (q 0) (q 1) :: laterL s

/-- What is said about the last point of `X`: a point of the other kind has a later point. -/
def lastC (p : Par) : List Cl :=
  let f := fun L : List St => L.map fun s => (occL s).not :: laterL s
  match p.last with
  | .any => []
  | .low => f (states.filter fun s => !(noCupEnd s && noCapEnd s))
  | .through => f (states.filter fun s => noCupEnd s && noCapEnd s)

/-- The 20 labels without a 5-chain. -/
def lows : List St := states.filter fun s => noCupEnd s && noCapEnd s

/-- The labels without a 5-cup and the labels without a 5-cap; the 20 labels of `lows` occur twice. -/
def twice : List St := states.flatMap fun s => (if noCupEnd s then [s] else []) ++ if noCapEnd s then [s] else []

/-- The counted lists, with the value that is counted. -/
def list (r : ℕ) : Bool × List St :=
  match r with
  | 0 => (false, twice)
  | 1 => (true, states.filter noCapEnd)
  | 2 => (true, states.filter noCupEnd)
  | 3 => (true, lows)
  | 4 => (false, lows)
  | _ => (false, states)

/-- The limits; the last one says that `X` has at least 20 points. -/
def sizeC (p : Par) : List Cl :=
  Cf.countC 0 false (list 0).2 (70 - p.w) ++ Cf.countC 1 true (list 1).2 p.rc ++ Cf.countC 2 true (list 2).2 p.ra ++ Cf.countC 3 true (list 3).2 p.hi ++
    Cf.countC 4 false (list 4).2 (20 - p.lo) ++ Cf.countC 5 false (list 5).2 30

/-- **The formula of `term44.cpp`.** -/
def base (p : Par) : List Cl :=
  [[occL box.zero], [occL box.one]] ++ (states.flatMap cornerC) ++
    (names.flatMap fun s => names.flatMap fun t => orderC s t ++ rankC s t ++ labelC s t ++ turnC s t) ++ tailC ++ lastC p ++ sizeC p

/-! ### Pieces -/

/-- The labels without a 5-chain, except those of the first two points. -/
def free : List St := lows.filter fun s => s != box.zero && s != box.one

/-- `s` comes before `m` in the order in which the missing labels are named, or `s = m`. -/
def before (p : Par) (s m : St) : Bool := if p.desc then Nat.ble m.code s.code else Nat.ble s.code m.code

/-- The labels in the order in which the missing ones are named. -/
def order (p : Par) : List St := if p.desc then free.reverse else free

/-- The unit clauses of a piece: the labels `M` do not occur; the other labels before the last one of `M` do (all other labels, if `lo = hi`). -/
def units (p : Par) (M : List St) : List Cl :=
  [[occL box.zero], [occL box.one]] ++
    ((order p).filter fun s => p.lo == p.hi || M.any fun m => before p s m).map fun s => if M.contains s then [(occL s).not] else [occL s]

/-- The pieces: the first `20 - hi` missing labels. -/
def pieces (p : Par) : List (List St) := (order p).sublistsLen (20 - p.hi)

/-! ### The lists of formulas -/

def t43le16 : Par := ⟨43, 0, 16, 23, 25, .any, false⟩
/-- weight 43 with at most 16 small points, the unused labels named from the largest one down -/
def h43le16 : Par := ⟨43, 0, 16, 23, 25, .any, true⟩
def t44_17 : Par := ⟨44, 17, 17, 23, 25, .any, false⟩
def t45_18 : Par := ⟨45, 18, 18, 23, 25, .any, false⟩
def t46_19 : Par := ⟨46, 19, 19, 23, 25, .any, false⟩
def p47_20_YP : Par := ⟨47, 20, 20, 23, 25, .through, false⟩

/-! ### The runs for fewer points -/

/-- Weight `n` for at most `n - 27` points that end no 5-chain. `row 43` is `t43le16`. -/
def row (n : ℕ) : Par := ⟨n, 0, n - 27, 23, 25, .any, false⟩

/-- **All pieces are unsatisfiable**, with the missing labels named from the smallest one up (`d = false`) or from the largest one down (`d = true`). The order has to be the same for all
pieces of one `p`. -/
def Refuted (p : Par) : Prop := ∃ d : Bool, ∀ M ∈ pieces { p with desc := d }, Unsat (base p ++ units { p with desc := d } M)

end Heptagon.Term
