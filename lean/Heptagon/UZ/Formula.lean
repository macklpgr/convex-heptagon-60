module

public import Heptagon.Own.Formula

/-!
# The formula for points without through points (`uz.cpp`)

For a set of points in a line order with signs on triples, without a 6-cup, a 6-cap and a cup and a cap with common ends and nine points together. The set consists of `u` points
that end no chain of five points (cup or cap) and `z` others that start none. A point of the first kind has as its name its *end label*, the label of `Heptagon.Own` with
numbers `≤ 3`; a point of the second kind has as its name its *start label*, the same read from the other side.

`base u z` is the list of all clauses: those of `uz u z FILE SIG0 TOT (u+z) EXACT`. `units M`: the unit clauses of a piece, where `M` is the list of the end labels
that do not occur. `pieces u`: the pieces with `20 - u` such labels, one of each pair that is exchanged by swapping cups and caps.
-/

@[expose] public section

namespace Heptagon.UZ

open Heptagon.Cnf Heptagon.Own

/-- The name of a point: `(false, end label)` or `(true, start label)`. -/
abbrev Nm := Bool × St

/-- The names of the variables. -/
inductive Va
  /-- some point has the name `i` -/
  | occ (i : Nm)
  /-- the point `i` is before the point `j` -/
  | lt (i j : Nm)
  /-- a chain of colour `u` (`true`: cup) with at least `k` edges ends (`q = false`) or starts (`q = true`) with the edge `i, j` -/
  | rk (q u : Bool) (i j : Nm) (k : ℕ)
  /-- the edge between `l` and `o` has the corner number `a` of the label of `l` -/
  | cor (l o : Nm) (a : ℕ)
  /-- the triple is a cup; the names are sorted by `key` -/
  | sg (x y z : Nm)
  /-- a chain of colour `u` with 4 points starts at `x` and has the last edge `y, z` -/
  | ch (u : Bool) (x y z : Nm)
  /-- a cup with `m` points goes from `s` to `t` -/
  | cupTo (m : ℕ) (s t : Nm)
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

/-- A number for each name. -/
def key (i : Nm) : ℕ := if i.1 then i.2.code + 100000 else i.2.code

/-- The sign of three names in any order. -/
def sgL (i j k : Nm) : Li :=
  if key i < key j then
    if key j < key k then .pos (.sg i j k) else if key i < key k then .pos (.sg i k j) else .pos (.sg k i j)
  else
    if key i < key k then .pos (.sg j i k) else if key j < key k then .pos (.sg j k i) else .pos (.sg k j i)

/-- Labels are decreasing lists of three numbers `≤ 3`. -/
def box : Cf := ⟨3, 3, 0, none⟩

/-- The 20 labels. -/
def states : List St := box.states

/-- The 40 names. -/
def names : List Nm := states.map (Prod.mk false) ++ states.map (Prod.mk true)

/-- The point `i` may be before the point `j`. -/
def may : Nm → Nm → Bool
  | (false, s), (false, t) => box.fe s t
  | (true, s), (true, t) => box.fe t s
  | (false, _), (true, _) => true
  | (true, s), (false, t) => !(s == box.zero) && !(t == box.zero)

def ltL (i j : Nm) : Li := if may i j then .pos (.lt i j) else .ff

/-- The largest number of edges of a chain that ends (`q = false`) or starts (`q = true`) with the edge `i, j`. -/
def top (q : Bool) (i j : Nm) : ℕ := if q then (if i.1 then 3 else 4) else (if j.1 then 4 else 3)

/-- `rk[q][c][i][j][k]`. -/
def rkL (q u : Bool) (i j : Nm) (k : ℕ) : Li :=
  if may i j && Nat.ble k (top q i j) then (if Nat.ble k 1 then .pos (.lt i j) else .pos (.rk q u i j k)) else .ff

/-- Order. -/
def orderC (i j : Nm) : List Cl :=
  if i = j then [] else
  [[(ltL i j).not, .pos (.occ i)], [(ltL i j).not, .pos (.occ j)], [(ltL i j).not, (ltL j i).not],
    [.neg (.occ i), .neg (.occ j), ltL i j, ltL j i]] ++
  names.map fun k => [(ltL i j).not, (ltL j k).not, ltL i k]

def rankC (i j : Nm) : List Cl :=
  [false, true].flatMap fun q => [false, true].flatMap fun u => (List.range 3).map fun k => [(rkL q u i j (k + 2)).not, rkL q u i j (k + 1)]

/-- The edge between `l` and `o` on the labelled side of `l`: `o, l` for an end label, `l, o` for a start label. -/
def rkS (u : Bool) (l o : Nm) (k : ℕ) : Li := if l.1 then rkL true u l o k else rkL false u o l k

/-- The edge between `l` and `o` on the other side, with chains that go through `l`. -/
def rkO (u : Bool) (l o : Nm) (k : ℕ) : Li := if l.1 then rkL true u o l k else rkL false u l o k

def ltO (l o : Nm) : Li := if l.1 then ltL o l else ltL l o

/-- An edge on the labelled side has its pair in the label; an edge on the other side makes every cell longer. -/
def labelC (l o : Nm) : List Cl :=
  (List.range 3).flatMap fun a =>
    [(rkS false l o (a + 1)).not, (rkS true l o (l.2.h (a + 1) + 1)).not] ::
      if 0 < l.2.h (a + 1) then [[(ltO l o).not, rkO false l o (a + 2), rkO true l o (l.2.h (a + 1) + 1)]] else []

/-- Every corner of the label is the pair of some edge on the labelled side. -/
def cornerC (l : Nm) : List Cl :=
  (List.range 3).flatMap fun a =>
    if l.2.h (a + 1) = 0 ∨ (a + 1 < 3 ∧ l.2.h (a + 2) = l.2.h (a + 1)) then [] else
    let S := names.filter fun o => !isFalse (rkS false l o (a + 1)) && !isFalse (rkS true l o (l.2.h (a + 1)))
    (.neg (.occ l) :: S.map fun o => .pos (.cor l o (a + 1))) ::
      S.flatMap fun o => [[.neg (.cor l o (a + 1)), rkS false l o (a + 1)], [.neg (.cor l o (a + 1)), rkS true l o (l.2.h (a + 1))]]

/-- A turn `x, y, z` of colour `u` makes chains longer; no chain has five edges. -/
def growC (x y z : Nm) : List Cl :=
  [false, true].flatMap fun u => (List.range 4).flatMap fun k =>
    [[(colL u (sgL x y z)).not, (rkL false u x y (k + 1)).not, (ltL y z).not, rkL false u y z (k + 2)],
      [(colL u (sgL x y z)).not, (rkL true u y z (k + 1)).not, (ltL x y).not, rkL true u x y (k + 2)],
      [(colL u (sgL x y z)).not, (rkL false u x y (k + 1)).not, (rkL true u y z (4 - k)).not]]

/-- A cup with `m` points from `s` to `t` for `u = true`, no cup with `9 - m` points for `u = false`. -/
def endL (u : Bool) (m : ℕ) (s t : Nm) : Li := if u then .pos (.cupTo m s t) else .neg (.cupTo (9 - m) s t)

/-- Chains with 4 points. -/
def chainC (x y z : Nm) : List Cl :=
  [false, true].flatMap fun u => [[.neg (.ch u x y z), rkL false u y z 3], [.neg (.ch u x y z), endL u 4 x z]]

/-- One more point. -/
def pathC (x y z w : Nm) : List Cl :=
  [false, true].flatMap fun u =>
    [[(ltL x y).not, (ltL y z).not, (ltL z w).not, (colL u (sgL x y z)).not, (colL u (sgL y z w)).not, .pos (.ch u x z w)],
      [.neg (.ch u x y z), (ltL z w).not, (colL u (sgL y z w)).not, if isFalse (rkL false u z w 4) then .ff else endL u 5 x w]]

/-- All clauses that begin with the names `x, y`. -/
def turnC (x y : Nm) : List Cl :=
  if may x y then
    (names.filter fun z => may y z && may x z).flatMap fun z =>
      growC x y z ++ chainC x y z ++ (names.filter fun w => may z w && may y w && may x w).flatMap fun w => pathC x y z w
  else []

/-- Counter: at least `j` of the first `i` literals of list `r` are true. -/
def cntL (r i j : ℕ) : Li := if j = 0 then .tt else if i < j then .ff else .pos (.cnt r i j)

/-- At least `m` names `i` of `L` with `occ i = b`. -/
def countC (r : ℕ) (b : Bool) (L : List Nm) (m : ℕ) : List Cl :=
  if m = 0 then [] else
  ((List.range L.length).flatMap fun i =>
    let l := colL b (.pos (.occ (L.getD i (false, []))))
    (List.range m).flatMap fun j => [[(cntL r (i + 1) (j + 1)).not, cntL r i (j + 1), l], [(cntL r (i + 1) (j + 1)).not, cntL r i (j + 1), cntL r i j]]) ++
  [[cntL r L.length m]]

/-- The counted lists. -/
def list (r : ℕ) : Bool × List Nm :=
  match r with
  | 0 => (true, states.map (Prod.mk false))
  | 1 => (true, states.map (Prod.mk true))
  | 2 => (true, names)
  | 3 => (false, states.map (Prod.mk false))
  | _ => (false, states.map (Prod.mk true))

/-- Exactly `u` points of the first kind and `z` of the second. -/
def sizeC (u z : ℕ) : List Cl :=
  countC 0 true (list 0).2 u ++ countC 1 true (list 1).2 z ++ countC 2 true (list 2).2 (u + z) ++ countC 3 false (list 3).2 (20 - u) ++
    countC 4 false (list 4).2 (20 - z)

/-- **The formula of `uz.cpp`.** -/
def base (u z : ℕ) : List Cl :=
  (names.flatMap cornerC) ++ (names.flatMap fun i => names.flatMap fun j => orderC i j ++ rankC i j ++ labelC i j ++ turnC i j) ++ sizeC u z

/-! ### Pieces -/

/-- The unit clauses of a piece: the end labels `M` do not occur, the others do. -/
def units (M : List St) : List Cl := states.map fun s => if M.contains s then [.neg (.occ (false, s))] else [.pos (.occ (false, s))]

/-- The labels whose transposed label is in `M`. -/
def flip (M : List St) : List St := states.filter fun s => M.contains (s.tr 3)

/-- The piece isn't later in the order than the piece with cups and caps exchanged. -/
def first (M : List St) : Bool := !decide (List.Lex (· < ·) ((flip M).map St.code) (M.map St.code))

/-- The pieces with `20 - u` missing end labels. -/
def pieces (u : ℕ) : List (List St) := (states.sublistsLen (20 - u)).filter first

end Heptagon.UZ
