import PlutusCore.UPLC.ExBudget
import PlutusCore.UPLC.Term

namespace PlutusCore.UPLC.CostModels

open PlutusCore.UPLC.ExBudget
open PlutusCore.UPLC.Term (BuiltinFun)

/-! # Costing functions and cost model parameters

A cost model gives the CEK machine's step costs and, for each builtin, a costing function
of the sizes of its arguments. The ledger's cost model parameters, from the protocol
parameters, replace a model's numbers but never its shapes: each shape comes from the
default cost model of the semantics variant. This follows 1.64's `CostingFun/Core.hs`
(shapes and how they are evaluated), `CostingFun/JSON.hs` (parameter names) and
`CostModelInterface.hs` (`applyCostModelParams`).

Two differences from 1.64 remain, neither reachable with mainnet parameters:

- 1.64 computes costs in `SatInt`, which saturates at `2 ^ 63 - 1`. Here they are
  unbounded. Either way such a cost exceeds every budget.
- 1.64 can return a negative cost, which a negative parameter could cause. Here a
  negative cost counts as 0, as budgets are natural numbers. -/

/-- The shape of a costing function, with its coefficients: the constructors of
    `ModelOneArgument` … `ModelSixArguments` in 1.64's `CostingFun/Core.hs`, named
    after their JSON `type`. `x`, `y`, `z` and `u` are the sizes of the builtin's first
    to fourth arguments (see `Model.eval`). -/
inductive Model where
  /-- `constant_cost`: `c`. -/
  | constantCost (c : Int)
  /-- `linear_in_x`: `intercept + slope * x`. -/
  | linearInX (intercept slope : Int)
  /-- `linear_in_y`: `intercept + slope * y`. -/
  | linearInY (intercept slope : Int)
  /-- `linear_in_z`: `intercept + slope * z`. -/
  | linearInZ (intercept slope : Int)
  /-- `linear_in_u`: `intercept + slope * u`. -/
  | linearInU (intercept slope : Int)
  /-- `linear_in_y2`: `intercept + slope * y`. 1.64 stores a `minimum` but does not use
      it (`ModelTwoArgumentsLinearInY2`). -/
  | linearInY2 (intercept slope minimum : Int)
  /-- `linear_in_x_and_y`: `intercept + slope1 * x + slope2 * y`. -/
  | linearInXAndY (intercept slope1 slope2 : Int)
  /-- `linear_in_y_and_z`: `intercept + slope1 * y + slope2 * z`. -/
  | linearInYAndZ (intercept slope1 slope2 : Int)
  /-- `linear_in_max_yz`: `intercept + slope * max y z`. -/
  | linearInMaxYZ (intercept slope : Int)
  /-- `literal_in_y_or_linear_in_z`: `y` if it is not 0, else `intercept + slope * z`. -/
  | literalInYOrLinearInZ (intercept slope : Int)
  /-- `added_sizes`: `intercept + slope * (x + y)`. -/
  | addedSizes (intercept slope : Int)
  /-- `subtracted_sizes`: `intercept + slope * max minimum (x - y)`. -/
  | subtractedSizes (intercept slope minimum : Int)
  /-- `multiplied_sizes`: `intercept + slope * (x * y)`. -/
  | multipliedSizes (intercept slope : Int)
  /-- `min_size`: `intercept + slope * min x y`. -/
  | minSize (intercept slope : Int)
  /-- `max_size`: `intercept + slope * max x y`. -/
  | maxSize (intercept slope : Int)
  /-- `linear_on_diagonal`: `intercept + slope * x` if `x = y`, else `constant`. -/
  | linearOnDiagonal (constant intercept slope : Int)
  /-- `const_off_diagonal`: `constant` if `x ≠ y`, else the one-argument `model` of `x`. -/
  | constOffDiagonal (constant : Int) (model : Model)
  /-- `const_above_diagonal`: `constant` if `x < y`, else `model` of `x` and `y`. -/
  | constAboveDiagonal (constant : Int) (model : Model)
  /-- `const_below_diagonal`: `constant` if `x > y`, else `model` of `x` and `y`. -/
  | constBelowDiagonal (constant : Int) (model : Model)
  /-- `above_and_below_diagonal`: `model` of `max x y` and `min x y`. 1.64 stores a
      `constant` but does not use it (`ModelTwoArgumentsAboveAndBelowDiagonal`). -/
  | aboveAndBelowDiagonal (constant : Int) (model : Model)
  /-- `quadratic_in_x`: `c0 + c1 * x + c2 * x ^ 2`. -/
  | quadraticInX (c0 c1 c2 : Int)
  /-- `quadratic_in_y`: `c0 + c1 * y + c2 * y ^ 2`. -/
  | quadraticInY (c0 c1 c2 : Int)
  /-- `quadratic_in_z`: `c0 + c1 * z + c2 * z ^ 2`. -/
  | quadraticInZ (c0 c1 c2 : Int)
  /-- `quadratic_in_x_and_y`: `c00 + c10 * x + c01 * y + c20 * x ^ 2 + c11 * x * y +
      c02 * y ^ 2`, at least `minimum`. -/
  | quadraticInXAndY (minimum c00 c10 c01 c20 c11 c02 : Int)
  /-- `quadratic_in_y_and_z`: as `quadraticInXAndY`, of `y` and `z`. -/
  | quadraticInYAndZ (minimum c00 c10 c01 c20 c11 c02 : Int)
  /-- `with_interaction_in_x_and_y`: `c00 + c10 * x + c01 * y + c11 * x * y`. -/
  | withInteractionInXAndY (c00 c10 c01 c11 : Int)
  /-- `exp_mod_cost`, for `expModInteger a e m` (`x`, `y`, `z`): `cost0 = c00 + c11 * y * z
      + c12 * y * z ^ 2`, plus half of it, rounded down, if `x > z`. -/
  | expModCost (c00 c11 c12 : Int)
deriving Repr, BEq, Inhabited

/-- The value of model `m`, where `size i` is the size of the builtin's argument `i`,
    counting from 0 (`runOneArgumentModel` … `runSixArgumentModel`). -/
def Model.eval : Model → (Nat → Nat) → Int
  | .constantCost c, _ => c
  | .linearInX i s, size => i + s * size 0
  | .linearInY i s, size => i + s * size 1
  | .linearInZ i s, size => i + s * size 2
  | .linearInU i s, size => i + s * size 3
  | .linearInY2 i s _, size => i + s * size 1
  | .linearInXAndY i s1 s2, size => i + s1 * size 0 + s2 * size 1
  | .linearInYAndZ i s1 s2, size => i + s1 * size 1 + s2 * size 2
  | .linearInMaxYZ i s, size => i + s * max (size 1) (size 2)
  | .literalInYOrLinearInZ i s, size => if size 1 = 0 then i + s * size 2 else size 1
  | .addedSizes i s, size => i + s * (size 0 + size 1)
  | .subtractedSizes i s m, size => i + s * max m ((size 0 : Int) - size 1)
  | .multipliedSizes i s, size => i + s * (size 0 * size 1)
  | .minSize i s, size => i + s * min (size 0) (size 1)
  | .maxSize i s, size => i + s * max (size 0) (size 1)
  | .linearOnDiagonal c i s, size => if size 0 = size 1 then i + s * size 0 else c
  | .constOffDiagonal c m, size => if size 0 ≠ size 1 then c else m.eval size
  | .constAboveDiagonal c m, size => if size 0 < size 1 then c else m.eval size
  | .constBelowDiagonal c m, size => if size 0 > size 1 then c else m.eval size
  | .aboveAndBelowDiagonal _ m, size =>
      let x := size 0
      let y := size 1
      m.eval fun i => if i = 0 then max x y else if i = 1 then min x y else size i
  | .quadraticInX c0 c1 c2, size => c0 + c1 * size 0 + c2 * (size 0 * size 0)
  | .quadraticInY c0 c1 c2, size => c0 + c1 * size 1 + c2 * (size 1 * size 1)
  | .quadraticInZ c0 c1 c2, size => c0 + c1 * size 2 + c2 * (size 2 * size 2)
  | .quadraticInXAndY m c00 c10 c01 c20 c11 c02, size =>
      let x : Int := size 0
      let y : Int := size 1
      max m (c00 + c10 * x + c01 * y + c20 * x * x + c11 * x * y + c02 * y * y)
  | .quadraticInYAndZ m c00 c10 c01 c20 c11 c02, size =>
      let y : Int := size 1
      let z : Int := size 2
      max m (c00 + c10 * y + c01 * z + c20 * y * y + c11 * y * z + c02 * z * z)
  | .withInteractionInXAndY c00 c10 c01 c11, size =>
      let x : Int := size 0
      let y : Int := size 1
      c10 * x + c01 * y + c11 * (x * y) + c00
  | .expModCost c00 c11 c12, size =>
      let e : Int := size 1
      let m : Int := size 2
      let cost0 := c00 + c11 * e * m + c12 * e * m * m
      if size 0 ≤ size 2 then cost0 else cost0 + cost0 / 2

/-- `(m.eval size).toNat` (`Model.cost_eq`), computed in `Nat` where the shape only adds,
    multiplies and takes maxima and `m`'s numbers are not negative, as in every default
    model but for `quadratic_in_x_and_y` and `quadratic_in_y_and_z`. Blaster then sees a
    cost as `Nat` arithmetic on sizes. It gives a `Nat`-valued function, such as
    `List.length`, an unbounded result, so it cannot drop `Int.toNat` from
    `(1000 + 24838 * cs.length).toNat`. -/
def Model.cost (m : Model) (size : Nat → Nat) : Nat :=
  match m with
  | .constantCost c => c.toNat
  | .linearInX i s => if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * size 0 else (m.eval size).toNat
  | .linearInY i s => if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * size 1 else (m.eval size).toNat
  | .linearInZ i s => if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * size 2 else (m.eval size).toNat
  | .linearInU i s => if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * size 3 else (m.eval size).toNat
  | .linearInY2 i s _ => if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * size 1 else (m.eval size).toNat
  | .linearInXAndY i s1 s2 =>
      if 0 ≤ i ∧ 0 ≤ s1 ∧ 0 ≤ s2 then i.toNat + s1.toNat * size 0 + s2.toNat * size 1
      else (m.eval size).toNat
  | .linearInYAndZ i s1 s2 =>
      if 0 ≤ i ∧ 0 ≤ s1 ∧ 0 ≤ s2 then i.toNat + s1.toNat * size 1 + s2.toNat * size 2
      else (m.eval size).toNat
  | .linearInMaxYZ i s =>
      if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * max (size 1) (size 2) else (m.eval size).toNat
  | .literalInYOrLinearInZ i s =>
      if size 1 = 0 then (if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * size 2 else (m.eval size).toNat)
      else size 1
  | .addedSizes i s =>
      if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * (size 0 + size 1) else (m.eval size).toNat
  | .subtractedSizes i s mn =>
      if 0 ≤ i ∧ 0 ≤ s ∧ 0 ≤ mn then i.toNat + s.toNat * max mn.toNat (size 0 - size 1)
      else (m.eval size).toNat
  | .multipliedSizes i s =>
      if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * (size 0 * size 1) else (m.eval size).toNat
  | .minSize i s =>
      if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * min (size 0) (size 1) else (m.eval size).toNat
  | .maxSize i s =>
      if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * max (size 0) (size 1) else (m.eval size).toNat
  | .linearOnDiagonal c i s =>
      if size 0 = size 1 then (if 0 ≤ i ∧ 0 ≤ s then i.toNat + s.toNat * size 0 else (m.eval size).toNat)
      else c.toNat
  | .constOffDiagonal c m' => if size 0 ≠ size 1 then c.toNat else m'.cost size
  | .constAboveDiagonal c m' => if size 0 < size 1 then c.toNat else m'.cost size
  | .constBelowDiagonal c m' => if size 0 > size 1 then c.toNat else m'.cost size
  | .aboveAndBelowDiagonal _ m' =>
      let x := size 0
      let y := size 1
      m'.cost fun i => if i = 0 then max x y else if i = 1 then min x y else size i
  | .quadraticInX c0 c1 c2 =>
      if 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 then c0.toNat + c1.toNat * size 0 + c2.toNat * (size 0 * size 0)
      else (m.eval size).toNat
  | .quadraticInY c0 c1 c2 =>
      if 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 then c0.toNat + c1.toNat * size 1 + c2.toNat * (size 1 * size 1)
      else (m.eval size).toNat
  | .quadraticInZ c0 c1 c2 =>
      if 0 ≤ c0 ∧ 0 ≤ c1 ∧ 0 ≤ c2 then c0.toNat + c1.toNat * size 2 + c2.toNat * (size 2 * size 2)
      else (m.eval size).toNat
  | .withInteractionInXAndY c00 c10 c01 c11 =>
      if 0 ≤ c00 ∧ 0 ≤ c10 ∧ 0 ≤ c01 ∧ 0 ≤ c11 then
        c10.toNat * size 0 + c01.toNat * size 1 + c11.toNat * (size 0 * size 1) + c00.toNat
      else (m.eval size).toNat
  | .expModCost c00 c11 c12 =>
      if 0 ≤ c00 ∧ 0 ≤ c11 ∧ 0 ≤ c12 then
        let cost0 := c00.toNat + c11.toNat * size 1 * size 2 + c12.toNat * size 1 * size 2 * size 2
        if size 0 ≤ size 2 then cost0 else cost0 + cost0 / 2
      else (m.eval size).toNat
  | .quadraticInXAndY .. | .quadraticInYAndZ .. => (m.eval size).toNat

private theorem toNat_of_cast {a : Int} {n : Nat} (h : (n : Int) = a) : n = a.toNat := by
  subst h; simp

theorem Model.cost_eq (m : Model) (size : Nat → Nat) : m.cost size = (m.eval size).toNat := by
  induction m generalizing size with
  | constOffDiagonal c m ih | constAboveDiagonal c m ih | constBelowDiagonal c m ih =>
    simp only [Model.cost, Model.eval]; split <;> simp [ih]
  | aboveAndBelowDiagonal c m ih => simp only [Model.cost, Model.eval]; exact ih _
  | subtractedSizes i s mn =>
    simp only [Model.cost, Model.eval]
    split
    · next h =>
      apply toNat_of_cast
      have : ((max mn.toNat (size 0 - size 1) : Nat) : Int) = max mn ((size 0 : Int) - size 1) := by
        omega
      simp [this, Int.max_eq_left h.1, Int.max_eq_left h.2.1]
    · rfl
  | _ =>
    simp only [Model.cost, Model.eval]
    repeat' split
    all_goals first
      | rfl
      | (apply toNat_of_cast; simp_all [Int.max_eq_left]; try omega)

/-- The parameters of model `m`, named as 1.64's JSON flattens them, after the builtin
    and `cpu` or `memory` (`extractParams`): e.g. `arguments-intercept`. -/
def Model.params : Model → List (String × Int)
  | .constantCost c => [("arguments", c)]
  | .linearInX i s | .linearInY i s | .linearInZ i s | .linearInU i s | .linearInMaxYZ i s
  | .literalInYOrLinearInZ i s | .addedSizes i s | .multipliedSizes i s | .minSize i s
  | .maxSize i s => [("arguments-intercept", i), ("arguments-slope", s)]
  | .linearInY2 i s m | .subtractedSizes i s m =>
      [("arguments-intercept", i), ("arguments-slope", s), ("arguments-minimum", m)]
  | .linearInXAndY i s1 s2 | .linearInYAndZ i s1 s2 =>
      [("arguments-intercept", i), ("arguments-slope1", s1), ("arguments-slope2", s2)]
  | .linearOnDiagonal c i s =>
      [("arguments-constant", c), ("arguments-intercept", i), ("arguments-slope", s)]
  | .constOffDiagonal c m | .constAboveDiagonal c m | .constBelowDiagonal c m
  | .aboveAndBelowDiagonal c m =>
      ("arguments-constant", c) :: m.params.map fun (n, v) => ("arguments-model-" ++ n, v)
  | .quadraticInX c0 c1 c2 | .quadraticInY c0 c1 c2 | .quadraticInZ c0 c1 c2 =>
      [("arguments-c0", c0), ("arguments-c1", c1), ("arguments-c2", c2)]
  | .quadraticInXAndY m c00 c10 c01 c20 c11 c02 | .quadraticInYAndZ m c00 c10 c01 c20 c11 c02 =>
      [("arguments-minimum", m), ("arguments-c00", c00), ("arguments-c10", c10),
       ("arguments-c01", c01), ("arguments-c20", c20), ("arguments-c11", c11),
       ("arguments-c02", c02)]
  | .withInteractionInXAndY c00 c10 c01 c11 =>
      [("arguments-c00", c00), ("arguments-c10", c10), ("arguments-c01", c01),
       ("arguments-c11", c11)]
  | .expModCost c00 c11 c12 =>
      [("arguments-coefficient00", c00), ("arguments-coefficient11", c11),
       ("arguments-coefficient12", c12)]

/-- Model `m` with its parameter `name` (as `Model.params` names it) set to `v`, or
    `none` if `m` has no such parameter. -/
def Model.set (m : Model) (name : String) (v : Int) : Option Model :=
  let modelPrefix := "arguments-model-"
  match m, name with
  | .constantCost _, "arguments" => some (.constantCost v)
  | .linearInX _ s, "arguments-intercept" => some (.linearInX v s)
  | .linearInX i _, "arguments-slope" => some (.linearInX i v)
  | .linearInY _ s, "arguments-intercept" => some (.linearInY v s)
  | .linearInY i _, "arguments-slope" => some (.linearInY i v)
  | .linearInZ _ s, "arguments-intercept" => some (.linearInZ v s)
  | .linearInZ i _, "arguments-slope" => some (.linearInZ i v)
  | .linearInU _ s, "arguments-intercept" => some (.linearInU v s)
  | .linearInU i _, "arguments-slope" => some (.linearInU i v)
  | .linearInMaxYZ _ s, "arguments-intercept" => some (.linearInMaxYZ v s)
  | .linearInMaxYZ i _, "arguments-slope" => some (.linearInMaxYZ i v)
  | .literalInYOrLinearInZ _ s, "arguments-intercept" => some (.literalInYOrLinearInZ v s)
  | .literalInYOrLinearInZ i _, "arguments-slope" => some (.literalInYOrLinearInZ i v)
  | .addedSizes _ s, "arguments-intercept" => some (.addedSizes v s)
  | .addedSizes i _, "arguments-slope" => some (.addedSizes i v)
  | .multipliedSizes _ s, "arguments-intercept" => some (.multipliedSizes v s)
  | .multipliedSizes i _, "arguments-slope" => some (.multipliedSizes i v)
  | .minSize _ s, "arguments-intercept" => some (.minSize v s)
  | .minSize i _, "arguments-slope" => some (.minSize i v)
  | .maxSize _ s, "arguments-intercept" => some (.maxSize v s)
  | .maxSize i _, "arguments-slope" => some (.maxSize i v)
  | .linearInY2 _ s m, "arguments-intercept" => some (.linearInY2 v s m)
  | .linearInY2 i _ m, "arguments-slope" => some (.linearInY2 i v m)
  | .linearInY2 i s _, "arguments-minimum" => some (.linearInY2 i s v)
  | .subtractedSizes _ s m, "arguments-intercept" => some (.subtractedSizes v s m)
  | .subtractedSizes i _ m, "arguments-slope" => some (.subtractedSizes i v m)
  | .subtractedSizes i s _, "arguments-minimum" => some (.subtractedSizes i s v)
  | .linearInXAndY _ s1 s2, "arguments-intercept" => some (.linearInXAndY v s1 s2)
  | .linearInXAndY i _ s2, "arguments-slope1" => some (.linearInXAndY i v s2)
  | .linearInXAndY i s1 _, "arguments-slope2" => some (.linearInXAndY i s1 v)
  | .linearInYAndZ _ s1 s2, "arguments-intercept" => some (.linearInYAndZ v s1 s2)
  | .linearInYAndZ i _ s2, "arguments-slope1" => some (.linearInYAndZ i v s2)
  | .linearInYAndZ i s1 _, "arguments-slope2" => some (.linearInYAndZ i s1 v)
  | .linearOnDiagonal _ i s, "arguments-constant" => some (.linearOnDiagonal v i s)
  | .linearOnDiagonal c _ s, "arguments-intercept" => some (.linearOnDiagonal c v s)
  | .linearOnDiagonal c i _, "arguments-slope" => some (.linearOnDiagonal c i v)
  | .constOffDiagonal _ m, "arguments-constant" => some (.constOffDiagonal v m)
  | .constAboveDiagonal _ m, "arguments-constant" => some (.constAboveDiagonal v m)
  | .constBelowDiagonal _ m, "arguments-constant" => some (.constBelowDiagonal v m)
  | .aboveAndBelowDiagonal _ m, "arguments-constant" => some (.aboveAndBelowDiagonal v m)
  | .constOffDiagonal c m, n =>
      if n.startsWith modelPrefix then (m.set (n.drop modelPrefix.length) v).map (.constOffDiagonal c)
      else none
  | .constAboveDiagonal c m, n =>
      if n.startsWith modelPrefix then (m.set (n.drop modelPrefix.length) v).map (.constAboveDiagonal c)
      else none
  | .constBelowDiagonal c m, n =>
      if n.startsWith modelPrefix then (m.set (n.drop modelPrefix.length) v).map (.constBelowDiagonal c)
      else none
  | .aboveAndBelowDiagonal c m, n =>
      if n.startsWith modelPrefix then
        (m.set (n.drop modelPrefix.length) v).map (.aboveAndBelowDiagonal c)
      else none
  | .quadraticInX _ c1 c2, "arguments-c0" => some (.quadraticInX v c1 c2)
  | .quadraticInX c0 _ c2, "arguments-c1" => some (.quadraticInX c0 v c2)
  | .quadraticInX c0 c1 _, "arguments-c2" => some (.quadraticInX c0 c1 v)
  | .quadraticInY _ c1 c2, "arguments-c0" => some (.quadraticInY v c1 c2)
  | .quadraticInY c0 _ c2, "arguments-c1" => some (.quadraticInY c0 v c2)
  | .quadraticInY c0 c1 _, "arguments-c2" => some (.quadraticInY c0 c1 v)
  | .quadraticInZ _ c1 c2, "arguments-c0" => some (.quadraticInZ v c1 c2)
  | .quadraticInZ c0 _ c2, "arguments-c1" => some (.quadraticInZ c0 v c2)
  | .quadraticInZ c0 c1 _, "arguments-c2" => some (.quadraticInZ c0 c1 v)
  | .quadraticInXAndY m c00 c10 c01 c20 c11 c02, n =>
      (setQuadratic m c00 c10 c01 c20 c11 c02 n v).map fun (m, c00, c10, c01, c20, c11, c02) =>
        .quadraticInXAndY m c00 c10 c01 c20 c11 c02
  | .quadraticInYAndZ m c00 c10 c01 c20 c11 c02, n =>
      (setQuadratic m c00 c10 c01 c20 c11 c02 n v).map fun (m, c00, c10, c01, c20, c11, c02) =>
        .quadraticInYAndZ m c00 c10 c01 c20 c11 c02
  | .withInteractionInXAndY _ c10 c01 c11, "arguments-c00" => some (.withInteractionInXAndY v c10 c01 c11)
  | .withInteractionInXAndY c00 _ c01 c11, "arguments-c10" => some (.withInteractionInXAndY c00 v c01 c11)
  | .withInteractionInXAndY c00 c10 _ c11, "arguments-c01" => some (.withInteractionInXAndY c00 c10 v c11)
  | .withInteractionInXAndY c00 c10 c01 _, "arguments-c11" => some (.withInteractionInXAndY c00 c10 c01 v)
  | .expModCost _ c11 c12, "arguments-coefficient00" => some (.expModCost v c11 c12)
  | .expModCost c00 _ c12, "arguments-coefficient11" => some (.expModCost c00 v c12)
  | .expModCost c00 c11 _, "arguments-coefficient12" => some (.expModCost c00 c11 v)
  | _, _ => none
where
  /-- The coefficients of a two-variable quadratic model with `name` set to `v`. -/
  setQuadratic (m c00 c10 c01 c20 c11 c02 : Int) (name : String) (v : Int) :
      Option (Int × Int × Int × Int × Int × Int × Int) :=
    match name with
    | "arguments-minimum" => some (v, c00, c10, c01, c20, c11, c02)
    | "arguments-c00" => some (m, v, c10, c01, c20, c11, c02)
    | "arguments-c10" => some (m, c00, v, c01, c20, c11, c02)
    | "arguments-c01" => some (m, c00, c10, v, c20, c11, c02)
    | "arguments-c20" => some (m, c00, c10, c01, v, c11, c02)
    | "arguments-c11" => some (m, c00, c10, c01, c20, v, c02)
    | "arguments-c02" => some (m, c00, c10, c01, c20, c11, v)
    | _ => none

/-- A builtin's costing functions for CPU and memory (`CostingFun` in 1.64). -/
structure CostingFun where
  cpu : Model
  memory : Model
deriving Repr, BEq, Inhabited

/-- The cost of a call whose argument `i` has size `size i`. A negative cost, possible
    only with negative parameters, counts as 0. -/
def CostingFun.cost (f : CostingFun) (size : Nat → Nat) : ExBudget :=
  ⟨⟨f.cpu.cost size⟩, ⟨f.memory.cost size⟩⟩

/-- A costing function for every builtin (`BuiltinCostModel` in 1.64). -/
abbrev BuiltinCostModel := BuiltinFun → CostingFun

/-- The CEK machine's costs: one to start, and one per step of each kind
    (`CekMachineCosts` in 1.64). -/
structure CekMachineCosts where
  startupCost : ExBudget
  stepCostVar : ExBudget
  stepCostConst : ExBudget
  stepCostLam : ExBudget
  stepCostDelay : ExBudget
  stepCostForce : ExBudget
  stepCostApply : ExBudget
  stepCostBuiltin : ExBudget
  stepCostConstr : ExBudget
  stepCostCase : ExBudget
deriving Repr, BEq, Inhabited

/-- The CEK machine's costs by their names in 1.64's JSON. -/
private def CekMachineCosts.fields : List (String × (CekMachineCosts → ExBudget)) :=
  [("cekStartupCost", (·.startupCost)), ("cekVarCost", (·.stepCostVar)),
   ("cekConstCost", (·.stepCostConst)), ("cekLamCost", (·.stepCostLam)),
   ("cekDelayCost", (·.stepCostDelay)), ("cekForceCost", (·.stepCostForce)),
   ("cekApplyCost", (·.stepCostApply)), ("cekBuiltinCost", (·.stepCostBuiltin)),
   ("cekConstrCost", (·.stepCostConstr)), ("cekCaseCost", (·.stepCostCase))]

/-- The parameters of machine costs `c`, by name, as 1.64's JSON flattens them: e.g.
    `cekStartupCost-exBudgetCPU`. -/
def CekMachineCosts.params (c : CekMachineCosts) : List (String × Int) :=
  CekMachineCosts.fields.flatMap fun (name, get) =>
    [(name ++ "-exBudgetCPU", (get c).exBudgetCPU.unExCPU),
     (name ++ "-exBudgetMemory", (get c).exBudgetMemory.unExMemory)]

/-- Machine costs `c` with parameter `name` (as `CekMachineCosts.params` names it) set to
    `v`, or `none` if there is no such parameter. A negative `v` counts as 0. -/
def CekMachineCosts.set (c : CekMachineCosts) (name : String) (v : Int) : Option CekMachineCosts :=
  match name.splitOn "-" with
  | [field, unit] =>
      let update (e : ExBudget) : Option ExBudget :=
        match unit with
        | "exBudgetCPU" => some { e with exBudgetCPU := ⟨v.toNat⟩ }
        | "exBudgetMemory" => some { e with exBudgetMemory := ⟨v.toNat⟩ }
        | _ => none
      match field with
      | "cekStartupCost" => (update c.startupCost).map fun e => { c with startupCost := e }
      | "cekVarCost" => (update c.stepCostVar).map fun e => { c with stepCostVar := e }
      | "cekConstCost" => (update c.stepCostConst).map fun e => { c with stepCostConst := e }
      | "cekLamCost" => (update c.stepCostLam).map fun e => { c with stepCostLam := e }
      | "cekDelayCost" => (update c.stepCostDelay).map fun e => { c with stepCostDelay := e }
      | "cekForceCost" => (update c.stepCostForce).map fun e => { c with stepCostForce := e }
      | "cekApplyCost" => (update c.stepCostApply).map fun e => { c with stepCostApply := e }
      | "cekBuiltinCost" => (update c.stepCostBuiltin).map fun e => { c with stepCostBuiltin := e }
      | "cekConstrCost" => (update c.stepCostConstr).map fun e => { c with stepCostConstr := e }
      | "cekCaseCost" => (update c.stepCostCase).map fun e => { c with stepCostCase := e }
      | _ => none
  | _ => none

/-- The costs of a CEK machine run (`CostModel CekMachineCosts BuiltinCostModel` in 1.64). -/
structure CostModel where
  machineCosts : CekMachineCosts
  builtinCosts : BuiltinCostModel

/-- Cost model parameters by name, as 1.64's JSON flattens a cost model
    (`CostModelParams`): e.g. `cekStartupCost-exBudgetCPU` or
    `addInteger-cpu-arguments-intercept`. -/
abbrev CostModelParams := List (String × Int)

/-- Why a cost model cannot take parameters (`CostModelApplyError` in 1.64). Its two
    internal errors, which concern JSON, have no counterpart here. -/
inductive CostModelApplyError
  /-- The cost model has no parameter `name` (`CMUnknownParamError`). -/
  | unknownParam (name : String)
deriving Repr, BEq, DecidableEq

end PlutusCore.UPLC.CostModels
