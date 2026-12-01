import Blaster
import PlutusCore.UPLC.BuiltinFunctions.List
import PlutusCore.UPLC.CekValue

-- https://github.com/input-output-hk/PlutusCoreBlaster/issues/37
--
-- `mkCons` must reject consing an element of the wrong type onto a
-- `ConstList`, matching Haskell's builtin type check. Args are reversed on the
-- Cek machine stack: `[existingList, newElement]`.
namespace Tests.Issue37

open PlutusCore.UPLC.BuiltinFunctions.List
open PlutusCore.UPLC.CekValue
open PlutusCore.UPLC.Term (BuiltinType Const)

set_option warn.sorry false

private def integer : BuiltinType := .AtomicType .TypeInteger

-- Consing a Bool onto a non-empty list(integer) must fail.
example :
    mkCons [ CekValue.VCon (Const.ConstList integer [Const.Integer 1, Const.Integer 2])
           , CekValue.VCon (Const.Bool true) ] = none := by
  blaster

-- Consing an Integer onto a non-empty list(integer) must still succeed.
example :
    mkCons [ CekValue.VCon (Const.ConstList integer [Const.Integer 1, Const.Integer 2])
           , CekValue.VCon (Const.Integer 3) ]
      = some (CekValue.VCon (Const.ConstList integer [Const.Integer 3, Const.Integer 1, Const.Integer 2])) := by
  blaster

-- Consing onto an empty list is checked too: the list keeps its element type
-- (see issue #92).
example :
    mkCons [ CekValue.VCon (Const.ConstList integer []), CekValue.VCon (Const.Bool true) ] = none := by
  blaster

-- Arrays and values are compared by type as well.
example :
    mkCons [ CekValue.VCon (Const.ConstList (.TypeOperator (.TypeArray integer)) [Const.ConstArray integer [Const.Integer 1]])
           , CekValue.VCon (Const.ConstArray integer []) ]
      = some (CekValue.VCon (Const.ConstList (.TypeOperator (.TypeArray integer))
          [Const.ConstArray integer [], Const.ConstArray integer [Const.Integer 1]])) := by
  blaster

example :
    mkCons [ CekValue.VCon (Const.ConstList (.TypeOperator (.TypeArray integer)) [Const.ConstArray integer [Const.Integer 1]])
           , CekValue.VCon (Const.ConstArray (.AtomicType .TypeBool) []) ] = none := by
  blaster

example :
    mkCons [ CekValue.VCon (Const.ConstList (.AtomicType .TypeValue) [Const.Value []])
           , CekValue.VCon (Const.Value []) ]
      = some (CekValue.VCon (Const.ConstList (.AtomicType .TypeValue) [Const.Value [], Const.Value []])) := by
  blaster

end Tests.Issue37
