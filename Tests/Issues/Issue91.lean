import Blaster
import PlutusCore.UPLC

-- https://github.com/input-output-hk/PlutusCoreBlaster/issues/91
--
-- When the ledger evaluates a decoded script it checks (`mkTermToEvaluate`,
-- `evaluateScriptRestricting` and `processLogsAndErrors` in 1.64's
-- `PlutusLedgerApi/Common/Eval.hs`):
--
-- 1. that the script's Plutus Core version is available to its ledger language at the
--    protocol version. Version 1.0.0 is available from the protocol version at which
--    the language is. Version 1.1.0 is available to PlutusV3 from Chang (protocol
--    version 9), but to PlutusV1 and PlutusV2 only from van Rossem (11);
-- 2. that the script, applied to its arguments, has no free variables outside `constr`
--    and `case`, even ones that evaluation would never reach;
-- 3. that a PlutusV3 script returns `unit`.
--
-- The cases for check 1 are those of `testLanguageVersions` in 1.64's
-- `plutus-ledger-api/test/Spec/Versions.hs`, and those for check 2 are those of
-- `testWith` in `Spec/Eval.hs`. Budgets are what 1.64's `uplc evaluate -c` reports for
-- the same programs, with the arguments applied in the text.
--
-- The ledger charges the costs of an evaluation context, which it builds from the cost
-- model parameters in the protocol parameters (`mkEvaluationContext` in 1.64's
-- `PlutusLedgerApi/V*/EvaluationContext.hs`). The tests use each semantics variant's
-- default costs (`defaultEvaluationContext`), except under "Cost model parameters".
namespace Tests.Issue91

open PlutusCore.Data (Data)
open PlutusCore.Default
open PlutusCore.UPLC.CekMachine (State cekExecuteProgram)
open PlutusCore.UPLC.ExBudget (ExBudget)
open PlutusCore.UPLC.FlatEncoding (decodeProgramFromHexString)
open PlutusCore.UPLC.LedgerEvaluation
open PlutusCore.UPLC.ScriptEncoding (deserialiseScriptFromSingleCborHex)
open PlutusCore.UPLC.Term
open PlutusCore.UPLC.Utils (fromHaltState isSuccessfulFor)

/-! ## Helpers -/

private def langs : List PlutusVersion := [.plutusV1, .plutusV2, .plutusV3]

/-- Protocol versions 2 (Shelley) to 12, one past van Rossem. -/
private def pvs : List MajorProtocolVersion := (List.range 11).map (· + 2)

private def v100 : Version := .Version 1 0 0
private def v110 : Version := .Version 1 1 0

/-- Enough for every script below. -/
private def budget : ExBudget := ⟨⟨10_000_000_000⟩, ⟨14_000_000⟩⟩

/-- The error, if any. -/
private def errorOf : Except EvaluationError α → Option EvaluationError
  | .error e => some e
  | .ok _    => none

/-- What the ledger gives for `p`, a script of `lang`, at `pv`, applied to `args`, with
    the costs of `ctx`. -/
private def run (lang : PlutusVersion) (pv : MajorProtocolVersion) (p : Program)
    (args : List Data := []) (b : ExBudget := budget)
    (ctx : EvaluationContext := defaultEvaluationContext lang) : Except EvaluationError ExBudget :=
  evaluateScriptRestricting lang pv ctx b p args

/-- The budget spent, as CPU and memory units, or the error. -/
inductive Outcome
  | ok (cpu mem : Nat)
  | failsWith (e : EvaluationError)
deriving BEq, Repr

private def outcome : Except EvaluationError ExBudget → Outcome
  | .ok b    => .ok b.exBudgetCPU.unExCPU b.exBudgetMemory.unExMemory
  | .error e => .failsWith e

open Outcome (ok failsWith)

/-- Whether the CEK machine alone, with no checks, halts on `p`. -/
private def halts (p : Program) : Bool := (fromHaltState (cekExecuteProgram p [] 100)).isSome

private def unit : Term := .Const .Unit

/-! ## Check 1: Plutus Core versions

`mkTestTerm` in `Spec/Versions.hs` decodes the script, then makes the checks of
`mkTermToEvaluate`; the decoding checks are those of #87 and pass for these scripts
whenever the ledger language is available. -/

/-- `(program 1.0.0 (con unit ()))`: `v100script` in `Spec/Versions.hs`. -/
private def v100script : Program := .Program v100 unit

/-- `(program 1.1.0 (constr 0))`: `v110script`. -/
private def v110script : Program := .Program v110 (.Constr 0 [])

/-- The protocol versions at which `mkTermToEvaluate` accepts `p` as a script of `lang`. -/
private def acceptedAt (lang : PlutusVersion) (p : Program) : List MajorProtocolVersion :=
  pvs.filter fun pv => (mkTermToEvaluate lang pv p []).toBool

/-- From `firstGood` on, as `testOkFrom` in `Spec/Versions.hs`. -/
private def from_ (firstGood : MajorProtocolVersion) : List MajorProtocolVersion :=
  pvs.filter (firstGood ≤ ·)

#guard acceptedAt .plutusV1 v100script == from_ alonzoPV
#guard acceptedAt .plutusV2 v100script == from_ vasilPV
#guard acceptedAt .plutusV3 v100script == from_ changPV
#guard acceptedAt .plutusV1 v110script == from_ vanRossemPV
#guard acceptedAt .plutusV2 v110script == from_ vanRossemPV
#guard acceptedAt .plutusV3 v110script == from_ changPV

-- The table itself.
#guard plcVersionIntroducedIn .plutusV1 v100 == some alonzoPV
#guard plcVersionIntroducedIn .plutusV2 v100 == some vasilPV
#guard plcVersionIntroducedIn .plutusV3 v100 == some changPV
#guard plcVersionIntroducedIn .plutusV1 v110 == some vanRossemPV
#guard plcVersionIntroducedIn .plutusV2 v110 == some vanRossemPV
#guard plcVersionIntroducedIn .plutusV3 v110 == some changPV

-- No other version is ever available: 1.64 checks membership of a set of versions.
#guard [Version.Version 1 2 0, .Version 1 0 1, .Version 1 1 1, .Version 2 0 0, .Version 0 1 0].all
  fun v => langs.all fun lang => pvs.all fun pv => !plcVersionAvailableIn lang pv v

-- The error names the version, the language and the protocol version.
#guard errorOf (run .plutusV1 plominPV v110script) ==
  some (.plutusCoreVersionNotAvailable v110 .plutusV1 plominPV)
#guard errorOf (run .plutusV3 9 (.Program (.Version 1 2 0) unit)) ==
  some (.plutusCoreVersionNotAvailable (.Version 1 2 0) .plutusV3 9)

-- From script bytes: `(program 1.1.0 (con unit ()))` as `uplc convert --of hex` writes
-- it. Decoding accepts it in PlutusV1 at Plomin (protocol version 10); evaluating it
-- does not.
private def v110unitHex : String := "450101004981"

#guard ((deserialiseScriptFromSingleCborHex .plutusV1 plominPV v110unitHex).toOption.map
  fun p => outcome (run .plutusV1 plominPV p)) ==
  some (failsWith (.plutusCoreVersionNotAvailable v110 .plutusV1 plominPV))
#guard ((deserialiseScriptFromSingleCborHex .plutusV1 vanRossemPV v110unitHex).toOption.map
  fun p => outcome (run .plutusV1 vanRossemPV p)) == some (ok 16100 200)

/-! ## Check 2: free variables

Variables are de Bruijn indices from 0 here and from 1 in Flat, where index 0 is never
bound and decodes to `Var (2 ^ 64 - 1)` here (`decodeVar`). The error gives the first
free variable's index as Flat writes it (`FreeIndex`). -/

/-- `(program 1.1.0 (lam x (delay <index 5>)))` in Flat: the issue's example. Index 5,
    counting from 1, reaches four binders past the only one. 1.64's `uplc evaluate`
    rejects it with `FreeIndex 5`. -/
private def issueScript : Option Program := decodeProgramFromHexString "010100210051"

/-- `(program 1.1.0 (lam x (delay x)))` in Flat. -/
private def issueScriptClosed : Option Program := decodeProgramFromHexString "010100210011"

#guard issueScript.map halts == some true
#guard langs.all fun lang =>
  issueScript.map (fun p => errorOf (run lang vanRossemPV p)) == some (some (.freeVariable 5))
-- The closed one passes the check; as a PlutusV3 script it returns a lambda, not `unit`.
#guard issueScriptClosed.map (fun p => outcome (run .plutusV1 vanRossemPV p)) == some (ok 16100 200)
#guard issueScriptClosed.map (fun p => outcome (run .plutusV3 vanRossemPV p)) ==
  some (failsWith .invalidReturnValue)

/-- `t` evaluated as a PlutusV1 script of Plutus Core 1.0.0 at Vasil, as `evalAPI` in
    `Spec/Eval.hs`. -/
private def evalAPI (t : Term) : Option EvaluationError :=
  errorOf (run .plutusV1 vasilPV (.Program v100 t))

/-- Flat's index 0: `var0` in `UntypedPlutusCore/Test/DeBruijn/Bad.hs`. -/
private def var0 : Term := .Var (2 ^ 64 - 1)
/-- `\x y -> x`: `const0` in `Good.hs`. -/
private def const0 : Term := .Lam (.Lam (.Var 1))
/-- `fun0var0` in `Bad.hs`. -/
private def fun0var0 : Term := .Lam var0
private def ifThenElse (c t e : Term) : Term :=
  .Apply (.Apply (.Apply (.Force (.Builtin .IfThenElse)) c) t) e
private def true_ : Term := .Const (.Bool true)

/-- The terms of `testWith` in `Spec/Eval.hs`, each of which fails the check. -/
private def spec : List (String × Term) :=
  [ ("delay0",     .Delay var0)
  , ("fun0var0",   fun0var0)
  , ("const0var0", .Apply (.Apply const0 unit) fun0var0)
  , ("iteLazy0",   ifThenElse true_ (.Delay true_) (.Delay var0))
  , ("iteStrict0", ifThenElse true_ true_ var0)
  ]

#guard spec.all fun (_, t) => evalAPI t == some (.freeVariable 0)
-- The CEK machine alone reaches no free variable in any but `iteStrict0`.
#guard spec.map (fun (n, t) => (n, halts (.Program v100 t))) ==
  [("delay0", true), ("fun0var0", true), ("const0var0", true), ("iteLazy0", true), ("iteStrict0", false)]
-- With bound variables in their place they pass.
#guard evalAPI (.Delay unit) == none
#guard evalAPI (.Lam (.Var 0)) == none
#guard evalAPI (.Apply (.Apply const0 unit) (.Lam (.Var 0))) == none
#guard evalAPI (ifThenElse true_ (.Delay true_) (.Delay true_)) == none

/-- `n` lambdas around `body`. -/
private def lams : Nat → Term → Term
  | 0, body     => body
  | n + 1, body => .Lam (lams n body)

-- Under `n` binders, indices below `n` are bound: `deepFun0` in `Good.hs`. Flat's
-- index 0 never is.
#guard (List.range 20).all fun n => firstFreeIndex 0 (lams (n + 1) (.Var n)) == none
#guard (List.range 20).all fun n => firstFreeIndex 0 (lams n (.Var n)) == some (n + 1)
#guard (List.range 20).all fun n => firstFreeIndex 0 (lams n var0) == some 0
-- The function is checked before its argument.
#guard firstFreeIndex 0 (.Apply (.Lam (.Var 3)) (.Var 1)) == some 4

/-- Places for a subterm in a PlutusV3 script that returns `unit`, none of which
    evaluation reaches but the first. -/
private def contexts : List (String × (Term → Term)) :=
  [ ("the script",                       fun t => t)
  , ("an argument never forced",         fun t => .Apply (.Lam unit) (.Delay t))
  , ("a lambda never applied",           fun t => .Apply (.Lam unit) (.Lam t))
  , ("a case branch not taken",          fun t => .Case (.Constr 0 []) [unit, t])
  , ("a constr field",                   fun t => .Case (.Constr 0 [.Delay t]) [.Lam unit])
  , ("a builtin argument never forced",
      fun t => .Force (ifThenElse true_ (.Delay unit) (.Delay t)))
  ]

/-- A variable that is free under up to 5 binders: Flat's index 6. -/
private def free : Term := .Var 5

private def v3 (t : Term) : Option EvaluationError := errorOf (run .plutusV3 vanRossemPV (.Program v110 t))

-- `checkScope` looks inside neither `case` nor `constr`, so a free variable there that
-- evaluation never reaches passes. These, and the results below, are what 1.64's
-- `plutus --run` gives for the same Flat programs: it makes the same check, then
-- evaluates the program.
#guard contexts.all fun (_, c) => v3 (c unit) == none
#guard contexts.map (fun (n, c) => (n, v3 (c free))) ==
  [ ("the script", some (.freeVariable 6)), ("an argument never forced", some (.freeVariable 6))
  , ("a lambda never applied", some (.freeVariable 6)), ("a case branch not taken", none)
  , ("a constr field", none), ("a builtin argument never forced", some (.freeVariable 6)) ]
#guard contexts.all fun (n, c) => halts (.Program v110 (c free)) == (n != "the script")
#guard outcome (run .plutusV3 vanRossemPV (.Program v110 (.Case (.Constr 0 []) [unit, free]))) ==
  ok 48100 400
#guard outcome (run .plutusV3 vanRossemPV (.Program v110 (.Case (.Constr 0 [.Delay free]) [.Lam unit]))) ==
  ok 80100 600
#guard v3 (.Case (.Constr 0 []) [unit, var0]) == none
-- Not even at the scrutinee: a free variable that evaluation reaches fails it.
#guard v3 (.Case free [unit]) == some .cekError
-- The first free variable outside `case` is reported, even after one inside:
-- `[(lam x (case (constr 0) (con unit ()) <index 9>)) (lam y <index 7>)]`.
#guard v3 (.Apply (.Lam (.Case (.Constr 0 []) [unit, .Var 8])) (.Lam (.Var 6))) == some (.freeVariable 7)

-- The arguments bind no variables: a script whose body is a lambda with a free
-- variable fails even when applied to one.
#guard errorOf (run .plutusV3 vanRossemPV (.Program v110 (.Lam free)) [.I 5]) == some (.freeVariable 6)

/-! ## Check 3: the value a script returns -/

/-- Some values that aren't `unit`. -/
private def notUnit : List Term :=
  [ true_, .Const (.Integer 0), .Const (.Data (.I 0)), .Constr 0 [], .Lam unit, .Delay unit
  , .Builtin .AddInteger ]

#guard notUnit.all fun t => v3 t == some .invalidReturnValue
#guard notUnit.all fun t => ([.plutusV1, .plutusV2] : List PlutusVersion).all fun lang =>
  errorOf (run lang vanRossemPV (.Program v110 t)) == none

#guard outcome (run .plutusV3 vanRossemPV v100script) == ok 16100 200
#guard outcome (run .plutusV3 vanRossemPV (.Program v110 true_)) == failsWith .invalidReturnValue
#guard outcome (run .plutusV2 vanRossemPV (.Program v110 true_)) == ok 16100 200
-- Variant A charges 23000 CPU units for a step, not 16000.
#guard outcome (run .plutusV1 alonzoPV (.Program v100 true_)) == ok 23100 200

-- `[(lam a (lam b a)) (con unit ())]` returns a lambda.
private def partialConst : Program := .Program v110 (.Apply const0 unit)
#guard outcome (run .plutusV1 vanRossemPV partialConst) == ok 64100 500
#guard outcome (run .plutusV3 vanRossemPV partialConst) == failsWith .invalidReturnValue

/-! ## Arguments

The arguments are `data` constants, applied in order. -/

/-- `(lam d (con unit ()))`. -/
private def ignoreArg : Program := .Program v110 (.Lam unit)
/-- `(lam d d)`. -/
private def returnArg : Program := .Program v110 (.Lam (.Var 0))

-- `[(lam d (con unit ())) (con data (I 5))]` costs 64100 CPU and 500 memory units
-- under variants C and E.
#guard outcome (run .plutusV3 changPV ignoreArg [.I 5]) == ok 64100 500
#guard outcome (run .plutusV3 vanRossemPV ignoreArg [.I 5]) == ok 64100 500
-- Without the argument it returns a lambda.
#guard outcome (run .plutusV3 vanRossemPV ignoreArg) == failsWith .invalidReturnValue
#guard outcome (run .plutusV2 vanRossemPV ignoreArg) == ok 16100 200
-- With it, `(lam d d)` returns `data`.
#guard outcome (run .plutusV3 vanRossemPV returnArg [.I 5]) == failsWith .invalidReturnValue
#guard outcome (run .plutusV2 vanRossemPV returnArg [.I 5]) == ok 64100 500
-- One argument too many: `unit` can't be applied.
#guard outcome (run .plutusV3 vanRossemPV ignoreArg [.I 5, .I 6]) == failsWith .cekError

/-- `(lam a (lam b (force [(force (builtin ifThenElse)) [(builtin equalsData) a (con data (I 5))]
    (delay (con unit ())) (delay (error))])))`: `unit` if the first argument is `I 5`,
    and an error otherwise. -/
private def firstIs5 : Program :=
  .Program v110 (.Lam (.Lam (.Force (ifThenElse
    (.Apply (.Apply (.Builtin .EqualsData) (.Var 1)) (.Const (.Data (.I 5))))
    (.Delay unit) (.Delay .Error)))))

#guard outcome (run .plutusV3 vanRossemPV firstIs5 [.I 5, .I 6]) == ok 1430692 2102
#guard outcome (run .plutusV3 vanRossemPV firstIs5 [.I 6, .I 5]) == failsWith .cekError

/-! ## Evaluation errors and budgets -/

#guard langs.all fun lang =>
  outcome (run lang vanRossemPV (.Program v100 .Error)) == failsWith .cekError

-- `(con unit ())` costs exactly 16100 CPU and 200 memory units.
#guard outcome (run .plutusV3 vanRossemPV v100script [] ⟨⟨16100⟩, ⟨200⟩⟩) == ok 16100 200
#guard outcome (run .plutusV3 vanRossemPV v100script [] ⟨⟨16099⟩, ⟨200⟩⟩) == failsWith .budgetExhausted
#guard outcome (run .plutusV3 vanRossemPV v100script [] ⟨⟨16100⟩, ⟨199⟩⟩) == failsWith .budgetExhausted

/-! ## Cost model parameters

The ledger's cost model parameters replace the numbers of each semantics variant's
default cost model, but not its shapes (`applyCostModelParams`). -/

/-- PlutusV1's cost model parameters in mainnet's Alonzo genesis
    (`https://book.world.dev.cardano.org/environments/mainnet/alonzo-genesis.json`), in
    the order of `paramNamesV1`. The genesis gives them by name, from before `blake2b`
    became `blake2b_256` and `verifySignature` became `verifyEd25519Signature`; sorted by
    those names, they are the first 166 of `paramNamesV1`. -/
private def alonzoGenesisV1 : List Int := [
  197209, 0, 1, 1, 396231, 621, 0, 1, 150000, 1000,
  0, 1, 150000, 32, 2477736, 29175, 4, 29773, 100, 29773,
  100, 29773, 100, 29773, 100, 29773, 100, 29773, 100, 100,
  100, 29773, 100, 150000, 32, 150000, 32, 150000, 32, 150000,
  1000, 0, 1, 150000, 32, 150000, 1000, 0, 8, 148000,
  425507, 118, 0, 1, 1, 150000, 1000, 0, 8, 150000,
  112536, 247, 1, 150000, 10000, 1, 136542, 1326, 1, 1000,
  150000, 1000, 1, 150000, 32, 150000, 32, 150000, 32, 1,
  1, 150000, 1, 150000, 4, 103599, 248, 1, 103599, 248,
  1, 145276, 1366, 1, 179690, 497, 1, 150000, 32, 150000,
  32, 150000, 32, 150000, 32, 150000, 32, 150000, 32, 148000,
  425507, 118, 0, 1, 1, 61516, 11218, 0, 1, 150000,
  32, 148000, 425507, 118, 0, 1, 1, 148000, 425507, 118,
  0, 1, 1, 2477736, 29175, 4, 0, 82363, 4, 150000,
  5000, 0, 1, 150000, 32, 197209, 0, 1, 1, 150000,
  32, 150000, 32, 150000, 32, 150000, 32, 150000, 32, 150000,
  32, 150000, 32, 3345831, 1, 1 ]

private def alonzoV1 : Option EvaluationContext := (mkEvaluationContext .plutusV1 alonzoGenesisV1).toOption

-- The parameters of the 166 builtins and costs added since get `int64Max`.
#guard (tagWithParamNames .plutusV1 alonzoGenesisV1).2 == [.tooFewParams 332 166]
#guard alonzoV1.isSome

-- `(con bool True)` under variant A: 100 to start and 29773 for the constant, where the
-- default is 23000. A budget of 25000 CPU units suffices for the default costs, but not
-- for mainnet's at Alonzo.
#guard alonzoV1.map (fun ctx => outcome (run .plutusV1 alonzoPV (.Program v100 true_) [] budget ctx)) ==
  some (ok 29873 200)
#guard outcome (run .plutusV1 alonzoPV (.Program v100 true_) [] ⟨⟨25000⟩, ⟨200⟩⟩) == ok 23100 200
#guard alonzoV1.map (fun ctx => outcome (run .plutusV1 alonzoPV (.Program v100 true_) [] ⟨⟨25000⟩, ⟨200⟩⟩ ctx)) ==
  some (failsWith .budgetExhausted)
-- `[(builtin addInteger) (con integer 1) (con integer 2)]`: five steps of 29773 and 100,
-- and `addInteger`'s 197209 + 0 * 1 CPU and 1 + 1 * 1 memory units, where variant A's
-- defaults are 205665 + 812 * 1 and 1 + 1 * 1.
private def add12 : Program :=
  .Program v100 (.Apply (.Apply (.Builtin .AddInteger) (.Const (.Integer 1))) (.Const (.Integer 2)))
#guard alonzoV1.map (fun ctx => outcome (run .plutusV1 alonzoPV add12 [] budget ctx)) ==
  some (ok (100 + 5 * 29773 + 197209) (100 + 5 * 100 + 2))
#guard outcome (run .plutusV1 alonzoPV add12) == ok (100 + 5 * 23000 + 205665 + 812) (100 + 5 * 100 + 2)

-- The same parameters go to every variant of the language: at van Rossem (variant D),
-- the constant costs 29773 too. `serialiseData`, which PlutusV1 has from van Rossem,
-- costs `int64Max`, beyond any budget: its parameters come after Alonzo's 166.
#guard alonzoV1.map (fun ctx => outcome (run .plutusV1 vanRossemPV (.Program v100 true_) [] budget ctx)) ==
  some (ok 29873 200)
#guard paramNamesV1[166]? == some "serialiseData-cpu-arguments-intercept"
/-- `[(builtin serialiseData) (con data (I 1))]`. -/
private def serialiseI1 : Program :=
  .Program v110 (.Apply (.Builtin .SerializeData) (.Const (.Data (.I 1))))
#guard alonzoV1.map (fun ctx => outcome (run .plutusV1 vanRossemPV serialiseI1 [] budget ctx)) ==
  some (failsWith .budgetExhausted)
#guard outcome (run .plutusV1 vanRossemPV serialiseI1) matches ok _ _

/-! ## The order of the checks -/

-- The version before free variables.
#guard errorOf (run .plutusV1 plominPV (.Program v110 free)) ==
  some (.plutusCoreVersionNotAvailable v110 .plutusV1 plominPV)
-- Free variables before evaluation, even out of budget.
#guard errorOf (run .plutusV3 vanRossemPV (.Program v110 (.Apply .Error free))) == some (.freeVariable 6)
#guard errorOf (run .plutusV3 vanRossemPV (.Program v110 free) [] ⟨⟨0⟩, ⟨0⟩⟩) == some (.freeVariable 6)
-- Evaluation before the return value.
#guard errorOf (run .plutusV3 vanRossemPV (.Program v110 true_) [] ⟨⟨0⟩, ⟨0⟩⟩) == some .budgetExhausted

/-! ## `isSuccessfulFor` with Blaster -/

/-- `[(lam y (con unit ())) (con integer x)]`. -/
private def ignoreInt (x : Int) : Program := .Program v110 (.Apply (.Lam unit) (.Const (.Integer x)))
/-- `[(lam y y) (con integer x)]`. -/
private def returnInt (x : Int) : Program := .Program v110 (.Apply (.Lam (.Var 0)) (.Const (.Integer x)))

example : ∀ x : Int, isSuccessfulFor .plutusV3 (cekExecuteProgram (ignoreInt x) [] 20) := by blaster
example : ∀ x : Int, ¬ isSuccessfulFor .plutusV3 (cekExecuteProgram (returnInt x) [] 20) := by blaster
example : ∀ x : Int, isSuccessfulFor .plutusV2 (cekExecuteProgram (returnInt x) [] 20) := by blaster

end Tests.Issue91
