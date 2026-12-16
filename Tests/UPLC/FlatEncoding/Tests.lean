import PlutusCore.UPLC.FlatEncoding.Basic

namespace PlutusCore.UPLC.FlatEncoding

open PlutusCore.UPLC.Term
open PlutusCore.UPLC.FlatEncoding.Internal

example : decodeFixedNat 8 [true, true, true, true, false, false, false, false] = .some ([], 0xF0)      := by rfl
example : decodeFixedNat 7 [true, true, true, true, false, false, false, false] = .some ([false], 0x78) := by rfl

example : decodeList (decodeFixedNat 2) [true, false, true, true, true, false, false] = .some ([], [1, 2]) := by native_decide

example : decodeNat [false, false, true, false, true, false, true, false] = .some ([], 42) := by native_decide
example : decodeNat ([true]  ++ [true , true , true , true , true , true , true ]
                  ++ [false] ++ [false, false, false, false, false, false, true ]) = .some ([], 255) := by native_decide
example : decodeNat ([true]  ++ [false, false, false, false, false, false, false]
                  ++ [true]  ++ [false, false, false, false, false, false, false]
                  ++ [false] ++ [false, false, false, false, false, false, true ]) = .some ([], 16384) := by native_decide

-- Spec C.5. Example

/-- info: some
  (Program.Program (Version.Version 5 0 2)
    (((Term.Builtin BuiltinFun.IndexByteString).Apply
          (Term.Term.Const (Const.ByteString { data := "\x1a_x6%î" }))).Apply
      (Term.Term.Const (Const.Integer 54321)))) -/
#guard_msgs in
#eval decodeProgramFromHexString "0500023371C911071A5F783625EE8C004838B40181"

/-- info: some (Program.Program (Version.Version 1 0 0) (Term.Var 0).Lam.Delay.Lam.Lam.Lam) -/
#guard_msgs in
#eval decodeProgramFromHexString "0100002221200101"

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (((Term.Builtin BuiltinFun.AddInteger).Apply (Term.Term.Const (Const.Integer 16))).Apply
      (Term.Term.Const (Const.Integer 26)))) -/
#guard_msgs in
#eval decodeProgramFromHexString "01000033700901024069"

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (((Term.Builtin BuiltinFun.AddInteger).Apply (Term.Term.Const (Const.Integer 16))).Apply (Term.Var 0)).Lam) -/
#guard_msgs in
#eval decodeProgramFromHexString "01000023370090100009"

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (((Term.Builtin BuiltinFun.AddInteger).Apply (Term.Term.Const (Const.Integer 16))).Apply
            (Term.Var 0)).Delay.Force.Lam) -/
#guard_msgs in
#eval decodeProgramFromHexString "0100002513370090100009"

/-- info: some (Program.Program (Version.Version 1 0 0) Term.Error.Delay.Force.Lam) -/
#guard_msgs in
#eval decodeProgramFromHexString "010000251601"

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (((Term.Var 0).Apply (Term.Var 0)).Lam.Apply ((Term.Var 0).Apply (Term.Var 0)).Lam)) -/
#guard_msgs in
#eval decodeProgramFromHexString "010000323001001230010011"

/-- info: some (Program.Program (Version.Version 1 0 0) (Term.Var 0).Lam.Lam.Lam.Lam.Lam) -/
#guard_msgs in
#eval decodeProgramFromHexString "0100002222200101"

/-- info: some (Program.Program (Version.Version 1 0 0) Term.Error) -/
#guard_msgs in
#eval decodeProgramFromHexString "01000061"

/-- info: some (Program.Program (Version.Version 1 0 0) (Term.Builtin BuiltinFun.AddInteger)) -/
#guard_msgs in
#eval decodeProgramFromHexString "0100007001"

/-- info: some (Program.Program (Version.Version 1 0 0) (Term.Term.Const (Const.Integer 21))) -/
#guard_msgs in
#eval decodeProgramFromHexString "010000480a81"

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (Term.Term.Const (Const.ConstList (BuiltinType.AtomicType AtomicType.TypeInteger) [])))
-/
#guard_msgs in
#eval decodeProgramFromHexString "0100004bd601"

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (Term.Term.Const
      (Const.ConstList
        (BuiltinType.TypeOperator (TypeOperator.TypeList (BuiltinType.AtomicType AtomicType.TypeInteger))) [])))
-/
#guard_msgs in
#eval decodeProgramFromHexString "0100004bd6f581"

-- Aiken's Flat encoder emits these typed empty lists. BLS elements themselves
-- cannot be serialized, but decoding an empty list never decodes an element.
#guard match decodeProgramFromHexString "0101004bd721" with
  | some (.Program _ (.Const (.ConstList (.AtomicType .TypeBls12_381_G1_element) []))) => true
  | _ => false

#guard match decodeProgramFromHexString "0101004bd741" with
  | some (.Program _ (.Const (.ConstList (.AtomicType .TypeBls12_381_G2_element) []))) => true
  | _ => false

-- The reference Plutus type decoder also recognizes the ML result tag.
#guard match decodeProgramFromHexString "0101004bd761" with
  | some (.Program _ (.Const (.ConstList (.AtomicType .TypeBls12_381_MlResult) []))) => true
  | _ => false

-- Setting the list's element-present bit requires decoding a BLS value,
-- which the reference Flat decoders reject for all three types.
#guard (decodeProgramFromHexString "0101004bd729").isNone
#guard (decodeProgramFromHexString "0101004bd749").isNone
#guard (decodeProgramFromHexString "0101004bd769").isNone

-- A nonempty outer list can still contain an empty BLS-typed inner list.
#guard match decodeProgramFromHexString "0101004bd6f5ca01" with
  | some (.Program _ (.Const (.ConstList (.TypeOperator (.TypeList (.AtomicType .TypeBls12_381_G1_element)))
      [.ConstList (.AtomicType .TypeBls12_381_G1_element) []]))) => true
  | _ => false

-- Direct BLS constants likewise have no Flat value decoder.
#guard (decodeProgramFromHexString "0101004c81").isNone
#guard (decodeProgramFromHexString "0101004d01").isNone
#guard (decodeProgramFromHexString "0101004d81").isNone

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (Term.Term.Const (Const.ConstArray (BuiltinType.AtomicType AtomicType.TypeInteger) [])))
-/
#guard_msgs in
#eval decodeProgramFromHexString "0100004bf201"

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (Term.Term.Const (Const.ConstArray (BuiltinType.AtomicType AtomicType.TypeInteger) [Const.Integer 16])))
-/
#guard_msgs in
#eval decodeProgramFromHexString "0100004bf20901"

/-- info: some
  (Program.Program (Version.Version 1 0 0)
    (Term.Term.Const
      (Const.ConstList
        (BuiltinType.TypeOperator (TypeOperator.TypeList (BuiltinType.AtomicType AtomicType.TypeInteger)))
        [Const.ConstList (BuiltinType.AtomicType AtomicType.TypeInteger) [Const.Integer 0],
          Const.ConstList (BuiltinType.AtomicType AtomicType.TypeInteger)
            [Const.Integer 0, Const.Integer 1, Const.Integer 2],
          Const.ConstList (BuiltinType.AtomicType AtomicType.TypeInteger)
            [Const.Integer 4, Const.Integer 5, Const.Integer 2]])))
-/
#guard_msgs in
#eval decodeProgramFromHexString "0100004bd6f583006010282308854101"

example : Option.isSome (decodeProgramFromHexString "0100003232323232323232323232323232323232323232323232323232323232323232323232322225333023323232323232323232533302C3370E9001001099191929981019809001981880389919191919191919191919191919191919191919299982199B87480100084C8C8C8C8C94CC0E4CDC38058060A99982419B8753330483370E6EB4C128095200014800054CCC120CDC39BAD304A0254800852002153330483370E6EB4C128095200414801054CCC120CDC39BAD304A025480185200614802120001323232533304B3370E900200109929981E99B873304B2253330450011480004CDC018179BAB305230500013002304F0010083304B2253330450011480004CDC018179BAB305230500013002304F001007153303D3375E0020122A6607A6605E00A00C2A6607A66E24CDC119B8101101E0153370466E040500540784CDC499B823370202203C02666E08CDC080900980F18268008B182700118238009BAA00A153330483370EA66609066E1CDD69825012A4000290000A99982419B87375A609404A90010A40042A66609066E1CDD69825012A4008290020A99982419B87375A609404A90030A400C29004240042646464A66609666E1D200400213253303D3370E6609644A66608A00229000099B80302F375660A460A00026004609E0020106609644A66608A00229000099B80302F375660A460A00026004609E00200E2A6607A66EBC00402454CC0F4CC0BC01401854CC0F4CDC499B823370202203C02A66E08CDC080A00A80F099B893370466E0404407804CCDC119B8101201301E304D00116304E002304700137540142A66609066E1D4CCC120CDC39BAD304A0254800052000153330483370E6EB4C128095200214800854CCC120CDC39BAD304A0254801052004153330483370E6EB4C128095200614801852008480104C8C8C94CC0F0CDC3998251129998220008A4000266E00C0B8DD59828982780098011827000803998251129998220008A4000266E00C0B8DD598289827800980118270008030A9981E198170020028A9981E19B873370202003A90000A9981E299982599B8848000CDC080980A099B89302D3370466E04044048CDC019B8201402F3370466E0404C050CDC099B810030020013370402466E08CDC080980A19B8133702006004002266E24C0B4CDC119B810130143370066E080480BCCDC119B810110123370266E0400C008004CDC100A19B823370202202466E04CDC0801801000899991119191919191919191919191919191919192998281982119BA548000CC160C184044CC160C184040CC160C18403CCC160C184038CC160DD41BAD306100D3305837506EB4C184030CC160DD41BAD306100B3305837506EB4C18400CCC160DD41BAD30610023305837506EB4C184004CC160DD41BAD3061306000133058374E6EB0C184018CC160DD49BAE30610053305837526EB8C184010CC160DD41BAD3061306000405A01415330505330503371266E0810D4CCC17CCDC424000026266E04DD698308009BAD30610081337026EB4C184C180004DD69830803A99982F99B884800004C4CDC10099BAD306100B1337040246EB4C18402C54CC140CDC4299982F99B884800004C4CDC10099BAD306100B1337040246EB4C18402CCDC102199B80533305F337109000009899B81375A60C20026EB4C1840204CDC09BAD30613060001375A60C200E90010A9982819B8933704086A6660BE66E2120000131337026EB4C18400CDD69830805099B81375A60C20046EB4C1840254CCC17CCDC424000026266E0804CDD69830806099B82012375A60C2018266E214CCC17CCDC424000026266E0804CDD69830806099B82012375A60C201866E0810CCDC0299982F99B884800004C4CDC09BAD3061003375A60C2014266E04DD698308011BAD30610094800854CCC17CCDC4240000262A660A066E1CDD698308049BAD306100213370E6EB4C18401CDD6983098300008A9982819B87375A60C20146EB4C18400C4CDC39BAD3061008375A60C200260BE00260BC002608260BE02260B800260B600260B400260B200260B000260AE00260AC00260AA00260A800260A600260A400260A200260A000260A205C64646464018A66609C66E1D2000002132323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232323232325333080013370E6E340052038132323232323232324994CCC1F800452616308701003375A002610C020026108020066EB8004C20C04004C2040400C58DD7000984000800983F001999183E11299983B000883D09983C18019840808009801184000800919191919002A9998400099B87480000084C8C8C8C8C8C8C926533307D001149858C218040194CCC21004CDC3A400000426464A66610C0266E1CDC6800A40702646493299983F0008A4C2C610E020062C6EB8004C2180400454CCC21004CDC3A400400426464A66610C0266E1CDC6800A40702646493299983F0008A4C2C610E020062C6EB8004C2180400458C21C04008C20004004DD50009841008008A9998400099B87480080084C8C8C8C8C8C8C8C8C8C926533308001001149858C2240400CDD68009844008009843008019BAD001308501001308301003375A0026104020022C61060200460F80026EA8004DD6000983E800983D8019BAD001307A0013078003375A00260EE00260EA0066EB4004C1D0004C1C800CDD6800983880098378019BAD001306E001306C003375A00260D600260D20066EB4004C1A0004C1980194CCC190CDC3A40000042646464A6660CEA660AC66E1C005200013370E002901C0991919299983519B89371A00290200991924CA6660C40022930B18358018B1BAE001306A001306800416371A0026EB8004C19800458C19C008C180004DD500098310009830003299982F19B87480000084C8C8C94CCC1854CC140CDC3800A4000266E1C005203813232325333064337126E340052040132324994CCC17000452616306500316375C00260C800260C40082C6E34004DD700098300008B1830801182D0009BAA001305C001305A00653330583370E90000010991919299982DA9982519B87001480004CDC3800A40702646464A6660BC66E24DC6800A40802646493299982B0008A4C2C60BE0062C6EB8004C178004C17001058DC68009BAE001305A00116305B0023054001375400260AC00260A800CA6660A466E1D2000002132323253330555330443370E0029000099B87001480E04C8C8C94CCC160CDC49B8D001481004C8C9265333050001149858C16400C58DD7000982C000982B0020B1B8D001375C00260A80022C60AA004609C0026EA8004C14000458C144008C128004DD500419B81013014337020220246EB4C130C0D0C1340A8DD69825981A18260149BAD304A3034304B028153330483370EA66609066E1CDD69825012A4000290000A99982419B87375A609404A90010A40042A66609066E1CDD69825012A4008290020A99982419B87375A609404A90030A400C290042400C2646464606266064609A0020046EB0C130C8C130C130C130C130C0C0004C1340A8DD5982598199826000982501209919181819818A60126D8799FD87A9F581CB7F10508F0BCA230B30172C17AE98FC11846FF573B4B91B4EA41FFC6FFFF0000137566096606660980026094048609202A60900246EACC11C048DD5982300798228008B1823001181F8009BAA0013041304000C3040303F009375A607E6072608000E6EB4C0F8C0E0C0FC03CDD6981E981C181F0029BAD303C303B303D004375A6076607460780186EB4C0E8C0EC008DD6981C981D0051981180B002981B000981B981B181A806181A000981A800998181129998150008B0A99981999B8733026323756606C606A606E002606A00200690010981A80089801181A000801181918198081BAC30313030303000A375A6060605660620026603401A605E605C00A605C0022C605E00460500026EA8C0ACC0A8014C0AC004CC894CCC0A4CDC4001240002C2666050444A66605866E1C00920001302E00113300333702004900118168008010009BAD30293028004001375860500026050604E002604E004604C0042930B1980F111299980C800880109980199B8000248008C08C005200023370290000009119BAF374E60440046E9CC08800520C09A0C2301D300600123300124A229408CC00800C004888CC068894CCC050004489400454CCC074CDD7980D980F80080209802980F80089801180F0008009191118010019BAD301C00123018300200123017300200123016301100122323232323232323374A90001980A9BA83370266E04CC03C004C07801CDD6980F0021BAD301E00233015375066E04CDC099807800980F0031BAD301E003375A603C603A0046602A6EA0CDC080519807800980F0029980A9BA8533301C53300B323253300F3371E6EB8C080C07C008DD71810180F800899B8F375C60400046EB8C080004C080054C07CC07801C4C8C94CC03CCDC79BAE3020301F002375C6040603E002266E3CDD718100011BAE30200013020015301F301E0061480004CC03C00405005CDD5980E980E180F003980D800980D000980A180C800980C000980B800980B180C001241FDFFFFFFFFFFFFFFFE02466024002004294488CCC04400800400C52811191998020019BAE3012001375C602460220026024002444666600800490001199980280124000EB4DD5800801918011BA900122223300D2253330070011005153330103375E601C602400200C2600860286024002260046022002002AAE7CCDD2A4000660026EA4008CC004DD4801001ABA0489004BD70118031801000918029802800AAB9D2323002233002002001230022330020020015734AE895D0918011BAA0015573D")
  := by native_decide

-- `value` constants (type tag 13). Every vector below was checked against the
-- Plutus 1.64.0.0 `uplc` executable (`evaluate --if flat-namedDeBruijn`). The
-- Haskell Flat `Value` decoder (`buildValueWith`) is strict, unlike the text
-- parser: it rejects non-canonical payloads instead of normalising them.

private def decodedValue? (hex : String) : Option PlutusCore.Value.Value :=
  match decodeProgramFromHexString hex with
  | some (.Program _ (.Const (.Value v))) => some v
  | _ => none

private def bstr (s : String) : PlutusCore.ByteString.ByteString := ⟨s⟩

-- (con value [])
#guard decodedValue? "0101004e81" == some []

-- (con value [(#aa, [(#bb, 5)])])
#guard decodedValue? "0101004ea101aa008101bb000a01" == some [(bstr "\xaa", [(bstr "\xbb", 5)])]

-- (con value [(#, [(#, -1)]), (#aa, [(#aa, 2^127-1), (#bb, -2^127)]), (#bb, [(#cc, 7)])])
#guard decodedValue? "0101004ea1008100014101aa008101aa00feffffffffffffffffffffffffffffffffff038101bb00ffffffffffffffffffffffffffffffffffff034101bb008101cc000e01"
  == some [ (bstr "",     [(bstr "", -1)])
          , (bstr "\xaa", [(bstr "\xaa", 170141183460469231731687303715884105727),
                           (bstr "\xbb", -170141183460469231731687303715884105728)])
          , (bstr "\xbb", [(bstr "\xcc", 7)]) ]

-- 32-byte currency symbol and token name
#guard (decodedValue? "0101004ea120aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa008120bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb000201").isSome

-- (con (list value) [[(#aa, [(#bb, 5)])]])
#guard match decodeProgramFromHexString "0101004bd7ad01aa008101bb000a01" with
  | some (.Program _ (.Const (.ConstList (.AtomicType .TypeValue) [.Value v]))) => v == [(bstr "\xaa", [(bstr "\xbb", 5)])]
  | _ => false

-- Rejected by the 1.64 decoder:
-- currency symbol of 33 bytes
#guard (decodeProgramFromHexString "0101004ea121aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa008101bb000201").isNone
-- token name of 33 bytes
#guard (decodeProgramFromHexString "0101004ea101aa008121bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb000201").isNone
-- currencies out of order: [(#bb, ..), (#aa, ..)]
#guard (decodeProgramFromHexString "0101004ea101bb008101aa00024101aa008101aa000201").isNone
-- duplicate currency: [(#aa, [(#aa, 1)]), (#aa, [(#bb, 1)])]
#guard (decodeProgramFromHexString "0101004ea101aa008101aa00024101aa008101bb000201").isNone
-- tokens out of order: [(#aa, [(#bb, 1), (#aa, 1)])]
#guard (decodeProgramFromHexString "0101004ea101aa008101bb00028101aa000201").isNone
-- duplicate token: [(#aa, [(#aa, 1), (#aa, 2)])]
#guard (decodeProgramFromHexString "0101004ea101aa008101aa00028101aa000401").isNone
-- zero quantity: [(#aa, [(#aa, 0)])]
#guard (decodeProgramFromHexString "0101004ea101aa008101aa000001").isNone
-- empty inner map: [(#aa, [])]
#guard (decodeProgramFromHexString "0101004ea101aa0001").isNone
-- quantity 2^127
#guard (decodeProgramFromHexString "0101004ea101aa008101aa008080808080808080808080808080808080800401").isNone
-- quantity -2^127 - 1
#guard (decodeProgramFromHexString "0101004ea101aa008101aa008180808080808080808080808080808080800401").isNone

-- Padding and 64-bit naturals. Every vector below was checked against the Plutus
-- 1.64.0.0 `uplc` executable (`evaluate --if flat`).

private def termOf? (hex : String) : Option Term :=
  (decodeProgramFromHexString hex).map fun (.Program _ t) => t

-- Padding is any number of `0` bits, then a `1`, so it may be longer than a byte:
-- `(program 1.0.0 (error))` padded with 16 and with 24 bits.
#guard decodeProgramFromHexString "0100006001" == some (.Program (.Version 1 0 0) .Error)
#guard decodeProgramFromHexString "010000600001" == some (.Program (.Version 1 0 0) .Error)
-- It must still end with a `1`.
#guard (decodeProgramFromHexString "01000060").isNone

-- The same holds before the chunks of a bytestring: `(con bytestring #)` and
-- `(con string "a")` with 14 bits of padding before them.
#guard termOf? "0100004880010001" == some (.Const (.ByteString (bstr "")))
#guard termOf? "01000049000101610001" == some (.Const (.String "a"))
-- But the chunks must start on a byte boundary (1.64: "usedBits /= 0"):
-- `(con bytestring #)` with 1 and 7 bits of padding, which end 3 and 1 bits past one.
#guard (decodeProgramFromHexString "01000048a001").isNone
#guard (decodeProgramFromHexString "01000048808001").isNone

-- A de Bruijn index is a `Word64`. 1.64 decodes index 0, which refers to no binder,
-- and rejects it only when it checks the scope of the program (`FreeIndex 0`).
-- `Term.Var` counts from 0, so index `n` decodes to `n - 1` modulo 2 ^ 64.
#guard termOf? "0100000001" == some (.Var (2 ^ 64 - 1))
#guard termOf? "0100000ffffffffffffffffff011" == some (.Var (2 ^ 64 - 2))
#guard (decodeProgramFromHexString "0100000808080808080808080021").isNone -- index 2 ^ 64
-- A `Word64` has at most ten 7-bit chunks, even a small one ("Unexpected extra byte in
-- unsigned integer"): `(lam x x)` with index 1 in ten and in eleven chunks.
#guard termOf? "010000208180808080808080800001" == some (.Lam (.Var 0))
#guard (decodeProgramFromHexString "01000020818080808080808080800001").isNone

-- A `constr` tag is a `Word64` too: tags 2 ^ 64 - 1 and 2 ^ 64, and tag 0 in ten and
-- in eleven chunks.
#guard termOf? "0101008ffffffffffffffffff011" == some (.Constr (2 ^ 64 - 1) [])
#guard (decodeProgramFromHexString "0101008808080808080808080021").isNone
#guard termOf? "0101008808080808080808080001" == some (.Constr 0 [])
#guard (decodeProgramFromHexString "010100880808080808080808080001").isNone

end PlutusCore.UPLC.FlatEncoding
