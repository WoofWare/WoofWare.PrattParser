namespace WoofWare.PrattParser.Test

open NUnit.Framework
open FsUnitTyped
open WoofWare.PrattParser

[<TestFixture>]
module TestAlternatives =
    let private atom _ token =
        if 'a' <= token && token <= 'z' then
            Some (string token)
        else
            None

    let private basic = Parser.make id atom

    let private parse parser (input : string) =
        Parser.execute parser input (Seq.toList input)

    let private rule before boundaries after construct =
        {
            ConsumeBeforeInitialToken = before
            BoundaryTokens = Seq.toList boundaries
            ConsumeAfterFinalToken = after
            Construct = construct
        }

    let private show name args =
        name
        + "("
        + (args |> List.map (Option.defaultValue "_") |> String.concat ",")
        + ")"

    let private bothOrders opener first second parser =
        [
            parser
            |> Parser.withBracketLike opener first
            |> Parser.withBracketLike opener second
            parser
            |> Parser.withBracketLike opener second
            |> Parser.withBracketLike opener first
        ]

    [<Test>]
    let ``Grouping and calls select by position even when nested`` () =
        let group = rule false ")" false (show "group")
        let call = rule true ")" false (show "call")

        for parser in bothOrders '(' group call basic do
            parse parser "f((x))" |> shouldEqual ("call(f,group(x))", [])
            parse parser "(f)()" |> shouldEqual ("call(group(f),_)", [])

    [<Test>]
    let ``A left consuming bracket cannot hide an ordinary prefix`` () =
        let parser =
            basic
            |> Parser.withUnaryPrefix '-' ((), 9) (fun x -> "-" + x)
            |> Parser.withBracketLike '-' (rule true "]" false (show "index"))

        parse parser "-x" |> shouldEqual ("-x", [])

    [<Test>]
    let ``Every empty segment pattern reaches exactly one constructor with the promised arguments`` () =
        for count in 0..4 do
            let boundaries = List.take count [ '1' .. '4' ]

            for mask in 0 .. (1 <<< count) - 1 do
                let segments =
                    boundaries
                    |> List.mapi (fun i tag -> (if mask &&& (1 <<< i) = 0 then None else Some "x"), tag)

                for trailing in [ None ; Some None ; Some (Some "y") ] do
                    let prefix = rule false boundaries trailing.IsSome (show "prefix")
                    let suffix = rule true boundaries trailing.IsSome (show "suffix")

                    let contents =
                        segments
                        |> List.map (fun (x, tag) -> Option.defaultValue "" x + string tag)
                        |> String.concat ""

                    let input = "[" + contents + (trailing |> Option.flatten |> Option.defaultValue "")
                    let args = List.map fst segments @ Option.toList trailing

                    for parser in bothOrders '[' prefix suffix basic do
                        parse parser input |> shouldEqual (show "prefix" args, [])
                        parse parser ("a" + input) |> shouldEqual (show "suffix" (Some "a" :: args), [])

    [<Test>]
    let ``A failed extension leaves the complete shorter match and its original remainder`` () =
        let grammar =
            basic
            |> Parser.withInfix '*' (7, 8) (fun l r -> l + "*" + r)
            |> Parser.withBracketLike '(' (rule false ")" false (show "group"))

        let short = rule false "]" false (show "short")
        let long = rule false "]!" false (show "long")

        for parser in bothOrders '[' short long grammar do
            for input, expected, rest in
                [
                    "[x]", "short(x)", []
                    "[x]*a", "short(x)*a", []
                    "([x])", "group(short(x))", []
                    "[x]y*", "short(x)", [ 'y' ; '*' ]
                    "[x]!", "long(x,_)", []
                    "[x]y!z", "long(x,y)", [ 'z' ]
                ] do
                parse parser input |> shouldEqual (expected, rest)

    [<Test>]
    let ``The shorter rule can still have an empty trailing segment`` () =
        let short = rule false "T" true (show "if")
        let long = rule false "TE" true (show "ifElse")

        for parser in bothOrders 'I' short long basic do
            parse parser "IxT" |> shouldEqual ("if(x,_)", [])
            parse parser "IxTE" |> shouldEqual ("ifElse(x,_,_)", [])

    [<Test>]
    let ``Failed empty segments do not discard rules starting with an expression`` () =
        let prefix = basic |> Parser.withUnaryPrefix '-' ((), 9) (fun x -> "-" + x)
        let group = rule false ")" false (show "group")
        let longer = rule false "-,)" false (show "long")

        for parser in bothOrders '(' group longer prefix do
            parse parser "(-a)" |> shouldEqual ("group(-a)", [])
            parse parser "(-a,b)" |> shouldEqual ("long(_,a,b)", [])

    [<Test>]
    let ``A shared body is parsed exactly once at each nesting depth`` () =
        let mutable visits = 0
        let mutable constructions = 0

        let countedAtom input token =
            if token = 'y' then
                visits <- visits + 1

            atom input token

        let short =
            rule
                false
                "T"
                true
                (fun args ->
                    constructions <- constructions + 1
                    show "if" args
                )

        let long = rule false "TE" true (show "ifElse")

        for parser in bothOrders 'I' short long (Parser.make id countedAtom) do
            parse parser "IxTIxTyEz" |> shouldEqual ("if(x,ifElse(x,y,z))", [])

            for depth in 1..12 do
                visits <- 0
                constructions <- 0
                let input = String.replicate depth "IxT" + "y"
                let expected = String.replicate depth "if(x," + "y" + String.replicate depth ")"
                parse parser input |> shouldEqual (expected, [])
                (visits, constructions) |> shouldEqual (1, depth)

    [<Test>]
    let ``Only ties at the winning depth are ambiguous and neither tied constructor runs`` () =
        let mutable called = false

        let tied =
            rule
                false
                "]"
                false
                (fun _ ->
                    called <- true
                    "short"
                )

        let parser =
            basic
            |> Parser.withBracketLike '[' tied
            |> Parser.withBracketLike '[' tied
            |> Parser.withBracketLike '[' (rule false "]!" false (show "long"))

        parse parser "[x]!" |> shouldEqual ("long(x,_)", [])
        let ex = Assert.Throws<System.Exception> (fun () -> parse parser "[x]" |> ignore)
        Assert.That (ex.Message, Does.Contain "Ambiguous")
        called |> shouldEqual false

    [<Test>]
    let ``A constructor failure is never treated as a grammar mismatch`` () =
        let error = System.InvalidOperationException "bad clause"

        let parser =
            basic
            |> Parser.withBracketLike '[' (rule false "]" false (show "short"))
            |> Parser.withBracketLike '[' (rule false "]!" false (fun _ -> raise error))

        let ex =
            Assert.Throws<System.InvalidOperationException> (fun () -> parse parser "[x]!" |> ignore)

        Assert.That (ex, Is.SameAs error)
