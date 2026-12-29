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

    let private withMinus parser =
        Parser.withUnaryPrefix '-' ((), 9) (fun x -> "-" + x) parser

    [<Test>]
    let ``The longest rule wins across empty and populated segments before any constructor runs`` () =
        let mutable calls = []

        let construct name args =
            calls <- name :: calls
            show name args

        // On (-a,b) the first '-' is a boundary for one family and a prefix for the other.
        // Extending the empty rule past ')' fails, leaving the shorter rule viable.
        for sharedBoundary, prefix, prefixArgs in [ "", "", "" ; "_", "x_", "x," ] do
            let grammar =
                basic
                |> withMinus
                |> Parser.withBracketLike '(' (rule false (sharedBoundary + "-,)!") false (construct "extension"))

            for empty in [ "-" ; "-," ; "-,)" ] do
                for populated in [ ",)" ; "," ] do
                    let left = rule false (sharedBoundary + empty) false (construct "empty")
                    let right = rule false (sharedBoundary + populated) false (construct "populated")

                    for parser in bothOrders '(' left right grammar do
                        calls <- []
                        let input = "(" + prefix + "-a,b)"

                        match compare empty.Length populated.Length with
                        | 0 ->
                            let ex = Assert.Throws<System.Exception> (fun () -> parse parser input |> ignore)
                            Assert.That (ex.Message, Does.Contain "Ambiguous")
                            calls |> shouldEqual []
                        | n when n < 0 ->
                            parse parser input |> shouldEqual ("populated(" + prefixArgs + "-a,b)", [])
                            calls |> shouldEqual [ "populated" ]
                        | _ ->
                            let expected =
                                if empty = "-," then
                                    "empty(" + prefixArgs + "_,a)", [ 'b' ; ')' ]
                                else
                                    "empty(" + prefixArgs + "_,a,b)", []

                            parse parser input |> shouldEqual expected
                            calls |> shouldEqual [ "empty" ]

    [<Test>]
    let ``A tie on a shorter path cannot mask a deeper match`` () =
        let losing = rule false "-" false (fun _ -> failwith "losing constructor")

        let parser =
            basic
            |> withMinus
            |> Parser.withBracketLike '(' losing
            |> Parser.withBracketLike '(' losing
            |> Parser.withBracketLike '(' (rule false ",)" false (show "pair"))

        parse parser "(-a,b)" |> shouldEqual ("pair(-a,b)", [])

    [<Test>]
    let ``Nested unary retries share operands but keep their own binding powers`` () =
        let mutable atoms = 0
        let mutable groups = 0

        let countedAtom input token =
            if token = 'a' then
                atoms <- atoms + 1

            atom input token

        let group args =
            groups <- groups + 1
            show "group" args

        let parser =
            Parser.make id countedAtom
            |> withMinus
            |> Parser.withInfix '+' (5, 6) (fun l r -> "add(" + l + "," + r + ")")
            |> Parser.withBracketLike '(' (rule false ")" false group)
            |> Parser.withBracketLike '(' (rule false "-,)" false (show "long"))

        for depth in [ 1 ; 5 ; 15 ] do
            atoms <- 0
            groups <- 0
            let nested = String.replicate depth "(-" + "a" + String.replicate depth ")"
            let expected = String.replicate depth "group(-" + "a" + String.replicate depth ")"
            parse parser nested |> shouldEqual (expected, [])
            (atoms, groups) |> shouldEqual (1, depth)

        // The empty path reads (a+b) at binding 0. Unary minus needs just a at binding 9.
        parse parser "(-a+b)" |> shouldEqual ("group(add(-a,b))", [])
        parse parser "(-a+b,c)" |> shouldEqual ("long(_,add(a,b),c)", [])

    [<Test>]
    let ``Retries at the same binding power share the entire expression`` () =
        let mutable additions = 0

        let add l r =
            additions <- additions + 1
            "add(" + l + "," + r + ")"

        let parser =
            basic
            |> Parser.withUnaryPrefix '-' ((), 0) (fun x -> "-" + x)
            |> Parser.withInfix '+' (5, 6) add
            |> Parser.withBracketLike '(' (rule false ")" false (show "group"))
            |> Parser.withBracketLike '(' (rule false "-,)" false (show "long"))

        parse parser "(-a+b)" |> shouldEqual ("group(-add(a,b))", [])
        additions |> shouldEqual 1

    [<Test>]
    let ``An unmatched empty suffix still permits a postfix before the enclosing delimiter`` () =
        let grammar =
            basic
            |> Parser.withUnaryPostfix '!' (10, ()) (fun x -> x + "!")
            |> Parser.withBracketLike '!' (rule true ":]" false (show "index"))
            |> Parser.withBracketLike '(' (rule false ":)" false (show "pair"))

        for parser in
            [
                grammar
                grammar |> Parser.withBracketLike '!' (rule true "]" false (show "other"))
            ] do
            parse parser "(a!:b)" |> shouldEqual ("pair(a!,b)", [])
            parse parser "a!:b" |> shouldEqual ("a!", [ ':' ; 'b' ])
            parse parser "a!:b]" |> shouldEqual ("index(a,_,b)", [])

    [<Test>]
    let ``A delimiter seen immediately is ineligible for the populated segment`` () =
        let grammar =
            basic
            |> withMinus
            |> Parser.withBracketLike '(' (rule false "-)" false (show "split"))

        for parser in
            [
                grammar
                grammar |> Parser.withBracketLike '(' (rule false ")" false (show "group"))
            ] do
            parse parser "(-a)" |> shouldEqual ("split(_,a)", [])

            let ex = Assert.Throws<System.Exception> (fun () -> parse parser "(-a-b)" |> ignore)
            Assert.That (ex.Message, Does.Contain "Failed to parse any bracket-like")
