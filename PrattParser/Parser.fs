namespace WoofWare.PrattParser

/// Specification of how to parse things which act like brackets: that is, they start with a token,
/// then consume some stuff, then there's another token to mark the end.
///
/// Optionally you can specify that the bracket-like token consumes something at the end too:
/// for example, `if...then...` does not have a trailing "end-if".
/// The trailing clause will consume as much as it can, so e.g. `if foo then bar!` would parse as
/// `if foo then (bar!)`.
///
/// Optionally you can specify that the bracket-like token consumes something at the beginning too:
/// for example, `a.[3]` is a bracket pair `.[` and `]` with two inputs.
/// Note that you could use this to implement binary operators, but they will bind as loosely as possible
/// if you do this, and it's less efficient, and it's probably confusing to think about associativity.
///
/// Optionally you can specify a single construct with multiple delimiters:
/// for example, `if...then...else...` consumes three expressions.
type BracketLikeParser<'tokenTag, 'expr> =
    {
        /// Whether to consume input after the final token, e.g. like `if...then...else...` consumes,
        /// whereas `(...)` does not.
        ConsumeAfterFinalToken : bool
        /// Whether to consume the input before the initial token, e.g. like `a.[5]` consumes the `a`.
        ConsumeBeforeInitialToken : bool
        /// The successive list of delimiters after the initial delimiter that "opens the brackets".
        /// For example, this might be `[then]`, or `[then ; else]`, or `[')']`.
        BoundaryTokens : 'tokenTag list
        /// How to build an expression given that you've got all the constituent chunks that came
        /// between the delimiters.
        ///
        /// The input list length is determined as:
        /// (#BoundaryTokens) + (1 if ConsumeBeforeInitialToken else 0) + (1 if ConsumeAfterFinalToken else 0).
        /// For example:
        /// - `a.[5]` has BoundaryTokens=[']'], ConsumeBeforeInitialToken=true, ConsumeAfterFinalToken=false
        ///   and receives 2 elements: [Some a; Some 5]
        /// - `if...then...else` has BoundaryTokens=[then; else], ConsumeBeforeInitialToken=false,
        ///   ConsumeAfterFinalToken=true and receives 3 elements
        /// - `(...)` has BoundaryTokens=[')'], ConsumeBeforeInitialToken=false, ConsumeAfterFinalToken=false
        ///   and receives 1 element
        ///
        /// Each element is Some expr if that segment contained content, or None if the segment
        /// was empty. For segments before the final boundary token, a segment is empty if the next
        /// token is immediately a boundary token. For the final segment (when ConsumeAfterFinalToken=true),
        /// a segment is empty if the token stream is empty.
        /// For example, `[]` would pass `[None]` to a construct with one boundary token.
        Construct : 'expr option list -> 'expr
    }

// Each edge consumes a segment followed by its delimiter. Several rules may end
// at the same node. Ties only matter if that node wins.
type private Brackets<'tag, 'expr when 'tag : comparison> =
    {
        FinishHere : ('expr option list -> 'expr) list
        FinishAfterBody : ('expr option list -> 'expr) list
        Next : Map<'tag, Brackets<'tag, 'expr>>
    }

[<RequireQualifiedAccess>]
module private Brackets =
    let empty =
        {
            FinishHere = []
            FinishAfterBody = []
            Next = Map.empty
        }

    let add (rule : BracketLikeParser<'tag, 'expr>) opener roots =
        let rec insert remaining existing =
            let node = defaultArg existing empty

            match remaining with
            | tag :: tail ->
                Some
                    { node with
                        Next = Map.change tag (insert tail) node.Next
                    }
            | [] when rule.ConsumeAfterFinalToken ->
                Some
                    { node with
                        FinishAfterBody = rule.Construct :: node.FinishAfterBody
                    }
            | [] ->
                Some
                    { node with
                        FinishHere = rule.Construct :: node.FinishHere
                    }

        Map.change opener (insert rule.BoundaryTokens) roots

/// An entity which knows how to parse a stream of 'tokens into an 'expr.
type Parser<'tokenTag, 'token, 'expr> when 'tokenTag : comparison =
    private
        {
            GetTag : 'token -> 'tokenTag
            UnaryPrefix : Map<'tokenTag, (unit * int) * ('expr -> 'expr)>
            UnaryPostfix : Map<'tokenTag, (int * unit) * ('expr -> 'expr)>
            Infix : Map<'tokenTag, (int * int) * ('expr -> 'expr -> 'expr)>
            Atom : string -> 'token -> 'expr option
            PrefixBrackets : Map<'tokenTag, Brackets<'tokenTag, 'expr>>
            SuffixBrackets : Map<'tokenTag, Brackets<'tokenTag, 'expr>>
        }

/// Module for constructing and executing Parsers.
[<RequireQualifiedAccess>]
module Parser =
    /// The basic parser with the minimum possible information.
    /// You specify how to take a token and get a tag from it,
    /// and you specify how to convert atoms (such as constant ints, or variables) into expressions.
    ///
    /// The atom-parsing function is given the entire source string, as well as the 'token
    /// of which we are asking "is this an atom, and if so, how shall it be represented in the AST?".
    let make<'tokenTag, 'token, 'expr when 'tokenTag : comparison>
        (getTag : 'token -> 'tokenTag)
        (atoms : string -> 'token -> 'expr option)
        : Parser<'tokenTag, 'token, 'expr>
        =
        {
            GetTag = getTag
            UnaryPrefix = Map.empty
            UnaryPostfix = Map.empty
            Infix = Map.empty
            Atom = atoms
            PrefixBrackets = Map.empty
            SuffixBrackets = Map.empty
        }

    /// Add a prefix operator to this parser.
    /// The precedence is an int, where higher numbers bind more tightly.
    /// (Following [matklad](https://matklad.github.io/2020/04/13/simple-but-powerful-pratt-parsing.html), we
    /// express this as `unit * int` to make it clear that it's binding on the right.)
    let withUnaryPrefix<'tokenTag, 'token, 'expr when 'tokenTag : comparison>
        (tokenType : 'tokenTag)
        (precedence : unit * int)
        (construct : 'expr -> 'expr)
        (parser : Parser<'tokenTag, 'token, 'expr>)
        : Parser<'tokenTag, 'token, 'expr>
        =
        { parser with
            UnaryPrefix =
                parser.UnaryPrefix
                |> Map.change
                    tokenType
                    (fun existing ->
                        match existing with
                        | None -> Some (precedence, construct)
                        | Some _ -> failwithf "Duplicate unary prefix parser added for token %+A" tokenType
                    )
        }

    /// Add a postfix operator to this parser.
    /// The precedence is an int, where higher numbers bind more tightly.
    /// (Following [matklad](https://matklad.github.io/2020/04/13/simple-but-powerful-pratt-parsing.html), we
    /// express this as `int * unit` to make it clear that it's binding on the left.)
    let withUnaryPostfix<'tokenTag, 'token, 'expr when 'tokenTag : comparison>
        (tokenType : 'tokenTag)
        (precedence : int * unit)
        (construct : 'expr -> 'expr)
        (parser : Parser<'tokenTag, 'token, 'expr>)
        : Parser<'tokenTag, 'token, 'expr>
        =
        { parser with
            UnaryPostfix =
                parser.UnaryPostfix
                |> Map.change
                    tokenType
                    (fun existing ->
                        match existing with
                        | None -> Some (precedence, construct)
                        | Some _ -> failwithf "Duplicate unary postfix parser added for token %+A" tokenType
                    )
        }

    /// Add a binary infix operator to this parser.
    /// The precedence is a pair of ints, where higher numbers bind more tightly.
    ///
    /// For example, to make an operator associate on the left, you would give it
    /// tighter (higher-precedence) binding on the right, whereupon parsing would proceed as follows:
    ///
    /// 1 + 2 + 3 := 1 +2 +3
    ///
    /// after which the only possible bracketing that doesn't split up a tightly-bound operator is:
    ///
    /// (1 + 2) + 3
    ///
    /// This situation could be specified with a precedence of (n, n + 1), for example.
    let withInfix<'tokenTag, 'token, 'expr when 'tokenTag : comparison>
        (tokenType : 'tokenTag)
        (precedence : int * int)
        (construct : 'expr -> 'expr -> 'expr)
        (parser : Parser<'tokenTag, 'token, 'expr>)
        : Parser<'tokenTag, 'token, 'expr>
        =
        { parser with
            Infix =
                parser.Infix
                |> Map.change
                    tokenType
                    (fun existing ->
                        match existing with
                        | None -> Some (precedence, construct)
                        | Some _ -> failwithf "Duplicate infix parser added for token %+A" tokenType
                    )
        }

    /// Add a bracket-like parser to the parser, introduced by a given delimiter.
    /// See the docs for BracketLikeParser.
    ///
    /// Only rules whose ConsumeBeforeInitialToken agrees with the presence of a left operand
    /// compete. Among them the most matched boundaries win. A tie at the winning depth throws
    /// before either tied constructor runs. Exceptions from user callbacks propagate.
    let withBracketLike<'tokenTag, 'token, 'expr when 'tokenTag : comparison>
        (tokenType : 'tokenTag)
        (toAdd : BracketLikeParser<'tokenTag, 'expr>)
        (parser : Parser<'tokenTag, 'token, 'expr>)
        : Parser<'tokenTag, 'token, 'expr>
        =
        if toAdd.ConsumeBeforeInitialToken then
            { parser with
                SuffixBrackets = Brackets.add toAdd tokenType parser.SuffixBrackets
            }
        else
            { parser with
                PrefixBrackets = Brackets.add toAdd tokenType parser.PrefixBrackets
            }

    // Only syntax failures participate in fallback. Ambiguity and exceptions from
    // the caller's atom and constructor functions propagate unchanged.
    type private SyntaxError<'token> =
        | MissingOperand
        | UnexpectedToken of 'token
        | UnmatchedBracket of 'token

    // A missing delimiter lets the Pratt loop try the same token as an operator.
    // A malformed operand is an error unless an enclosing alternative can finish.
    type private BracketMatch<'token, 'expr> =
        | Matched of 'expr * 'token list
        | NoMatch
        | Malformed of SyntaxError<'token>

    let rec private parseBracketLike
        (parser : Parser<'tokenTag, 'token, 'expr>)
        (inputString : string)
        (opener : 'token)
        (node : Brackets<'tokenTag, 'expr>)
        (args : 'expr option list)
        (tokens : 'token list)
        : BracketMatch<'token, 'expr>
        =
        let ambiguous () =
            failwithf "Ambiguous parse for bracket-like construct at %+A" opener

        // A rule ending here owns none of the lookahead, even if a longer
        // alternative parsed an entire expression before failing.
        let finishHere otherwise =
            match node.FinishHere with
            | [] -> otherwise
            | [ construct ] -> Matched (construct (List.rev args), tokens)
            | _ -> ambiguous ()

        let finishAfter last rest otherwise =
            match node.FinishAfterBody, node.FinishHere with
            | [], _ -> finishHere otherwise
            | [ construct ], [] -> Matched (construct (List.rev (last :: args)), rest)
            | _ -> ambiguous ()

        let advance segment remaining =
            match remaining with
            | [] -> NoMatch
            | boundary :: tail ->
                match Map.tryFind (parser.GetTag boundary) node.Next with
                | None -> NoMatch
                | Some child -> parseBracketLike parser inputString opener child (segment :: args) tail

        if Map.isEmpty node.Next && node.FinishAfterBody.IsEmpty then
            finishHere NoMatch
        else
            match tokens with
            | [] -> finishAfter None [] (Malformed MissingOperand)
            | _ ->
                match advance None tokens with
                | Matched _ as matched -> matched
                | _ ->
                    // In "if x then y", y is both a potential segment before
                    // "else" and the last argument of the shorter rule.
                    match parseInner parser inputString tokens 0 with
                    | Error error -> finishHere (Malformed error)
                    | Ok (body, rest) ->
                        match advance (Some body) rest with
                        | Matched _ as matched -> matched
                        | mismatch -> finishAfter (Some body) rest mismatch

    and private parseInner
        (parser : Parser<'tokenTag, 'token, 'expr>)
        (inputString : string)
        (tokens : 'token list)
        (minBinding : int)
        : Result<'expr * 'token list, SyntaxError<'token>>
        =
        let start first rest =
            match parser.Atom inputString first with
            | Some atom -> Ok (atom, rest)
            | None ->

            let tag = parser.GetTag first

            match Map.tryFind tag parser.PrefixBrackets with
            | Some root ->
                match parseBracketLike parser inputString first root [] rest with
                | Matched (value, rest) -> Ok (value, rest)
                | NoMatch -> Error (UnmatchedBracket first)
                | Malformed error -> Error error
            | None ->
                match Map.tryFind tag parser.UnaryPrefix with
                | Some (((), precedence), assemble) ->
                    match parseInner parser inputString rest precedence with
                    | Ok (rhs, remaining) -> Ok (assemble rhs, remaining)
                    | Error error -> Error error
                | None -> Error (UnexpectedToken first)

        let rec go (lhs : 'expr) (tokens : 'token list) =
            match tokens with
            | [] -> Ok (lhs, [])
            | op :: rest ->

            let tag = parser.GetTag op

            let bracket =
                match Map.tryFind tag parser.SuffixBrackets with
                | Some root -> parseBracketLike parser inputString op root [ Some lhs ] rest
                | None -> NoMatch

            match bracket with
            | Malformed error -> Error error
            | Matched (result, remaining) -> go result remaining
            | NoMatch ->

            match Map.tryFind tag parser.UnaryPostfix with
            | Some ((precedence, ()), construct) ->
                if precedence < minBinding then
                    Ok (lhs, tokens)
                else
                    go (construct lhs) rest
            | None ->

            match Map.tryFind tag parser.Infix with
            | Some ((leftBinding, rightBinding), construct) when leftBinding >= minBinding ->
                match parseInner parser inputString rest rightBinding with
                | Ok (rhs, remaining) -> go (construct lhs rhs) remaining
                | Error error -> Error error
            | _ -> Ok (lhs, tokens)

        match tokens with
        | [] -> Error MissingOperand
        | first :: rest ->
            match start first rest with
            | Ok (lhs, remaining) -> go lhs remaining
            | Error error -> Error error

    /// Execute the given parser against a string which was tokenised in the given way.
    /// We give you the string so that you may have your tokens slice into it.
    ///
    /// Returns the parsed expression, and any leftover tokens that may be trailing.
    let execute<'tokenTag, 'token, 'expr when 'tokenTag : comparison>
        (parser : Parser<'tokenTag, 'token, 'expr>)
        (inputString : string)
        (tokens : 'token list)
        : 'expr * 'token list
        =
        match parseInner parser inputString tokens 0 with
        | Ok result -> result
        | Error MissingOperand -> failwith "cannot parse an empty list of tokens"
        | Error (UnexpectedToken token) -> failwithf "didn't get an atom or prefix, got: %+A" token
        | Error (UnmatchedBracket token) -> failwithf "Failed to parse any bracket-like parsers for %+A" token
