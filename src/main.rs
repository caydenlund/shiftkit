use shiftkit::{grammar::*, parser::generator::generate_parser};

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Number(i64),
    Identifier(String),
    Let,    // 'let'
    Assign, // '='
    Plus,   // '+'
    Minus,  // '-'
    Star,   // '*'
    Slash,  // '/'
    LParen, // '('
    RParen, // ')'
}

impl HasTokenType for Token {
    fn token_type(&self) -> TokenType {
        match self {
            Token::Number(_) => TokenType(0),
            Token::Plus => TokenType(1),
            Token::Minus => TokenType(2),
            Token::Star => TokenType(3),
            Token::Slash => TokenType(4),
            Token::LParen => TokenType(5),
            Token::RParen => TokenType(6),
            Token::Identifier(_) => TokenType(7),
            Token::Let => TokenType(8),
            Token::Assign => TokenType(9),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
}

type ExprId = AstNodeId;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Expr {
    Number(i64),
    Identifier(String),
    BinOp(AstNodeId, BinOp, ExprId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Statement {
    Expr(ExprId),
    Assign(String, ExprId),
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AstNode {
    Expr(Expr),
    Statement(Statement),
}

const NODE_STATEMENT: AstNodeType = AstNodeType(0);
const NODE_EXPR: AstNodeType = AstNodeType(1);

const NODE_EXPR_ATOM: AstNodeType = AstNodeType(2);
const NODE_EXPR_PRODUCT: AstNodeType = AstNodeType(3);
const NODE_EXPR_SUM: AstNodeType = AstNodeType(4);

fn display_token_type(token_type: TokenType) -> String {
    match token_type {
        t if t == Token::Number(0).token_type() => String::from("NUMBER"),
        t if t == Token::Plus.token_type() => String::from("PLUS"),
        t if t == Token::Minus.token_type() => String::from("MINUS"),
        t if t == Token::Star.token_type() => String::from("STAR"),
        t if t == Token::Slash.token_type() => String::from("SLASH"),
        t if t == Token::LParen.token_type() => String::from("LPAREN"),
        t if t == Token::RParen.token_type() => String::from("RPAREN"),
        t if t == Token::Identifier("".into()).token_type() => String::from("IDENTIFIER"),
        t if t == Token::Let.token_type() => String::from("LET"),
        t if t == Token::Assign.token_type() => String::from("ASSIGN"),
        t if t == TokenType(u32::MAX) => String::from("EOF"),
        TokenType(t) => format!("TOKEN({t})"),
    }
}

fn display_node_type(node_type: AstNodeType) -> String {
    match node_type {
        NODE_STATEMENT => String::from("statement"),
        NODE_EXPR => String::from("expr"),
        NODE_EXPR_ATOM => String::from("expr_atom"),
        NODE_EXPR_PRODUCT => String::from("expr_product"),
        NODE_EXPR_SUM => String::from("expr_sum"),
        AstNodeType(n) => format!("node({n})"),
    }
}

fn display_grammar_item(grammar_item: GrammarItem) -> String {
    match grammar_item {
        GrammarItem::Token(token_type) => display_token_type(token_type),
        GrammarItem::AstNode(ast_node_type) => display_node_type(ast_node_type),
    }
}

fn display_rule<T: HasTokenType, A>(grammar_rule: &GrammarRule<T, A>) -> String {
    format!(
        "{} => {}",
        display_node_type(grammar_rule.result),
        grammar_rule
            .components
            .iter()
            .copied()
            .map(display_grammar_item)
            .collect::<Vec<_>>()
            .join(" ")
    )
}

fn display_lr0_item<T: HasTokenType, A>(grammar_rule: &GrammarRule<T, A>, index: usize) -> String {
    format!(
        "{} => {}",
        display_node_type(grammar_rule.result),
        grammar_rule
            .components
            .iter()
            .copied()
            .take(index)
            .map(display_grammar_item)
            .chain(std::iter::once(String::from(".")))
            .chain(
                grammar_rule
                    .components
                    .iter()
                    .copied()
                    .skip(index)
                    .map(display_grammar_item)
            )
            .collect::<Vec<_>>()
            .join(" ")
    )
}

fn display_bin_op(bin_op: &BinOp) -> String {
    match bin_op {
        BinOp::Add => "+".into(),
        BinOp::Sub => "-".into(),
        BinOp::Mul => "*".into(),
        BinOp::Div => "/".into(),
    }
}

fn display_expr(ast_nodes: &[AstNode], expr: &Expr) -> String {
    match expr {
        Expr::Number(n) => n.to_string(),
        Expr::Identifier(i) => i.to_string(),
        Expr::BinOp(lhs, bin_op, rhs) => format!(
            "({} {} {})",
            display_ast(ast_nodes, *lhs),
            display_bin_op(bin_op),
            display_ast(ast_nodes, *rhs)
        ),
    }
}

fn display_statement(ast_nodes: &[AstNode], statement: &Statement) -> String {
    match statement {
        Statement::Expr(ast_node_id) => display_ast(ast_nodes, *ast_node_id),
        Statement::Assign(ident, ast_node_id) => {
            format!("{ident} = {}", display_ast(ast_nodes, *ast_node_id))
        }
    }
}

fn display_ast(ast_nodes: &[AstNode], node_id: AstNodeId) -> String {
    match &ast_nodes[node_id.0] {
        AstNode::Expr(expr) => display_expr(ast_nodes, expr),
        AstNode::Statement(statement) => display_statement(ast_nodes, statement),
    }
}

fn main() {
    let grammar = {
        let mut grammar: Grammar<Token, AstNode> = Grammar::new(NODE_STATEMENT);
        // statement => expr
        grammar.add_rule(
            NODE_STATEMENT,
            &[NODE_EXPR.into()],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::Statement(Statement::Expr(
                    indices[0].as_ast_node_id(),
                )))
            },
        );
        // statement => identifier ASSIGN expr
        grammar.add_rule(
            NODE_STATEMENT,
            &[
                Token::Identifier("".into()).token_type().into(),
                Token::Assign.token_type().into(),
                NODE_EXPR.into(),
            ],
            |indices, tokens, _nodes| {
                let Token::Identifier(i) = &tokens[indices[0].as_token_id().0] else {
                    unreachable!()
                };
                ReductionResult::NewNode(AstNode::Statement(Statement::Assign(
                    i.clone(),
                    indices[2].as_ast_node_id(),
                )))
            },
        );
        // expr => expr_sum
        grammar.add_rule(
            NODE_EXPR,
            &[NODE_EXPR_SUM.into()],
            |indices, _tokens, _nodes| ReductionResult::Forward(indices[0].as_ast_node_id()),
        );
        // expr_sum => expr_product
        grammar.add_rule(
            NODE_EXPR_SUM,
            &[NODE_EXPR_PRODUCT.into()],
            |indices, _tokens, _nodes| ReductionResult::Forward(indices[0].as_ast_node_id()),
        );
        // expr_product => expr_atom
        grammar.add_rule(
            NODE_EXPR_PRODUCT,
            &[NODE_EXPR_ATOM.into()],
            |indices, _tokens, _nodes| ReductionResult::Forward(indices[0].as_ast_node_id()),
        );
        // expr_atom => IDENTIFIER
        grammar.add_rule(
            NODE_EXPR_ATOM,
            &[Token::Identifier("".into()).token_type().into()],
            |indices, tokens, _nodes| {
                let Token::Identifier(i) = &tokens[indices[0].as_token_id().0] else {
                    unreachable!()
                };
                ReductionResult::NewNode(AstNode::Expr(Expr::Identifier(i.clone())))
            },
        );
        // expr_atom => NUMBER
        grammar.add_rule(
            NODE_EXPR_ATOM,
            &[Token::Number(0).token_type().into()],
            |indices, tokens, _nodes| {
                let Token::Number(n) = &tokens[indices[0].as_token_id().0] else {
                    unreachable!()
                };
                ReductionResult::NewNode(AstNode::Expr(Expr::Number(*n)))
            },
        );
        // expr_atom => ( expr )
        grammar.add_rule(
            NODE_EXPR_ATOM,
            &[
                Token::LParen.token_type().into(),
                NODE_EXPR.into(),
                Token::RParen.token_type().into(),
            ],
            |indices, _tokens, _nodes| ReductionResult::Forward(indices[1].as_ast_node_id()),
        );

        // expr_sum => expr_sum + expr_product
        grammar.add_rule(
            NODE_EXPR_SUM,
            &[
                NODE_EXPR_SUM.into(),
                Token::Plus.token_type().into(),
                NODE_EXPR_PRODUCT.into(),
            ],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::Expr(Expr::BinOp(
                    indices[0].as_ast_node_id(),
                    BinOp::Add,
                    indices[2].as_ast_node_id(),
                )))
            },
        );
        // expr_sum => expr_sum - expr_product
        grammar.add_rule(
            NODE_EXPR_SUM,
            &[
                NODE_EXPR_SUM.into(),
                Token::Minus.token_type().into(),
                NODE_EXPR_PRODUCT.into(),
            ],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::Expr(Expr::BinOp(
                    indices[0].as_ast_node_id(),
                    BinOp::Sub,
                    indices[2].as_ast_node_id(),
                )))
            },
        );

        // expr_product => expr_product * expr_atom
        grammar.add_rule(
            NODE_EXPR_PRODUCT,
            &[
                NODE_EXPR_PRODUCT.into(),
                Token::Star.token_type().into(),
                NODE_EXPR_ATOM.into(),
            ],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::Expr(Expr::BinOp(
                    indices[0].as_ast_node_id(),
                    BinOp::Mul,
                    indices[2].as_ast_node_id(),
                )))
            },
        );
        // expr_product => expr_product / expr_athm
        grammar.add_rule(
            NODE_EXPR_PRODUCT,
            &[
                NODE_EXPR_PRODUCT.into(),
                Token::Slash.token_type().into(),
                NODE_EXPR_ATOM.into(),
            ],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::Expr(Expr::BinOp(
                    indices[0].as_ast_node_id(),
                    BinOp::Div,
                    indices[2].as_ast_node_id(),
                )))
            },
        );

        grammar
    };

    let (parser, ambiguities) = generate_parser(grammar);

    // Print ambiguities to stderr
    for ambiguity in &ambiguities {
        use shiftkit::parser::AmbiguityKind;
        match &ambiguity.kind {
            AmbiguityKind::ReduceReduce { rules, chosen } => {
                eprintln!(
                    "Warning: REDUCE/REDUCE conflict in state {} for token {}",
                    ambiguity.state,
                    display_token_type(ambiguity.token)
                );
                for &rule_id in rules {
                    let rule = parser.grammar.get_rule(rule_id);
                    eprintln!("         Rule {}: {}", rule_id.0, display_rule(rule));
                }
                eprintln!("         Chosen: Rule {}", chosen.0);
            }
            AmbiguityKind::ShiftReduce {
                shift_items,
                reduce_rules,
            } => {
                eprintln!(
                    "Warning: SHIFT/REDUCE conflict in state {} for token {}",
                    ambiguity.state,
                    display_token_type(ambiguity.token)
                );
                for item in shift_items {
                    let rule = parser.grammar.get_rule(item.rule);
                    eprintln!(
                        "         Rule {}: Shift {}",
                        item.rule.0,
                        display_lr0_item(rule, item.index)
                    );
                }
                for &rule_id in reduce_rules {
                    let rule = parser.grammar.get_rule(rule_id);
                    eprintln!("         Rule {}: Reduce {}", rule_id.0, display_rule(rule));
                }
            }
        }
    }

    println!("Rules:");
    parser
        .grammar
        .rules
        .iter()
        .enumerate()
        .for_each(|(id, r)| println!("    {id}: {}", display_rule(r)));

    println!("\nTesting parser:");

    // Test: 2 + 3 * 4
    let tokens = vec![
        Token::Number(2),
        Token::Plus,
        Token::Number(3),
        Token::Star,
        Token::Number(4),
    ];

    match parser.parse(&tokens) {
        Ok((root_id, ast_nodes)) => {
            println!("Parse successful!");
            println!("Expression: {}", display_ast(&ast_nodes, root_id));
        }
        Err(e) => {
            eprintln!("Parse error: {:?}", e);
        }
    }

    // Test: (5 - 1) * 2
    let tokens2 = vec![
        Token::LParen,
        Token::Number(5),
        Token::Minus,
        Token::Number(1),
        Token::RParen,
        Token::Star,
        Token::Number(2),
    ];

    match parser.parse(&tokens2) {
        Ok((root_id, ast_nodes)) => {
            println!("\nParse successful!");
            println!("Expression: {}", display_ast(&ast_nodes, root_id));
        }
        Err(e) => {
            eprintln!("Parse error: {:?}", e);
        }
    }

    // Test: (5 * 2
    let tokens2 = vec![
        Token::LParen,
        Token::Number(5),
        Token::Star,
        Token::Number(2),
    ];

    match parser.parse(&tokens2) {
        Ok((root_id, ast_nodes)) => {
            println!("\nParse successful!");
            println!("Expression: {}", display_ast(&ast_nodes, root_id));
        }
        Err(e) => {
            eprintln!("Parse error: {:?}", e);
        }
    }

    // Test: 5 * 2 +
    let tokens2 = vec![Token::Number(5), Token::Star, Token::Number(2), Token::Plus];

    match parser.parse(&tokens2) {
        Ok((root_id, ast_nodes)) => {
            println!("\nParse successful!");
            println!("Expression: {}", display_ast(&ast_nodes, root_id));
        }
        Err(e) => {
            eprintln!("Parse error: {:?}", e);
        }
    }

    // Test: / 5 * 2
    let tokens2 = vec![
        Token::Slash,
        Token::Number(5),
        Token::Star,
        Token::Number(2),
    ];

    match parser.parse(&tokens2) {
        Ok((root_id, ast_nodes)) => {
            println!("\nParse successful!");
            println!("Expression: {}", display_ast(&ast_nodes, root_id));
        }
        Err(e) => {
            eprintln!("Parse error: {:?}", e);
        }
    }

    // Test: 1 / 5 * 2
    let tokens2 = vec![
        Token::Number(1),
        Token::Slash,
        Token::Number(5),
        Token::Star,
        Token::Number(2),
    ];

    match parser.parse(&tokens2) {
        Ok((root_id, ast_nodes)) => {
            println!("\nParse successful!");
            println!("Expression: {}", display_ast(&ast_nodes, root_id));
        }
        Err(e) => {
            eprintln!("Parse error: {:?}", e);
        }
    }

    // Test: x = 5 * 3
    let tokens3 = vec![
        Token::Identifier("x".into()),
        Token::Assign,
        Token::Number(5),
        Token::Star,
        Token::Number(3),
    ];

    match parser.parse(&tokens3) {
        Ok((root_id, ast_nodes)) => {
            println!("\nParse successful!");
            println!("Expression: {}", display_ast(&ast_nodes, root_id));
        }
        Err(e) => {
            eprintln!("Parse error: {:?}", e);
        }
    }
}
