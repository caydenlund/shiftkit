use shiftkit::{grammar::*, parser::generator::generate_parser};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Token {
    Number(i64),
    Plus,
    Minus,
    Star,
    Slash,
    LParen,
    RParen,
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

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AstNode {
    Number(i64),
    BinOp(AstNodeId, BinOp, AstNodeId),
}

const NODE_ATOM: AstNodeType = AstNodeType(0);
const NODE_PRODUCT: AstNodeType = AstNodeType(1);
const NODE_SUM: AstNodeType = AstNodeType(2);

fn display_token_type(token_type: TokenType) -> String {
    match token_type {
        t if t == Token::Number(0).token_type() => String::from("NUMBER"),
        t if t == Token::Plus.token_type() => String::from("PLUS"),
        t if t == Token::Minus.token_type() => String::from("MINUS"),
        t if t == Token::Star.token_type() => String::from("STAR"),
        t if t == Token::Slash.token_type() => String::from("SLASH"),
        t if t == Token::LParen.token_type() => String::from("LPAREN"),
        t if t == Token::RParen.token_type() => String::from("RPAREN"),
        t if t == TokenType(u32::MAX) => String::from("EOF"),
        TokenType(t) => format!("TOKEN({t})"),
    }
}

fn display_node_type(node_type: AstNodeType) -> String {
    match node_type.0 {
        0 => String::from("atom"),
        1 => String::from("product"),
        2 => String::from("sum"),
        n => format!("node({n})"),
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

fn display_ast(ast_nodes: &[AstNode], node_id: AstNodeId) -> String {
    match ast_nodes[node_id.0] {
        AstNode::Number(n) => format!("{n}"),
        AstNode::BinOp(left_id, op, right_id) => {
            let left = display_ast(ast_nodes, left_id);
            let right = display_ast(ast_nodes, right_id);
            let op_str = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
            };
            format!("({left} {op_str} {right})")
        }
    }
}

fn main() {
    let grammar = {
        let mut grammar: Grammar<Token, AstNode> = Grammar::new(NODE_SUM);
        grammar.add_rule(
            NODE_SUM,
            &[NODE_PRODUCT.into()],
            |indices, _tokens, _nodes| ReductionResult::Forward(indices[0].as_ast_node_id()),
        );
        grammar.add_rule(
            NODE_SUM,
            &[
                NODE_SUM.into(),
                Token::Plus.token_type().into(),
                NODE_PRODUCT.into(),
            ],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::BinOp(
                    indices[0].as_ast_node_id(),
                    BinOp::Add,
                    indices[2].as_ast_node_id(),
                ))
            },
        );
        grammar.add_rule(
            NODE_SUM,
            &[
                NODE_SUM.into(),
                Token::Minus.token_type().into(),
                NODE_PRODUCT.into(),
            ],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::BinOp(
                    indices[0].as_ast_node_id(),
                    BinOp::Sub,
                    indices[2].as_ast_node_id(),
                ))
            },
        );
        grammar.add_rule(
            NODE_PRODUCT,
            &[NODE_ATOM.into()],
            |indices, _tokens, _nodes| ReductionResult::Forward(indices[0].as_ast_node_id()),
        );
        grammar.add_rule(
            NODE_PRODUCT,
            &[
                NODE_PRODUCT.into(),
                Token::Star.token_type().into(),
                NODE_ATOM.into(),
            ],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::BinOp(
                    indices[0].as_ast_node_id(),
                    BinOp::Mul,
                    indices[2].as_ast_node_id(),
                ))
            },
        );
        grammar.add_rule(
            NODE_PRODUCT,
            &[
                NODE_PRODUCT.into(),
                Token::Slash.token_type().into(),
                NODE_ATOM.into(),
            ],
            |indices, _tokens, _nodes| {
                ReductionResult::NewNode(AstNode::BinOp(
                    indices[0].as_ast_node_id(),
                    BinOp::Div,
                    indices[2].as_ast_node_id(),
                ))
            },
        );
        grammar.add_rule(
            NODE_ATOM,
            &[Token::Number(0).token_type().into()],
            |indices, tokens, _nodes| {
                let Token::Number(n) = tokens[indices[0].as_token_id().0] else {
                    unreachable!();
                };

                ReductionResult::NewNode(AstNode::Number(n))
            },
        );
        grammar.add_rule(
            NODE_ATOM,
            &[
                Token::LParen.token_type().into(),
                NODE_SUM.into(),
                Token::RParen.token_type().into(),
            ],
            |indices, _tokens, _nodes| ReductionResult::Forward(indices[1].as_ast_node_id()),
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
}
