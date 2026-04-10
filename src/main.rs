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

fn main() {
    let grammar = {
        let mut grammar: Grammar<Token, AstNode> = Grammar::new(NODE_SUM);
        grammar.add_rule(
            NODE_SUM,
            &[Token::Number(0).token_type().into()],
            |indices, tokens, _nodes| {
                let Token::Number(n) = tokens[indices[0].as_token_id().0] else {
                    unreachable!()
                };

                ReductionResult::NewNode(AstNode::Number(n))
            },
        );
        grammar.add_rule(
            NODE_SUM,
            &[
                NODE_SUM.into(),
                Token::Plus.token_type().into(),
                NODE_SUM.into(),
            ],
            |indices, tokens, _nodes| {
                let Token::Number(n) = tokens[indices[0].as_token_id().0] else {
                    unreachable!()
                };

                ReductionResult::NewNode(AstNode::Number(n))
            },
        );
        // grammar.add_rule(
        //     NODE_SUM,
        //     &[NODE_PRODUCT.into()],
        //     |_indices, _tokens, _ast_nodes| ReductionResult::Forward(AstNodeId(0)),
        // );
        // grammar.add_rule(
        //     NODE_PRODUCT,
        //     &[NODE_ATOM.into()],
        //     |_indices, _tokens, _ast_nodes| ReductionResult::Forward(AstNodeId(0)),
        // );
        // grammar.add_rule(
        //     NODE_ATOM,
        //     &[Token::Number(0).token_type().into()],
        //     |_indices, _tokens, _ast_nodes| ReductionResult::Forward(AstNodeId(0)),
        // );
        grammar
    };

    let parser = generate_parser(grammar);
    println!("Rules:");
    parser.grammar.rules.iter().enumerate().for_each(|(id, r)| {
        println!(
            "    {id}: '{:?}' => {}",
            r.result,
            r.components
                .iter()
                .map(|c| format!("'{c:?}'"))
                .collect::<Vec<_>>()
                .join(" ")
        )
    });
}
