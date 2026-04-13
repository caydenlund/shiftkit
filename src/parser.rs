use std::collections::HashMap;

use crate::grammar::{
    AstNodeId, AstNodeType, Grammar, GrammarRuleId, HasTokenType, Index, ReductionResult, TokenType,
};

pub mod generator;

pub use generator::{Ambiguity, AmbiguityKind};

pub type StateId = usize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Action {
    Shift(StateId),
    Reduce(GrammarRuleId),
    Accept,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParseError {
    UnexpectedToken {
        state: StateId,
        token_type: TokenType,
        position: usize,
    },
    UnexpectedEof {
        state: StateId,
    },
}

#[derive(Clone)]
pub struct Parser<T: HasTokenType, A> {
    pub grammar: Grammar<T, A>,
    pub goto_table: Vec<HashMap<AstNodeType, usize>>,
    pub action_table: Vec<HashMap<TokenType, Action>>,
}

const TOKEN_EOF: TokenType = TokenType(u32::MAX);

impl<T: HasTokenType, A> Parser<T, A> {
    /// Parses a sequence of tokens using the LALR parser.
    ///
    /// # Errors
    ///
    /// Returns `ParseError::UnexpectedToken` if an unexpected token is encountered.
    /// Returns `ParseError::UnexpectedEof` if the end of input is reached unexpectedly.
    ///
    /// # Panics
    ///
    /// This function should not panic under normal operation. Internal assertions expect
    /// the state and value stacks to be non-empty during parsing, which is guaranteed
    /// by the parser's initialization and operation.
    pub fn parse(&self, tokens: &[T]) -> Result<(AstNodeId, Vec<A>), ParseError> {
        let mut state_stack: Vec<StateId> = vec![0];
        let mut value_stack: Vec<Index> = Vec::new();
        let mut ast_nodes: Vec<A> = Vec::new();
        let mut position = 0;

        loop {
            let current_state = *state_stack.last().expect("State stack should not be empty");
            let lookahead_token_type = if position < tokens.len() {
                tokens[position].token_type()
            } else {
                TOKEN_EOF
            };

            let action = self.action_table[current_state]
                .get(&lookahead_token_type)
                .ok_or_else(|| {
                    if lookahead_token_type == TOKEN_EOF {
                        ParseError::UnexpectedEof {
                            state: current_state,
                        }
                    } else {
                        ParseError::UnexpectedToken {
                            state: current_state,
                            token_type: lookahead_token_type,
                            position,
                        }
                    }
                })?;

            match action {
                Action::Shift(next_state) => {
                    value_stack.push(Index::Token(crate::grammar::TokenId(position)));
                    state_stack.push(*next_state);
                    position += 1;
                }
                Action::Reduce(rule_id) => {
                    let rule = self.grammar.get_rule(*rule_id);
                    let component_count = rule.components.len();

                    // Pop states and values
                    state_stack.truncate(state_stack.len() - component_count);
                    let popped_indices: Vec<Index> = value_stack
                        .drain(value_stack.len() - component_count..)
                        .collect();

                    // Execute reduction function
                    let result_node_id = match (rule.reduction)(&popped_indices, tokens, &ast_nodes)
                    {
                        ReductionResult::NewNode(node) => {
                            let node_id = AstNodeId(ast_nodes.len());
                            ast_nodes.push(node);
                            node_id
                        }
                        ReductionResult::Forward(node_id) => node_id,
                    };

                    // Push the result onto value stack
                    value_stack.push(Index::AstNode(result_node_id));

                    // Goto next state
                    let current_state =
                        *state_stack.last().expect("State stack should not be empty");
                    let next_state = self.goto_table[current_state]
                        .get(&rule.result)
                        .expect("Goto table should have entry for reduction result");
                    state_stack.push(*next_state);
                }
                Action::Accept => {
                    // The final value should be the root AST node
                    let root_id = value_stack
                        .last()
                        .expect("Value stack should contain result")
                        .as_ast_node_id();
                    return Ok((root_id, ast_nodes));
                }
            }
        }
    }
}
