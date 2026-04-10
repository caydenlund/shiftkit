use std::collections::HashMap;

use crate::grammar::{AstNodeType, Grammar, GrammarRuleId, HasTokenType, TokenType};

pub mod generator;

pub use generator::{Ambiguity, AmbiguityKind};

pub type StateId = usize;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Action {
    Shift(StateId),
    Reduce(GrammarRuleId),
    Accept,
}

#[derive(Clone)]
pub struct Parser<T: HasTokenType, A> {
    pub grammar: Grammar<T, A>,
    pub goto_table: Vec<HashMap<AstNodeType, usize>>,
    pub action_table: Vec<HashMap<TokenType, Action>>,
}
