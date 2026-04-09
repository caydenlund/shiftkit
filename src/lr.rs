use std::collections::HashSet;

use crate::grammar::{GrammarRuleId, TokenType};

/// Represents an LR(0) item
pub struct Lr0Item {
    /// Grammar rule represented
    pub rule: GrammarRuleId,
    /// Index into this grammar rule
    pub index: usize,
}

/// Represents an LR(1) item
pub struct Lr1Item {
    /// Grammar rule represented
    pub rule: GrammarRuleId,
    /// Index into this grammar rule
    pub index: usize,
    /// Lookahead token type
    pub lookahead: TokenType,
}

/// Represents a LALR(1) item
pub struct LalrItem {
    /// Grammar rule represented
    pub rule: GrammarRuleId,
    /// Index into this grammar rule
    pub index: usize,
    /// Lookahead token types
    pub lookaheads: HashSet<TokenType>,
}
