use std::collections::HashSet;

use crate::grammar::{GrammarRuleId, TokenType};

/// Represents an LR(0) item: a grammar rule with a position marker (dot)
/// Example: "E -> E . + T" (rule for "E -> E + T" with dot before "+")
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lr0Item {
    /// Grammar rule represented
    pub rule: GrammarRuleId,
    /// Index into this grammar rule (position of the dot)
    pub index: usize,
}

impl Lr0Item {
    /// Create a new LR(0) item
    #[must_use]
    pub const fn new(rule: GrammarRuleId, index: usize) -> Self {
        Self { rule, index }
    }

    /// Check if the dot is at the end of the rule (ready to reduce)
    #[must_use]
    pub const fn is_complete(&self, rule_length: usize) -> bool {
        self.index >= rule_length
    }
}

/// Represents an LR(1) item: an LR(0) item with a single lookahead token
/// Example: "E -> E . + T", "$"  (with "$" as lookahead)
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lr1Item {
    /// Grammar rule represented
    pub rule: GrammarRuleId,
    /// Index into this grammar rule (position of the dot)
    pub index: usize,
    /// Lookahead token type
    pub lookahead: TokenType,
}

impl Lr1Item {
    /// Create a new LR(1) item
    #[must_use]
    pub const fn new(rule: GrammarRuleId, index: usize, lookahead: TokenType) -> Self {
        Self {
            rule,
            index,
            lookahead,
        }
    }

    /// Check if the dot is at the end of the rule (ready to reduce)
    #[must_use]
    pub const fn is_complete(&self, rule_length: usize) -> bool {
        self.index >= rule_length
    }

    /// Get the LR(0) core of this item (without lookahead)
    #[must_use]
    pub const fn core(&self) -> Lr0Item {
        Lr0Item {
            rule: self.rule,
            index: self.index,
        }
    }
}

/// Represents a LALR(1) item: an LR(0) item with a set of lookahead tokens
/// This is what LALR(1) parsers use - combining LR(1) states with the same core
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LalrItem {
    /// Grammar rule represented
    pub rule: GrammarRuleId,
    /// Index into this grammar rule (position of the dot)
    pub index: usize,
    /// Lookahead token types (merged from multiple LR(1) items with same core)
    pub lookaheads: HashSet<TokenType>,
}

impl LalrItem {
    /// Create a new LALR(1) item with a single lookahead
    #[must_use]
    pub fn new(rule: GrammarRuleId, index: usize, lookahead: TokenType) -> Self {
        let mut lookaheads = HashSet::new();
        lookaheads.insert(lookahead);
        Self {
            rule,
            index,
            lookaheads,
        }
    }

    /// Create a new LALR(1) item with multiple lookaheads
    #[must_use]
    pub const fn with_lookaheads(
        rule: GrammarRuleId,
        index: usize,
        lookaheads: HashSet<TokenType>,
    ) -> Self {
        Self {
            rule,
            index,
            lookaheads,
        }
    }

    /// Check if the dot is at the end of the rule (ready to reduce)
    #[must_use]
    pub const fn is_complete(&self, rule_length: usize) -> bool {
        self.index >= rule_length
    }

    /// Get the LR(0) core of this item (without lookaheads)
    #[must_use]
    pub const fn core(&self) -> Lr0Item {
        Lr0Item {
            rule: self.rule,
            index: self.index,
        }
    }

    /// Add a lookahead token to this item
    pub fn add_lookahead(&mut self, lookahead: TokenType) -> bool {
        self.lookaheads.insert(lookahead)
    }

    /// Merge lookaheads from another LALR item with the same core
    /// Returns true if any new lookaheads were added
    pub fn merge_lookaheads(&mut self, other: &Self) -> bool {
        let original_len = self.lookaheads.len();
        self.lookaheads.extend(&other.lookaheads);
        self.lookaheads.len() > original_len
    }
}
