/// Each token type has a unique ID
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct TokenType(pub u32);

/// Each AST node type has a unique ID
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct AstNodeType(pub u32);

/// A single entry in a grammar rule - either a token type or AST node type
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum GrammarItem {
    Token(TokenType),
    AstNode(AstNodeType),
}

/// A grammar rule, a series of production items that are combined to produce a new AST node
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GrammarRule {
    pub result: AstNodeType,
    pub components: Vec<GrammarItem>,
}

/// Each grammar rule has a unique ID (the index into the `Grammar#rules` array)
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GrammarRuleId(pub usize);

/// A grammar defined as a set of grammar rules
#[derive(Debug, Clone)]
pub struct Grammar {
    pub rules: Vec<GrammarRule>,
}
