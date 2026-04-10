pub mod builder;

/// Each token type has a unique ID
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TokenType(pub u32);

/// Each AST node type has a unique ID
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct AstNodeType(pub u32);

/// A single entry in a grammar rule - either a token type or AST node type
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GrammarItem {
    Token(TokenType),
    AstNode(AstNodeType),
}

impl From<TokenType> for GrammarItem {
    fn from(token: TokenType) -> Self {
        Self::Token(token)
    }
}

impl From<AstNodeType> for GrammarItem {
    fn from(node: AstNodeType) -> Self {
        Self::AstNode(node)
    }
}

/// Index into the token slice provided to the parser
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct TokenId(pub usize);

/// Index into the AST Vec
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub struct AstNodeId(pub usize);

/// Index is either a token position or AST node position
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum Index {
    Token(TokenId),
    AstNode(AstNodeId),
}

impl Index {
    /// Unwrap as `TokenId`
    ///
    /// # Panics
    ///
    /// Panics if the index is not a `Token` variant
    #[must_use]
    pub fn as_token_id(&self) -> TokenId {
        match self {
            Self::Token(id) => *id,
            Self::AstNode(_) => panic!("Expected Token, found AstNode"),
        }
    }

    /// Unwrap as `AstNodeId`
    ///
    /// # Panics
    ///
    /// Panics if the index is not an `AstNode` variant
    #[must_use]
    pub fn as_ast_node_id(&self) -> AstNodeId {
        match self {
            Self::AstNode(id) => *id,
            Self::Token(_) => panic!("Expected AstNode, found Token"),
        }
    }
}

/// Result of a reduction function - either creates a new node or forwards an existing one
#[derive(Debug, Clone)]
pub enum ReductionResult<A> {
    /// Create a new AST node and append it to the `Vec`
    NewNode(A),
    /// Reuse an existing AST node (for pass-through rules like `Sum -> Product`)
    Forward(AstNodeId),
}

/// Trait that tokens must implement to provide their token type
pub trait HasTokenType {
    fn token_type(&self) -> TokenType;
}

/// Reduction function signature
pub type ReductionFn<T, A> = fn(&[Index], &[T], &[A]) -> ReductionResult<A>;

/// A grammar rule with its reduction function
#[derive(Debug, Clone)]
pub struct GrammarRule<T, A> {
    pub result: AstNodeType,
    pub components: Vec<GrammarItem>,
    pub reduction: ReductionFn<T, A>,
}

/// Each grammar rule has a unique ID (the index into the `Grammar#rules` array)
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GrammarRuleId(pub usize);

/// A grammar defined as a set of grammar rules
#[derive(Clone)]
pub struct Grammar<T, A> {
    pub root_ast_node: AstNodeType,
    pub rules: Vec<GrammarRule<T, A>>,
}

impl<T, A> Grammar<T, A> {
    /// Create a new empty grammar
    #[must_use]
    pub fn new(root_ast_node: AstNodeType) -> Self {
        Self {
            rules: vec![GrammarRule {
                result: root_ast_node,
                components: vec![root_ast_node.into()],
                reduction: |indices, _, _| ReductionResult::Forward(indices[0].as_ast_node_id()),
            }],
            root_ast_node,
        }
    }

    /// Add a production rule to the grammar
    pub fn add_rule(
        &mut self,
        result: AstNodeType,
        components: &[GrammarItem],
        reduction: ReductionFn<T, A>,
    ) {
        self.rules.push(GrammarRule {
            result,
            components: components.to_vec(),
            reduction,
        });
    }

    /// Get a rule by its ID
    #[must_use]
    pub fn get_rule(&self, id: GrammarRuleId) -> &GrammarRule<T, A> {
        &self.rules[id.0]
    }
}
