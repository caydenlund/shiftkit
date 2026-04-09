use crate::grammar::{Grammar, HasTokenType};

pub struct Parser<T: HasTokenType, A> {
    pub grammar: Grammar<T, A>,
}

impl<T: HasTokenType, A> Parser<T, A> {
    /// Create a new parser from a grammar
    #[must_use] 
    pub const fn from_grammar(grammar: Grammar<T, A>) -> Self {
        Self { grammar }
    }
}
